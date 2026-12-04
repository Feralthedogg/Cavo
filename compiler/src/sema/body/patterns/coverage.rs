use super::*;

const SIGN_BIT: u128 = 1u128 << 127;
const MAX_MISSING: usize = 8;

#[derive(Clone, Copy, PartialEq, Eq)]
enum ScalarKind {
    Signed { bits: u16 },
    Unsigned { bits: u16 },
    Char,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct Interval {
    lo: u128,
    hi: u128,
}

#[derive(Clone)]
enum Cover {
    Any,
    Bool(bool),
    Int(Interval),
    Variant(DefId, Vec<Cover>),
    Record(Vec<Cover>),
    Or(Vec<Cover>),
    Scalar,
}

struct Constructor {
    variant: Option<DefId>,
    boolean: Option<bool>,
    record: Option<DefId>,
    fields: Vec<TyId>,
}

impl ScalarKind {
    fn from_ty(ty: &Ty) -> Option<Self> {
        match *ty {
            Ty::Char => Some(Self::Char),
            Ty::Integer { signed, bits } => {
                let bits = if bits == 0 { 64 } else { bits };
                Some(if signed {
                    Self::Signed { bits }
                } else {
                    Self::Unsigned { bits }
                })
            }
            _ => None,
        }
    }

    fn domain(self) -> Vec<Interval> {
        match self {
            Self::Char => vec![
                Interval { lo: 0, hi: 0xD7FF },
                Interval {
                    lo: 0xE000,
                    hi: 0x10_FFFF,
                },
            ],
            Self::Unsigned { bits } => vec![Interval {
                lo: 0,
                hi: unsigned_max(bits),
            }],
            Self::Signed { bits } => {
                let half = 1u128 << (bits - 1);
                vec![Interval {
                    lo: SIGN_BIT - half,
                    hi: SIGN_BIT + (half - 1),
                }]
            }
        }
    }

    fn encode(self, constant: &hir::Constant) -> Option<u128> {
        match (self, constant) {
            (Self::Char, hir::Constant::Char(value)) => Some(u128::from(u32::from(*value))),
            (
                Self::Unsigned { bits },
                hir::Constant::Integer {
                    magnitude,
                    negative,
                },
            ) => (!*negative || *magnitude == 0)
                .then_some(*magnitude)
                .filter(|value| *value <= unsigned_max(bits)),
            (
                Self::Signed { bits },
                hir::Constant::Integer {
                    magnitude,
                    negative,
                },
            ) => {
                let half = 1u128 << (bits - 1);
                if *negative && *magnitude != 0 {
                    (*magnitude <= half).then(|| SIGN_BIT - *magnitude)
                } else {
                    (*magnitude < half).then(|| SIGN_BIT + *magnitude)
                }
            }
            _ => None,
        }
    }

    fn encode_range(
        self,
        start: &hir::Constant,
        end: &hir::Constant,
        inclusive: bool,
    ) -> Option<Interval> {
        let lo = self.encode(start)?;
        let raw_hi = self.encode(end)?;
        let hi = if inclusive {
            raw_hi
        } else {
            raw_hi.checked_sub(1)?
        };
        (lo <= hi).then_some(Interval { lo, hi })
    }

    fn format_value(self, key: u128) -> String {
        match self {
            Self::Char => char::from_u32(key as u32)
                .map_or_else(|| format!("'\\u{{{:X}}}'", key), |c| format!("{c:?}")),
            Self::Unsigned { .. } => key.to_string(),
            Self::Signed { .. } => ((key ^ SIGN_BIT) as i128).to_string(),
        }
    }

    fn format_interval(self, interval: Interval) -> String {
        if interval.lo == interval.hi {
            self.format_value(interval.lo)
        } else {
            format!(
                "{}..={}",
                self.format_value(interval.lo),
                self.format_value(interval.hi)
            )
        }
    }
}

fn unsigned_max(bits: u16) -> u128 {
    if bits >= 128 {
        u128::MAX
    } else {
        (1u128 << bits) - 1
    }
}

impl Body<'_, '_> {
    pub(super) fn check_match_coverage(&mut self, ty: TyId, arms: &[hir::MatchArm], span: Span) {
        let rows = self.coverage_rows(arms);
        match self.covered(&[ty], rows, 0, &mut 200_000) {
            Some(true) => {}
            Some(false) => self.report_missing_cases(ty, arms, span),
            None => self.context.error(
                "E-MATCH-LIMIT",
                "pattern exhaustiveness exceeds its resource limit",
                span,
            ),
        }
    }

    fn coverage_rows(&mut self, arms: &[hir::MatchArm]) -> Vec<Vec<Cover>> {
        arms.iter()
            .filter(|arm| arm.guard.is_none())
            .map(|arm| vec![self.cover(&arm.pattern)])
            .collect()
    }

    fn cover(&mut self, pattern: &Pattern) -> Cover {
        match &pattern.kind {
            PatternKind::Wildcard | PatternKind::Binding { .. } => Cover::Any,
            PatternKind::Literal(hir::Constant::Bool(value)) => Cover::Bool(*value),
            PatternKind::Literal(constant) => ScalarKind::from_ty(self.type_kind(pattern.ty))
                .and_then(|kind| kind.encode(constant))
                .map_or(Cover::Scalar, |key| {
                    Cover::Int(Interval { lo: key, hi: key })
                }),
            PatternKind::Range {
                start,
                end,
                inclusive,
            } => ScalarKind::from_ty(self.type_kind(pattern.ty))
                .and_then(|kind| kind.encode_range(start, end, *inclusive))
                .map_or(Cover::Scalar, Cover::Int),
            PatternKind::Variant { definition, fields } => {
                Cover::Variant(*definition, fields.iter().map(|f| self.cover(f)).collect())
            }
            PatternKind::Record(fields) => {
                Cover::Record(fields.iter().map(|f| self.cover(f)).collect())
            }
            PatternKind::Or(choices) => self.simplify_or(pattern.ty, choices),
        }
    }

    fn simplify_or(&mut self, ty: TyId, choices: &[Pattern]) -> Cover {
        let mut flat = Vec::new();
        for choice in choices {
            match self.cover(choice) {
                Cover::Any => return Cover::Any,
                Cover::Or(nested) => flat.extend(nested),
                other => flat.push(other),
            }
        }
        if let Some(kind) = ScalarKind::from_ty(self.type_kind(ty))
            && flat.iter().all(|item| matches!(item, Cover::Int(_)))
        {
            let domain = kind.domain();
            let raw: Vec<_> = flat
                .iter()
                .filter_map(|item| match item {
                    Cover::Int(interval) => Some(*interval),
                    _ => None,
                })
                .collect();
            let merged = merge_intervals(raw, &domain);
            if merged == domain {
                return Cover::Any;
            }
            return match merged.as_slice() {
                [single] => Cover::Int(*single),
                _ => Cover::Or(merged.into_iter().map(Cover::Int).collect()),
            };
        }
        if ty == TyId::BOOL
            && flat.iter().any(|c| matches!(c, Cover::Bool(false)))
            && flat.iter().any(|c| matches!(c, Cover::Bool(true)))
        {
            return Cover::Any;
        }
        if self.or_covers_all_variants(ty, &flat) {
            return Cover::Any;
        }
        match flat.len() {
            0 => Cover::Scalar,
            1 => flat.pop().unwrap_or(Cover::Scalar),
            _ => Cover::Or(flat),
        }
    }

    fn or_covers_all_variants(&mut self, ty: TyId, choices: &[Cover]) -> bool {
        let Some(constructors) = self.constructors(ty) else {
            return false;
        };
        if constructors.is_empty() || constructors.iter().any(|c| c.variant.is_none()) {
            return false;
        }
        constructors.iter().all(|constructor| {
            choices.iter().any(|choice| match choice {
                Cover::Variant(variant, fields) if constructor.variant == Some(*variant) => {
                    fields.iter().all(|field| matches!(field, Cover::Any))
                }
                _ => false,
            })
        })
    }

    fn report_missing_cases(&mut self, ty: TyId, arms: &[hir::MatchArm], span: Span) {
        let rows = self.coverage_rows(arms);
        let mut diagnostic = Diagnostic::error(
            "E-MATCH-EXHAUSTIVE",
            "match coverage is not established; add the missing cases or a wildcard arm",
            span,
        )
        .primary_label("some possible values are not covered by these arms");
        let missing = self.missing_cases(ty, rows);
        if !missing.is_empty() {
            diagnostic = diagnostic.note(format!(
                "cases not fully covered include: {}",
                missing.join(", ")
            ));
        }
        report(self.context.diagnostics, diagnostic);
    }

    fn missing_cases(&mut self, ty: TyId, rows: Vec<Vec<Cover>>) -> Vec<String> {
        let mut remaining = 200_000;
        let Some(rows) = expand_head(rows, &mut remaining) else {
            return Vec::new();
        };
        if let Some(kind) = ScalarKind::from_ty(self.type_kind(ty)) {
            return missing_scalar_cases(kind, &rows);
        }
        let mut missing = Vec::new();
        for constructor in self.constructors(ty).unwrap_or_default() {
            let specialized: Vec<_> = rows
                .iter()
                .filter_map(|row| specialize(row, &constructor))
                .collect();
            match self.covered(&constructor.fields, specialized.clone(), 0, &mut remaining) {
                Some(false) => {}
                Some(true) => continue,
                None => break,
            }
            if let Some(name) = self.format_missing_constructor(&constructor, specialized) {
                missing.push(name);
            }
            if missing.len() == MAX_MISSING {
                break;
            }
        }
        missing
    }

    fn format_missing_constructor(
        &mut self,
        constructor: &Constructor,
        specialized: Vec<Vec<Cover>>,
    ) -> Option<String> {
        if let Some(boolean) = constructor.boolean {
            return Some(boolean.to_string());
        }
        let mut remaining = 50_000;
        let witnesses = self.find_witness(&constructor.fields, specialized, 0, &mut remaining);
        if let Some(variant) = constructor.variant {
            let item = self.context.definition(variant);
            let crate::hir::DefinitionKind::Variant { parent, .. } = item.kind else {
                return None;
            };
            let owner = self.context.definition(parent);
            let name = format!(
                "{}::{}",
                self.context.symbols.get(owner.name),
                self.context.symbols.get(item.name)
            );
            return Some(if constructor.fields.is_empty() {
                name
            } else {
                let inner = witnesses
                    .map(|parts| parts.join(", "))
                    .unwrap_or_else(|| "...".into());
                format!("{name}({inner})")
            });
        }
        let record = constructor.record?;
        let name = self
            .context
            .symbols
            .get(self.context.definition(record).name);
        let inner = witnesses
            .map(|parts| parts.join(", "))
            .unwrap_or_else(|| "..".into());
        Some(format!("{name} {{ {inner} }}"))
    }

    fn find_witness(
        &mut self,
        columns: &[TyId],
        rows: Vec<Vec<Cover>>,
        depth: usize,
        remaining: &mut usize,
    ) -> Option<Vec<String>> {
        *remaining = remaining.checked_sub(rows.len() + 1)?;
        if depth >= 32 {
            return None;
        }
        let (&ty, rest) = columns.split_first()?;
        let rows = expand_head(rows, remaining)?;
        if let Some(kind) = ScalarKind::from_ty(self.type_kind(ty)) {
            let domain = kind.domain();
            let patterns = head_intervals(&rows);
            for interval in partition_intervals(&domain, &patterns) {
                let specialized = specialize_interval_rows(&rows, interval);
                if self.covered(rest, specialized.clone(), depth + 1, remaining) == Some(false) {
                    let mut result = vec![kind.format_interval(interval)];
                    result.extend(self.find_witness_tail(rest, specialized, depth + 1, remaining));
                    return Some(result);
                }
            }
            return None;
        }
        if let Some(constructors) = self.constructors(ty) {
            for constructor in constructors {
                let specialized: Vec<_> = rows
                    .iter()
                    .filter_map(|row| specialize(row, &constructor))
                    .collect();
                let mut next_cols = constructor.fields.clone();
                next_cols.extend_from_slice(rest);
                if self.covered(&next_cols, specialized.clone(), depth + 1, remaining)
                    == Some(false)
                {
                    let head = self
                        .format_missing_constructor(&constructor, Vec::new())
                        .unwrap_or_else(|| "_".into());
                    let mut result = vec![head];
                    result.extend(vec!["_".into(); rest.len()]);
                    return Some(result);
                }
            }
            return None;
        }
        let defaults: Vec<_> = rows.into_iter().filter_map(default_row).collect();
        let mut result = vec!["_".into()];
        result.extend(self.find_witness_tail(rest, defaults, depth + 1, remaining));
        Some(result)
    }

    fn find_witness_tail(
        &mut self,
        rest: &[TyId],
        rows: Vec<Vec<Cover>>,
        depth: usize,
        remaining: &mut usize,
    ) -> Vec<String> {
        if rest.is_empty() {
            return Vec::new();
        }
        self.find_witness(rest, rows, depth, remaining)
            .unwrap_or_else(|| vec!["_".into(); rest.len()])
    }

    fn covered(
        &mut self,
        columns: &[TyId],
        rows: Vec<Vec<Cover>>,
        depth: usize,
        remaining: &mut usize,
    ) -> Option<bool> {
        *remaining = remaining.checked_sub(rows.len() + 1)?;
        if depth >= 128 {
            return None;
        }
        let Some((&ty, rest)) = columns.split_first() else {
            return Some(!rows.is_empty());
        };
        if rows
            .iter()
            .any(|row| row.iter().all(|cell| matches!(cell, Cover::Any)))
        {
            return Some(true);
        }
        if rows.is_empty() {
            return Some(
                columns
                    .iter()
                    .any(|&col| self.constructors(col).is_some_and(|v| v.is_empty())),
            );
        }
        let rows = expand_head(rows, remaining)?;
        if rows
            .iter()
            .all(|row| matches!(row.first(), Some(Cover::Any)))
        {
            if self.constructors(ty).is_some_and(|v| v.is_empty()) {
                return Some(true);
            }
            let defaults = rows.into_iter().filter_map(default_row).collect();
            return self.covered(rest, defaults, depth + 1, remaining);
        }
        if let Some(kind) = ScalarKind::from_ty(self.type_kind(ty)) {
            return self.covered_scalar(kind, rest, &rows, depth, remaining);
        }
        let Some(constructors) = self.constructors(ty) else {
            let defaults = rows.into_iter().filter_map(default_row).collect();
            return self.covered(rest, defaults, depth + 1, remaining);
        };
        self.covered_constructors(constructors, rest, &rows, depth, remaining)
    }

    fn covered_scalar(
        &mut self,
        kind: ScalarKind,
        rest: &[TyId],
        rows: &[Vec<Cover>],
        depth: usize,
        remaining: &mut usize,
    ) -> Option<bool> {
        let domain = kind.domain();
        let intervals = partition_intervals(&domain, &head_intervals(rows));
        for interval in intervals {
            let specialized = specialize_interval_rows(rows, interval);
            if !self.covered(rest, specialized, depth + 1, remaining)? {
                return Some(false);
            }
        }
        Some(true)
    }

    fn covered_constructors(
        &mut self,
        constructors: Vec<Constructor>,
        rest: &[TyId],
        rows: &[Vec<Cover>],
        depth: usize,
        remaining: &mut usize,
    ) -> Option<bool> {
        for constructor in constructors {
            if constructor
                .fields
                .len()
                .saturating_add(rest.len())
                .saturating_mul(rows.len())
                > *remaining
            {
                return None;
            }
            let mut columns = constructor.fields.clone();
            columns.extend_from_slice(rest);
            let specialized = rows
                .iter()
                .filter_map(|row| specialize(row, &constructor))
                .collect();
            if !self.covered(&columns, specialized, depth + 1, remaining)? {
                return Some(false);
            }
        }
        Some(true)
    }

    fn constructors(&mut self, ty: TyId) -> Option<Vec<Constructor>> {
        if ty == TyId::BOOL {
            return Some(
                [false, true]
                    .into_iter()
                    .map(|value| Constructor {
                        variant: None,
                        boolean: Some(value),
                        record: None,
                        fields: Vec::new(),
                    })
                    .collect(),
            );
        }
        let Ty::Named {
            definition,
            arguments,
        } = self.type_kind(ty).clone()
        else {
            return None;
        };
        if let Some(slot) = self.context.record_indices[definition.0 as usize] {
            let fields = self.context.program.records[slot].fields.clone();
            let fields = fields
                .iter()
                .map(|field| {
                    self.context
                        .program
                        .types
                        .substitute(field.ty, definition, &arguments)
                })
                .collect();
            return Some(vec![Constructor {
                variant: None,
                boolean: None,
                record: Some(definition),
                fields,
            }]);
        }
        let variants = self
            .context
            .program
            .enums
            .iter()
            .find(|enumeration| enumeration.definition == definition)?
            .variants
            .clone();
        Some(
            variants
                .into_iter()
                .map(|variant| Constructor {
                    variant: Some(variant),
                    boolean: None,
                    record: None,
                    fields: self.variant_fields(ty, variant),
                })
                .collect(),
        )
    }
}

fn expand_head(rows: Vec<Vec<Cover>>, remaining: &mut usize) -> Option<Vec<Vec<Cover>>> {
    let mut output = Vec::with_capacity(rows.len());
    for row in rows {
        let Some((head, tail)) = row.split_first() else {
            output.push(row);
            continue;
        };
        if !matches!(head, Cover::Or(_)) {
            output.push(row);
            continue;
        }
        let mut stack = vec![head.clone()];
        let mut heads = Vec::new();
        while let Some(item) = stack.pop() {
            *remaining = remaining.checked_sub(1)?;
            match item {
                Cover::Or(choices) => {
                    for choice in choices.into_iter().rev() {
                        stack.push(choice);
                    }
                }
                other => heads.push(other),
            }
        }
        for expanded in heads {
            let mut next = Vec::with_capacity(tail.len() + 1);
            next.push(expanded);
            next.extend_from_slice(tail);
            output.push(next);
        }
    }
    Some(output)
}

fn head_intervals(rows: &[Vec<Cover>]) -> Vec<Interval> {
    rows.iter()
        .filter_map(|row| match row.first() {
            Some(Cover::Int(interval)) => Some(*interval),
            _ => None,
        })
        .collect()
}

fn merge_intervals(intervals: Vec<Interval>, domain: &[Interval]) -> Vec<Interval> {
    let mut merged: Vec<Interval> = Vec::new();
    for seg in domain {
        let mut clamped: Vec<_> = intervals
            .iter()
            .filter_map(|iv| {
                let lo = iv.lo.max(seg.lo);
                let hi = iv.hi.min(seg.hi);
                (lo <= hi).then_some(Interval { lo, hi })
            })
            .collect();
        clamped.sort_unstable();
        for iv in clamped {
            if let Some(last) = merged.last_mut()
                && last.hi >= seg.lo
                && iv.lo <= last.hi.saturating_add(1)
            {
                last.hi = last.hi.max(iv.hi);
            } else {
                merged.push(iv);
            }
        }
    }
    merged
}

fn partition_intervals(domain: &[Interval], patterns: &[Interval]) -> Vec<Interval> {
    let mut output = Vec::new();
    for seg in domain {
        let mut starts = vec![seg.lo];
        for p in patterns {
            if p.lo <= seg.hi && p.hi >= seg.lo {
                let lo = p.lo.max(seg.lo);
                let hi = p.hi.min(seg.hi);
                starts.push(lo);
                if hi < seg.hi {
                    starts.push(hi + 1);
                }
            }
        }
        starts.sort_unstable();
        starts.dedup();
        for (idx, &lo) in starts.iter().enumerate() {
            let hi = if idx + 1 < starts.len() {
                starts[idx + 1] - 1
            } else {
                seg.hi
            };
            output.push(Interval { lo, hi });
        }
    }
    output
}

fn missing_scalar_cases(kind: ScalarKind, rows: &[Vec<Cover>]) -> Vec<String> {
    let domain = kind.domain();
    let elementary = partition_intervals(&domain, &head_intervals(rows));
    let uncovered: Vec<_> = elementary
        .into_iter()
        .filter(|&interval| specialize_interval_rows(rows, interval).is_empty())
        .collect();
    merge_intervals(uncovered, &domain)
        .into_iter()
        .take(MAX_MISSING)
        .map(|interval| kind.format_interval(interval))
        .collect()
}

fn specialize_interval_rows(rows: &[Vec<Cover>], interval: Interval) -> Vec<Vec<Cover>> {
    rows.iter()
        .filter_map(|row| {
            let (head, tail) = row.split_first()?;
            match head {
                Cover::Any => Some(tail.to_vec()),
                Cover::Int(pat) if pat.lo <= interval.lo && interval.hi <= pat.hi => {
                    Some(tail.to_vec())
                }
                _ => None,
            }
        })
        .collect()
}

fn default_row(mut row: Vec<Cover>) -> Option<Vec<Cover>> {
    if !matches!(row.first(), Some(Cover::Any)) {
        return None;
    }
    row.remove(0);
    Some(row)
}

fn specialize(row: &[Cover], constructor: &Constructor) -> Option<Vec<Cover>> {
    let (head, tail) = row.split_first()?;
    let mut result = match head {
        Cover::Any => vec![Cover::Any; constructor.fields.len()],
        Cover::Bool(value) if constructor.boolean == Some(*value) => Vec::new(),
        Cover::Variant(variant, fields) if constructor.variant == Some(*variant) => fields.clone(),
        Cover::Record(fields) if constructor.record.is_some() => fields.clone(),
        _ => return None,
    };
    result.extend_from_slice(tail);
    Some(result)
}
