use super::RemovedBody;
use crate::{
    hir,
    mir::effects::Effect,
    source::{FileId, Span},
    symbol::Interner,
    syntax::ast::Visibility,
    types::EffectRow,
};
use std::collections::{BTreeMap, BTreeSet};

/// These edits describe the semantic interface only. Loadable capsules retain
/// their source rows, aliases and certified source offsets.
#[derive(Clone, Debug, Default)]
pub(crate) struct EffectEdits(BTreeMap<FileId, BTreeMap<(u32, u32), String>>);

impl EffectEdits {
    fn replace(&mut self, span: Span, text: String) {
        self.0
            .entry(span.file)
            .or_default()
            .insert((span.start, span.end), text);
    }

    pub(crate) fn alias(
        &mut self,
        span: Span,
        definition: &hir::Definition,
        fixed: &BTreeSet<Effect>,
        symbols: &Interner,
    ) {
        let visibility = match definition.visibility {
            Visibility::Private => {
                self.replace(span, String::new());
                return;
            }
            Visibility::Package => "pub(package)",
            Visibility::Public => "pub",
        };
        let name = symbols.get(definition.name);
        let fixed = fixed_text(fixed);
        self.replace(
            span,
            format!("{visibility} effect {name} = effect({fixed});"),
        );
    }

    pub(crate) fn row(&mut self, span: Span, row: &EffectRow, retained: &[Span]) {
        let mut prefix = fixed_text(&row.fixed);
        let Some(&first) = retained.first() else {
            self.replace(span, prefix);
            return;
        };
        // An explicit empty row with only frame clauses has a tighter bound
        // than a declaration that contains frame clauses alone.
        if prefix.is_empty() && row.terms.is_empty() {
            prefix.push_str("effect()");
        }
        if !prefix.is_empty() {
            prefix.push(',');
        }
        self.replace(Span::new(span.file, span.start, first.start), prefix);
        // Edits touch only gaps between retained terms. A drop type or frame
        // can contain a nested callable row with its own disjoint edits.
        for pair in retained.windows(2) {
            self.replace(Span::new(span.file, pair[0].end, pair[1].start), ",".into());
        }
        let end = retained.last().expect("retained effect term").end;
        if end < span.end {
            self.replace(Span::new(span.file, end, span.end), String::new());
        }
    }

    pub(super) fn render(
        &self,
        source: &crate::source::SourceFile,
        removals: &[RemovedBody],
    ) -> Result<Option<String>, String> {
        let Some(rows) = self.0.get(&source.id) else {
            return Ok(None);
        };
        let mut edits: Vec<_> = rows
            .iter()
            .map(|(&(start, end), text)| (start, end, text.as_str()))
            .collect();
        edits.extend(
            removals
                .iter()
                .map(|body| (body.span.start, body.span.end, body.replacement())),
        );
        // At the same start, removals cover rows in the eliminated body.
        edits.sort_unstable_by_key(|&(start, end, _)| (start, std::cmp::Reverse(end)));
        let mut next = 0;
        let mut output = String::new();
        for (start, end, replacement) in edits {
            if start < next {
                if end > next {
                    return Err("overlapping interface effect row ranges".into());
                }
                continue;
            }
            output.push_str(source.slice(Span::new(source.id, next, start)));
            output.push_str(replacement);
            next = end;
        }
        output.push_str(&source.text()[next as usize..]);
        Ok(Some(output))
    }
}

fn fixed_text(fixed: &BTreeSet<Effect>) -> String {
    fixed
        .iter()
        .map(|effect| effect.name())
        .collect::<Vec<_>>()
        .join(",")
}
