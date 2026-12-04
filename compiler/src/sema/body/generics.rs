use super::*;
use crate::{
    sema::const_generics::TypeScope,
    syntax::ast::{BinaryOp, UnaryOp},
    types::{
        ConstId, ConstKind, ConstValue, EffectRow, EffectRowId, EffectTerm, GenericArg,
        GenericParamKind,
    },
};
use std::{cmp::Ordering, collections::BTreeMap};

#[derive(Default)]
pub(super) struct EffectInference(BTreeMap<u32, EffectBounds>);

#[derive(Default)]
struct EffectBounds {
    lower: Option<EffectRow>,
    upper: Option<EffectRow>,
    exact: Option<EffectRow>,
}

impl EffectBounds {
    fn constrain(&mut self, row: EffectRow, variance: i8) -> Option<&EffectRow> {
        match variance.cmp(&0) {
            Ordering::Greater => self
                .lower
                .get_or_insert_with(EffectRow::default)
                .union(&row),
            Ordering::Less => {
                if let Some(upper) = &mut self.upper {
                    intersect_effect_row(upper, row);
                } else {
                    self.upper = Some(row);
                }
            }
            Ordering::Equal => {
                if self.exact.as_ref().is_some_and(|exact| *exact != row) {
                    return None;
                }
                self.exact = Some(row);
            }
        }
        // The substituted signature and declaration bounds validate the resulting
        // row, including symbolic effects. Keep upper-only inference compatible.
        self.exact
            .as_ref()
            .or(self.lower.as_ref())
            .or(self.upper.as_ref())
    }
}

fn intersect_effect_row(upper: &mut EffectRow, row: EffectRow) {
    let top = crate::mir::effects::all_effects();
    if upper.fixed == top {
        // `effect(*)` is the top of the lattice; intersecting it with a row
        // preserves symbolic effect parameters rather than emptying them.
        *upper = row;
    } else if row.fixed != top {
        upper.fixed.retain(|effect| row.fixed.contains(effect));
        upper.terms.retain(|term| row.terms.contains(term));
    }
}

pub(super) struct GenericSlots<'a> {
    pub(super) inferred: &'a mut [Option<GenericArg>],
    pub(super) fixed: &'a [bool],
    effects: &'a mut EffectInference,
    pub(super) fill_only: bool,
}

impl<'a> GenericSlots<'a> {
    pub(super) fn new(
        inferred: &'a mut [Option<GenericArg>],
        fixed: &'a [bool],
        effects: &'a mut EffectInference,
    ) -> Self {
        Self {
            inferred,
            fixed,
            effects,
            fill_only: false,
        }
    }

    fn is_fixed(&self, index: u32) -> bool {
        self.fixed.get(index as usize).copied().unwrap_or(false)
    }
}

impl Body<'_, '_> {
    pub(super) fn repeat_expression(
        &mut self,
        value: ast::ExprId,
        count: ast::ExprId,
        expected: Option<TyId>,
        span: Span,
    ) -> (H, TyId) {
        let hint = expected.and_then(|ty| match self.type_kind(ty) {
            Ty::Array { inner, .. } | Ty::SymbolicArray { inner, .. } => Some(*inner),
            _ => None,
        });
        let value = self.expression(value, hint);
        let bindings = self.constant_bindings();
        let count = match self
            .context
            .const_length(self.module, self.definition, count, &bindings)
        {
            Ok(count) => count,
            Err(error) => {
                self.context.report_constant(error);
                return (H::Error, TyId::ERROR);
            }
        };
        let inner = self.ty(value);
        if !self.context.is_copy_type(inner) {
            self.context.error(
                "E-COPY-REPEAT",
                "array repetition requires a Copy element",
                span,
            );
        }
        let ty = match self.context.program.types.array_type(inner, count) {
            Ok(ty) => ty,
            Err(error) => {
                self.context.error("E-CONST-EVAL", error.to_string(), span);
                return (H::Error, TyId::ERROR);
            }
        };
        let kind = match self.context.program.types.const_usize(count) {
            Some(count) => H::Repeat { value, count },
            None => H::RepeatConst { value, count },
        };
        (kind, ty)
    }
    pub(super) fn resolve_explicit_generic(
        &mut self,
        argument: &ast::GenericArg,
        kind: GenericParamKind,
    ) -> Option<GenericArg> {
        let bindings = self.constant_bindings();
        let scope = TypeScope {
            module: self.module,
            owner: self.definition,
            parameters: &self.generic_types,
        };
        match self
            .context
            .resolve_generic_argument(argument, kind, scope, &bindings)
        {
            Ok(argument) => Some(argument),
            Err(error) => {
                self.context.report_constant(error);
                None
            }
        }
    }

    pub(super) fn infer_generic(
        &mut self,
        pattern: TyId,
        actual: TyId,
        owner: DefId,
        inferred: &mut [Option<GenericArg>],
        span: Span,
    ) {
        let mut effects = EffectInference::default();
        let mut slots = GenericSlots::new(inferred, &[], &mut effects);
        self.infer_generic_with(pattern, actual, owner, &mut slots, 1, span);
    }

    pub(super) fn infer_generic_with(
        &mut self,
        pattern: TyId,
        actual: TyId,
        owner: DefId,
        slots: &mut GenericSlots<'_>,
        variance: i8,
        span: Span,
    ) {
        let mut pending = vec![(pattern, actual, variance)];
        let mut remaining = 4096usize;
        while let Some((pattern, actual, variance)) = pending.pop() {
            if remaining == 0 {
                self.context.error(
                    "E-TYPE-INFER",
                    "generic inference exceeds its work limit",
                    span,
                );
                return;
            }
            remaining -= 1;
            self.infer_pair(
                (pattern, actual, variance),
                owner,
                slots,
                span,
                &mut pending,
            );
        }
    }

    pub(super) fn mentions_unfixed_effect(&self, ty: TyId, owner: DefId, fixed: &[bool]) -> bool {
        let mut pending = vec![ty];
        let mut remaining = 4096usize;
        while let Some(current) = pending.pop() {
            if remaining == 0 {
                return true;
            }
            remaining -= 1;
            match self.type_kind(current) {
                Ty::Function {
                    parameters,
                    result,
                    effects,
                } => {
                    if effects
                        .row
                        .is_some_and(|row| self.row_mentions_unfixed_effect(row, owner, fixed))
                    {
                        return true;
                    }
                    pending.push(*result);
                    pending.extend(parameters.iter().copied());
                }
                Ty::Named { arguments, .. } | Ty::Dynamic { arguments, .. } => {
                    for arg in arguments {
                        match arg {
                            GenericArg::Type(inner) => pending.push(*inner),
                            GenericArg::Effect(row)
                                if self.row_mentions_unfixed_effect(*row, owner, fixed) =>
                            {
                                return true;
                            }
                            _ => {}
                        }
                    }
                }
                Ty::Reference { inner, .. }
                | Ty::Pointer { inner, .. }
                | Ty::Array { inner, .. }
                | Ty::SymbolicArray { inner, .. }
                | Ty::Slice(inner)
                | Ty::ForAll { inner, .. } => pending.push(*inner),
                _ => {}
            }
        }
        false
    }

    fn row_mentions_unfixed_effect(&self, row: EffectRowId, owner: DefId, fixed: &[bool]) -> bool {
        self.context
            .program
            .types
            .effect_row(row)
            .terms
            .iter()
            .any(|term| {
                matches!(
                    term,
                    EffectTerm::Parameter {
                        owner: found,
                        index,
                    } if *found == owner && !fixed.get(*index as usize).copied().unwrap_or(false)
                )
            })
    }

    fn infer_pair(
        &mut self,
        (pattern, actual, variance): (TyId, TyId, i8),
        owner: DefId,
        slots: &mut GenericSlots<'_>,
        span: Span,
        pending: &mut Vec<(TyId, TyId, i8)>,
    ) {
        let pattern = self.type_kind(pattern).clone();
        let actual_kind = self.type_kind(actual).clone();
        if let Ty::Parameter {
            owner: found,
            index,
        } = pattern
            && found == owner
        {
            self.bind_generic_slot(index, GenericArg::Type(actual), slots, span);
            return;
        }
        if let Some(pair) = element_pair(&pattern, &actual_kind, variance) {
            pending.push(pair);
            return;
        }
        self.infer_compound(
            (pattern, actual_kind, variance),
            owner,
            slots,
            span,
            pending,
        );
    }

    fn infer_compound(
        &mut self,
        (pattern, actual, variance): (Ty, Ty, i8),
        owner: DefId,
        slots: &mut GenericSlots<'_>,
        span: Span,
        pending: &mut Vec<(TyId, TyId, i8)>,
    ) {
        match (pattern, actual) {
            (Ty::SymbolicArray { inner, length }, actual) => {
                if let Some((element, count)) = self.array_arguments(actual) {
                    pending.push((inner, element, variance));
                    self.infer_const(length, count, owner, slots, span);
                }
            }
            (
                Ty::Named {
                    definition: a,
                    arguments: aa,
                },
                Ty::Named {
                    definition: b,
                    arguments: ba,
                },
            )
            | (
                Ty::Dynamic {
                    trait_definition: a,
                    arguments: aa,
                },
                Ty::Dynamic {
                    trait_definition: b,
                    arguments: ba,
                },
            ) if a == b => self.infer_nominal(aa, ba, owner, slots, span, pending),
            (
                Ty::Function {
                    parameters: a,
                    result: ar,
                    effects: ae,
                },
                Ty::Function {
                    parameters: b,
                    result: br,
                    effects: be,
                },
            ) => {
                self.infer_effect_row(ae.row, &be, owner, slots, variance, span);
                pending.push((ar, br, variance));
                pending.extend(a.into_iter().zip(b).map(|(p, q)| (p, q, -variance)));
            }
            _ => {}
        }
    }

    fn infer_effect_row(
        &mut self,
        pattern: Option<EffectRowId>,
        actual: &crate::types::CallableEffects,
        owner: DefId,
        slots: &mut GenericSlots<'_>,
        variance: i8,
        span: Span,
    ) {
        let Some(pattern) = pattern else {
            return;
        };
        let row = self.context.program.types.effect_row(pattern).clone();
        let variables: Vec<_> = row
            .terms
            .iter()
            .filter_map(|term| match term {
                EffectTerm::Parameter {
                    owner: found,
                    index,
                } if *found == owner => Some(*index),
                _ => None,
            })
            .collect();
        let [index] = variables.as_slice() else {
            return;
        };
        if slots.is_fixed(*index) {
            return;
        }
        let required = self.required_effect_row(&row, actual);
        self.combine_effect_slot(*index, required, slots, variance, span);
    }

    fn required_effect_row(
        &self,
        pattern: &EffectRow,
        actual: &crate::types::CallableEffects,
    ) -> EffectRow {
        let mut resolved = actual
            .row
            .map(|id| self.context.program.types.effect_row(id).clone())
            .unwrap_or_else(|| EffectRow {
                fixed: actual.upper.clone(),
                ..Default::default()
            });
        resolved
            .fixed
            .retain(|effect| !pattern.fixed.contains(effect));
        resolved.terms.retain(|term| !pattern.terms.contains(term));
        resolved
    }

    fn combine_effect_slot(
        &mut self,
        index: u32,
        required: EffectRow,
        slots: &mut GenericSlots<'_>,
        variance: i8,
        span: Span,
    ) {
        let Some(slot) = slots.inferred.get_mut(index as usize) else {
            return;
        };
        if slot.is_some() && (slots.fill_only || !matches!(slot, Some(GenericArg::Effect(_)))) {
            return;
        }
        let bounds = slots.effects.0.entry(index).or_default();
        let Some(candidate) = bounds.constrain(required, variance) else {
            self.context.error(
                "E-TYPE-INFER",
                "conflicting inferred generic arguments",
                span,
            );
            return;
        };
        let id = self
            .context
            .program
            .types
            .intern_effect_row(candidate.clone());
        *slot = Some(GenericArg::Effect(id));
    }

    fn array_arguments(&mut self, actual: Ty) -> Option<(TyId, crate::types::ConstId)> {
        match actual {
            Ty::Array { inner, length } => {
                Some((inner, self.context.program.types.const_value(length)))
            }
            Ty::SymbolicArray { inner, length } => Some((inner, length)),
            _ => None,
        }
    }

    fn infer_nominal(
        &mut self,
        pattern: Vec<GenericArg>,
        actual: Vec<GenericArg>,
        owner: DefId,
        slots: &mut GenericSlots<'_>,
        span: Span,
        pending: &mut Vec<(TyId, TyId, i8)>,
    ) {
        for (pattern, actual) in pattern.into_iter().zip(actual) {
            match (pattern, actual) {
                (GenericArg::Type(a), GenericArg::Type(b)) => pending.push((a, b, 0)),
                (GenericArg::Const(a), GenericArg::Const(b)) => {
                    self.infer_const(a, b, owner, slots, span)
                }
                (GenericArg::Effect(a), GenericArg::Effect(b)) => self.infer_effect_row(
                    Some(a),
                    &crate::types::CallableEffects {
                        row: Some(b),
                        ..Default::default()
                    },
                    owner,
                    slots,
                    0,
                    span,
                ),
                _ => {}
            }
        }
    }

    fn infer_const(
        &mut self,
        pattern: ConstId,
        actual: ConstId,
        owner: DefId,
        slots: &mut GenericSlots<'_>,
        span: Span,
    ) {
        let pattern = self
            .context
            .program
            .types
            .normalize_const(pattern)
            .unwrap_or(pattern);
        let actual = self
            .context
            .program
            .types
            .normalize_const(actual)
            .unwrap_or(actual);
        if let Some((index, candidate)) = self.solve_const_binding(pattern, actual, owner) {
            self.bind_generic_slot(index, GenericArg::Const(candidate), slots, span);
        }
    }

    fn solve_const_binding(
        &mut self,
        mut pattern: ConstId,
        mut actual: ConstId,
        owner: DefId,
    ) -> Option<(u32, ConstId)> {
        for _ in 0..32 {
            if let ConstKind::Parameter {
                owner: found,
                index,
            } = self.context.program.types.const_term(pattern).kind
            {
                return (found == owner).then_some((index, actual));
            }
            if let Some(target) = self.context.program.types.const_usize(actual) {
                return self.solve_affine_const(pattern, target, owner);
            }
            let (
                ConstKind::Binary {
                    op: p_op,
                    left: pl,
                    right: pr,
                },
                ConstKind::Binary {
                    op: a_op,
                    left: al,
                    right: ar,
                },
            ) = (
                self.context.program.types.const_term(pattern).kind.clone(),
                self.context.program.types.const_term(actual).kind.clone(),
            )
            else {
                return None;
            };
            if p_op != a_op {
                return None;
            }
            let (next_pattern, next_actual, common) = if pr == ar {
                (pl, al, pr)
            } else if pl == al {
                (pr, ar, pl)
            } else {
                return None;
            };
            if !self.can_cancel_symbolic_operand(p_op, common) {
                return None;
            }
            pattern = next_pattern;
            actual = next_actual;
        }
        None
    }

    fn can_cancel_symbolic_operand(&self, op: BinaryOp, common: ConstId) -> bool {
        // Checked addition and subtraction and fixed-mask XOR are injective
        // in either operand. Multiplication also needs a known nonzero factor.
        match op {
            BinaryOp::Add | BinaryOp::Subtract | BinaryOp::BitXor => true,
            BinaryOp::Multiply => self
                .context
                .program
                .types
                .const_usize(common)
                .is_some_and(|factor| factor != 0),
            _ => false,
        }
    }

    fn solve_affine_const(
        &mut self,
        pattern: ConstId,
        target: u64,
        owner: DefId,
    ) -> Option<(u32, ConstId)> {
        let affine = self.affine_const(pattern, owner, 0)?;
        let index = affine.param?;
        if affine.coeff == 0 {
            return None;
        }
        let rhs = i128::from(target).checked_sub(affine.bias)?;
        if rhs % affine.coeff != 0 {
            return None;
        }
        let solved = u64::try_from(rhs / affine.coeff).ok()?;
        let candidate = self.context.program.types.const_value(solved);
        self.verify_const_solution(pattern, owner, index, candidate, target)
            .then_some((index, candidate))
    }

    fn affine_const(&self, id: ConstId, owner: DefId, depth: usize) -> Option<AffineConst> {
        if depth >= 32 {
            return None;
        }
        match self.context.program.types.const_term(id).kind {
            ConstKind::Value(ConstValue::Usize(value)) => Some(AffineConst {
                param: None,
                coeff: 0,
                bias: i128::from(value),
            }),
            ConstKind::Parameter {
                owner: found,
                index,
            } if found == owner => Some(AffineConst {
                param: Some(index),
                coeff: 1,
                bias: 0,
            }),
            ConstKind::Unary {
                op: UnaryOp::Positive,
                operand,
            } => self.affine_const(operand, owner, depth + 1),
            ConstKind::Binary { op, left, right } => {
                let left = self.affine_const(left, owner, depth + 1)?;
                let right = self.affine_const(right, owner, depth + 1)?;
                combine_affine(op, left, right)
            }
            _ => None,
        }
    }

    fn verify_const_solution(
        &mut self,
        pattern: ConstId,
        owner: DefId,
        index: u32,
        candidate: ConstId,
        expected: u64,
    ) -> bool {
        let mut arguments = self.context.program.types.generic_arguments(owner);
        let Some(slot) = arguments.get_mut(index as usize) else {
            return false;
        };
        *slot = GenericArg::Const(candidate);
        let Ok(evaluated) = self
            .context
            .program
            .types
            .const_substitute(pattern, owner, &arguments)
        else {
            return false;
        };
        self.context.program.types.const_usize(evaluated) == Some(expected)
    }

    fn bind_generic_slot(
        &mut self,
        index: u32,
        actual: GenericArg,
        slots: &mut GenericSlots<'_>,
        span: Span,
    ) {
        let Some(slot) = slots.inferred.get_mut(index as usize) else {
            return;
        };
        if slots.fill_only && slot.is_some() {
            return;
        }
        match *slot {
            None => *slot = Some(actual),
            Some(expected)
                if self
                    .context
                    .program
                    .types
                    .generic_compatible(actual, expected) => {}
            Some(_) => self.context.error(
                "E-TYPE-INFER",
                "conflicting inferred generic arguments",
                span,
            ),
        }
    }

    pub(super) fn generic_constant(&mut self, name: ast::Name) -> Option<ExprId> {
        let index = self
            .context
            .program
            .types
            .generic_parameters(self.definition)
            .iter()
            .position(|&(symbol, kind)| symbol == name.symbol && kind == GenericParamKind::Const)?;
        let value = self
            .context
            .program
            .types
            .const_parameter(self.definition, index as u32);
        let ty = self.context.program.types.const_term(value).ty;
        Some(self.add_expr(H::ConstTerm(value), ty, name.span))
    }
}

#[derive(Clone, Copy)]
struct AffineConst {
    param: Option<u32>,
    coeff: i128,
    bias: i128,
}

fn combine_affine(op: BinaryOp, left: AffineConst, right: AffineConst) -> Option<AffineConst> {
    let param = match (left.param, right.param) {
        (Some(a), Some(b)) if a != b => return None,
        (Some(a), _) | (_, Some(a)) => Some(a),
        (None, None) => None,
    };
    match op {
        BinaryOp::Add => Some(AffineConst {
            param,
            coeff: left.coeff.checked_add(right.coeff)?,
            bias: left.bias.checked_add(right.bias)?,
        }),
        BinaryOp::Subtract => Some(AffineConst {
            param,
            coeff: left.coeff.checked_sub(right.coeff)?,
            bias: left.bias.checked_sub(right.bias)?,
        }),
        BinaryOp::Multiply if left.param.is_none() => Some(AffineConst {
            param: right.param,
            coeff: right.coeff.checked_mul(left.bias)?,
            bias: right.bias.checked_mul(left.bias)?,
        }),
        BinaryOp::Multiply if right.param.is_none() => Some(AffineConst {
            param: left.param,
            coeff: left.coeff.checked_mul(right.bias)?,
            bias: left.bias.checked_mul(right.bias)?,
        }),
        BinaryOp::ShiftLeft if right.param.is_none() && (0..64).contains(&right.bias) => {
            let scale = 1i128 << right.bias;
            Some(AffineConst {
                param: left.param,
                coeff: left.coeff.checked_mul(scale)?,
                bias: left.bias.checked_mul(scale)?,
            })
        }
        _ => None,
    }
}

fn element_pair(pattern: &Ty, actual: &Ty, variance: i8) -> Option<(TyId, TyId, i8)> {
    match (pattern, actual) {
        (
            Ty::Reference {
                mutable: true,
                inner: a,
                ..
            },
            Ty::Reference { inner: b, .. },
        )
        | (
            Ty::Pointer {
                constant: false,
                inner: a,
            },
            Ty::Pointer { inner: b, .. },
        ) => Some((*a, *b, 0)),
        (Ty::Reference { inner: a, .. }, Ty::Reference { inner: b, .. })
        | (Ty::Pointer { inner: a, .. }, Ty::Pointer { inner: b, .. })
        | (Ty::Array { inner: a, .. } | Ty::Slice(a), Ty::Array { inner: b, .. } | Ty::Slice(b))
        | (Ty::ForAll { inner: a, .. }, Ty::ForAll { inner: b, .. }) => Some((*a, *b, variance)),
        _ => None,
    }
}
