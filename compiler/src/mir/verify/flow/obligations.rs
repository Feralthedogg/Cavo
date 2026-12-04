use super::*;
use std::{
    borrow::Cow,
    collections::{BTreeSet, HashMap},
};

#[derive(Default)]
struct ObligationHits {
    concrete: bool,
    params: BTreeSet<u32>,
}

fn unfinished_error(span: Span) -> InvariantError {
    let mut error = InvariantError::new("resource requires an explicit finish operation".into());
    error.kind = FailureKind::UnfinishedResource;
    error.at(span)
}

impl Flow<'_, '_> {
    pub(super) fn check_resource_drop(
        &mut self,
        cleanup: Option<ExitKind>,
        place: &Place,
        state: &State,
    ) -> Result<(), InvariantError> {
        let program = self.verifier.program;
        if program.obligations.required.is_empty()
            || matches!(cleanup, Some(ExitKind::Cancel | ExitKind::Panic))
        {
            // Abnormal edges run the resource's verified Drop fallback.
            return Ok(());
        }
        let ty = self.verifier.place(place)?;
        let access = self.access(place, state, 0)?;
        if access
            .node
            .is_some_and(|node| !self.paths.may_hold_obligation(node, state))
        {
            return Ok(());
        }
        let finished = self.explicit_finish_receiver(place);
        let mut probe = ObligationProbe {
            flow: self,
            state,
            hits: ObligationHits::default(),
        };
        probe.place(place, ty, access.node, finished, 0);
        let hits = probe.hits;
        self.record_or_reject_obligation(hits)
    }

    pub(super) fn check_resource_discard_call(
        &mut self,
        cleanup: Option<ExitKind>,
        definition: hir::DefId,
        parameter_types: &[TyId],
    ) -> Result<(), InvariantError> {
        let program = self.verifier.program;
        if program.obligations.required.is_empty()
            || matches!(cleanup, Some(ExitKind::Cancel | ExitKind::Panic))
        {
            return Ok(());
        }
        let Some(&role) = program.contracts.intrinsics.get(&definition) else {
            return Ok(());
        };
        let Some(element) = discarded_element(program, role, parameter_types) else {
            return Ok(());
        };
        let mut hits = ObligationHits::default();
        scan_type_obligations(
            program,
            self.verifier.properties,
            element,
            false,
            self.verifier.body.definition,
            &mut hits,
        );
        self.record_or_reject_obligation(hits)
    }

    fn record_or_reject_obligation(&mut self, hits: ObligationHits) -> Result<(), InvariantError> {
        if hits.concrete {
            return Err(unfinished_error(self.source_span));
        }
        self.dropped_params.extend(hits.params);
        Ok(())
    }

    fn explicit_finish_receiver(&self, place: &Place) -> bool {
        let verifier = self.verifier;
        let owner = verifier.body.definition;
        place.projection.is_empty()
            && !verifier.source.parameters.is_empty()
            && verifier
                .body
                .locals
                .iter()
                .position(|local| local.kind == LocalKind::Parameter)
                == Some(place.local.0 as usize)
            && verifier.program.obligations.finisher.is_some_and(|marker| {
                verifier.program.definitions[owner]
                    .attributes
                    .iter()
                    .any(|attribute| attribute.name == marker)
            })
    }

    pub(super) fn restore_obligation_live(&self, local: LocalId, state: &mut State) {
        if self.verifier.program.obligations.required.is_empty() {
            return;
        }
        self.paths
            .restore_obligation_from_init(self.paths.roots[local.0 as usize], state);
    }

    pub(super) fn narrow_assigned_variant(
        &self,
        destination: &Place,
        variant: hir::DefId,
        state: &mut State,
    ) {
        if self.verifier.program.obligations.required.is_empty() {
            return;
        }
        if let Ok(access) = self.access(destination, state, 0)
            && !access.indexed
            && !access.borrowed
            && let Some(node) = access.node
        {
            self.paths
                .keep_only_variant_obligation(node, variant, state);
        }
    }

    pub(super) fn narrow_switch_variant(
        &self,
        place: &Place,
        variant: hir::DefId,
        matched: &mut State,
        unmatched: &mut State,
    ) {
        if self.verifier.program.obligations.required.is_empty() {
            return;
        }
        if let Ok(access) = self.access(place, matched, 0)
            && !access.indexed
            && !access.borrowed
            && let Some(node) = access.node
        {
            self.paths
                .keep_only_variant_obligation(node, variant, matched);
            self.paths
                .exclude_variant_obligation(node, variant, unmatched);
        }
    }

    fn known_variant(&self, place: &Place, state: &State) -> Option<hir::DefId> {
        state.variants.iter().find_map(|&id| {
            let test = &self.sites.tests[id];
            (test.place == place).then_some(test.variant)
        })
    }
}

struct ObligationProbe<'a, 'f, 'p> {
    flow: &'a Flow<'f, 'p>,
    state: &'a State,
    hits: ObligationHits,
}

impl ObligationProbe<'_, '_, '_> {
    fn place(
        &mut self,
        place: &Place,
        ty: TyId,
        node: Option<usize>,
        finished: bool,
        depth: usize,
    ) {
        let program = self.flow.verifier.program;
        let properties = self.flow.verifier.properties;
        let owner = self.flow.verifier.body.definition;
        let Some(node) = node else {
            scan_type_obligations(program, properties, ty, finished, owner, &mut self.hits);
            return;
        };
        if depth >= 64 || !self.flow.paths.may_hold_obligation(node, self.state) {
            return;
        }
        if record_direct_obligation(program, ty, finished, owner, &mut self.hits) {
            return;
        }
        if let Some(variants) = properties.enum_variants(ty) {
            self.enum_variants(place, ty, node, variants, depth);
        } else if !properties.union(ty)
            && opaque_element(program, ty).is_none()
            && let Some(fields) = properties.fields(ty)
        {
            self.fields(place, node, fields, depth);
        } else {
            scan_type_obligations(program, properties, ty, true, owner, &mut self.hits);
        }
    }

    fn enum_variants(
        &mut self,
        place: &Place,
        ty: TyId,
        node: usize,
        variants: &[hir::DefId],
        depth: usize,
    ) {
        let known = self.flow.known_variant(place, self.state);
        let properties = self.flow.verifier.properties;
        for &variant in variants {
            if known.is_some_and(|active| active != variant) {
                continue;
            }
            let Some(fields) = properties.variant_fields(ty, variant) else {
                continue;
            };
            let Ok(variant_node) = self.flow.paths.variant(node, variant) else {
                continue;
            };
            let mut downcast = place.clone();
            downcast.projection.push(Projection::Downcast(variant));
            self.fields(&downcast, variant_node, fields, depth);
        }
    }

    fn fields(&mut self, base: &Place, node: usize, fields: &[TyId], depth: usize) {
        for (index, &field_ty) in fields.iter().enumerate() {
            let Ok(field_node) = self.flow.paths.field(node, index as u32) else {
                continue;
            };
            let mut field_place = base.clone();
            field_place.projection.push(Projection::Field(index as u32));
            self.place(&field_place, field_ty, Some(field_node), false, depth + 1);
        }
    }
}

pub(in crate::mir::verify) fn check_generic_drops(
    mir: &Program,
    program: &hir::Program,
    properties: &Properties,
    dropped: &mut HashMap<hir::DefId, BTreeSet<u32>>,
) -> Result<(), InvariantError> {
    if program.obligations.required.is_empty() || dropped.is_empty() {
        return Ok(());
    }
    let mut checker = GenericDropChecker {
        program,
        properties,
        dropped,
    };
    let limit = mir.functions.len().saturating_add(1).min(4096);
    for _ in 0..limit {
        let mut changed = false;
        for body in &mir.functions {
            for block in &body.blocks {
                if matches!(block.cleanup, Some(ExitKind::Cancel | ExitKind::Panic)) {
                    continue;
                }
                let (Terminator::Call {
                    callee: Operand::Function { definition, .. },
                    type_arguments,
                    ..
                }
                | Terminator::Spawn {
                    callee: Operand::Function { definition, .. },
                    type_arguments,
                    ..
                }) = &block.terminator
                else {
                    continue;
                };
                changed |=
                    checker.propagate(body.definition, *definition, type_arguments, block.span)?;
            }
        }
        if !changed {
            return Ok(());
        }
    }
    Ok(())
}

struct GenericDropChecker<'a> {
    program: &'a hir::Program,
    properties: &'a Properties,
    dropped: &'a mut HashMap<hir::DefId, BTreeSet<u32>>,
}

impl GenericDropChecker<'_> {
    fn propagate(
        &mut self,
        caller: hir::DefId,
        callee: hir::DefId,
        type_arguments: &[crate::types::GenericArg],
        span: Span,
    ) -> Result<bool, InvariantError> {
        let Some((target, arguments)) =
            resolve_drop_call(self.program, self.dropped, callee, type_arguments)
        else {
            return Ok(false);
        };
        let indices: Vec<_> = self.dropped[&target].iter().copied().collect();
        let mut hits = ObligationHits::default();
        for index in indices {
            if let Some(crate::types::GenericArg::Type(arg_ty)) = arguments.get(index as usize) {
                scan_type_obligations(
                    self.program,
                    self.properties,
                    *arg_ty,
                    false,
                    caller,
                    &mut hits,
                );
            }
        }
        if hits.concrete {
            return Err(unfinished_error(span));
        }
        if hits.params.is_empty() {
            return Ok(false);
        }
        let entry = self.dropped.entry(caller).or_default();
        let before = entry.len();
        entry.extend(hits.params);
        Ok(entry.len() > before)
    }
}

fn resolve_drop_call<'a>(
    program: &hir::Program,
    dropped: &HashMap<hir::DefId, BTreeSet<u32>>,
    definition: hir::DefId,
    arguments: &'a [crate::types::GenericArg],
) -> Option<(hir::DefId, Cow<'a, [crate::types::GenericArg]>)> {
    if dropped.contains_key(&definition) {
        return Some((definition, Cow::Borrowed(arguments)));
    }
    let selected = hir::traits::select_method(program, definition, arguments)
        .ok()
        .flatten()?;
    dropped
        .contains_key(&selected.definition)
        .then_some((selected.definition, Cow::Owned(selected.type_arguments)))
}

fn record_direct_obligation(
    program: &hir::Program,
    ty: TyId,
    finished: bool,
    owner: hir::DefId,
    hits: &mut ObligationHits,
) -> bool {
    match program.types.get(ty) {
        Ty::Named { definition, .. }
            if !finished && program.obligations.required.contains(definition) =>
        {
            hits.concrete = true;
            true
        }
        Ty::Parameter {
            owner: param_owner,
            index,
        } if *param_owner == owner => {
            hits.params.insert(*index);
            true
        }
        _ => false,
    }
}

fn scan_type_obligations(
    program: &hir::Program,
    properties: &Properties,
    root: TyId,
    finished: bool,
    owner: hir::DefId,
    hits: &mut ObligationHits,
) {
    let mut pending = vec![(root, finished)];
    let mut seen = HashSet::new();
    while let Some((ty, finished)) = pending.pop() {
        if !seen.insert((ty, finished)) {
            continue;
        }
        if record_direct_obligation(program, ty, finished, owner, hits) {
            if hits.concrete {
                return;
            }
            continue;
        }
        let mut children = Vec::new();
        owned_fields(program, properties, ty, &mut children);
        pending.extend(children.into_iter().map(|child| (child, false)));
    }
}

fn owned_fields(
    program: &hir::Program,
    properties: &Properties,
    ty: TyId,
    children: &mut Vec<TyId>,
) {
    match program.types.get(ty) {
        Ty::Array { inner, length } if *length > 0 => children.push(*inner),
        Ty::SymbolicArray { inner, length } if program.types.const_usize(*length) != Some(0) => {
            children.push(*inner);
        }
        _ => {
            if let Some(element) = opaque_element(program, ty) {
                children.push(element);
            } else if let Some(fields) = properties.fields(ty) {
                children.extend(fields);
            } else if let Some(variants) = properties.enum_variants(ty) {
                children.extend(
                    variants
                        .iter()
                        .filter_map(|&variant| properties.variant_fields(ty, variant))
                        .flatten(),
                );
            }
        }
    }
}

fn opaque_element(program: &hir::Program, ty: TyId) -> Option<TyId> {
    crate::vector::element(program, ty)
        .or_else(|| crate::shared::logical_element(program, ty))
        .or_else(|| crate::channel::element(program, ty))
        .or_else(|| crate::tasks::task_arguments(program, ty).map(|(_, result)| result))
        .or_else(|| crate::supervised::element(program, ty))
}

fn discarded_element(
    program: &hir::Program,
    role: crate::contracts::Intrinsic,
    parameter_types: &[TyId],
) -> Option<TyId> {
    use crate::contracts::Intrinsic;
    let first = *parameter_types.first()?;
    match role {
        Intrinsic::TaskIgnore => {
            crate::tasks::task_arguments(program, first).map(|(_, result)| result)
        }
        role if crate::vector::drops_elements(role) => match program.types.get(first) {
            Ty::Reference { inner, .. } => crate::vector::element(program, *inner),
            _ => None,
        },
        _ => None,
    }
}
