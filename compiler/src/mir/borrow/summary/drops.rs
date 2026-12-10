use super::*;
use std::collections::HashMap;

/// Destructor selection for one immutable HIR and storage-shape snapshot.
pub(crate) struct Dependencies<'a> {
    hir: &'a hir::Program,
    properties: &'a Structural,
    methods: HashMap<TyId, Option<Box<[hir::DefId]>>>,
    remaining: usize,
}

impl<'a> Dependencies<'a> {
    pub(crate) fn new(hir: &'a hir::Program, properties: &'a Structural) -> Self {
        Self {
            hir,
            properties,
            methods: HashMap::new(),
            remaining: 65_536,
        }
    }

    pub(crate) fn for_places<'body>(
        &mut self,
        body: &Body,
        places: impl Iterator<Item = &'body Place>,
    ) -> BTreeSet<hir::DefId> {
        let mut dependencies = BTreeSet::new();
        for place in places {
            if let Some(ty) = place_type(body, place, self.hir, self.properties)
                && self.properties.get(ty).may_drop
            {
                self.extend(ty, &mut dependencies);
            }
        }
        dependencies
    }

    fn extend(&mut self, ty: TyId, dependencies: &mut BTreeSet<hir::DefId>) {
        if let Some(cached) = self.methods.get(&ty) {
            dependencies.extend(cached.iter().flatten().copied());
            return;
        }
        let selected = methods(ty, self.hir, self.properties);
        dependencies.extend(
            selected
                .iter()
                .flat_map(|selected| &selected.definitions)
                .copied(),
        );
        // Charge one slot per queried type and one per retained method. Large
        // dependency sets can still be used even when there is no cache room.
        let cost = 1 + selected
            .as_ref()
            .map_or(0, |selected| selected.definitions.len());
        if let Some(remaining) = self.remaining.checked_sub(cost) {
            self.remaining = remaining;
            self.methods.insert(
                ty,
                selected.map(|selected| selected.definitions.into_iter().collect()),
            );
        }
    }
}

pub(in crate::mir::borrow) fn coverage(
    ty: TyId,
    context: &Context<'_>,
) -> Option<(BTreeSet<crate::external::AssumptionId>, bool)> {
    let selected = methods(ty, context.hir, context.properties)?;
    let mut assumptions = BTreeSet::new();
    for method in selected.definitions {
        if context.hir.modular.image_drops.contains(&method) {
            continue;
        }
        let index = method.0 as usize;
        let summary = context.summaries.inferred(method)?;
        let frame = context.summaries.frames[index].as_ref()?;
        if !preserves_origins(summary, frame, context.hir, context.properties) {
            return None;
        }
        assumptions.extend(&summary.assumptions);
    }
    Some((assumptions, selected.requires_specialization))
}

pub(in crate::mir::borrow) fn preserves_origins(
    summary: &FunctionSummary,
    frame: &Frame,
    hir: &hir::Program,
    properties: &Structural,
) -> bool {
    if !summary.complete || summary.limited || summary.panic.is_some() || summary.cancel.is_some() {
        return false;
    }
    let Some(normal) = &summary.normal else {
        return false;
    };
    !summary.accesses.iter().any(|access| {
        access.write
            && access.target.input != 0
            && !scalar_target(&access.target, frame, hir, properties)
    }) && !normal.writes.iter().any(|write| {
        // An unknown scalar write cannot change provenance. A write into a
        // reference, raw pointer or callable cell needs its exact origin.
        !scalar_target(&write.target, frame, hir, properties)
            && (write.target.input != 0 || !write.value.fields.is_empty() || write.value.unknown)
    })
}

fn scalar_target(
    target: &Footprint,
    frame: &Frame,
    hir: &hir::Program,
    properties: &Structural,
) -> bool {
    let Some(input) = frame.inputs.get(target.input as usize) else {
        return false;
    };
    let Ty::Reference { inner, .. } = hir.types.get(input.ty) else {
        return false;
    };
    let mut ty = *inner;
    let mut variant = None;
    for step in &target.path {
        ty = match step {
            Step::Split { .. } | Step::Window => continue,
            Step::Owned => crate::shared::logical_element(hir, ty).unwrap_or(TyId::ERROR),
            Step::TaskResult => {
                crate::tasks::task_arguments(hir, ty).map_or(TyId::ERROR, |(_, result)| result)
            }
            Step::Variant(selected) => {
                variant = Some(*selected);
                continue;
            }
            Step::Field(field) => {
                let fields = variant.take().map_or_else(
                    || properties.fields(ty),
                    |variant| properties.variant_fields(ty, variant),
                );
                let Some(&field) = fields.and_then(|fields| fields.get(*field as usize)) else {
                    return false;
                };
                field
            }
            Step::Element | Step::Index(_) => match crate::vector::sequence_element(hir, ty) {
                Some(inner) => inner,
                None => return false,
            },
            Step::Deref => match hir.types.get(ty) {
                Ty::Reference { inner, .. } => *inner,
                _ => return false,
            },
        };
    }
    // Scalar data does not change loan, raw-pointer, callable or vtable identity.
    // Aggregate/reference stores still require full destructor summary replay.
    matches!(
        hir.types.get(ty),
        Ty::Bool | Ty::Char | Ty::Integer { .. } | Ty::Float { .. }
    )
}

#[derive(Default)]
struct DropMethods {
    definitions: BTreeSet<hir::DefId>,
    requires_specialization: bool,
}

fn methods(ty: TyId, hir: &hir::Program, properties: &Structural) -> Option<DropMethods> {
    let mut methods = DropMethods::default();
    let mut seen = HashSet::new();
    let mut pending = vec![ty];
    while let Some(ty) = pending.pop() {
        if !seen.insert(ty) || !properties.get(ty).may_drop {
            continue;
        }
        if seen.len() > 4096 {
            return None;
        }
        if matches!(hir.types.get(ty), Ty::Parameter { .. }) {
            methods.requires_specialization = true;
            continue;
        }
        if matches!(
            crate::shared::owner(hir, ty),
            Some((crate::shared::Ownership::Weak, _))
        ) {
            continue;
        }
        if crate::locks::guard(hir, ty).is_some() || crate::locks::condvar(hir, ty) {
            continue;
        }
        if let Some(selection) = hir::traits::select_drop(hir, ty).ok()? {
            methods.definitions.insert(selection.definition);
        }
        if let Some(Ty::Dynamic {
            trait_definition, ..
        }) = crate::owned::dynamic_element(hir, ty).map(|inner| hir.types.get(inner))
        {
            pending.extend(hir.vtables.iter().filter_map(|table| {
                (table.owned && table.trait_ref.definition == *trait_definition)
                    .then_some(table.concrete)
            }));
            continue;
        }
        if let Some(inner) = crate::channel::element(hir, ty)
            .or_else(|| crate::shared::logical_element(hir, ty))
            .or_else(|| crate::vector::element(hir, ty))
        {
            pending.push(inner);
            continue;
        }
        match hir.types.get(ty) {
            // A task observation handle is opaque and its drop is a no-op: the
            // owning scope drain reclaims the child record and its result.
            Ty::Named { definition, .. } if hir.tasks.task == Some(*definition) => {}
            Ty::Named { definition, .. } => {
                if let Some(fields) = properties.fields(ty) {
                    pending.extend(fields);
                } else {
                    let enumeration = hir
                        .enums
                        .iter()
                        .find(|value| value.definition == *definition)?;
                    for &variant in &enumeration.variants {
                        pending.extend(properties.variant_fields(ty, variant)?);
                    }
                }
            }
            Ty::Array { inner, .. } | Ty::SymbolicArray { inner, .. } => pending.push(*inner),
            _ => return None,
        }
    }
    Some(methods)
}

pub(super) fn place_type(
    body: &Body,
    place: &Place,
    hir: &hir::Program,
    properties: &Structural,
) -> Option<TyId> {
    let local = body.local(place.local);
    let mut ty = local.ty;
    let mut variant = None;
    for (index, projection) in place.projection.iter().enumerate() {
        ty = match projection {
            Projection::Deref if index == 0 && local.kind == LocalKind::Address => ty,
            Projection::Deref => match hir.types.get(ty) {
                Ty::Reference { inner, .. } | Ty::Pointer { inner, .. } => *inner,
                _ => return None,
            },
            Projection::Downcast(_) => ty,
            Projection::Field(field) => *variant
                .map_or_else(
                    || properties.fields(ty),
                    |variant| properties.variant_fields(ty, variant),
                )?
                .get(*field as usize)?,
            Projection::Index(_) => match hir.types.get(ty) {
                Ty::Array { inner, .. } | Ty::SymbolicArray { inner, .. } | Ty::Slice(inner) => {
                    *inner
                }
                _ => return None,
            },
        };
        variant = if let Projection::Downcast(variant) = projection {
            Some(*variant)
        } else {
            None
        };
    }
    Some(ty)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn drop_dependencies_distinguish_instantiations_of_the_same_record() {
        let mut compilation = crate::Compilation::default();
        let file = compilation
            .sources
            .add(
                "drop-dependencies.cavo",
                "
            @lang(drop) trait Drop { void drop(&mut self); }
            struct First {} impl Drop for First { void drop(&mut self) {} }
            struct Second {} impl Drop for Second { void drop(&mut self) {} }
            struct Wrapper<T> { T item; }
            void first(Wrapper<First> value) {}
            void second(Wrapper<Second> value) {}
        "
                .into(),
            )
            .unwrap();
        compilation.parse(file);
        let mut hir = compilation
            .check_types()
            .unwrap_or_else(|| panic!("{:#?}", compilation.diagnostics));
        let mir = crate::mir::lower(&mut hir).unwrap();
        mir.validate(&mut hir).unwrap();
        let properties = Structural::compute(&mut hir);
        let mut dependencies = Dependencies::new(&hir, &properties);
        for (function, payload) in [("first", "First"), ("second", "Second"), ("first", "First")] {
            let body = mir
                .functions
                .iter()
                .find(|body| {
                    compilation
                        .symbols
                        .get(hir.definitions[body.definition].name)
                        == function
                })
                .unwrap();
            let ty = hir
                .definitions
                .iter()
                .find(|d| compilation.symbols.get(d.name) == payload)
                .unwrap()
                .ty;
            let drop = hir::traits::select_drop(&hir, ty).unwrap().unwrap();
            let references = crate::mir::references::BodyReferences::collect(body);
            assert_eq!(
                dependencies.for_places(body, references.drop_places(body)),
                BTreeSet::from([drop.definition])
            );
        }
    }
}
