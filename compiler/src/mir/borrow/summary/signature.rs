use super::*;
use crate::types::{Region, TyId};

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum Storage {
    Parameter { parameter: u32, path: Vec<Step> },
    Pointee { input: u32, path: Vec<Step> },
}

#[derive(Clone, Debug)]
pub(crate) struct Input {
    pub parameter: u32,
    pub path: Vec<Step>,
    pub storage: Storage,
    pub ty: TyId,
    pub region: Region,
    pub mutable: bool,
    pub shared_payload: bool,
}

struct Position {
    parameter: u32,
    path: Vec<Step>,
    storage: Storage,
    parent: Option<Region>,
    shared_payload: bool,
}

#[derive(Clone, Debug)]
pub(crate) struct Requirement {
    pub kind: RequirementKind,
    pub path: Vec<Step>,
    pub region: Region,
    pub invariant: bool,
    pub mutable: bool,
    pub pointee: TyId,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum RequirementKind {
    Reference,
    TaskScope,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(in crate::mir::borrow) enum ShapeCoverage {
    Complete,
    GenericValue,
    Unknown,
}

impl ShapeCoverage {
    fn unexpanded(ty: &Ty, path: &[Step]) -> Self {
        // A by-value type parameter can be forwarded by its input projection.
        // Its actual loans and required regions are checked after specialization.
        if matches!(ty, Ty::Parameter { .. }) && !path.contains(&Step::Deref) {
            Self::GenericValue
        } else {
            Self::Unknown
        }
    }
}

#[derive(Clone, Debug)]
pub(crate) struct Requirements {
    pub paths: Vec<Requirement>,
    pub(in crate::mir::borrow) coverage: ShapeCoverage,
}

impl Requirements {
    pub(in crate::mir::borrow) fn is_complete(&self) -> bool {
        self.coverage == ShapeCoverage::Complete
    }

    fn retain_declaration_regions(&mut self, declaration: &Self) -> bool {
        if self.paths.len() != declaration.paths.len() {
            return false;
        }
        for (slot, original) in self.paths.iter_mut().zip(&declaration.paths) {
            if slot.path != original.path
                || slot.kind != original.kind
                || slot.mutable != original.mutable
                || slot.invariant != original.invariant
            {
                return false;
            }
            slot.region = original.region;
        }
        true
    }
}

#[derive(Clone, Debug)]
pub(crate) struct Frame {
    pub inputs: Vec<Input>,
    pub(in crate::mir::borrow) input_coverage: ShapeCoverage,
    pub result: Requirements,
    pub shared_reference_storage: bool,
    pub stores: Vec<Requirements>,
    pub relations: Vec<(Region, Region)>,
    pub preconditions: Vec<(Region, Region)>,
}
impl Frame {
    pub fn declaration(
        definition: hir::DefId,
        hir: &hir::Program,
        properties: &Structural,
    ) -> Self {
        let signature = hir
            .types
            .callable(hir.definitions[definition].ty)
            .unwrap_or(hir.definitions[definition].ty);
        let Ty::Function {
            parameters,
            result,
            effects,
        } = hir.types.get(signature)
        else {
            return Self {
                inputs: Vec::new(),
                input_coverage: ShapeCoverage::Unknown,
                result: Requirements {
                    paths: Vec::new(),
                    coverage: ShapeCoverage::Unknown,
                },
                shared_reference_storage: false,
                stores: Vec::new(),
                relations: Vec::new(),
                preconditions: Vec::new(),
            };
        };
        let mut frame = Self::signature(parameters, *result, hir, properties);
        frame.relations.extend(&effects.requires_outlives);
        frame.preconditions.clone_from(&effects.requires_outlives);
        frame
    }

    pub fn signature(
        parameters: &[TyId],
        result: TyId,
        hir: &hir::Program,
        properties: &Structural,
    ) -> Self {
        let mut frame = Self {
            inputs: Vec::new(),
            input_coverage: ShapeCoverage::Complete,
            result: Self::requirements(result, hir, properties),
            shared_reference_storage: parameters
                .iter()
                .any(|&t| shared_reference_storage(t, hir, properties).is_some()),
            stores: Vec::new(),
            relations: Vec::new(),
            preconditions: Vec::new(),
        };
        for (index, &ty) in parameters.iter().enumerate() {
            let position = Position {
                parameter: index as u32,
                path: Vec::new(),
                storage: Storage::Parameter {
                    parameter: index as u32,
                    path: Vec::new(),
                },
                parent: None,
                shared_payload: false,
            };
            frame.collect(ty, position, hir, properties);
        }
        frame.stores = frame
            .inputs
            .iter()
            .map(|input| Self::requirements(input.ty, hir, properties))
            .collect();
        frame
    }

    // Opaque consumers need a complete frame. A checked body can establish
    // coverage using the reads, writes and exits it performs.
    pub fn is_complete(&self) -> bool {
        self.input_coverage == ShapeCoverage::Complete
            && self.result.is_complete()
            && self.stores.iter().all(Requirements::is_complete)
    }

    pub fn covers_contract(&self, contract: &crate::modular::Contract) -> bool {
        self.input_coverage == ShapeCoverage::Complete
            && self.result.is_complete()
            && (contract.memory_read_only() || self.stores.iter().all(Requirements::is_complete))
    }

    pub(super) fn retain_declaration_regions(&mut self, declaration: &Self) -> bool {
        if self.inputs.len() != declaration.inputs.len()
            || !self.result.retain_declaration_regions(&declaration.result)
        {
            return false;
        }
        for (input, original) in self.inputs.iter_mut().zip(&declaration.inputs) {
            if input.parameter != original.parameter
                || input.path != original.path
                || input.storage != original.storage
                || input.mutable != original.mutable
                || input.shared_payload != original.shared_payload
            {
                return false;
            }
            input.region = original.region;
        }
        for (store, original) in self.stores.iter_mut().zip(&declaration.stores) {
            if !store.retain_declaration_regions(original) {
                return false;
            }
        }
        self.relations.clone_from(&declaration.relations);
        self.preconditions.clone_from(&declaration.preconditions);
        true
    }

    fn collect(
        &mut self,
        ty: TyId,
        position: Position,
        hir: &hir::Program,
        properties: &Structural,
    ) {
        if position.path.len() >= 64 || self.inputs.len() >= 128 {
            self.input_coverage = ShapeCoverage::Unknown;
            return;
        }
        if let Some(arguments) = crate::tasks::task_arguments(hir, ty) {
            self.task(ty, arguments, position, hir, properties);
            return;
        }
        if !properties.get(ty).references {
            return;
        }
        if matches!(hir.types.get(ty), Ty::Reference { .. }) {
            self.reference(ty, position, hir, properties);
            return;
        }
        if matches!(
            hir.types.get(ty),
            Ty::Dynamic { .. } | Ty::Parameter { .. } | Ty::Str
        ) && matches!(position.storage, Storage::Pointee { .. })
        {
            return;
        }
        let Some(fields) = children(ty, hir, properties) else {
            self.input_coverage = self
                .input_coverage
                .max(ShapeCoverage::unexpanded(hir.types.get(ty), &position.path));
            return;
        };
        let shared_payload = position.shared_payload || shared_payload(ty, hir).is_some();
        for (suffix, field) in fields {
            let mut path = position.path.clone();
            path.extend(&suffix);
            let mut storage = position.storage.clone();
            for step in suffix {
                storage = storage.project(step);
            }
            let child = Position {
                parameter: position.parameter,
                path,
                storage,
                parent: position.parent,
                shared_payload,
            };
            self.collect(field, child, hir, properties);
        }
    }
    fn reference(
        &mut self,
        ty: TyId,
        position: Position,
        hir: &hir::Program,
        properties: &Structural,
    ) {
        let Ty::Reference {
            inner,
            region,
            mutable,
        } = hir.types.get(ty)
        else {
            unreachable!("reference input");
        };
        let input = self.inputs.len() as u32;
        if let Some(parent) = position.parent {
            self.relations.push((*region, parent));
        }
        self.inputs.push(Input {
            parameter: position.parameter,
            path: position.path.clone(),
            storage: position.storage,
            ty,
            region: *region,
            mutable: *mutable,
            shared_payload: position.shared_payload,
        });
        let mut path = position.path;
        path.push(Step::Deref);
        let child = Position {
            parameter: position.parameter,
            path,
            storage: Storage::Pointee {
                input,
                path: Vec::new(),
            },
            parent: Some(*region),
            shared_payload: position.shared_payload,
        };
        self.collect(*inner, child, hir, properties);
    }

    fn task(
        &mut self,
        ty: TyId,
        arguments: (Region, TyId),
        position: Position,
        hir: &hir::Program,
        properties: &Structural,
    ) {
        let (scope, result) = arguments;
        if let Some(parent) = position.parent {
            self.relations.push((scope, parent));
        }
        self.inputs.push(Input {
            parameter: position.parameter,
            path: position.path.clone(),
            storage: position.storage.clone(),
            ty,
            region: scope,
            mutable: false,
            shared_payload: false,
        });
        let mut path = position.path;
        path.push(Step::TaskResult);
        self.collect(
            result,
            Position {
                parameter: position.parameter,
                path,
                storage: position.storage.project(Step::TaskResult),
                parent: Some(scope),
                shared_payload: false,
            },
            hir,
            properties,
        );
    }

    fn requirements(ty: TyId, hir: &hir::Program, properties: &Structural) -> Requirements {
        let mut result = Vec::new();
        let mut coverage = ShapeCoverage::Complete;
        let mut pending = vec![(ty, Vec::new(), false)];
        while let Some((ty, path, invariant)) = pending.pop() {
            if path.len() >= 64 || result.len() >= 128 {
                coverage = ShapeCoverage::Unknown;
                break;
            }
            if let Some((region, value)) = crate::tasks::task_arguments(hir, ty) {
                result.push(Requirement {
                    kind: RequirementKind::TaskScope,
                    path: path.clone(),
                    region,
                    invariant,
                    mutable: false,
                    pointee: ty,
                });
                let mut path = path;
                path.push(Step::TaskResult);
                pending.push((value, path, invariant));
                continue;
            }
            match hir.types.get(ty) {
                Ty::Reference {
                    region,
                    inner,
                    mutable,
                } => {
                    result.push(Requirement {
                        kind: RequirementKind::Reference,
                        path: path.clone(),
                        region: *region,
                        invariant,
                        mutable: *mutable,
                        pointee: *inner,
                    });
                    if !matches!(
                        hir.types.get(*inner),
                        Ty::Str | Ty::Parameter { .. } | Ty::Dynamic { .. }
                    ) {
                        let mut path = path;
                        path.push(Step::Deref);
                        pending.push((*inner, path, invariant || *mutable));
                    }
                }
                _ if properties.get(ty).references => {
                    if let Some(fields) = children(ty, hir, properties) {
                        let invariant = invariant || shared_payload(ty, hir).is_some();
                        for (suffix, field) in fields {
                            let mut path = path.clone();
                            path.extend(suffix);
                            pending.push((field, path, invariant));
                        }
                    } else {
                        coverage =
                            coverage.max(ShapeCoverage::unexpanded(hir.types.get(ty), &path));
                    }
                }
                _ => {}
            }
        }
        Requirements {
            paths: result,
            coverage,
        }
    }
    pub fn outlives(&self, input: u32, region: Region) -> bool {
        let Some(input) = self.inputs.get(input as usize) else {
            return false;
        };
        if matches!(region, Region::Infer(_)) && self.inputs.len() == 1 {
            return true;
        }
        self.region_outlives(input.region, region)
    }
    pub fn region_outlives(&self, longer: Region, shorter: Region) -> bool {
        crate::types::region_outlives(longer, shorter, &self.relations)
    }
    pub fn reference_cell(&self, target: &Footprint) -> Option<usize> {
        self.inputs.iter().position(|value| matches!(&value.storage, Storage::Pointee { input, path } if *input == target.input && *path == target.path))
    }
    pub fn syntax_input(&self, parameter: u32, path: &[Step]) -> Option<usize> {
        self.inputs
            .iter()
            .position(|input| input.parameter == parameter && input.path == path)
    }
}
impl Storage {
    fn project(&self, step: Step) -> Self {
        match self {
            Self::Parameter { parameter, path } => {
                let mut path = path.clone();
                path.push(step);
                Self::Parameter {
                    parameter: *parameter,
                    path,
                }
            }
            Self::Pointee { input, path } => {
                let mut path = path.clone();
                path.push(step);
                Self::Pointee {
                    input: *input,
                    path,
                }
            }
        }
    }
}

pub(in crate::mir::borrow) fn children(
    ty: TyId,
    hir: &hir::Program,
    properties: &Structural,
) -> Option<Vec<(Vec<Step>, TyId)>> {
    if let Some(element) = crate::vector::element(hir, ty) {
        return Some(vec![(vec![Step::Element], element)]);
    }
    if let Some((_, element)) = crate::locks::guard(hir, ty) {
        let owner = *properties.fields(ty)?.first()?;
        return Some(vec![
            (vec![Step::Field(0)], owner),
            (vec![Step::Owned], element),
        ]);
    }
    if let Some(element) =
        crate::channel::element(hir, ty).or_else(|| crate::shared::logical_element(hir, ty))
    {
        return Some(vec![(vec![Step::Owned], element)]);
    }
    if let Some((_, result)) = crate::tasks::task_arguments(hir, ty) {
        return Some(vec![(vec![Step::TaskResult], result)]);
    }
    if let Some(fields) = properties.fields(ty) {
        return Some(
            fields
                .iter()
                .enumerate()
                .map(|(i, &ty)| (vec![Step::Field(i as u32)], ty))
                .collect(),
        );
    }
    match hir.types.get(ty) {
        Ty::Array { inner, .. } | Ty::SymbolicArray { inner, .. } | Ty::Slice(inner) => {
            Some(vec![(vec![Step::Element], *inner)])
        }
        Ty::Named { definition, .. } => {
            let enumeration = hir
                .enums
                .iter()
                .find(|value| value.definition == *definition)?;
            let mut fields = Vec::new();
            for &variant in &enumeration.variants {
                for (index, &ty) in properties.variant_fields(ty, variant)?.iter().enumerate() {
                    fields.push((vec![Step::Variant(variant), Step::Field(index as u32)], ty));
                }
            }
            Some(fields)
        }
        _ => None,
    }
}

fn shared_payload(ty: TyId, hir: &hir::Program) -> Option<TyId> {
    crate::cell::element(hir, ty)
        .or_else(|| crate::locks::element(hir, ty))
        .or_else(|| match crate::channel::endpoint(hir, ty) {
            Some((false, payload)) => Some(payload),
            _ => None,
        })
}

pub(in crate::mir::borrow) enum SharedReferenceStorage {
    Cell,
    Opaque,
}

/// Shared borrow permission alone cannot rule out writes to these payloads.
pub(in crate::mir::borrow) fn shared_reference_storage(
    ty: TyId,
    hir: &hir::Program,
    properties: &Structural,
) -> Option<SharedReferenceStorage> {
    let mut pending = vec![ty];
    let mut seen = BTreeSet::new();
    let mut storage = None;
    while let Some(ty) = pending.pop() {
        if !seen.insert(ty) {
            continue;
        }
        if seen.len() > 256 {
            return Some(SharedReferenceStorage::Opaque);
        }
        if shared_payload(ty, hir).is_some_and(|t| properties.carries_origins(t)) {
            if crate::cell::element(hir, ty).is_none() {
                return Some(SharedReferenceStorage::Opaque);
            }
            storage = Some(SharedReferenceStorage::Cell);
        }
        if let Ty::Reference { inner, .. } = hir.types.get(ty) {
            pending.push(*inner);
        } else if properties.carries_origins(ty)
            && let Some(children) = children(ty, hir, properties)
        {
            pending.extend(children.into_iter().map(|(_, t)| t));
        }
    }
    storage
}
