use super::*;
use crate::types::{Region, TyId};

#[derive(Clone, Debug)]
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
}

struct Position {
    parameter: u32,
    path: Vec<Step>,
    storage: Storage,
    parent: Option<Region>,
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

#[derive(Clone, Debug)]
pub(crate) struct Frame {
    pub inputs: Vec<Input>,
    pub result: Vec<Requirement>,
    pub result_complete: bool,
    pub origin_cells: bool,
    pub stores: Vec<Vec<Requirement>>,
    pub relations: Vec<(Region, Region)>,
    pub preconditions: Vec<(Region, Region)>,
    pub complete: bool,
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
                result: Vec::new(),
                result_complete: false,
                origin_cells: false,
                stores: Vec::new(),
                relations: Vec::new(),
                preconditions: Vec::new(),
                complete: false,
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
            result: Vec::new(),
            result_complete: true,
            origin_cells: parameters
                .iter()
                .any(|&t| contains_origin_cell(t, hir, properties)),
            stores: Vec::new(),
            relations: Vec::new(),
            preconditions: Vec::new(),
            complete: true,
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
            };
            frame.collect(ty, position, hir, properties);
        }
        (frame.result, frame.result_complete) = Self::requirements(result, hir, properties);
        frame.complete &= frame.result_complete;
        let inputs: Vec<_> = frame.inputs.iter().map(|input| input.ty).collect();
        frame.stores = inputs
            .into_iter()
            .map(|ty| {
                let (requirements, complete) = Self::requirements(ty, hir, properties);
                frame.complete &= complete;
                requirements
            })
            .collect();
        frame
    }
    fn collect(
        &mut self,
        ty: TyId,
        position: Position,
        hir: &hir::Program,
        properties: &Structural,
    ) {
        if position.path.len() >= 64 || self.inputs.len() >= 128 {
            self.complete = false;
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
            self.complete = false;
            return;
        };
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
            },
            hir,
            properties,
        );
    }

    fn requirements(
        ty: TyId,
        hir: &hir::Program,
        properties: &Structural,
    ) -> (Vec<Requirement>, bool) {
        let mut result = Vec::new();
        let mut complete = true;
        let mut pending = vec![(ty, Vec::new(), false)];
        while let Some((ty, path, invariant)) = pending.pop() {
            if path.len() >= 64 || result.len() >= 128 {
                complete = false;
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
                        let invariant = invariant || crate::cell::element(hir, ty).is_some();
                        for (suffix, field) in fields {
                            let mut path = path.clone();
                            path.extend(suffix);
                            pending.push((field, path, invariant));
                        }
                    } else {
                        complete = false;
                    }
                }
                _ => {}
            }
        }
        (result, complete)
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

/// An opaque callable's shared Cell argument is writable through its sealed
/// operation even when the ordinary reference permission is read-only.
/// Cycles/budget exhaustion conservatively require an explicit analysis gap.
pub(in crate::mir::borrow) fn contains_origin_cell(
    ty: TyId,
    hir: &hir::Program,
    properties: &Structural,
) -> bool {
    let mut pending = vec![ty];
    let mut seen = BTreeSet::new();
    while let Some(ty) = pending.pop() {
        if !seen.insert(ty) {
            continue;
        }
        if seen.len() > 256 {
            return true;
        }
        if crate::cell::element(hir, ty).is_some_and(|t| properties.carries_origins(t)) {
            return true;
        }
        if let Ty::Reference { inner, .. } = hir.types.get(ty) {
            pending.push(*inner);
        } else if properties.carries_origins(ty)
            && let Some(children) = children(ty, hir, properties)
        {
            pending.extend(children.into_iter().map(|(_, t)| t));
        }
    }
    false
}
