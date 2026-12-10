//! Auto traits are structural obligations, not promises supplied by their names.
use crate::{
    hir::{
        self,
        properties::{Structural, substitute_field},
        traits::LanguageItem,
    },
    types::{Ty, TyId},
};
use std::{collections::HashSet, fmt};

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Property {
    Send,
    Sync,
    TaskTransfer,
    SuspendSafe,
}

impl Property {
    pub fn name(self) -> &'static str {
        match self {
            Self::Send => "Send",
            Self::Sync => "Sync",
            Self::TaskTransfer => "TaskTransfer",
            Self::SuspendSafe => "SuspendSafe",
        }
    }
    pub(crate) fn from_role(role: LanguageItem) -> Option<Self> {
        Some(match role {
            LanguageItem::Send => Self::Send,
            LanguageItem::Sync => Self::Sync,
            LanguageItem::TaskTransfer => Self::TaskTransfer,
            LanguageItem::SuspendSafe => Self::SuspendSafe,
            _ => return None,
        })
    }
    pub(crate) fn role(self) -> LanguageItem {
        match self {
            Self::Send => LanguageItem::Send,
            Self::Sync => LanguageItem::Sync,
            Self::TaskTransfer => LanguageItem::TaskTransfer,
            Self::SuspendSafe => LanguageItem::SuspendSafe,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum FailureKind {
    MissingBound,
    Identity,
    RawPointer,
    Opaque,
    Resource,
}

#[derive(Debug)]
pub(crate) struct Failure {
    pub kind: FailureKind,
    /// Structural leaf responsible for the failure, when independently known.
    pub cause: Option<TyId>,
    pub missing_supertrait: Option<(hir::DefId, Property)>,
    detail: String,
}
impl Failure {
    fn new(kind: FailureKind, detail: impl Into<String>) -> Self {
        Self {
            kind,
            cause: None,
            missing_supertrait: None,
            detail: detail.into(),
        }
    }

    fn at(mut self, ty: TyId) -> Self {
        self.cause = Some(ty);
        self
    }
}
impl fmt::Display for Failure {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        out.write_str(&self.detail)
    }
}

pub(crate) fn check(
    program: &hir::Program,
    properties: &Structural,
    ty: TyId,
    property: Property,
) -> Result<(), Failure> {
    establish(program, properties, ty, property).map(|_| ())
}

/// Declaration indices shared by transfer obligations in one trait proof.
/// Field substitutions can intern types during that proof.
#[derive(Default)]
pub(crate) struct Bounds {
    declarations: Option<Vec<Option<FieldOwner>>>,
}

#[derive(Clone, Copy)]
enum FieldOwner {
    Record(usize),
    Enum(usize),
}

impl Bounds {
    pub(crate) fn check(
        &mut self,
        program: &mut hir::Program,
        ty: TyId,
        property: Property,
    ) -> Result<(), Failure> {
        Walk::run(ty, property, |work, target, property| {
            if (Checker { program, work }).step(target, property)? == Step::Fields {
                let fields = self.fields(program, target).ok_or_else(missing_fields)?;
                work.pending
                    .extend(fields.into_iter().map(|ty| (ty, property)));
            }
            Ok(())
        })
        .map(|_| ())
    }

    fn fields(&mut self, program: &mut hir::Program, ty: TyId) -> Option<Vec<TyId>> {
        let Ty::Named {
            definition,
            arguments,
        } = program.types.get(ty)
        else {
            return None;
        };
        let definition = *definition;
        let owners = self
            .declarations
            .get_or_insert_with(|| field_owners(program));
        let owner = owners.get(definition.0 as usize)?.as_ref()?;
        let mut fields: Vec<_> = match *owner {
            FieldOwner::Record(index) => program.records[index]
                .fields
                .iter()
                .map(|field| field.ty)
                .collect(),
            FieldOwner::Enum(index) => program.enums[index]
                .variants
                .iter()
                .flat_map(|&variant| program.variant_payload_types(variant).iter().copied())
                .collect(),
        };
        let arguments = arguments.clone();
        for field in &mut fields {
            *field = substitute_field(&mut program.types, *field, definition, &arguments)
                .unwrap_or(*field);
        }
        Some(fields)
    }
}

fn field_owners(program: &hir::Program) -> Vec<Option<FieldOwner>> {
    let mut owners = vec![None; program.definitions.len()];
    for (index, record) in program.records.iter().enumerate() {
        owners[record.definition.0 as usize] = Some(FieldOwner::Record(index));
    }
    for (index, enumeration) in program.enums.iter().enumerate() {
        owners[enumeration.definition.0 as usize] = Some(FieldOwner::Enum(index));
    }
    owners
}

fn missing_fields() -> Failure {
    Failure::new(
        FailureKind::Opaque,
        "the owning type's transfer shape is unavailable",
    )
}

pub(crate) fn establish(
    program: &hir::Program,
    properties: &Structural,
    ty: TyId,
    property: Property,
) -> Result<std::collections::BTreeSet<hir::DefId>, Failure> {
    Walk::run(ty, property, |work, target, property| {
        if (Checker { program, work }).step(target, property)? == Step::Fields {
            work.fields(properties, target, property)?;
        }
        Ok(())
    })
}

#[derive(PartialEq, Eq)]
enum Step {
    Done,
    Fields,
}

#[derive(Default)]
struct Walk {
    pending: Vec<(TyId, Property)>,
    visited: HashSet<(TyId, Property)>,
    trusted: std::collections::BTreeSet<hir::DefId>,
}

impl Walk {
    fn run(
        ty: TyId,
        property: Property,
        mut step: impl FnMut(&mut Self, TyId, Property) -> Result<(), Failure>,
    ) -> Result<std::collections::BTreeSet<hir::DefId>, Failure> {
        let mut work = Walk::default();
        work.pending.push((ty, property));
        while let Some((ty, property)) = work.pending.pop() {
            if !work.visited.insert((ty, property)) {
                continue;
            }
            if work.visited.len() > 4096 {
                return Err(Failure::new(
                    FailureKind::Resource,
                    "task transfer analysis exceeded its type budget",
                ));
            }
            step(&mut work, ty, property)?;
        }
        Ok(work.trusted)
    }

    fn fields(&mut self, shapes: &Structural, ty: TyId, property: Property) -> Result<(), Failure> {
        if let Some(fields) = shapes.fields(ty) {
            self.pending.extend(fields.iter().map(|&ty| (ty, property)));
        } else if let Some(variants) = shapes.enum_variants(ty) {
            for &variant in variants {
                let fields = shapes.variant_fields(ty, variant).ok_or_else(|| {
                    Failure::new(FailureKind::Opaque, "enum transfer shape is unavailable")
                })?;
                self.pending.extend(fields.iter().map(|&ty| (ty, property)));
            }
        } else {
            return Err(missing_fields());
        }
        Ok(())
    }
}

struct Checker<'a> {
    program: &'a hir::Program,
    work: &'a mut Walk,
}
impl Checker<'_> {
    fn step(&mut self, ty: TyId, property: Property) -> Result<Step, Failure> {
        match self.program.types.get(ty) {
            Ty::Void
            | Ty::Bool
            | Ty::Char
            | Ty::Integer { .. }
            | Ty::Float { .. }
            | Ty::Function { .. }
            | Ty::ForAll { .. }
            | Ty::Str => {}
            Ty::Reference { mutable, inner, .. } => self.reference(*inner, *mutable, property),
            Ty::Array { inner, .. } | Ty::SymbolicArray { inner, .. } | Ty::Slice(inner) => {
                self.work.pending.push((*inner, property))
            }
            Ty::Pointer { .. } => {
                return Err(Failure::new(
                    FailureKind::RawPointer,
                    "raw addresses need an owning wrapper and an explicit trusted transfer contract",
                ).at(ty));
            }
            Ty::Parameter { owner, index } => {
                if !hir::traits::parameter_has_role(self.program, *owner, *index, property.role()) {
                    return Err(Failure::new(
                        FailureKind::MissingBound,
                        format!("type parameter requires the {property:?} bound"),
                    ));
                }
            }
            Ty::Named { definition, .. } => return self.nominal(ty, *definition, property),
            Ty::Dynamic {
                trait_definition,
                arguments,
            } => self.dynamic(*trait_definition, arguments, property)?,
            _ => {
                return Err(Failure::new(
                    FailureKind::Opaque,
                    "the opaque type's transfer representation is not established",
                ));
            }
        }
        Ok(Step::Done)
    }

    fn reference(&mut self, inner: TyId, mutable: bool, property: Property) {
        if property == Property::TaskTransfer {
            // Task lifetime/ownership is separate from moving to another OS
            // thread. Portable admission independently requires Send as well.
            self.work.pending.push((inner, Property::TaskTransfer));
            return;
        }
        let inner_property = if property == Property::Send {
            if mutable {
                Property::Send
            } else {
                Property::Sync
            }
        } else {
            property
        };
        self.work.pending.push((inner, inner_property));
    }

    fn nominal(
        &mut self,
        ty: TyId,
        definition: hir::DefId,
        property: Property,
    ) -> Result<Step, Failure> {
        if self
            .program
            .tasks
            .forbidden
            .get(&definition)
            .is_some_and(|items| items.contains(&property))
            || hir::traits::negative_roles(self.program, definition)
                .any(|role| role == property.role())
        {
            return Err(Failure::new(
                FailureKind::Identity,
                format!("the type's declared identity forbids {property:?}"),
            ));
        }
        if crate::tasks::task_arguments(self.program, ty).is_some() {
            return if property == Property::TaskTransfer {
                Err(Failure::new(
                    FailureKind::Identity,
                    "a task observation belongs to its original scope and task",
                ))
            } else {
                Ok(Step::Done)
            };
        }
        if crate::supervised::local(self.program, ty)
            && matches!(property, Property::Send | Property::Sync)
        {
            return Err(Failure::new(
                FailureKind::Identity,
                "a local spawner is bound to its current native-thread domain",
            ));
        }
        if self.check_storage(ty, property)? {
            return Ok(Step::Done);
        }
        if let Some(trait_) = self
            .program
            .traits
            .iter()
            .find(|t| t.language_item == Some(property.role()))
        {
            let reference = hir::traits::TraitRef {
                definition: trait_.definition,
                arguments: Vec::new(),
            };
            if let Ok(Some((index, _))) = hir::traits::select_trait(self.program, ty, &reference) {
                let implementation = self.program.implementations[index].definition;
                if self.program.tasks.trusted.contains_key(&implementation) {
                    self.work.trusted.insert(implementation);
                    return Ok(Step::Done);
                }
            }
        }
        Ok(Step::Fields)
    }

    /// Queue the logical contents of compiler-recognized storage.
    fn check_storage(&mut self, ty: TyId, property: Property) -> Result<bool, Failure> {
        let pending = &mut self.work.pending;
        if let Some(element) = crate::supervised::element(self.program, ty) {
            pending.push((element, Property::Send));
            pending.push((element, Property::TaskTransfer));
        } else if let Some(element) = crate::channel::element(self.program, ty) {
            pending.push((element, Property::Send));
            pending.push((element, Property::TaskTransfer));
            if property == Property::SuspendSafe {
                pending.push((element, property));
            }
        } else if let Some((_, element)) = crate::locks::guard(self.program, ty) {
            if matches!(property, Property::TaskTransfer | Property::SuspendSafe) {
                return Err(Failure::new(
                    FailureKind::Identity,
                    "a mutex guard cannot cross a task-transfer or parking boundary",
                ));
            }
            pending.push((element, property));
        } else if let Some(element) = crate::locks::element(self.program, ty) {
            let needed = match property {
                Property::Send | Property::Sync => Property::Send,
                Property::TaskTransfer => Property::TaskTransfer,
                Property::SuspendSafe => Property::SuspendSafe,
            };
            pending.push((element, needed));
        } else if let Some(element) = crate::shared::element(self.program, ty) {
            // Cross-thread aliases can release T anywhere. Same-thread local
            // transfer still checks task/drop validity, without granting Send.
            if matches!(property, Property::Send | Property::Sync) {
                pending.push((element, Property::Send));
                pending.push((element, Property::Sync));
            } else {
                pending.push((element, property));
            }
        } else if let Some(element) = crate::cell::element(self.program, ty) {
            if property == Property::Sync {
                return Err(Failure::new(
                    FailureKind::Identity,
                    "Cell permits non-atomic shared mutation and cannot be Sync",
                ));
            }
            pending.push((element, property));
        } else if let Some(element) = crate::atomic::element(self.program, ty) {
            // Only validated scalar atomics gain shared mutation. A containing
            // record cannot opt an arbitrary shared field into this permission.
            pending.push((element, property));
        } else if let Some(element) = crate::owned::element(self.program, ty)
            .or_else(|| crate::vector::element(self.program, ty))
        {
            pending.push((element, property));
        } else {
            return Ok(false);
        }
        Ok(true)
    }

    fn dynamic(
        &self,
        definition: hir::DefId,
        _arguments: &[crate::types::GenericArg],
        property: Property,
    ) -> Result<(), Failure> {
        let mut pending = vec![definition];
        let mut visited = HashSet::new();
        while let Some(definition) = pending.pop() {
            if !visited.insert(definition) {
                continue;
            }
            if visited.len() > 4096 {
                return Err(Failure::new(
                    FailureKind::Resource,
                    "dynamic transfer trait budget exceeded",
                ));
            }
            let Some(item) = self
                .program
                .traits
                .iter()
                .find(|item| item.definition == definition)
            else {
                continue;
            };
            if item.language_item == Some(property.role()) {
                return Ok(());
            }
            pending.extend(item.supertraits.iter().map(|parent| parent.definition));
        }
        let mut failure = Failure::new(
            FailureKind::Opaque,
            format!("dynamic trait requires a declared {property:?} supertrait"),
        );
        failure.missing_supertrait = Some((definition, property));
        Err(failure)
    }
}
