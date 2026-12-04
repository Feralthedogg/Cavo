//! Auto traits are structural obligations, not promises supplied by their names.
use crate::{
    hir::{self, traits::LanguageItem},
    local::properties::{Properties, Structural},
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
    properties: &Properties,
    ty: TyId,
    property: Property,
) -> Result<(), Failure> {
    establish(program, properties, ty, property).map(|_| ())
}

pub(crate) fn check_bound(
    program: &mut hir::Program,
    ty: TyId,
    property: Property,
) -> Result<(), Failure> {
    let mut shapes = None;
    Walk::run(ty, property, |work, target, property| {
        if matches!(program.types.get(target), Ty::Named { .. }) {
            shapes
                .get_or_insert_with(|| Structural::new(program))
                .resolve_type(program, target);
        }
        Checker {
            program,
            properties: shapes.as_ref(),
            work,
        }
        .step(target, property)
    })
    .map(|_| ())
}

pub(crate) fn establish(
    program: &hir::Program,
    properties: &Properties,
    ty: TyId,
    property: Property,
) -> Result<std::collections::BTreeSet<hir::DefId>, Failure> {
    establish_structural(program, properties, ty, property)
}

fn establish_structural(
    program: &hir::Program,
    properties: &Structural,
    ty: TyId,
    property: Property,
) -> Result<std::collections::BTreeSet<hir::DefId>, Failure> {
    Walk::run(ty, property, |work, target, property| {
        Checker {
            program,
            properties: Some(properties),
            work,
        }
        .step(target, property)
    })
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
}

struct Checker<'a> {
    program: &'a hir::Program,
    properties: Option<&'a Structural>,
    work: &'a mut Walk,
}
impl Checker<'_> {
    fn step(&mut self, ty: TyId, property: Property) -> Result<(), Failure> {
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
            Ty::Named { definition, .. } => self.nominal(ty, *definition, property)?,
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
        Ok(())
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
    ) -> Result<(), Failure> {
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
                Ok(())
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
        if let Some(element) = crate::supervised::element(self.program, ty) {
            self.work.pending.push((element, Property::Send));
            self.work.pending.push((element, Property::TaskTransfer));
            return Ok(());
        }
        if let Some(element) = crate::channel::element(self.program, ty) {
            self.work.pending.push((element, Property::Send));
            self.work.pending.push((element, Property::TaskTransfer));
            if property == Property::SuspendSafe {
                self.work.pending.push((element, property));
            }
            return Ok(());
        }
        if let Some((_, element)) = crate::locks::guard(self.program, ty) {
            if matches!(property, Property::TaskTransfer | Property::SuspendSafe) {
                return Err(Failure::new(
                    FailureKind::Identity,
                    "a mutex guard cannot cross a task-transfer or parking boundary",
                ));
            }
            self.work.pending.push((element, property));
            return Ok(());
        }
        if let Some(element) = crate::locks::element(self.program, ty) {
            let needed = match property {
                Property::Send | Property::Sync => Property::Send,
                Property::TaskTransfer => Property::TaskTransfer,
                Property::SuspendSafe => Property::SuspendSafe,
            };
            self.work.pending.push((element, needed));
            return Ok(());
        }
        if let Some(element) = crate::shared::element(self.program, ty) {
            // Cross-thread aliases can release T anywhere. Same-thread local
            // transfer still checks task/drop validity, without granting Send.
            if matches!(property, Property::Send | Property::Sync) {
                self.work.pending.push((element, Property::Send));
                self.work.pending.push((element, Property::Sync));
            } else {
                self.work.pending.push((element, property));
            }
            return Ok(());
        }
        if let Some(element) = crate::cell::element(self.program, ty) {
            if property == Property::Sync {
                return Err(Failure::new(
                    FailureKind::Identity,
                    "Cell permits non-atomic shared mutation and cannot be Sync",
                ));
            }
            self.work.pending.push((element, property));
            return Ok(());
        }
        if let Some(element) = crate::atomic::element(self.program, ty) {
            // Only validated scalar atomics gain shared mutation. A containing
            // record cannot opt an arbitrary shared field into this permission.
            self.work.pending.push((element, property));
            return Ok(());
        }
        if let Some(element) = crate::owned::element(self.program, ty)
            .or_else(|| crate::vector::element(self.program, ty))
        {
            self.work.pending.push((element, property));
            return Ok(());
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
                    return Ok(());
                }
            }
        }
        let shapes = self.properties.expect("visited nominal transfer type");
        if let Some(fields) = shapes.fields(ty) {
            self.work
                .pending
                .extend(fields.iter().map(|&ty| (ty, property)));
        } else if let Some(variants) = shapes.enum_variants(ty) {
            for &variant in variants {
                let fields = shapes.variant_fields(ty, variant).ok_or_else(|| {
                    Failure::new(FailureKind::Opaque, "enum transfer shape is unavailable")
                })?;
                self.work
                    .pending
                    .extend(fields.iter().map(|&ty| (ty, property)));
            }
        } else {
            return Err(Failure::new(
                FailureKind::Opaque,
                "the owning type's transfer shape is unavailable",
            ));
        }
        Ok(())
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
