//! Declaration identities and implementation witnesses for static/dynamic dispatch.

use super::DefId;
use crate::arena::Access as _;
use crate::types::{GenericArg, Ty, TyId};
use std::{
    collections::BTreeMap,
    fmt,
    ops::{Deref, DerefMut},
    sync::OnceLock,
};
mod associated;
pub use associated::AssociatedTypes;
pub(crate) use associated::associated_value;
mod bounds;
mod callable;
pub(crate) use bounds::parameter_owners;
mod copy;
pub(crate) use copy::eligibility as copy_eligibility;
pub(crate) use copy::implementations as copy_implementations;
mod verify;
pub(crate) use verify::{dynamic_methods, validate};
mod select;
pub(crate) use callable::validate_closure_trait;
pub(crate) use select::Matcher;
pub(crate) use select::infer_trait_effects;
pub use select::supertraits;
pub(crate) use select::{BoundProbe, supertraits_in};
pub use select::{SelectionError, check_bounds, select_drop, select_method, select_trait};
pub use select::{check_bounds as validate_arguments, require_trait};

/// Built-ins have language-defined permission; nominal values require a checked
/// Copy impl and its ordinary trait-bound obligations. This is the sole query.
pub fn is_copy(program: &mut super::Program, ty: TyId) -> bool {
    select::copy(program, ty)
}

pub(crate) fn assumes_copy(program: &mut super::Program, ty: TyId) -> bool {
    select::assumes_copy(program, ty)
}

pub fn has_drop(program: &super::Program, ty: TyId) -> bool {
    crate::channel::element(program, ty).is_some()
        || crate::locks::storage(program, ty)
        || crate::supervised::affine(program, ty)
        || crate::shared::logical_element(program, ty).is_some()
        || crate::vector::element(program, ty).is_some()
        || matches!(program.types.get(ty), crate::types::Ty::Named { .. })
            && !matches!(select_drop(program, ty), Ok(None))
}

pub(crate) fn is_drop_method(program: &super::Program, definition: DefId) -> bool {
    let drop = program
        .traits
        .iter()
        .find(|trait_| trait_.language_item == Some(LanguageItem::Drop))
        .and_then(|trait_| trait_.methods.first())
        .map(|method| method.definition);
    drop.is_some_and(|drop| {
        definition == drop
            || program
                .implementations
                .method_declarations(definition)
                .contains(&Some(drop))
    })
}

pub(crate) fn type_owner_is_unbound(program: &super::Program, owner: DefId, target: TyId) -> bool {
    let Ty::Named {
        definition,
        arguments,
    } = program.types.get(target)
    else {
        return false;
    };
    let declaration = &program.definitions[owner];
    let arity = declaration.generic_parameter_kinds.len();
    if declaration.ty != target || arity == 0 {
        return false;
    }
    if *definition == owner {
        return true;
    }
    // A full positional alias such as Box<T> is unbound. Fixed, repeated
    // or reordered arguments must retain their selected substitutions.
    arguments.len() == arity
        && arguments.iter().enumerate().all(|(position, argument)| {
            let GenericArg::Type(ty) = argument else {
                return false;
            };
            matches!(program.types.get(*ty), Ty::Parameter { owner: parameter_owner, index }
                if *parameter_owner == owner && *index as usize == position)
        })
}

pub fn parameter_has_role(
    program: &super::Program,
    owner: DefId,
    index: u32,
    role: LanguageItem,
) -> bool {
    let Some(definition) = program.definitions.get_id(owner) else {
        return false;
    };
    let mut pending: Vec<_> = definition
        .bounds
        .iter()
        .filter(|bound| bound.subject == BoundSubject::Parameter(index))
        .map(|bound| bound.trait_ref.definition)
        .collect();
    let mut seen = std::collections::HashSet::new();
    while let Some(definition) = pending.pop() {
        if !seen.insert(definition) {
            continue;
        }
        if seen.len() > 4096 {
            return false;
        }
        let Some(trait_) = program
            .traits
            .iter()
            .find(|trait_| trait_.definition == definition)
        else {
            continue;
        };
        if trait_.language_item == Some(role) {
            return true;
        }
        pending.extend(trait_.supertraits.iter().map(|parent| parent.definition));
    }
    false
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum LanguageItem {
    Send,
    Sync,
    TaskTransfer,
    SuspendSafe,
    Copy,
    SimdLane,
    SimdIntegerLane,
    Drop,
    From,
    Fn,
    FnMut,
    FnOnce,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct TraitRef {
    pub definition: DefId,
    pub arguments: Vec<GenericArg>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TraitBound {
    pub subject: BoundSubject,
    pub trait_ref: TraitRef,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BoundSubject {
    Parameter(u32),
    Type(TyId),
}

impl BoundSubject {
    pub fn from_type(types: &crate::types::TypeContext, owner: DefId, ty: TyId) -> Self {
        match *types.get(ty) {
            crate::types::Ty::Parameter {
                owner: found,
                index,
            } if found == owner => Self::Parameter(index),
            _ => Self::Type(ty),
        }
    }
    pub fn parameter(self) -> Option<u32> {
        match self {
            Self::Parameter(index) => Some(index),
            Self::Type(_) => None,
        }
    }
    pub fn ty(self, types: &mut crate::types::TypeContext, owner: DefId) -> TyId {
        match self {
            Self::Parameter(index) => types.intern(crate::types::Ty::Parameter { owner, index }),
            Self::Type(ty) => ty,
        }
    }
    pub fn matches(self, types: &crate::types::TypeContext, owner: DefId, target: TyId) -> bool {
        match self {
            Self::Type(ty) => ty == target,
            Self::Parameter(index) => {
                matches!(types.get(target), crate::types::Ty::Parameter { owner: found, index: found_index } if *found == owner && *found_index == index)
            }
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Trait {
    pub definition: DefId,
    pub methods: Vec<TraitMethod>,
    pub language_item: Option<LanguageItem>,
    pub supertraits: Vec<TraitRef>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TraitMethod {
    pub definition: DefId,
    /// Prefix of method arguments supplied by Self and the owning trait.
    pub inherited_parameters: u32,
    pub has_default: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Impl {
    pub negative: bool,
    pub definition: DefId,
    pub target: TyId,
    pub trait_ref: Option<TraitRef>,
    pub methods: Vec<ImplMethod>,
}

impl Impl {
    pub(crate) fn default_method_arguments(
        &self,
        types: &mut crate::types::TypeContext,
        target: TyId,
        arguments: &[GenericArg],
    ) -> Result<Option<Vec<GenericArg>>, crate::types::ConstError> {
        let Some(reference) = &self.trait_ref else {
            return Ok(None);
        };
        let mut inherited = Vec::with_capacity(reference.arguments.len() + 1);
        inherited.push(GenericArg::Type(target));
        for &argument in &reference.arguments {
            inherited.push(types.substitute_arg(argument, self.definition, arguments)?);
        }
        Ok(Some(inherited))
    }
}

#[derive(Clone, Default)]
pub struct Implementations {
    entries: Vec<Impl>,
    by_trait: OnceLock<BTreeMap<DefId, Vec<usize>>>,
    by_method: OnceLock<BTreeMap<DefId, Vec<Option<DefId>>>>,
}

impl Implementations {
    pub(crate) fn for_trait(&self, definition: DefId) -> impl Iterator<Item = (usize, &Impl)> {
        let index = self.by_trait.get_or_init(|| {
            let mut index = BTreeMap::<DefId, Vec<usize>>::new();
            for (slot, item) in self.entries.iter().enumerate() {
                if let Some(reference) = &item.trait_ref {
                    index.entry(reference.definition).or_default().push(slot);
                }
            }
            index
        });
        index
            .get(&definition)
            .into_iter()
            .flatten()
            .map(|&slot| (slot, &self.entries[slot]))
    }

    pub(crate) fn method_declarations(&self, definition: DefId) -> &[Option<DefId>] {
        let index = self.by_method.get_or_init(|| {
            let mut index = BTreeMap::<DefId, Vec<Option<DefId>>>::new();
            for method in self.entries.iter().flat_map(|item| &item.methods) {
                index
                    .entry(method.implementation)
                    .or_default()
                    .push(method.declaration);
            }
            index
        });
        index.get(&definition).map_or(&[], Vec::as_slice)
    }
}

impl Deref for Implementations {
    type Target = Vec<Impl>;

    fn deref(&self) -> &Self::Target {
        &self.entries
    }
}

impl DerefMut for Implementations {
    fn deref_mut(&mut self) -> &mut Self::Target {
        self.by_trait.take();
        self.by_method.take();
        &mut self.entries
    }
}

impl<'a> IntoIterator for &'a Implementations {
    type Item = &'a Impl;
    type IntoIter = std::slice::Iter<'a, Impl>;

    fn into_iter(self) -> Self::IntoIter {
        self.entries.iter()
    }
}

impl fmt::Debug for Implementations {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        // Structural certificates must depend only on the declarations.
        self.entries.fmt(formatter)
    }
}

/// Restrictions are consulted before positive selection. They cannot become
/// witnesses or acquire trust, and therefore need no recursive trait matching.
pub(crate) fn negative_roles(
    program: &super::Program,
    nominal: DefId,
) -> impl Iterator<Item = LanguageItem> + '_ {
    program.implementations.iter().filter_map(move |item| {
        if !item.negative
            || !matches!(program.types.get(item.target), crate::types::Ty::Named { definition, .. } if *definition == nominal)
        {
            return None;
        }
        let reference = item.trait_ref.as_ref()?;
        program.traits.iter().find(|trait_| trait_.definition == reference.definition)?.language_item
    })
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ImplMethod {
    pub declaration: Option<DefId>,
    pub implementation: DefId,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct MethodSelection {
    pub definition: DefId,
    pub type_arguments: Vec<GenericArg>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Vtable {
    pub trait_ref: TraitRef,
    pub concrete: TyId,
    pub(crate) owned: bool,
    pub slots: Vec<VtableSlot>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VtableSlot {
    pub declaration: DefId,
    pub implementation: DefId,
    pub signature: TyId,
    pub type_arguments: Vec<GenericArg>,
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn method_declaration_index_tracks_order_and_mutations() {
        let mut implementations = Implementations::default();
        let method = DefId(1);
        let inherited = DefId(2);
        implementations.push(Impl {
            negative: false,
            definition: DefId(0),
            target: TyId::ERROR,
            trait_ref: None,
            methods: vec![
                ImplMethod {
                    declaration: None,
                    implementation: method,
                },
                ImplMethod {
                    declaration: Some(inherited),
                    implementation: method,
                },
            ],
        });
        let debug = format!("{implementations:?}");
        assert_eq!(
            implementations.method_declarations(method),
            &[None, Some(inherited)]
        );
        assert_eq!(format!("{implementations:?}"), debug);

        let replacement = DefId(3);
        implementations[0].methods[1].implementation = replacement;
        assert_eq!(implementations.method_declarations(method), &[None]);
        assert_eq!(
            implementations.method_declarations(replacement),
            &[Some(inherited)]
        );
    }
}
