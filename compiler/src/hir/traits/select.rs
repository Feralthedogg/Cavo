use super::*;
use crate::{
    hir::Program,
    types::{CallableEffects, ConstId, ConstKind, EffectRow, EffectRowId, EffectTerm, Region, Ty},
};
use std::{collections::HashSet, fmt};

mod infer;
use infer::EffectMatch;
pub(crate) use infer::infer_trait_effects;

fn effect_parameter(row: &EffectRow, owner: DefId) -> Option<u32> {
    if row.fixed.is_empty()
        && row.terms.len() == 1
        && let Some(EffectTerm::Parameter {
            owner: found,
            index,
        }) = row.terms.first()
        && *found == owner
    {
        Some(*index)
    } else {
        None
    }
}

#[derive(Clone, Debug)]
pub struct SelectionError(pub String);
impl fmt::Display for SelectionError {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        out.write_str(&self.0)
    }
}
impl std::error::Error for SelectionError {}

pub fn select_method(
    program: &Program,
    method: DefId,
    arguments: &[GenericArg],
) -> Result<Option<MethodSelection>, SelectionError> {
    let Some((trait_, declaration)) = program.traits.iter().find_map(|trait_| {
        trait_
            .methods
            .iter()
            .find(|found| found.definition == method)
            .map(|found| (trait_, found))
    }) else {
        return Ok(None);
    };
    select_declared_method(program, trait_, declaration, arguments)
}

fn select_declared_method(
    program: &Program,
    trait_: &Trait,
    declaration: &TraitMethod,
    arguments: &[GenericArg],
) -> Result<Option<MethodSelection>, SelectionError> {
    let Some(GenericArg::Type(target)) = arguments.first() else {
        return Err(error("trait method requires a Self type argument"));
    };
    let count = declaration.inherited_parameters as usize;
    let Some(inherited) = arguments.get(1..count) else {
        return Err(error("trait method generic arguments are incomplete"));
    };
    let reference = TraitRef {
        definition: trait_.definition,
        arguments: inherited.to_vec(),
    };
    if let Some(selected) =
        super::callable::closure_selection_for_role(program, *target, trait_.language_item)
    {
        return Ok(Some(selected));
    }
    let Some((index, mut inferred)) = select_trait(program, *target, &reference)? else {
        return Ok(None);
    };
    let implementation = &program.implementations[index];
    let method = declaration.definition;
    let Some(target) = implementation
        .methods
        .iter()
        .find(|target| target.declaration == Some(method))
    else {
        return Err(error("implementation has no required method"));
    };
    if target.implementation == method && declaration.has_default {
        return Ok(Some(MethodSelection {
            definition: method,
            type_arguments: arguments.to_vec(),
        }));
    }
    inferred.extend_from_slice(&arguments[count..]);
    Ok(Some(MethodSelection {
        definition: target.implementation,
        type_arguments: inferred,
    }))
}

pub fn select_drop(program: &Program, ty: TyId) -> Result<Option<MethodSelection>, SelectionError> {
    if let Some(specialization) = program.specialized_drops.get(&ty) {
        return Ok(Some(specialization.clone()));
    }
    let Some(trait_) = program
        .traits
        .iter()
        .find(|trait_| trait_.language_item == Some(LanguageItem::Drop))
    else {
        return Ok(None);
    };
    let Some(method) = trait_.methods.first() else {
        return Err(error("Drop trait has no destructor method"));
    };
    select_declared_method(program, trait_, method, &[GenericArg::Type(ty)])
}

/// Returns an implementation witness and its inferred arguments. Its bounds
/// remain obligations: callers must run `check_bounds` before using the witness.
pub fn select_trait(
    program: &Program,
    target: TyId,
    reference: &TraitRef,
) -> Result<Option<(usize, Vec<GenericArg>)>, SelectionError> {
    let target_definition = match program.types.get(target) {
        Ty::Named { definition, .. } => Some(*definition),
        _ => None,
    };
    let mut selected = None;
    for (index, implementation) in program.implementations.for_trait(reference.definition) {
        if implementation.negative {
            continue;
        }
        let Some(found) = &implementation.trait_ref else {
            continue;
        };
        if found.arguments.len() != reference.arguments.len() {
            continue;
        }
        if let Ty::Named { definition, .. } = program.types.get(implementation.target)
            && Some(*definition) != target_definition
        {
            continue;
        }
        let mut matcher = Matcher::new(program, implementation.definition);
        if !matcher.ty(implementation.target, target, 0)?
            || !matcher.arguments(&found.arguments, &reference.arguments, 0)?
        {
            continue;
        }
        let Some(arguments) = matcher.complete() else {
            return Err(error(
                "implementation arguments cannot be uniquely inferred",
            ));
        };
        if selected.replace((index, arguments)).is_some() {
            return Err(error("more than one trait implementation matches"));
        }
    }
    Ok(selected)
}

pub fn check_bounds(
    program: &mut Program,
    owner: DefId,
    arguments: &[GenericArg],
) -> Result<(), SelectionError> {
    Bounds::new(program).definition(owner, arguments, 0)
}

/// Run speculative trait obligations on declaration HIR. Signature bounds,
/// closure shapes and transfer roles are available before bodies are checked.
/// Any new substitutions or obligations belong to this private snapshot.
pub(crate) struct BoundProbe(Program);

impl BoundProbe {
    pub(crate) fn new(program: &Program) -> Self {
        Self(program.clone_with_bodies(Vec::new()))
    }

    pub(crate) fn check(
        &mut self,
        owner: DefId,
        arguments: &[GenericArg],
    ) -> Result<(), SelectionError> {
        check_bounds(&mut self.0, owner, arguments)
    }
}

pub fn require_trait(
    program: &mut Program,
    target: TyId,
    reference: &TraitRef,
) -> Result<(), SelectionError> {
    Bounds::new(program).obligation(target, reference.clone(), 0)
}

pub(super) fn copy(program: &mut Program, target: TyId) -> bool {
    Bounds::new(program).copy_type(target, 0).is_ok()
}

pub(super) fn assumes_copy(program: &mut Program, target: TyId) -> bool {
    Bounds::new(program).assumed_copy(target).unwrap_or(false)
}

pub fn supertraits(
    program: &mut Program,
    reference: &TraitRef,
) -> Result<Vec<TraitRef>, SelectionError> {
    supertraits_in(&mut program.types, &program.traits, reference)
}

pub(crate) fn supertraits_in(
    types: &mut crate::types::TypeContext,
    traits: &[Trait],
    reference: &TraitRef,
) -> Result<Vec<TraitRef>, SelectionError> {
    let mut found = Vec::new();
    let mut seen = HashSet::new();
    let mut pending = std::collections::VecDeque::from([(reference.clone(), 0usize)]);
    while let Some((current, depth)) = pending.pop_front() {
        if depth >= 64 || found.len() >= 4096 {
            return Err(error("supertrait expansion exceeds its resource limit"));
        }
        if !seen.insert(current.clone()) {
            continue;
        }
        let trait_ = traits
            .iter()
            .find(|trait_| trait_.definition == current.definition)
            .ok_or_else(|| error("supertrait reference does not name a trait"))?;
        let parents = trait_.supertraits.clone();
        for mut parent in parents {
            for argument in &mut parent.arguments {
                *argument = types
                    .substitute_arg(*argument, current.definition, &current.arguments)
                    .map_err(|problem| error(&problem.to_string()))?;
            }
            pending.push_back((parent, depth + 1));
        }
        found.push(current);
    }
    Ok(found)
}

struct Bounds<'a> {
    program: &'a mut Program,
    active: HashSet<(TyId, TraitRef)>,
    satisfied: HashSet<(TyId, TraitRef)>,
    transfer: crate::tasks::transfer::Bounds,
    remaining: usize,
}
impl<'a> Bounds<'a> {
    fn new(program: &'a mut Program) -> Self {
        Self {
            program,
            active: HashSet::new(),
            satisfied: HashSet::new(),
            transfer: Default::default(),
            remaining: 4096,
        }
    }

    fn definition(
        &mut self,
        owner: DefId,
        arguments: &[GenericArg],
        depth: usize,
    ) -> Result<(), SelectionError> {
        self.charge(depth)?;
        let mode = if self.program.definitions[owner].kind == crate::hir::DefinitionKind::Function {
            crate::types::RegionObligation::Call
        } else {
            crate::types::RegionObligation::Type
        };
        self.program
            .types
            .check_lifetime_bounds(owner, arguments, mode)
            .map_err(|_| {
                error("lifetime argument does not establish the required outlives relation")
            })?;
        self.program
            .types
            .check_effect_bounds(owner, arguments)
            .map_err(|_| error("effect argument exceeds its declared upper bound"))?;
        for bound in crate::hir::callables::schemas(self.program, owner) {
            if let Some(selected) =
                crate::hir::callables::check_bound(self.program, &bound, arguments)?
            {
                self.definition(selected.definition, &selected.type_arguments, depth + 1)?;
            }
        }
        let bounds = self.program.definitions[owner].bounds.clone();
        for bound in bounds {
            let subject = bound.subject.ty(&mut self.program.types, owner);
            let target = self
                .program
                .types
                .substitute_generics(subject, owner, arguments)
                .map_err(|problem| error(&problem.to_string()))?;
            let mut required = bound.trait_ref;
            for argument in &mut required.arguments {
                *argument = self
                    .program
                    .types
                    .substitute_arg(*argument, owner, arguments)
                    .map_err(|problem| error(&problem.to_string()))?;
            }
            self.obligation(target, required, depth + 1)?;
        }
        Ok(())
    }
    fn obligation(
        &mut self,
        target: TyId,
        required: TraitRef,
        depth: usize,
    ) -> Result<(), SelectionError> {
        self.charge(depth)?;
        let key = (target, required.clone());
        if self.satisfied.contains(&key) {
            return Ok(());
        }
        // Only a completed constraint check is reusable. In-progress obligations still
        // reach the independent cycle check; failures never become witnesses.
        self.prove_obligation(target, required, depth)?;
        self.satisfied.insert(key);
        Ok(())
    }

    fn assumed(&mut self, target: TyId, required: &TraitRef) -> Result<bool, SelectionError> {
        let owners = parameter_owners(&self.program.types, target)
            .ok_or_else(|| error("trait bound subject exceeds the type traversal budget"))?;
        for owner in owners {
            let bounds = self.program.definitions[owner].bounds.clone();
            for bound in bounds {
                if bound.subject.matches(&self.program.types, owner, target)
                    && supertraits(self.program, &bound.trait_ref)?.contains(required)
                {
                    return Ok(true);
                }
            }
        }
        Ok(false)
    }

    fn prove_obligation(
        &mut self,
        target: TyId,
        required: TraitRef,
        depth: usize,
    ) -> Result<(), SelectionError> {
        if self.assumed(target, &required)? {
            return Ok(());
        }
        if let Some(projected) = self.project_associated(target, depth)? {
            return self.obligation(projected, required, depth + 1);
        }
        if self.program.traits.iter().any(|trait_| {
            trait_.definition == required.definition
                && trait_.language_item == Some(LanguageItem::Copy)
        }) {
            return self.copy_type(target, depth + 1);
        }
        if validate_closure_trait(self.program, target, &required)? {
            return self.parents(target, &required, depth + 1);
        }
        let property = self
            .program
            .traits
            .iter()
            .find(|trait_| trait_.definition == required.definition)
            .and_then(|trait_| trait_.language_item)
            .and_then(crate::tasks::transfer::Property::from_role);
        if let Some(property) = property {
            self.transfer
                .check(self.program, target, property)
                .map_err(|message| error(&message.to_string()))?;
            return self.parents(target, &required, depth + 1);
        }
        self.implementation(target, required, depth)
    }

    fn assumed_copy(&mut self, target: TyId) -> Result<bool, SelectionError> {
        if let Some(trait_) = self
            .program
            .traits
            .iter()
            .find(|item| item.language_item == Some(LanguageItem::Copy))
        {
            let required = TraitRef {
                definition: trait_.definition,
                arguments: Vec::new(),
            };
            if self.assumed(target, &required)? {
                return Ok(true);
            }
        }
        Ok(false)
    }

    fn copy_type(&mut self, target: TyId, depth: usize) -> Result<(), SelectionError> {
        self.charge(depth)?;
        match self.program.types.get(target) {
            Ty::Void
            | Ty::Bool
            | Ty::Char
            | Ty::Integer { .. }
            | Ty::Float { .. }
            | Ty::Pointer { .. }
            | Ty::Function { .. }
            | Ty::ForAll { .. }
            | Ty::Reference { mutable: false, .. } => Ok(()),
            Ty::Array { inner, .. } | Ty::SymbolicArray { inner, .. } => {
                let inner = *inner;
                if self.assumed_copy(target)? {
                    return Ok(());
                }
                self.copy_type(inner, depth + 1)
            }
            Ty::Parameter { owner, index }
                if parameter_has_role(self.program, *owner, *index, LanguageItem::Copy) =>
            {
                Ok(())
            }
            Ty::Named { .. } => {
                if self.assumed_copy(target)? {
                    return Ok(());
                }
                if let Some(projected) = self.project_associated(target, depth)? {
                    return self.copy_type(projected, depth + 1);
                }
                if crate::tasks::task_arguments(self.program, target).is_some()
                    || has_drop(self.program, target)
                {
                    return Err(error(
                        "owning task handles and types with user Drop cannot be Copy",
                    ));
                }
                let definition = self
                    .program
                    .traits
                    .iter()
                    .find(|item| item.language_item == Some(LanguageItem::Copy))
                    .map(|item| item.definition)
                    .ok_or_else(|| error("nominal type has no Copy declaration"))?;
                self.implementation(
                    target,
                    TraitRef {
                        definition,
                        arguments: Vec::new(),
                    },
                    depth + 1,
                )
            }
            _ => Err(error("type has no permission to copy its value")),
        }
    }

    fn project_associated(
        &mut self,
        target: TyId,
        depth: usize,
    ) -> Result<Option<TyId>, SelectionError> {
        let Ty::Named {
            definition,
            arguments,
        } = self.program.types.get(target)
        else {
            return Ok(None);
        };
        let member = *definition;
        let Some(selected) = super::associated::select(self.program, member, arguments)? else {
            return Ok(None);
        };
        let arguments = arguments.clone();
        self.definition(selected.owner, &selected.arguments, depth + 1)?;
        selected
            .instantiate(self.program, member, &arguments)
            .map(Some)
    }

    fn implementation(
        &mut self,
        target: TyId,
        required: TraitRef,
        depth: usize,
    ) -> Result<(), SelectionError> {
        self.charge(depth)?;
        let key = (target, required.clone());
        if !self.active.insert(key.clone()) {
            return Err(error(
                "trait obligation cycle has no established implementation",
            ));
        }
        let Some((index, arguments)) = select_trait(self.program, target, &required)? else {
            return Err(error("required trait implementation is not established"));
        };
        let owner = self.program.implementations[index].definition;
        let result = self
            .definition(owner, &arguments, depth + 1)
            .and_then(|()| {
                for parent in supertraits(self.program, &required)?.into_iter().skip(1) {
                    self.obligation(target, parent, depth + 1)?;
                }
                Ok(())
            });
        self.active.remove(&key);
        result
    }
    fn charge(&mut self, depth: usize) -> Result<(), SelectionError> {
        if depth >= 64 || self.remaining == 0 {
            return Err(error("trait selection exceeds its resource limit"));
        }
        self.remaining -= 1;
        Ok(())
    }

    fn parents(
        &mut self,
        target: TyId,
        reference: &TraitRef,
        depth: usize,
    ) -> Result<(), SelectionError> {
        for parent in supertraits(self.program, reference)?.into_iter().skip(1) {
            self.obligation(target, parent, depth + 1)?;
        }
        Ok(())
    }
}

pub(crate) struct Matcher<'a> {
    program: &'a Program,
    owner: DefId,
    inferred: Vec<Option<GenericArg>>,
    remaining: usize,
    effect_matches: Option<Vec<EffectMatch>>,
}
impl<'a> Matcher<'a> {
    pub(crate) fn new(program: &'a Program, owner: DefId) -> Self {
        Self {
            program,
            owner,
            inferred: vec![None; program.definitions[owner].generic_parameter_kinds.len()],
            remaining: 4096,
            effect_matches: None,
        }
    }
    pub(crate) fn complete(self) -> Option<Vec<GenericArg>> {
        self.inferred.into_iter().collect()
    }
    pub(crate) fn with_arguments(
        program: &'a Program,
        owner: DefId,
        arguments: &[GenericArg],
    ) -> Self {
        Self {
            program,
            owner,
            inferred: arguments.iter().copied().map(Some).collect(),
            remaining: 4096,
            effect_matches: None,
        }
    }
    fn bind(&mut self, index: u32, argument: GenericArg) -> bool {
        let Some(slot) = self.inferred.get_mut(index as usize) else {
            return false;
        };
        match slot {
            Some(old) => *old == argument,
            None => {
                *slot = Some(argument);
                true
            }
        }
    }
    pub(crate) fn arguments(
        &mut self,
        pattern: &[GenericArg],
        actual: &[GenericArg],
        depth: usize,
    ) -> Result<bool, SelectionError> {
        if pattern.len() != actual.len() {
            return Ok(false);
        }
        for (&pattern, &actual) in pattern.iter().zip(actual) {
            let matches = match (pattern, actual) {
                (GenericArg::Type(pattern), GenericArg::Type(actual)) => {
                    self.ty(pattern, actual, depth + 1)?
                }
                (GenericArg::Const(pattern), GenericArg::Const(actual)) => {
                    self.constant(pattern, actual)
                }
                (GenericArg::Lifetime(pattern), GenericArg::Lifetime(actual)) => {
                    self.region(pattern, actual)
                }
                (GenericArg::Effect(pattern), GenericArg::Effect(actual)) => {
                    self.effect(pattern, actual)
                }
                _ => false,
            };
            if !matches {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn effect(&mut self, pattern: EffectRowId, actual: EffectRowId) -> bool {
        if let Some(matches) = &mut self.effect_matches {
            matches.push(EffectMatch::Argument { pattern, actual });
            return true;
        }
        let types = &self.program.types;
        let mut row = types.resolved_effect_row(pattern);
        if let Some(index) = effect_parameter(&row, self.owner) {
            return self.bind(index, GenericArg::Effect(actual));
        }
        // A compound row cannot solve for its variables uniquely. They must
        // already be inferred from another argument, such as the receiver.
        for term in std::mem::take(&mut row.terms) {
            if let EffectTerm::Parameter { owner, index } = term
                && owner == self.owner
            {
                let Some(Some(GenericArg::Effect(value))) = self.inferred.get(index as usize)
                else {
                    return false;
                };
                row.union(&types.resolved_effect_row(*value));
            } else {
                row.terms.insert(term);
            }
        }
        row == types.resolved_effect_row(actual)
    }
    pub(crate) fn ty(
        &mut self,
        pattern: TyId,
        actual: TyId,
        depth: usize,
    ) -> Result<bool, SelectionError> {
        if depth >= 128 || self.remaining == 0 {
            return Err(error("implementation matching exceeds its resource limit"));
        }
        self.remaining -= 1;
        if let Ty::Parameter { owner, index } = *self.program.types.get(pattern)
            && owner == self.owner
        {
            return Ok(self.bind(index, GenericArg::Type(actual)));
        }
        if pattern == actual && self.effect_matches.is_none() {
            return Ok(true);
        }
        if let Some(matches) = self.arrays(pattern, actual, depth)? {
            return Ok(matches);
        }
        if let Some(matches) = self.functions(pattern, actual, depth)? {
            return Ok(matches);
        }
        let matches = match (
            self.program.types.get(pattern),
            self.program.types.get(actual),
        ) {
            (
                Ty::Named {
                    definition: a,
                    arguments: aa,
                },
                Ty::Named {
                    definition: b,
                    arguments: ba,
                },
            ) => a == b && self.arguments(aa, ba, depth + 1)?,
            (
                Ty::Dynamic {
                    trait_definition: a,
                    arguments: aa,
                },
                Ty::Dynamic {
                    trait_definition: b,
                    arguments: ba,
                },
            ) if self.effect_matches.is_some() => a == b && self.arguments(aa, ba, depth + 1)?,
            (
                Ty::Reference {
                    region: a,
                    mutable: am,
                    inner: ai,
                },
                Ty::Reference {
                    region: b,
                    mutable: bm,
                    inner: bi,
                },
            ) => am == bm && self.region(*a, *b) && self.ty(*ai, *bi, depth + 1)?,
            (
                Ty::Pointer {
                    constant: a,
                    inner: ai,
                },
                Ty::Pointer {
                    constant: b,
                    inner: bi,
                },
            ) => a == b && self.ty(*ai, *bi, depth + 1)?,
            (Ty::Slice(a), Ty::Slice(b)) => self.ty(*a, *b, depth + 1)?,
            _ => pattern == actual,
        };
        Ok(matches)
    }
    fn functions(
        &mut self,
        pattern: TyId,
        actual: TyId,
        depth: usize,
    ) -> Result<Option<bool>, SelectionError> {
        let matches = match (
            self.program.types.get(pattern),
            self.program.types.get(actual),
        ) {
            (
                Ty::Function {
                    parameters: ap,
                    result: ar,
                    effects: ae,
                },
                Ty::Function {
                    parameters: bp,
                    result: br,
                    effects: be,
                },
            ) => {
                if ap.len() != bp.len() || !self.callable_effects_match(pattern, actual, ae, be) {
                    return Ok(Some(false));
                }
                for (&a, &b) in ap.iter().zip(bp) {
                    if !self.ty(a, b, depth + 1)? {
                        return Ok(Some(false));
                    }
                }
                self.ty(*ar, *br, depth + 1)?
            }
            (
                Ty::ForAll {
                    parameters: ap,
                    inner: a,
                },
                Ty::ForAll {
                    parameters: bp,
                    inner: b,
                },
            ) => ap == bp && self.ty(*a, *b, depth + 1)?,
            _ => return Ok(None),
        };
        Ok(Some(matches))
    }
    fn callable_effects_match(
        &mut self,
        pattern: TyId,
        actual: TyId,
        expected: &CallableEffects,
        found: &CallableEffects,
    ) -> bool {
        if expected.row.is_some()
            && let Some(matches) = &mut self.effect_matches
        {
            matches.push(EffectMatch::Callable { pattern, actual });
            return true;
        }
        found.refines(expected, &self.program.types)
    }
    fn arrays(
        &mut self,
        pattern: TyId,
        actual: TyId,
        depth: usize,
    ) -> Result<Option<bool>, SelectionError> {
        let matches = match (
            self.program.types.get(pattern),
            self.program.types.get(actual),
        ) {
            (
                Ty::Array {
                    inner: a,
                    length: al,
                },
                Ty::Array {
                    inner: b,
                    length: bl,
                },
            ) => al == bl && self.ty(*a, *b, depth + 1)?,
            (
                Ty::SymbolicArray {
                    inner: a,
                    length: al,
                },
                Ty::SymbolicArray {
                    inner: b,
                    length: bl,
                },
            ) => self.constant(*al, *bl) && self.ty(*a, *b, depth + 1)?,
            (
                Ty::SymbolicArray { inner: a, length },
                Ty::Array {
                    inner: b,
                    length: actual_length,
                },
            ) => self.array_constant(*length, *actual_length) && self.ty(*a, *b, depth + 1)?,
            _ => return Ok(None),
        };
        Ok(Some(matches))
    }
    fn constant(&mut self, pattern: ConstId, actual: ConstId) -> bool {
        match self.program.types.const_term(pattern).kind {
            ConstKind::Parameter { owner, index } if owner == self.owner => {
                self.bind(index, GenericArg::Const(actual))
            }
            _ => pattern == actual,
        }
    }
    fn array_constant(&mut self, pattern: ConstId, actual: u64) -> bool {
        if let Some(value) = self.program.types.const_usize(pattern) {
            return value == actual;
        }
        self.program
            .types
            .interned_const_usize(actual)
            .is_some_and(|actual| self.constant(pattern, actual))
    }
    fn region(&mut self, pattern: Region, actual: Region) -> bool {
        if let Region::Named { owner, name } = pattern
            && owner == self.owner
            && let Some(index) = self
                .program
                .types
                .generic_parameters(owner)
                .iter()
                .position(|(candidate, _)| *candidate == name)
        {
            return self.bind(index as u32, GenericArg::Lifetime(actual));
        }
        matches!(pattern, Region::Infer(_)) || pattern == actual
    }
}

fn error(message: &str) -> SelectionError {
    SelectionError(message.into())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn speculative_callable_bounds_keep_closure_obligations_local() {
        let source = "
            @lang(fn) trait Call<A, R> { @effects(*) R call(&self, A argument); }
            i32 apply<F: Call<i32, i32>>(F callback) { return callback(3); }
            i32 example() {
                auto callback = [](i32 value) -> i32 { return value + 1; };
                return callback(3);
            }
        ";
        let mut compilation = crate::Compilation::default();
        let file = compilation
            .sources
            .add("bound-probe.cavo", source.into())
            .unwrap();
        compilation.parse(file);
        let program = compilation.check_types().unwrap();
        let owner = DefId(
            program
                .definitions
                .iter()
                .position(|definition| compilation.symbols.get(definition.name) == "apply")
                .unwrap() as u32,
        );
        let closure = &program.closures[0];
        let arguments = [GenericArg::Type(
            program.definitions[closure.environment].ty,
        )];
        let mut ordinary = program.clone();
        let mut probe = BoundProbe::new(&program);
        assert!(probe.0.functions.is_empty());
        assert!(probe.check(owner, &arguments).is_ok());
        assert!(check_bounds(&mut ordinary, owner, &arguments).is_ok());

        let original = program.definitions[closure.function].attributes.len();
        assert!(ordinary.definitions[closure.function].attributes.len() > original);
        assert_eq!(
            ordinary.definitions[closure.function].attributes.len(),
            probe.0.definitions[closure.function].attributes.len()
        );
        let invalid = [GenericArg::Type(TyId::BOOL)];
        assert_eq!(
            probe.check(owner, &invalid).map_err(|error| error.0),
            check_bounds(&mut ordinary, owner, &invalid).map_err(|error| error.0)
        );
    }
}
