use super::{FileId, workspace::Workspace};
use crate::{
    hir::{
        self, DefId, ExprKind, ModuleId,
        traits::{self, BoundProbe, Matcher, MethodSelection, TraitRef},
    },
    sema::visible_from,
    types::{GenericArg, Ty, TyId, TypeContext},
};
use std::collections::{BTreeMap, HashSet};

type MethodCandidate = (DefId, Option<MethodSelection>);

pub(super) struct Methods {
    pub(super) selections: BTreeMap<String, MethodSelection>,
    // Supertrait substitutions can refer to types interned during lookup.
    pub(super) instantiated: Option<TypeContext>,
}

pub(super) struct Receiver<'a> {
    pub view: &'a Workspace,
    pub program: &'a hir::Program,
    ty: TyId,
    owner: DefId,
    requester: ModuleId,
    access: MethodAccess,
}

enum MethodAccess {
    Instance,
    Associated { infer_owner: bool },
}

impl Workspace {
    pub(super) fn receiver(&self, file: FileId, end: usize) -> Option<Receiver<'_>> {
        let end = u32::try_from(end).ok()?;
        // Locate the last byte of the receiver before converting the end
        // point, which may sit at a replacement boundary.
        let cursor = self.mapped_span(file, end.checked_sub(1)?, end)?;
        let (view, point) = self.view(cursor);
        let program = view.program.as_ref()?;
        let (expression, function) = program
            .functions
            .iter()
            .filter(|f| {
                f.body.span.file == point.file
                    && f.body.span.start <= point.start
                    && point.end <= f.body.span.end
            })
            .flat_map(|f| f.expressions.iter().map(move |expr| (expr, f)))
            .filter(|(expr, _)| expr.span.end == point.end && expr.ty != TyId::ERROR)
            .max_by_key(|(expr, _)| receiver_expression(&expr.kind))?;
        let ty = referent(program, expression.ty);
        Some(Receiver {
            view,
            program,
            ty,
            owner: function.definition,
            requester: program.definitions[function.definition].module,
            access: MethodAccess::Instance,
        })
    }
}

impl<'a> Receiver<'a> {
    pub(super) fn for_type(
        view: &'a Workspace,
        program: &'a hir::Program,
        owner: DefId,
        requester: ModuleId,
    ) -> Self {
        let ty = program.definitions[owner].ty;
        Self {
            view,
            program,
            ty,
            owner,
            requester,
            access: MethodAccess::Associated {
                infer_owner: traits::type_owner_is_unbound(program, owner, ty),
            },
        }
    }

    pub(super) fn fields(&self, prefix: &str) -> BTreeMap<String, String> {
        let program = self.program;
        let Ty::Named {
            definition,
            arguments,
        } = program.types.get(self.ty)
        else {
            return BTreeMap::new();
        };
        let Some(record) = program.records.iter().find(|r| r.definition == *definition) else {
            return BTreeMap::new();
        };
        let symbols = &self.view.compilation.symbols;
        let origin = program.definitions[*definition].module;
        let mut instantiated = None;
        record
            .fields
            .iter()
            .filter_map(|field| {
                let name = symbols.get(field.name);
                if !name.starts_with(prefix)
                    || !visible_from(program, symbols, field.visibility, origin, self.requester)
                {
                    return None;
                }
                let (types, ty) = if arguments.is_empty() {
                    (&program.types, field.ty)
                } else {
                    let types = instantiated.get_or_insert_with(|| program.types.clone());
                    let ty = types
                        .substitute_generics(field.ty, *definition, arguments)
                        .ok()?;
                    (&*types, ty)
                };
                Some((
                    name.to_owned(),
                    types.display(ty, symbols, &program.definitions),
                ))
            })
            .collect()
    }

    pub(super) fn methods(&self, prefix: &str) -> Methods {
        let program = self.program;
        let symbols = &self.view.compilation.symbols;
        let mut methods = BTreeMap::new();
        let mut instantiated = None;
        for (id, selection) in self.method_candidates(prefix, &mut instantiated) {
            let def = &program.definitions[id];
            let name = symbols.get(def.name);
            if !name.starts_with(prefix) {
                continue;
            }
            let selection = selection.filter(|_| {
                visible_from(program, symbols, def.visibility, def.module, self.requester)
                    && !traits::is_drop_method(program, id)
            });
            methods
                .entry(name.to_owned())
                .and_modify(|previous| *previous = None)
                .or_insert(selection);
        }
        Methods {
            selections: methods
                .into_iter()
                .filter_map(|(name, selection)| Some((name, selection?)))
                .collect(),
            instantiated,
        }
    }

    pub(super) fn method_label(
        &self,
        selection: &MethodSelection,
        instantiated: &mut Option<TypeContext>,
    ) -> String {
        let id = selection.definition;
        let ty = self.program.definitions[id].ty;
        let symbols = &self.view.compilation.symbols;
        let definitions = &self.program.definitions;
        if selection.type_arguments.is_empty() {
            return self.program.types.display(ty, symbols, definitions);
        }
        let key = (self.ty, self.owner, id);
        if let Some(label) = self.view.member_labels.borrow().get(&key) {
            return label.clone();
        }
        let types = instantiated.get_or_insert_with(|| self.program.types.clone());
        let specialized = specialize_method(types, ty, selection).unwrap_or(ty);
        let label = types.display(specialized, symbols, definitions);
        self.view
            .member_labels
            .borrow_mut()
            .insert(key, label.clone());
        label
    }

    fn method_candidates(
        &self,
        prefix: &str,
        instantiated: &mut Option<TypeContext>,
    ) -> Vec<MethodCandidate> {
        let program = self.program;
        let bounds = match program.types.get(self.ty) {
            Ty::Dynamic {
                trait_definition,
                arguments,
            } => vec![TraitRef {
                definition: *trait_definition,
                arguments: arguments.clone(),
            }],
            Ty::Parameter { owner, .. } => program.definitions[*owner]
                .bounds
                .iter()
                .filter(|b| b.subject.matches(&program.types, *owner, self.ty))
                .map(|b| b.trait_ref.clone())
                .collect(),
            _ => return self.concrete_methods(prefix, instantiated),
        };
        self.bound_methods(bounds, instantiated)
    }

    fn bound_methods(
        &self,
        bounds: Vec<TraitRef>,
        instantiated: &mut Option<TypeContext>,
    ) -> Vec<MethodCandidate> {
        let program = self.program;
        let mut seen = HashSet::new();
        let mut methods = Vec::new();
        for bound in bounds {
            let references = if program.traits.iter().any(|trait_| {
                trait_.definition == bound.definition && !trait_.supertraits.is_empty()
            }) {
                let types = instantiated.get_or_insert_with(|| program.types.clone());
                let Ok(references) = traits::supertraits_in(types, &program.traits, &bound) else {
                    continue;
                };
                references
            } else {
                vec![bound]
            };
            for reference in references {
                if !seen.insert(reference.clone()) {
                    continue;
                }
                let Some(trait_) = program
                    .traits
                    .iter()
                    .find(|t| t.definition == reference.definition)
                else {
                    continue;
                };
                let mut arguments = vec![GenericArg::Type(self.ty)];
                arguments.extend(reference.arguments);
                methods.extend(trait_.methods.iter().map(|method| {
                    let id = method.definition;
                    let selection = self.has_receiver(id, None).then(|| MethodSelection {
                        definition: id,
                        type_arguments: arguments.clone(),
                    });
                    (id, selection)
                }));
            }
        }
        methods
    }

    fn concrete_methods(
        &self,
        prefix: &str,
        instantiated: &mut Option<TypeContext>,
    ) -> Vec<MethodCandidate> {
        let program = self.program;
        let symbols = &self.view.compilation.symbols;
        let instance = matches!(self.access, MethodAccess::Instance);
        let infer_owner = matches!(self.access, MethodAccess::Associated { infer_owner: true });
        let mut scratch = None;
        let mut methods = Vec::new();
        for item in &program.implementations {
            let Some(arguments) = self.implementation_arguments(item) else {
                continue;
            };
            let mut established = None;
            for method in &item.methods {
                let id = method.implementation;
                if !symbols
                    .get(program.definitions[id].name)
                    .starts_with(prefix)
                {
                    continue;
                }
                let default = method.declaration == Some(id);
                let arguments_for_receiver = (!default).then_some(arguments.as_slice());
                let applicable = (!instance || self.has_receiver(id, arguments_for_receiver))
                    && (infer_owner
                        || *established.get_or_insert_with(|| {
                            self.establishes_bounds(item.definition, &arguments, &mut scratch)
                        }));
                let selection = applicable
                    .then(|| self.concrete_selection(id, default, item, &arguments, instantiated))
                    .flatten();
                methods.push((id, selection));
            }
        }
        methods
    }

    fn concrete_selection(
        &self,
        id: DefId,
        default: bool,
        item: &traits::Impl,
        arguments: &[GenericArg],
        instantiated: &mut Option<TypeContext>,
    ) -> Option<MethodSelection> {
        let type_arguments = if default {
            let types = instantiated.get_or_insert_with(|| self.program.types.clone());
            item.default_method_arguments(types, self.ty, arguments)
                .ok()??
        } else {
            arguments.to_vec()
        };
        Some(MethodSelection {
            definition: id,
            type_arguments,
        })
    }

    fn implementation_arguments(&self, item: &traits::Impl) -> Option<Vec<GenericArg>> {
        let program = self.program;
        if item.negative || item.methods.is_empty() {
            return None;
        }
        if let Ty::Named { definition, .. } = program.types.get(item.target)
            && !matches!(program.types.get(self.ty), Ty::Named { definition: found, .. } if found == definition)
        {
            return None;
        }
        let mut matcher = Matcher::new(program, item.definition);
        if !matcher.ty(item.target, self.ty, 0).ok()? {
            return None;
        }
        matcher.complete()
    }

    fn establishes_bounds(
        &self,
        owner: DefId,
        arguments: &[GenericArg],
        scratch: &mut Option<BoundProbe>,
    ) -> bool {
        let program = self.program;
        if program.definitions[owner].bounds.is_empty()
            && program.types.declared_outlives(owner).is_empty()
            && program.types.effect_constraints(owner).is_empty()
            && !program.modular.callable_owners.contains_key(&owner)
        {
            return true;
        }
        let key = (owner, self.ty);
        if let Some(established) = self.view.member_bounds.borrow().get(&key).copied() {
            return established;
        }
        // The compiler's bounds solver may intern substitutions. Keep those
        // changes outside the checked snapshot, and retain only the answer.
        let scratch = scratch.get_or_insert_with(|| BoundProbe::new(program));
        let established = scratch.check(owner, arguments).is_ok();
        self.view
            .member_bounds
            .borrow_mut()
            .insert(key, established);
        established
    }

    fn has_receiver(&self, id: DefId, arguments: Option<&[GenericArg]>) -> bool {
        let program = self.program;
        let Ty::Function { parameters, .. } = program.types.get(program.definitions[id].ty) else {
            return false;
        };
        let Some(&parameter) = parameters.first() else {
            return false;
        };
        let formal = referent(program, parameter);
        if let Some(arguments) = arguments {
            return Matcher::with_arguments(program, id, arguments)
                .ty(formal, self.ty, 0)
                .is_ok_and(|matched| matched);
        }
        // Trait declarations have Self as their first type parameter.
        formal == self.ty
            || matches!(program.types.get(formal), Ty::Parameter { owner, index: 0 } if *owner == id)
    }
}

fn specialize_method(
    types: &mut TypeContext,
    ty: TyId,
    selection: &MethodSelection,
) -> Result<TyId, crate::types::ConstError> {
    let id = selection.definition;
    let known = &selection.type_arguments;
    if types.generic_parameters(id).len() <= known.len() {
        return types.substitute_generics(ty, id, known);
    }
    // Keep method-owned parameters unresolved until the user supplies arguments.
    let mut arguments = types.generic_arguments(id);
    for (argument, &known) in arguments.iter_mut().zip(known) {
        *argument = known;
    }
    types.substitute_generics(ty, id, &arguments)
}

fn receiver_expression(kind: &ExprKind) -> u8 {
    match kind {
        ExprKind::Call { .. } | ExprKind::DynCall { .. } => 3,
        ExprKind::Local(_) | ExprKind::Field { .. } | ExprKind::Index { .. } => 2,
        ExprKind::Definition(_) => 0,
        _ => 1,
    }
}

fn referent(program: &hir::Program, ty: TyId) -> TyId {
    match program.types.get(ty) {
        Ty::Reference { inner, .. } => *inner,
        _ => ty,
    }
}
