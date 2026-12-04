use super::{FileId, workspace::Workspace};
use crate::{
    hir::{self, DefId, ExprKind, ModuleId, traits::Matcher},
    syntax::ast::Visibility,
    types::{Ty, TyId},
};
use std::collections::BTreeMap;

pub(super) struct Receiver<'a> {
    pub view: &'a Workspace,
    pub program: &'a hir::Program,
    ty: TyId,
    owner: DefId,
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
        })
    }
}

impl Receiver<'_> {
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
        let module = program.definitions[self.owner].module;
        let origin = program.definitions[*definition].module;
        let mut types = program.types.clone();
        record
            .fields
            .iter()
            .filter_map(|field| {
                let name = symbols.get(field.name);
                if !name.starts_with(prefix) || !visible(program, field.visibility, origin, module)
                {
                    return None;
                }
                let ty = types
                    .substitute_generics(field.ty, *definition, arguments)
                    .ok()?;
                Some((
                    name.to_owned(),
                    types.display(ty, symbols, &program.definitions),
                ))
            })
            .collect()
    }

    pub(super) fn methods(&self, prefix: &str) -> BTreeMap<String, DefId> {
        let program = self.program;
        let requester = program.definitions[self.owner].module;
        let symbols = &self.view.compilation.symbols;
        let mut methods = BTreeMap::new();
        for id in self.method_candidates() {
            let def = &program.definitions[id];
            let name = symbols.get(def.name);
            if name.starts_with(prefix)
                && visible(program, def.visibility, def.module, requester)
                && self.has_receiver(id)
            {
                methods
                    .entry(name.to_owned())
                    .and_modify(|previous| {
                        if *previous != Some(id) {
                            *previous = None;
                        }
                    })
                    .or_insert(Some(id));
            }
        }
        methods
            .into_iter()
            .filter_map(|(name, id)| Some((name, id?)))
            .collect()
    }

    fn method_candidates(&self) -> Vec<DefId> {
        let program = self.program;
        let bounds = match program.types.get(self.ty) {
            Ty::Dynamic {
                trait_definition, ..
            } => vec![*trait_definition],
            Ty::Parameter { owner, .. } => program.definitions[*owner]
                .bounds
                .iter()
                .filter(|b| b.subject.matches(&program.types, *owner, self.ty))
                .map(|b| b.trait_ref.definition)
                .collect(),
            _ => {
                return program
                    .implementations
                    .iter()
                    .filter(|item| {
                        let mut matcher = Matcher::new(program, item.definition);
                        !item.negative
                            && matches!(matcher.ty(item.target, self.ty, 0), Ok(true))
                            && matcher.complete().is_some()
                    })
                    .flat_map(|item| item.methods.iter().map(|m| m.implementation))
                    .collect();
            }
        };
        let mut pending = bounds;
        let mut seen = std::collections::BTreeSet::new();
        let mut methods = Vec::new();
        while let Some(id) = pending.pop() {
            if seen.insert(id)
                && let Some(trait_) = program.traits.iter().find(|t| t.definition == id)
            {
                methods.extend(trait_.methods.iter().map(|m| m.definition));
                pending.extend(trait_.supertraits.iter().map(|t| t.definition));
            }
        }
        methods
    }

    fn has_receiver(&self, id: DefId) -> bool {
        // Source receiver shorthand is definitive. For an explicit first
        // parameter, accept the same nominal receiver as the implementation.
        let program = self.program;
        let definition = &program.definitions[id];
        if program
            .traits
            .iter()
            .any(|t| t.methods.iter().any(|m| m.definition == id))
        {
            return matches!(program.types.get(definition.ty), Ty::Function { parameters, .. }
                if !parameters.is_empty());
        }
        let Ty::Function { parameters, .. } = program.types.get(definition.ty) else {
            return false;
        };
        parameters.first().is_some_and(|&param| {
            let formal = referent(program, param);
            formal == self.ty
                || matches!((program.types.get(formal), program.types.get(self.ty)),
                (Ty::Named { definition: a, .. }, Ty::Named { definition: b, .. }) if a == b)
        })
    }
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

pub(super) fn visible(
    program: &hir::Program,
    visibility: Visibility,
    owner: ModuleId,
    from: ModuleId,
) -> bool {
    match visibility {
        Visibility::Private => owner == from,
        Visibility::Public => true,
        Visibility::Package => {
            program.modules[owner.0 as usize].path.first()
                == program.modules[from.0 as usize].path.first()
        }
    }
}
