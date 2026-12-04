use super::*;
use crate::syntax::token::TokenKind;
impl Context<'_> {
    pub(super) fn validate_local_snapshots(&mut self) {
        let items: Vec<_> = self
            .program
            .contracts
            .intrinsics
            .iter()
            .filter(|(_, role)| **role == crate::contracts::Intrinsic::LocalGet)
            .map(|(&id, _)| id)
            .collect();
        for id in items {
            let t = match self.program.types.get(self.program.definitions[id].ty) {
                Ty::Function { parameters, .. } => {
                    parameters
                        .first()
                        .and_then(|t| match self.program.types.get(*t) {
                            Ty::Reference { inner, .. } => {
                                crate::task_local::element(&self.program, *inner)
                            }
                            _ => None,
                        })
                }
                _ => None,
            };
            if t.is_some_and(|t| !hir::traits::is_copy(&mut self.program, t)) {
                self.error(
                    "E-INTRINSIC",
                    "task-local snapshots require a checked Copy payload",
                    self.program.definitions[id].span,
                );
            }
        }
    }

    pub(super) fn register_local_key(&mut self) {
        for n in 0..self.program.definitions.len() {
            let id = DefId(n as u32);
            let d = &self.program.definitions[id];
            if !d.attributes.iter().any(|a| is_key(a, self.symbols)) {
                continue;
            }
            if self.program.local_key.is_some()
                || !crate::owned::provider_shape(&self.program, id)
                || crate::shared::conflicting_provider(&self.program, id)
                || [self.program.arc, self.program.weak].contains(&Some(id))
                || d.attributes
                    .iter()
                    .any(|a| matches!(self.symbols.get(a.name), "repr" | "align" | "packed"))
            {
                self.error(
                    "E-LANG-TASK-LOCAL",
                    "task-local keys require a distinct opaque single-parameter struct",
                    d.span,
                );
            } else {
                self.program.local_key = Some(id);
            }
        }
    }
}
fn is_key(a: &hir::Attribute, symbols: &Interner) -> bool {
    if symbols.get(a.name) != "lang" {
        return false;
    }
    matches!(a.arguments.as_slice(),[crate::syntax::token::Token{kind:TokenKind::Ident(n),..}] if symbols.get(*n)=="task_local_key")
}
