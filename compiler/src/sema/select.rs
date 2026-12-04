use super::*;
use crate::syntax::token::TokenKind;
impl Context<'_> {
    pub(super) fn register_select_roles(&mut self) {
        for n in 0..self.program.definitions.len() {
            let id = DefId(n as u32);
            let d = &self.program.definitions[id];
            let Some(result) = d
                .attributes
                .iter()
                .find_map(|a| select_role(a, self.symbols))
            else {
                continue;
            };
            let old = if result {
                self.program.select_result
            } else {
                self.program.select_op
            };
            if old.is_some() || !crate::select::provider(&self.program, id, result) {
                self.error(
                    "E-LANG-SELECT",
                    "select providers require the exact typed operation or selection enum schema",
                    d.span,
                );
            } else if result {
                self.program.select_result = Some(id);
            } else {
                self.program.select_op = Some(id);
            }
        }
    }
}
fn select_role(a: &hir::Attribute, symbols: &Interner) -> Option<bool> {
    if symbols.get(a.name) != "lang" {
        return None;
    }
    let [
        crate::syntax::token::Token {
            kind: TokenKind::Ident(n),
            ..
        },
    ] = a.arguments.as_slice()
    else {
        return None;
    };
    match symbols.get(*n) {
        "select_operation" => Some(false),
        "select_result" => Some(true),
        _ => None,
    }
}
