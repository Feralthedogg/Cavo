use super::*;
use crate::syntax::token::TokenKind;
impl Context<'_> {
    pub(super) fn register_supervised(&mut self) {
        for n in 0..self.program.definitions.len() {
            let id = DefId(n as u32);
            let d = &self.program.definitions[id];
            let role = d.attributes.iter().find_map(|a| {
                if self.symbols.get(a.name) != "lang" {
                    return None;
                }
                match a.arguments.as_slice() {
                    [
                        crate::syntax::token::Token {
                            kind: TokenKind::Ident(s),
                            ..
                        },
                    ] => match self.symbols.get(*s) {
                        "supervisor" => Some(0),
                        "thread_executor" => Some(1),
                        "local_spawner" => Some(2),
                        "observation" => Some(3),
                        _ => None,
                    },
                    _ => None,
                }
            });
            let Some(role) = role else {
                continue;
            };
            let present = match role {
                0 => self.program.supervisor,
                1 => self.program.thread_executor,
                2 => self.program.local_spawner,
                _ => self.program.observation,
            };
            let shape = crate::supervised::provider_shape(&self.program, id, role == 3);
            if present.is_some()
                || !shape
                || crate::shared::conflicting_provider(&self.program, id)
                || [self.program.arc, self.program.weak].contains(&Some(id))
                || d.attributes
                    .iter()
                    .any(|a| matches!(self.symbols.get(a.name), "repr" | "align" | "packed"))
            {
                self.error(
                    "E-LANG-SUPERVISOR",
                    "supervised handles require distinct opaque storage schemas",
                    d.span,
                );
            } else {
                match role {
                    0 => self.program.supervisor = Some(id),
                    1 => self.program.thread_executor = Some(id),
                    2 => self.program.local_spawner = Some(id),
                    _ => self.program.observation = Some(id),
                }
            }
        }
    }
}
