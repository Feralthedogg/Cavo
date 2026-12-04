use super::*;
use crate::syntax::token::TokenKind;

impl Context<'_> {
    pub(super) fn register_channel_roles(&mut self) {
        for n in 0..self.program.definitions.len() {
            let id = DefId(n as u32);
            let d = &self.program.definitions[id];
            let Some(receiver) = d
                .attributes
                .iter()
                .find_map(|a| channel_role(a, self.symbols))
            else {
                continue;
            };
            let old = if receiver {
                self.program.receiver
            } else {
                self.program.sender
            };
            if old.is_some()
                || !crate::owned::provider_shape(&self.program, id)
                || crate::shared::conflicting_provider(&self.program, id)
                || [self.program.arc, self.program.weak].contains(&Some(id))
                || d.attributes
                    .iter()
                    .any(|a| matches!(self.symbols.get(a.name), "repr" | "align" | "packed"))
            {
                self.error(
                    "E-LANG-CHANNEL",
                    "channel endpoints require distinct opaque single-parameter structs",
                    d.span,
                );
            } else if receiver {
                self.program.receiver = Some(id);
            } else {
                self.program.sender = Some(id);
            }
        }
    }
    pub(super) fn validate_channel_cleanup(&mut self) {
        let spans: Vec<_> = self
            .program
            .implementations
            .iter()
            .filter(|i| {
                crate::channel::replacement_drop(&self.program, i)
                    || crate::supervised::replacement_drop(&self.program, i)
            })
            .map(|i| self.program.definitions[i.definition].span)
            .collect();
        for span in spans {
            self.error(
                "E-CHANNEL-DROP",
                "channel endpoints and supervised handles use compiler-owned lifetime cleanup",
                span,
            );
        }
    }
}
fn channel_role(a: &hir::Attribute, symbols: &Interner) -> Option<bool> {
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
        "channel_sender" => Some(false),
        "channel_receiver" => Some(true),
        _ => None,
    }
}
