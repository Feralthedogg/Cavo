use super::*;
use crate::syntax::token::TokenKind;

impl Context<'_> {
    pub(super) fn register_shared_roles(&mut self) {
        for index in 0..self.program.definitions.len() {
            let id = DefId(index as u32);
            let item = &self.program.definitions[id];
            let Some(role) = shared_role(&item.attributes, self.symbols) else {
                continue;
            };
            let previous = if role == crate::shared::Ownership::Strong {
                self.program.arc
            } else {
                self.program.weak
            };
            let layout = item
                .attributes
                .iter()
                .any(|a| matches!(self.symbols.get(a.name), "repr" | "align" | "packed"));
            if previous.is_some()
                || layout
                || !crate::owned::provider_shape(&self.program, id)
                || crate::shared::conflicting_provider(&self.program, id)
            {
                self.error(
                    "E-LANG-SHARED",
                    "shared ownership requires an opaque single-parameter struct without fields or layout attributes",
                    item.span,
                );
            } else if role == crate::shared::Ownership::Strong {
                self.program.arc = Some(id);
            } else {
                self.program.weak = Some(id);
            }
        }
    }

    pub(super) fn validate_shared_cleanup(&mut self) {
        let spans: Vec<_> = self
            .program
            .implementations
            .iter()
            .filter(|i| crate::shared::replacement_drop(&self.program, i))
            .map(|i| self.program.definitions[i.definition].span)
            .collect();
        for span in spans {
            self.error(
                "E-SHARED-DROP",
                "shared storage uses compiler-owned last-owner cleanup",
                span,
            );
        }
    }
}

fn shared_role(
    attributes: &[hir::Attribute],
    symbols: &Interner,
) -> Option<crate::shared::Ownership> {
    attributes.iter().find_map(|a| {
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
            "shared_owner" => Some(crate::shared::Ownership::Strong),
            "weak_owner" => Some(crate::shared::Ownership::Weak),
            _ => None,
        }
    })
}
