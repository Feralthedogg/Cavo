use super::*;
use crate::syntax::token::TokenKind;

impl Context<'_> {
    pub(super) fn register_owned_role(&mut self) {
        for index in 0..self.program.definitions.len() {
            let definition = DefId(index as u32);
            let item = &self.program.definitions[definition];
            let requested = item.attributes.iter().any(|attribute| {
                if self.symbols.get(attribute.name) != "lang" {
                    return false;
                }
                let [
                    crate::syntax::token::Token {
                        kind: TokenKind::Ident(name),
                        ..
                    },
                ] = attribute.arguments.as_slice()
                else {
                    return false;
                };
                self.symbols.get(*name) == "owned_storage"
            });
            if !requested {
                continue;
            }
            let layout = item
                .attributes
                .iter()
                .any(|a| matches!(self.symbols.get(a.name), "repr" | "align" | "packed"));
            let span = item.span;
            if self.program.owned.is_some()
                || layout
                || !crate::owned::provider_shape(&self.program, definition)
            {
                self.error(
                    "E-LANG-OWNED",
                    "owned storage needs an opaque, single-parameter struct without fields or layout attributes",
                    span,
                );
            } else {
                self.program.owned = Some(definition);
            }
        }
    }

    pub(super) fn validate_owned_intrinsics(&mut self) {
        let roles = self.program.contracts.intrinsics.clone();
        for (definition, role) in roles {
            if crate::owned::intrinsic(role)
                && !crate::owned::intrinsic_shape(
                    &self.program,
                    self.definition(definition).ty,
                    role,
                )
            {
                self.error(
                    "E-LANG-OWNED",
                    "owned operation must preserve its payload, original failure value and receiver lifetime",
                    self.definition(definition).span,
                );
            }
        }
        self.reject_owned_drop_impls();
    }

    fn reject_owned_drop_impls(&mut self) {
        let invalid: Vec<_> = self
            .program
            .implementations
            .iter()
            .filter(|implementation| crate::owned::replacement_drop(&self.program, implementation))
            .map(|implementation| self.program.definitions[implementation.definition].span)
            .collect();
        for span in invalid {
            self.error(
                "E-OWNED-DROP",
                "opaque owned storage uses compiler-owned element destruction",
                span,
            );
        }
    }
}
