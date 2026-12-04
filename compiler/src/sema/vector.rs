use super::*;
use crate::syntax::token::TokenKind;

impl Context<'_> {
    pub(super) fn register_vector_role(&mut self) {
        for index in 0..self.program.definitions.len() {
            let id = DefId(index as u32);
            let item = &self.program.definitions[id];
            let requested = item.attributes.iter().any(|attribute| {
                self.symbols.get(attribute.name) == "lang"
                    && matches!(attribute.arguments.as_slice(), [crate::syntax::token::Token {
                        kind: TokenKind::Ident(name), .. }] if self.symbols.get(*name) == "owned_buffer")
            });
            if !requested {
                continue;
            }
            let span = item.span;
            let layout = item
                .attributes
                .iter()
                .any(|a| matches!(self.symbols.get(a.name), "repr" | "align" | "packed"));
            if self.program.vector.is_some()
                || layout
                || !crate::vector::provider_shape(&self.program, id)
            {
                self.error(
                    "E-LANG-VECTOR",
                    "owned_buffer needs an opaque, single-parameter struct without fields or layout attributes",
                    span,
                );
            } else {
                self.program.vector = Some(id);
            }
        }
    }

    pub(super) fn register_owned_string_role(&mut self) {
        for index in 0..self.program.definitions.len() {
            let id = DefId(index as u32);
            let item = &self.program.definitions[id];
            let requested = item.attributes.iter().any(|attribute| {
                self.symbols.get(attribute.name) == "lang"
                    && matches!(attribute.arguments.as_slice(), [crate::syntax::token::Token {
                        kind: TokenKind::Ident(name), .. }] if self.symbols.get(*name) == "owned_string")
            });
            if !requested {
                continue;
            }
            let span = item.span;
            let layout = item
                .attributes
                .iter()
                .any(|a| matches!(self.symbols.get(a.name), "repr" | "align" | "packed"));
            if self.program.owned_string.is_some()
                || layout
                || !crate::vector::owned_string_shape(&self.program, id)
            {
                self.error(
                    "E-LANG-STRING",
                    "owned_string needs a non-generic struct with a single private Vec<u8> field and no layout attributes",
                    span,
                );
            } else {
                self.program.owned_string = Some(id);
            }
        }
    }

    pub(super) fn validate_vector_intrinsics(&mut self) {
        let invalid: Vec<_> = self
            .program
            .contracts
            .intrinsics
            .iter()
            .filter_map(|(&id, &role)| {
                (crate::vector::intrinsic(role)
                    && !crate::vector::intrinsic_shape(
                        &self.program,
                        self.program.definitions[id].ty,
                        role,
                    ))
                .then_some(self.program.definitions[id].span)
            })
            .collect();
        for span in invalid {
            self.error(
                "E-LANG-VECTOR",
                "vector operation must preserve its element, failure value and receiver lifetime",
                span,
            );
        }
        let invalid: Vec<_> = self
            .program
            .implementations
            .iter()
            .filter(|implementation| crate::vector::replacement_drop(&self.program, implementation))
            .map(|implementation| self.program.definitions[implementation.definition].span)
            .collect();
        for span in invalid {
            self.error(
                "E-VECTOR-DROP",
                "vector storage uses compiler-owned initialized-prefix cleanup",
                span,
            );
        }
    }
}
