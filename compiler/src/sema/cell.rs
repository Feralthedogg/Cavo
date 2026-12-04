use super::*;

impl Context<'_> {
    pub(super) fn validate_cell_cleanup(&mut self) {
        let spans: Vec<_> = self
            .program
            .implementations
            .iter()
            .filter(|i| crate::cell::replacement_drop(&self.program, i))
            .map(|i| self.program.definitions[i.definition].span)
            .collect();
        for span in spans {
            self.error(
                "E-CELL-DROP",
                "Cell storage uses compiler-owned payload cleanup",
                span,
            );
        }
    }

    pub(super) fn register_cell_role(&mut self) {
        for index in 0..self.program.definitions.len() {
            let id = DefId(index as u32);
            let d = &self.program.definitions[id];
            let requested = d.attributes.iter().any(|a| {
                if self.symbols.get(a.name) != "lang" {
                    return false;
                }
                let [
                    crate::syntax::token::Token {
                        kind: crate::syntax::token::TokenKind::Ident(n),
                        ..
                    },
                ] = a.arguments.as_slice()
                else {
                    return false;
                };
                self.symbols.get(*n) == "shared_cell"
            });
            if !requested {
                continue;
            }
            if self.program.cell.is_some()
                || !crate::cell::provider(&self.program, id)
                || d.attributes
                    .iter()
                    .any(|a| matches!(self.symbols.get(a.name), "repr" | "packed" | "align"))
            {
                self.error(
                    "E-LANG-CELL",
                    "shared_cell requires a single private generic payload field without layout attributes",
                    d.span,
                );
            } else {
                self.program.cell = Some(id);
            }
        }
    }
}
