use super::*;

impl Context<'_> {
    pub(super) fn register_atomic_roles(&mut self) {
        for index in 0..self.program.definitions.len() {
            let id = DefId(index as u32);
            let attributes = self.program.definitions[id].attributes.clone();
            for attribute in &attributes {
                if self.symbols.get(attribute.name) != "lang" {
                    continue;
                }
                let [
                    crate::syntax::token::Token {
                        kind: crate::syntax::token::TokenKind::Ident(name),
                        ..
                    },
                ] = attribute.arguments.as_slice()
                else {
                    continue;
                };
                match self.symbols.get(*name) {
                    "atomic_storage" => self.register_atomic_storage(id),
                    "atomic_ordering" => self.register_atomic_order(id),
                    _ => {}
                }
            }
        }
    }

    fn register_atomic_storage(&mut self, id: DefId) {
        let item = &self.program.definitions[id];
        if self.program.atomic.is_some()
            || !crate::owned::provider_shape(&self.program, id)
            || item
                .attributes
                .iter()
                .any(|a| matches!(self.symbols.get(a.name), "repr" | "align" | "packed"))
        {
            self.error("E-LANG-ATOMIC", "atomic_storage requires one opaque generic struct without fields or layout attributes",item.span);
        } else {
            self.program.atomic = Some(id);
        }
    }

    fn register_atomic_order(&mut self, id: DefId) {
        let expected = ["Relaxed", "Acquire", "Release", "AcqRel", "SeqCst"];
        let valid = self.program.enums.iter().find(|e| e.definition == id).is_some_and(|e| {
            e.variants.len() == 5 && e.variants.iter().zip(expected).all(|(&v,name)| {
                self.symbols.get(self.program.definitions[v].name) == name
                    && matches!(self.program.types.get(self.program.definitions[v].ty), Ty::Named { definition, arguments } if *definition == id && arguments.is_empty())
            })
        });
        if !valid || self.program.atomic_ordering.is_some() {
            self.error("E-LANG-ATOMIC", "atomic_ordering requires exactly Relaxed, Acquire, Release, AcqRel and SeqCst unit variants",self.program.definitions[id].span);
        } else {
            self.program.atomic_ordering = Some(id);
        }
    }
}
