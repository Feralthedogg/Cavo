use super::*;
use crate::syntax::token::TokenKind;

#[derive(Clone, Copy)]
enum Provider {
    Mutex,
    Guard,
    Condvar,
}

impl Context<'_> {
    pub(super) fn register_lock_roles(&mut self) {
        // Mutex first: the guard schema contains a reference to Mutex<T>.
        for wanted in [Provider::Mutex, Provider::Guard, Provider::Condvar] {
            for index in 0..self.program.definitions.len() {
                let id = DefId(index as u32);
                let item = &self.program.definitions[id];
                if !item
                    .attributes
                    .iter()
                    .any(|a| is_provider(a, self.symbols, wanted))
                {
                    continue;
                }
                let span = item.span;
                let layout = item
                    .attributes
                    .iter()
                    .any(|a| matches!(self.symbols.get(a.name), "repr" | "align" | "packed"));
                let present = match wanted {
                    Provider::Mutex => self.program.mutex,
                    Provider::Guard => self.program.mutex_guard,
                    Provider::Condvar => self.program.condvar,
                };
                if present.is_some()
                    || layout
                    || conflicting(&self.program, id)
                    || !provider_shape(&self.program, id, wanted)
                {
                    self.error(
                        "E-LANG-LOCK",
                        "lock providers require the sealed Mutex, guard or Condvar schema",
                        span,
                    );
                    continue;
                }
                match wanted {
                    Provider::Mutex => self.program.mutex = Some(id),
                    Provider::Guard => self.program.mutex_guard = Some(id),
                    Provider::Condvar => self.program.condvar = Some(id),
                }
            }
        }
    }
    pub(super) fn validate_lock_cleanup(&mut self) {
        let spans: Vec<_> = self
            .program
            .implementations
            .iter()
            .filter(|i| crate::locks::replacement_drop(&self.program, i))
            .map(|i| self.program.definitions[i.definition].span)
            .collect();
        for span in spans {
            self.error(
                "E-LOCK-DROP",
                "lock storage and guards use compiler-owned cleanup",
                span,
            );
        }
    }
}
fn is_provider(a: &hir::Attribute, symbols: &Interner, wanted: Provider) -> bool {
    if symbols.get(a.name) != "lang" {
        return false;
    }
    let [
        crate::syntax::token::Token {
            kind: TokenKind::Ident(n),
            ..
        },
    ] = a.arguments.as_slice()
    else {
        return false;
    };
    symbols.get(*n)
        == match wanted {
            Provider::Mutex => "mutex_storage",
            Provider::Guard => "mutex_guard",
            Provider::Condvar => "condition_variable",
        }
}
fn conflicting(p: &hir::Program, id: DefId) -> bool {
    [
        p.owned,
        p.vector,
        p.cell,
        p.atomic,
        p.arc,
        p.weak,
        p.mutex,
        p.mutex_guard,
        p.condvar,
        p.tasks.task,
    ]
    .into_iter()
    .flatten()
    .any(|other| other == id)
}
fn provider_shape(p: &hir::Program, id: DefId, role: Provider) -> bool {
    match role {
        Provider::Mutex => crate::owned::provider_shape(p, id),
        Provider::Guard => crate::locks::guard_provider(p, id),
        Provider::Condvar => {
            p.definitions[id].kind == hir::DefinitionKind::Record
                && p.definitions[id].generic_parameter_kinds.is_empty()
                && p.records
                    .iter()
                    .any(|r| r.definition == id && r.fields.is_empty())
        }
    }
}
