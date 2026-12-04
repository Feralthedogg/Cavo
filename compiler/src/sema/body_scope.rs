//! Body resolution for independently linked, closed native functions. The
//! caller has already checked the surrounding package against their signatures.
//! All declarations and trait implementations participate in name resolution.
use super::*;
use std::collections::{HashSet, VecDeque};

impl Context<'_> {
    pub(super) fn check_native_bodies(&mut self, roots: &HashSet<Span>) {
        let implicit: HashSet<_> = self
            .program
            .implementations
            .iter()
            .filter(|implementation| implementation.trait_ref.is_some())
            .flat_map(|implementation| implementation.methods.iter().map(|m| m.implementation))
            .chain(
                self.program
                    .traits
                    .iter()
                    .flat_map(|t| t.methods.iter().map(|m| m.definition)),
            )
            .collect();
        let mut items = vec![None; self.program.definitions.len()];
        let mut pending = VecDeque::new();
        for (index, item) in self.ast.items.iter().enumerate() {
            let Some(id) = self.item_definitions[index] else {
                continue;
            };
            let seed = match &item.kind {
                ItemKind::Function(f) => {
                    f.body.is_none()
                        || f.constant
                        || !f.clauses.is_empty()
                        || implicit.contains(&id)
                        || roots.contains(&self.program.definitions[id].span)
                        || item.attributes.iter().any(|a| {
                            !matches!(
                                self.symbols.get(a.name.symbol),
                                "effects" | "bounded" | "nosuspend" | "nopreempt"
                            )
                        })
                }
                ItemKind::Contract { .. } => true,
                _ => continue,
            };
            items[id.0 as usize] = Some(index);
            if seed {
                pending.push_back(id);
            }
        }
        while let Some(id) = pending.pop_front() {
            let Some(index) = items.get_mut(id.0 as usize).and_then(Option::take) else {
                continue;
            };
            let start = self.program.functions.len();
            self.check_item_body(index);
            for f in &self.program.functions[start..] {
                references(f, &mut pending);
            }
            if let Some(f) = self.program.contracts.signatures.get(&id) {
                references(f, &mut pending);
            }
            if let Some(f) = self
                .program
                .contracts
                .predicates
                .get(&id)
                .and_then(|p| p.body.as_ref())
            {
                references(f, &mut pending);
            }
        }
    }
}

fn references(f: &hir::Function, pending: &mut VecDeque<DefId>) {
    pending.extend(f.expressions.iter().filter_map(|e| match e.kind {
        hir::ExprKind::Definition(target) => Some(target),
        hir::ExprKind::DynCall { trait_method, .. } => Some(trait_method),
        _ => None,
    }));
}
