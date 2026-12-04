//! Partition a checked executable without separating address uses from the
//! code they refer to. Generic library code and image-wide runtime support
//! have a common owner. Root bodies can otherwise evolve in separate objects.
use super::{Graph, Module, Unit, direct_call, emit_units, owners_for, references, stable};
use crate::{codegen::Artifact, mono, symbol::Interner};
use std::collections::{BTreeMap, BTreeSet};

pub(crate) const SLOTS: usize = 8;

pub(crate) fn name(root: &str, slot: usize) -> String {
    format!("{root}-body-{slot}")
}

pub(crate) fn split(
    artifact: &Artifact,
    program: &mono::Program,
    symbols: &Interner,
    root: &str,
    managed: bool,
) -> Option<Vec<Unit>> {
    // For small programs, launching LLVM is cheaper than distributing it.
    if artifact.llvm_ir.len() < 128 * 1024 || !artifact.c_bridge.is_empty() {
        return None;
    }
    let module = Module::parse(&artifact.llvm_ir)?;
    let graph = Graph::new(&module);
    let slots: Vec<_> = (0..SLOTS).map(|slot| name(root, slot)).collect();
    let owners = function_slots(program, symbols, root);
    let pinned = address_owners(&module, &graph);
    let fixed = module
        .definitions
        .iter()
        .enumerate()
        .map(|(index, def)| {
            if pinned.contains(&index) {
                Some(root)
            } else if def.is_function() {
                Some(owners.get(def.name).map_or(root, |&slot| &slots[slot]))
            } else {
                None
            }
        })
        .collect::<Vec<_>>();
    let mut groups = owners_for(&fixed, &graph.indices, &graph.references, root);
    for group in &mut groups {
        if *group == "shared" {
            *group = root;
        }
    }
    emit_units(&module, &groups, &graph, program, symbols, managed)
}

fn function_slots(
    program: &mono::Program,
    symbols: &Interner,
    root: &str,
) -> BTreeMap<String, usize> {
    stable::root_instances(program, symbols, root)
        .map(|(definition, key)| {
            let slot = usize::from(crate::external::digest::sha256(key.as_bytes()).0[0]) % SLOTS;
            (format!("__cavo_f_{}", definition.0), slot)
        })
        .collect()
}

fn address_owners(module: &Module<'_>, graph: &Graph<'_>) -> BTreeSet<usize> {
    let mut pinned = BTreeSet::new();
    for (owner, definition) in module.definitions.iter().enumerate() {
        for line in definition.text.lines() {
            let mut uses = references(line).filter_map(|name| {
                let &target = graph.indices.get(name)?;
                (target != owner && module.definitions[target].is_function())
                    .then_some((name, target))
            });
            let Some((name, target)) = uses.next() else {
                continue;
            };
            let rest = uses.next();
            if direct_call(line, name).is_some() && rest.is_none() {
                continue;
            }
            // This also covers the finite target list of a dynamic call,
            // since its native lowering tests each concrete function address.
            pinned.insert(owner);
            pinned.insert(target);
            pinned.extend(rest.into_iter().chain(uses).map(|(_, index)| index));
        }
    }
    pinned
}
