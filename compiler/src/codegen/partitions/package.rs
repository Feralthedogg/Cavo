//! Split package objects while keeping function address uses with their targets.
//! Library bodies from one source file share an LLVM optimization unit.
use super::{Graph, Module, Unit, direct_call, emit_units, owners_for, references, stable};
use crate::{
    codegen::Artifact,
    hir::DefId,
    mono,
    source::{FileId, SourceMap},
    symbol::Interner,
};
use std::collections::{BTreeMap, BTreeSet};

pub(crate) const SLOTS: usize = 8;
const MIN_PARTITION_IR: usize = 128 * 1024;
const LARGE_BASE_IR: usize = 4 * SLOTS * MIN_PARTITION_IR;

pub(crate) fn name(root: &str, slot: usize) -> String {
    format!("{root}-body-{slot}")
}

pub(crate) enum Role<'a> {
    Executable,
    Library {
        sources: &'a SourceMap,
        exports: &'a BTreeMap<DefId, String>,
    },
}

pub(crate) fn split(
    artifact: &Artifact,
    program: &mono::Program,
    symbols: &Interner,
    root: &str,
    managed: bool,
    role: Role<'_>,
) -> Option<Vec<Unit>> {
    // For small programs, launching LLVM is cheaper than distributing it.
    if artifact.llvm_ir.len() < MIN_PARTITION_IR || !artifact.c_bridge.is_empty() {
        return None;
    }
    let module = Module::parse(&artifact.llvm_ir)?;
    let graph = Graph::new(&module);
    let slots: Vec<_> = (0..SLOTS).map(|slot| name(root, slot)).collect();
    let no_exports = BTreeMap::new();
    let (mut owners, exports) = match role {
        Role::Executable => (
            function_slots(program, symbols, root, &no_exports),
            &no_exports,
        ),
        Role::Library { sources, exports } => (
            library_slots(program, symbols, root, sources, exports),
            exports,
        ),
    };
    let pinned = address_owners(&module, &graph);
    let follow_callers =
        add_large_base_slots(&module, &pinned, &mut owners, program, symbols, exports);
    let fixed = module
        .definitions
        .iter()
        .enumerate()
        .map(|(index, def)| {
            if pinned.contains(&index) {
                Some(root)
            } else if let Some(&slot) = owners.get(def.name) {
                Some(slots[slot].as_str())
            } else {
                // Keep small private helpers with a unique caller's object when
                // distributing the base, so LLVM can still inline those calls.
                (def.is_function() && (!follow_callers || !def.is_local())).then_some(root)
            }
        })
        .collect::<Vec<_>>();
    let mut groups = owners_for(&fixed, &graph.indices, &graph.references, root);
    for group in &mut groups {
        if *group == "shared" {
            *group = root;
        }
    }
    if !groups.contains(&root) {
        // The package receipt uses the base object as its anchor.
        let base = *groups.iter().min()?;
        groups
            .iter_mut()
            .filter(|group| **group == base)
            .for_each(|group| *group = root);
    }
    emit_units(
        &module,
        &groups,
        &graph,
        program,
        symbols,
        managed,
        Some(root),
    )
}

fn add_large_base_slots(
    module: &Module<'_>,
    pinned: &BTreeSet<usize>,
    owners: &mut BTreeMap<String, usize>,
    program: &mono::Program,
    symbols: &Interner,
    exports: &BTreeMap<DefId, String>,
) -> bool {
    let Some(candidates) = large_base_functions(module, pinned, owners) else {
        return false;
    };
    let previous_slots = owners.len();
    owners.extend(
        stable::source_instances(program, symbols, |definition, _| {
            candidates.contains(function_name(definition, exports).as_str())
        })
        .map(|(definition, key)| (function_name(definition, exports), slot(key.as_bytes()))),
    );
    owners.len() > previous_slots
}

fn large_base_functions<'a>(
    module: &Module<'a>,
    pinned: &BTreeSet<usize>,
    owners: &BTreeMap<String, usize>,
) -> Option<BTreeSet<&'a str>> {
    let mut bytes = 0;
    let mut candidates = BTreeSet::new();
    for (index, definition) in module.definitions.iter().enumerate() {
        let pinned = pinned.contains(&index);
        if !definition.is_function() || (!pinned && owners.contains_key(definition.name)) {
            continue;
        }
        let size = definition.text.len();
        bytes += size;
        if !pinned && size >= MIN_PARTITION_IR && definition.is_local() {
            candidates.insert(definition.name);
        }
    }
    // Large instantiations owned by the base can dominate LLVM's critical path.
    // Share the existing slots and preserve their source owners and address pins.
    (bytes >= LARGE_BASE_IR && !candidates.is_empty()).then_some(candidates)
}

fn function_slots(
    program: &mono::Program,
    symbols: &Interner,
    root: &str,
    exports: &BTreeMap<DefId, String>,
) -> BTreeMap<String, usize> {
    stable::source_instances(program, symbols, |_, namespace| namespace == root)
        .map(|(definition, key)| (function_name(definition, exports), slot(key.as_bytes())))
        .collect()
}

fn library_slots(
    program: &mono::Program,
    symbols: &Interner,
    root: &str,
    sources: &SourceMap,
    exports: &BTreeMap<DefId, String>,
) -> BTreeMap<String, usize> {
    let files: BTreeMap<FileId, usize> = sources
        .files()
        .iter()
        .filter_map(|file| {
            let relative = file.path.strip_prefix(root).ok()?;
            Some((file.id, slot(relative.as_os_str().as_encoded_bytes())))
        })
        .collect();
    let owners: BTreeMap<_, _> = program
        .instances
        .iter()
        .filter_map(|instance| {
            let file = program.hir.definitions[instance.key.definition].span.file;
            let &slot = files.get(&file)?;
            Some((function_name(instance.definition, exports), slot))
        })
        .collect();
    // A large single-file library can still use the stable function slots.
    if owners.values().min() == owners.values().max() {
        return function_slots(program, symbols, root, exports);
    }
    owners
}

fn function_name(definition: DefId, exports: &BTreeMap<DefId, String>) -> String {
    exports
        .get(&definition)
        .cloned()
        .unwrap_or_else(|| format!("__cavo_f_{}", definition.0))
}

fn slot(key: &[u8]) -> usize {
    usize::from(crate::external::digest::sha256(key).0[0]) % SLOTS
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

#[cfg(test)]
mod tests {
    use super::{
        Graph, LARGE_BASE_IR, MIN_PARTITION_IR, Module, address_owners, large_base_functions,
    };
    use std::collections::{BTreeMap, BTreeSet};

    #[test]
    fn oversized_base_preserves_source_slots_and_address_owners() {
        let body = " ".repeat(MIN_PARTITION_IR);
        let fixed = BTreeMap::from([("assigned".into(), 3)]);
        let mut ir = String::new();
        for name in ["movable", "assigned", "addressed"] {
            ir.push_str(&format!(
                "define internal void @{name}() {{\n  ;{body}\n  ret void\n}}\n"
            ));
        }
        ir.push_str("@target = private constant ptr @addressed\n");
        let small = Module::parse(&ir).unwrap();
        let pinned = address_owners(&small, &Graph::new(&small));
        assert!(large_base_functions(&small, &pinned, &fixed).is_none());

        let entry_body = " ".repeat(LARGE_BASE_IR);
        ir.push_str(&format!(
            "define void @entry() {{\n  ;{entry_body}\n  ret void\n}}\n"
        ));
        let large = Module::parse(&ir).unwrap();
        let pinned = address_owners(&large, &Graph::new(&large));
        assert_eq!(
            large_base_functions(&large, &pinned, &fixed),
            Some(BTreeSet::from(["movable"]))
        );
    }
}
