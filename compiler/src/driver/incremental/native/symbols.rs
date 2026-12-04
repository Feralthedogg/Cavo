//! Native import/export selection and canonical link names.
use crate::{
    Compilation,
    codegen::{UnitBindings, partitions::canonical_link_identity},
    hir, mono,
    source::FileId,
    symbol::Interner,
    syntax::ast::Visibility,
    types::GenericParamKind,
};
use std::collections::BTreeSet;

pub(super) fn roots(
    program: &hir::Program,
    compilation: &Compilation,
    own: &[FileId],
    executable: bool,
) -> Result<Vec<mono::InstanceKey>, String> {
    let internal = program.internal_definitions();
    let (inherent_methods, trait_methods) = impl_method_sets(program);
    let mut roots = Vec::new();
    for root in mono::default_roots(program) {
        let def = &program.definitions[root.definition];
        if executable && crate::stdlib::reachability::image_entry(compilation, def.span) {
            roots.push(root);
            continue;
        }
        if !own.contains(&def.span.file) {
            continue;
        }
        let is_free = !internal.contains(&root.definition);
        let is_main = is_free && compilation.symbols.get(def.name) == "main";
        if !executable && is_main {
            return Err("a dependency defines an executable entry".into());
        }
        if executable {
            if is_main {
                roots.push(root);
            }
            continue;
        }
        let exported = (is_free && def.visibility == Visibility::Public)
            || (inherent_methods.contains(&root.definition)
                && def.visibility == Visibility::Public)
            || trait_methods.contains(&root.definition);
        if exported {
            roots.push(root);
        }
    }
    Ok(roots)
}

fn impl_method_sets(program: &hir::Program) -> (BTreeSet<hir::DefId>, BTreeSet<hir::DefId>) {
    let mut inherent = BTreeSet::new();
    let mut trait_impl = BTreeSet::new();
    for implementation in &program.implementations {
        let target = if implementation.trait_ref.is_some() {
            &mut trait_impl
        } else {
            &mut inherent
        };
        target.extend(implementation.methods.iter().map(|m| m.implementation));
    }
    (inherent, trait_impl)
}

pub(super) fn bindings(
    compilation: &Compilation,
    program: &mono::Program,
    own: &[FileId],
    executable: bool,
    linkable: &BTreeSet<hir::DefId>,
) -> Result<UnitBindings, String> {
    let hir = &program.hir;
    let mut bindings = UnitBindings::default();
    for instance in &program.instances {
        if linkable.contains(&instance.key.definition) {
            continue;
        }
        let file = hir.definitions[instance.key.definition].span.file;
        if !own.contains(&file)
            && !compilation.stdlib_files.contains(&file)
            && !compilation.verified_modules.contains_key(&file)
        {
            return Err("an imported body needs whole-program native analysis".into());
        }
    }
    for root in &program.roots {
        let instance = &program.instances[root.0 as usize];
        let id = instance.key.definition;
        if !executable
            || crate::stdlib::reachability::image_entry(compilation, hir.definitions[id].span)
        {
            bindings.exports.insert(
                instance.definition,
                link_symbol(hir, &compilation.symbols, id)?,
            );
        }
    }
    let linked_instances: BTreeSet<hir::DefId> = program
        .instances
        .iter()
        .filter(|instance| linkable.contains(&instance.key.definition))
        .map(|instance| instance.definition)
        .collect();
    for &id in hir.modular.imported.keys() {
        if linked_instances.contains(&id) {
            continue;
        }
        if hir.definitions[id]
            .generic_parameter_kinds
            .iter()
            .all(|kind| *kind == GenericParamKind::Lifetime)
        {
            let identity = canonical_link_identity(hir, &compilation.symbols, id)
                .ok_or("imported definition has no stable link identity")?;
            bindings.imports.insert(id, symbol(&identity));
        }
    }
    Ok(bindings)
}

pub(super) fn symbol(name: &str) -> String {
    let digest = crate::external::digest::sha256(name.as_bytes()).to_string();
    format!("__cavo_link_{}", &digest[7..39])
}

pub(super) fn link_symbol(
    hir: &hir::Program,
    symbols: &Interner,
    id: hir::DefId,
) -> Result<String, String> {
    canonical_link_identity(hir, symbols, id)
        .map(|identity| symbol(&identity))
        .ok_or_else(|| "native boundary has no stable link identity".to_owned())
}
