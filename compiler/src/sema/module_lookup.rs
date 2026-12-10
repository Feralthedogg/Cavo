use crate::{
    hir::{DefId, DefinitionKind, ModuleId, Program},
    packages::package_qualifier,
    symbol::{Interner, Symbol},
    syntax::ast::Visibility,
    types::Ty,
};
use std::collections::HashMap;

#[derive(Debug, Default)]
pub(crate) struct ModuleLookup {
    pub(super) paths: HashMap<Vec<Symbol>, ModuleId>,
    pub(super) imports: Vec<HashMap<Symbol, ImportBinding>>,
    pub(super) names: Vec<HashMap<Symbol, DefId>>,
}

#[derive(Clone, Copy, Debug)]
pub(super) struct ImportBinding {
    pub(super) module: ModuleId,
    pub(super) explicit: bool,
}

#[derive(Clone, Copy)]
pub(crate) struct QualifiedModules {
    pub(crate) primary: ModuleId,
    pub(crate) fallback: Option<ModuleId>,
}

impl QualifiedModules {
    pub(crate) fn single(module: ModuleId) -> Self {
        Self {
            primary: module,
            fallback: None,
        }
    }
}

impl ModuleLookup {
    pub(crate) fn definition(&self, module: ModuleId, name: Symbol) -> Option<DefId> {
        self.names[module.0 as usize].get(&name).copied()
    }

    pub(crate) fn prelude(&self, symbols: &Interner) -> Option<ModuleId> {
        self.paths
            .get([symbols.lookup("std")?, symbols.lookup("prelude")?].as_slice())
            .copied()
    }

    pub(crate) fn aliases(&self, requester: ModuleId) -> impl Iterator<Item = Symbol> + '_ {
        self.imports[requester.0 as usize].keys().copied()
    }

    pub(crate) fn has_alias(&self, requester: ModuleId, name: Symbol) -> bool {
        self.imports[requester.0 as usize].contains_key(&name)
    }

    pub(crate) fn qualified(
        &self,
        program: &Program,
        symbols: &Interner,
        requester: ModuleId,
        path: &[Symbol],
    ) -> Option<QualifiedModules> {
        if let Some(&module) = self.paths.get(path) {
            return Some(QualifiedModules::single(module));
        }
        let (&root, tail) = path.split_first()?;
        if let Some(package) = package_qualifier(symbols.get(root)) {
            return self.package_modules(program, symbols, requester, package, tail);
        }
        let imported = self.imports[requester.0 as usize].get(&root)?.module;
        self.imported_path(program, imported, tail)
            .map(QualifiedModules::single)
    }

    fn package_modules(
        &self,
        program: &Program,
        symbols: &Interner,
        requester: ModuleId,
        (namespace, shorthand): (&str, &str),
        tail: &[Symbol],
    ) -> Option<QualifiedModules> {
        let direct = symbols
            .lookup(namespace)
            .and_then(|root| self.path_with_prefix(&[root], tail));
        let imported = symbols
            .lookup(shorthand)
            .and_then(|name| self.imports[requester.0 as usize].get(&name))
            .filter(|binding| binding.explicit)
            .and_then(|binding| self.imported_path(program, binding.module, tail));
        let primary = direct.or(imported)?;
        Some(QualifiedModules {
            primary,
            fallback: direct.and(imported).filter(|&module| module != primary),
        })
    }

    pub(crate) fn member(
        &self,
        program: &Program,
        symbols: &Interner,
        requester: ModuleId,
        modules: QualifiedModules,
        name: Symbol,
    ) -> Option<DefId> {
        let direct = self.definition(modules.primary, name);
        let Some(imported) = modules
            .fallback
            .and_then(|module| self.definition(module, name))
        else {
            return direct;
        };
        // Compact dependency interfaces may omit private definitions. A private
        // package member must not shadow a declaration from an explicit import.
        direct
            .filter(|&id| {
                let def = &program.definitions[id];
                visible_from(program, symbols, def.visibility, def.module, requester)
            })
            .or(Some(imported))
    }

    fn imported_path(
        &self,
        program: &Program,
        imported: ModuleId,
        tail: &[Symbol],
    ) -> Option<ModuleId> {
        if tail.is_empty() {
            return Some(imported);
        }
        self.path_with_prefix(&program.modules[imported].path, tail)
    }

    fn path_with_prefix(&self, prefix: &[Symbol], tail: &[Symbol]) -> Option<ModuleId> {
        if tail.is_empty() {
            return self.paths.get(prefix).copied();
        }
        let mut expanded = Vec::with_capacity(prefix.len() + tail.len());
        expanded.extend_from_slice(prefix);
        expanded.extend_from_slice(tail);
        self.paths.get(&expanded).copied()
    }
}

pub(crate) fn path_member_owner(program: &Program, definition: DefId) -> DefId {
    let declaration = &program.definitions[definition];
    if declaration.kind == DefinitionKind::TypeAlias
        && declaration.generic_parameter_kinds.is_empty()
        && let Ty::Named {
            definition: nominal,
            arguments,
        } = program.types.get(declaration.ty)
        && arguments.is_empty()
    {
        return *nominal;
    }
    definition
}

pub(crate) fn visible_from(
    program: &Program,
    symbols: &Interner,
    visibility: Visibility,
    owner: ModuleId,
    requester: ModuleId,
) -> bool {
    use super::package_identity;
    match visibility {
        Visibility::Private => owner == requester,
        Visibility::Public => true,
        Visibility::Package => {
            package_identity(program, symbols, owner)
                == package_identity(program, symbols, requester)
        }
    }
}
