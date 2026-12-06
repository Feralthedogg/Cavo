use crate::{
    hir::{DefId, DefinitionKind, ModuleId, Program},
    symbol::{Interner, Symbol},
    syntax::ast::Visibility,
    types::Ty,
};
use std::collections::HashMap;

#[derive(Debug, Default)]
pub(crate) struct ModuleLookup {
    pub(super) paths: HashMap<Vec<Symbol>, ModuleId>,
    pub(super) imports: Vec<HashMap<Symbol, ModuleId>>,
    pub(super) names: Vec<HashMap<Symbol, DefId>>,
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

    pub(crate) fn aliases(&self, requester: ModuleId) -> &HashMap<Symbol, ModuleId> {
        &self.imports[requester.0 as usize]
    }

    pub(crate) fn qualified(
        &self,
        program: &Program,
        requester: ModuleId,
        path: &[Symbol],
    ) -> Option<ModuleId> {
        if let Some(&module) = self.paths.get(path) {
            return Some(module);
        }
        let (root, tail) = path.split_first()?;
        let imported = *self.aliases(requester).get(root)?;
        if tail.is_empty() {
            return Some(imported);
        }
        let mut expanded = program.modules[imported].path.clone();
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
