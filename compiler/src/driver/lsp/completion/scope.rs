use super::{BTreeMap, CompletionName, Workspace};
use crate::driver::lsp::members::{Methods, Receiver};
use crate::{
    hir::{DefId, DefinitionKind, ModuleId, Program},
    sema::{ModuleLookup, QualifiedModules, path_member_owner, visible_from},
    source::{FileId, Span},
    symbol::{Interner, Symbol},
    syntax::ast::Visibility,
};

#[derive(Clone, Copy)]
enum Target {
    Module(QualifiedModules),
    Type(DefId),
    Shadowed,
}

pub(super) struct PathScope<'a> {
    workspace: &'a Workspace,
    program: &'a Program,
    lookup: &'a ModuleLookup,
    symbols: &'a Interner,
    requester: ModuleId,
    target: Option<Target>,
}

impl<'a> PathScope<'a> {
    pub(super) fn resolve(
        workspace: &'a Workspace,
        file: FileId,
        start: u32,
        qualifier: &str,
    ) -> Option<Self> {
        let navigation = workspace.compilation.navigation.as_ref()?;
        let program = workspace.program.as_ref()?;
        let requester = navigation.module(file)?;
        let mut scope = Self {
            workspace,
            program,
            lookup: &navigation.module_lookup,
            symbols: &workspace.compilation.symbols,
            requester,
            target: Some(Target::Module(QualifiedModules::single(requester))),
        };
        if !qualifier.is_empty() {
            // Package roots and dependency aliases have already been rewritten
            // in this source, including when the final identifier is unfinished.
            let span = workspace.mapped_span(file, start, start + qualifier.len() as u32)?;
            let canonical = workspace.compilation.sources.file(file).slice(span);
            scope.target = scope.qualify(canonical, span);
        }
        Some(scope)
    }

    fn qualify(&self, path: &str, span: Span) -> Option<Target> {
        let parts = path
            .split("::")
            .map(|part| self.symbols.lookup(part))
            .collect::<Option<Vec<_>>>()?;
        if let Some(module) =
            self.lookup
                .qualified(self.program, self.symbols, self.requester, &parts)
        {
            return Some(Target::Module(module));
        }
        if self.local_shadows(*parts.first()?, span) {
            return Some(Target::Shadowed);
        }
        self.type_owner(&parts).map(Target::Type)
    }

    fn local_shadows(&self, root: Symbol, span: Span) -> bool {
        let name = self.symbols.get(root);
        let (view, point) = self.workspace.view(span);
        view.compilation
            .navigation
            .as_ref()
            .is_some_and(|navigation| {
                navigation
                    .visible_locals(point)
                    .any(|local| view.compilation.symbols.get(local.name) == name)
            })
    }

    fn type_owner(&self, parts: &[Symbol]) -> Option<DefId> {
        let (&name, qualifier) = parts.split_last()?;
        let id = if qualifier.is_empty() {
            self.lookup.definition(self.requester, name).or_else(|| {
                let prelude = self.lookup.prelude(self.symbols)?;
                let id = self.lookup.definition(prelude, name)?;
                (self.program.definitions[id].visibility == Visibility::Public).then_some(id)
            })?
        } else {
            let module =
                self.lookup
                    .qualified(self.program, self.symbols, self.requester, qualifier)?;
            self.lookup
                .member(self.program, self.symbols, self.requester, module, name)?
        };
        let def = &self.program.definitions[id];
        (matches!(
            def.kind,
            DefinitionKind::Record
                | DefinitionKind::Union
                | DefinitionKind::Enum
                | DefinitionKind::TypeAlias
        ) && self.visible(def.visibility, def.module))
        .then_some(id)
    }

    pub(super) fn names(&self, bare: bool, prefix: &str) -> BTreeMap<&'a str, CompletionName> {
        let mut names = match self.target {
            Some(Target::Module(target)) => self.module_names(target, prefix),
            Some(Target::Type(owner)) => self.type_names(owner, prefix),
            _ => BTreeMap::new(),
        };
        if bare {
            for alias in self.lookup.aliases(self.requester) {
                let name = self.symbols.get(alias);
                if name.starts_with(prefix) {
                    names.entry(name).or_insert(CompletionName::Item(9));
                }
            }
        }
        names
    }

    fn module_names(
        &self,
        modules: QualifiedModules,
        prefix: &str,
    ) -> BTreeMap<&'a str, CompletionName> {
        std::iter::once(modules.primary)
            .chain(modules.fallback)
            .flat_map(|module| &self.program.modules[module].definitions)
            .filter_map(|&id| {
                let def = &self.program.definitions[id];
                let name = self.symbols.get(def.name);
                if !name.starts_with(prefix) || !self.visible(def.visibility, def.module) {
                    return None;
                }
                let matches = modules.fallback.is_none()
                    || self.lookup.member(
                        self.program,
                        self.symbols,
                        self.requester,
                        modules,
                        def.name,
                    ) == Some(id);
                matches.then(|| (name, CompletionName::Item(item_kind(def.kind))))
            })
            .collect()
    }

    fn type_names(&self, owner: DefId, prefix: &str) -> BTreeMap<&'a str, CompletionName> {
        let mut names = BTreeMap::new();
        let nominal = path_member_owner(self.program, owner);
        if let Some(enum_) = self
            .program
            .enums
            .iter()
            .find(|item| item.definition == nominal)
        {
            for &id in &enum_.variants {
                let def = &self.program.definitions[id];
                let name = self.symbols.get(def.name);
                if name.starts_with(prefix) && self.visible(def.visibility, def.module) {
                    names.insert(name, CompletionName::Item(20));
                }
            }
        }
        let receiver = Receiver::for_type(self.workspace, self.program, owner, self.requester);
        let Methods {
            selections,
            mut instantiated,
        } = receiver.methods(prefix);
        for selection in selections.values() {
            let name = self
                .symbols
                .get(self.program.definitions[selection.definition].name);
            names.entry(name).or_insert_with(|| {
                CompletionName::Method(receiver.method_label(selection, &mut instantiated))
            });
        }
        names
    }

    fn visible(&self, visibility: Visibility, owner: ModuleId) -> bool {
        visible_from(
            self.program,
            self.symbols,
            visibility,
            owner,
            self.requester,
        )
    }

    pub(super) fn has_target(&self) -> bool {
        self.target.is_some()
    }

    pub(super) fn has_qualifier(&self, name: &str) -> bool {
        self.symbols.lookup(name).is_some_and(|symbol| {
            self.lookup.has_alias(self.requester, symbol) || self.type_owner(&[symbol]).is_some()
        })
    }
}

fn item_kind(kind: DefinitionKind) -> u8 {
    match kind {
        DefinitionKind::Function => 3,
        DefinitionKind::Global => 6,
        DefinitionKind::Enum => 13,
        DefinitionKind::Trait => 8,
        DefinitionKind::Record | DefinitionKind::Union => 22,
        _ => 7,
    }
}
