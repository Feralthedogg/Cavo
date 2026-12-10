mod body;
mod body_scope;
mod callable_bounds;
mod callable_effects;
mod const_generics;
mod constants;
mod effect_arguments;
mod layout;
mod literal;
pub(crate) use literal::decode_format_text;
mod moves;
mod names;
mod visibility;
mod where_clause;
pub(crate) use moves::suggest_copy;
pub(crate) use moves::validate as validate_moves;
mod atomic;
mod attributes;
mod bitfields;
mod cell;
mod channel;
mod contracts;
mod derive;
mod discriminants;
mod effect_aliases;
mod locks;
mod owned;
mod select;
mod shared;
mod supervised;
mod task_local;
mod tasks;
mod traits;
mod vector;
pub(crate) use discriminants::enum_discriminants;
pub(crate) use traits::validate_destructors;

use crate::{
    compilation::Cancelled,
    diagnostic::{Diagnostic, report},
    hir::{self, DefId, DefinitionKind as D, ModuleId, properties::Structural},
    source::{SourceMap, Span},
    symbol::{Interner, Symbol},
    syntax::ast::{self, Ast, GenericParam, ItemKind, Name, TypeKind, Visibility},
    types::{Region, Ty, TyId, TypeContext},
};
use std::{
    collections::{BTreeSet, HashMap, HashSet},
    rc::Rc,
    sync::atomic::AtomicBool,
};

struct LoopState {
    first_local: usize,
    has_break: bool,
}

impl LoopState {
    fn new(first_local: usize) -> Self {
        Self {
            first_local,
            has_break: false,
        }
    }
}

fn package_identity(
    program: &hir::Program,
    symbols: &Interner,
    module: ModuleId,
) -> Option<Symbol> {
    program.modules[module]
        .path
        .first()
        .copied()
        .filter(|name| symbols.get(*name).starts_with("__cavo_pkg_"))
}

pub fn check(
    ast: &Ast,
    sources: &SourceMap,
    symbols: &Interner,
    diagnostics: &mut Vec<Diagnostic>,
) -> hir::Program {
    check_with_modules(
        ast,
        sources,
        symbols,
        diagnostics,
        ModuleProviders {
            verified: &Default::default(),
            bundled: &Default::default(),
            omit_bundled_bodies: false,
            native_function_roots: None,
            editor_bodies: None,
            editor_types: None,
            cancel: None,
            navigation: None,
            warnings: None,
        },
        &Default::default(),
        false,
    )
    .expect("ordinary semantic checking has no cancellation signal")
}

pub(crate) struct ModuleProviders<'a> {
    pub verified: &'a std::collections::BTreeMap<
        crate::source::FileId,
        crate::modular::capsule::VerifiedImport,
    >,
    pub bundled: &'a std::collections::BTreeSet<crate::source::FileId>,
    pub omit_bundled_bodies: bool,
    pub native_function_roots: Option<&'a std::collections::HashSet<Span>>,
    pub editor_bodies: Option<&'a HashSet<Span>>,
    pub editor_types: Option<TypeContext>,
    pub cancel: Option<&'a AtomicBool>,
    pub navigation: Option<&'a mut Navigation>,
    pub warnings: Option<&'a mut Vec<Diagnostic>>,
}

mod module_lookup;
mod navigation;
use module_lookup::ImportBinding;
pub(crate) use module_lookup::{ModuleLookup, QualifiedModules, path_member_owner, visible_from};
pub(crate) use navigation::{FieldShorthand, LocalReference, Navigation};

pub(crate) fn check_with_modules(
    ast: &Ast,
    sources: &SourceMap,
    symbols: &Interner,
    diagnostics: &mut Vec<Diagnostic>,
    providers: ModuleProviders<'_>,
    derives: &crate::derive::Expansion,
    capture_interface_effects: bool,
) -> Result<hir::Program, Cancelled> {
    Cancelled::checkpoint(providers.cancel)?;
    let mut context = Context::new(ast, sources, symbols, diagnostics, &providers);
    if let Some(types) = providers.editor_types {
        context.program.types = types;
    }
    context.navigation = providers.navigation;
    context.warnings = providers.warnings;
    if let Some(navigation) = &mut context.navigation {
        navigation.clear_resolution();
    }
    if capture_interface_effects {
        context.program.modular.interface_effects = Some(Default::default());
    }
    if !context.resolve_declarations(providers.bundled, derives) {
        return Ok(context.finish());
    }
    // Body checks can now depend on the complete Drop declarations.
    context.drop_effect_cursor = Some(0);
    Cancelled::checkpoint(providers.cancel)?;
    context.index_method_receivers();
    if let Some(bodies) = providers.editor_bodies {
        context.check_editor_bodies(bodies);
        return Ok(context.finish());
    } else if let Some(roots) = providers.native_function_roots {
        context.check_native_bodies(roots);
    } else {
        context.check_bodies(
            providers.omit_bundled_bodies.then_some(providers.bundled),
            providers.cancel,
        )?;
    }
    Cancelled::checkpoint(providers.cancel)?;
    context.validate_trait_contracts();
    tasks::validate_callable_identities(&mut context);
    tasks::validate_escapes(&mut context);
    context.check_instantiated_assertions();
    Ok(context.finish())
}

struct Context<'a> {
    navigation: Option<&'a mut Navigation>,
    bundled: &'a BTreeSet<crate::source::FileId>,
    verified_modules: &'a std::collections::BTreeMap<
        crate::source::FileId,
        crate::modular::capsule::VerifiedImport,
    >,
    ast: &'a Ast,
    sources: &'a SourceMap,
    symbols: &'a Interner,
    diagnostics: &'a mut Vec<Diagnostic>,
    warnings: Option<&'a mut Vec<Diagnostic>>,
    unresolved_names: HashMap<(ModuleId, Vec<Symbol>), UnknownName>,
    program: hir::Program,
    module_lookup: ModuleLookup,
    item_definitions: Vec<Option<DefId>>,
    item_modules: Vec<Option<ModuleId>>,
    generics: HashMap<DefId, Vec<Symbol>>,
    const_parameter_types: HashMap<(DefId, u32), ast::TypeId>,
    constant_assertions: HashSet<(DefId, crate::types::ConstId, Span)>,
    variants: HashMap<(DefId, Symbol), DefId>,
    record_indices: Vec<Option<usize>>,
    aliases: Vec<AliasState>,
    alias_depth: usize,
    type_depth: usize,
    region_binders: Vec<Vec<Symbol>>,
    result_item: Option<DefId>,
    option_item: Option<DefId>,
    constant_queries: constants::Queries,
    trait_state: traits::State,
    debug_plan: Option<DefId>,
    partial_eq: Option<DefId>,
    structural_cache: Option<Rc<Structural>>,
    drop_effect_cursor: Option<usize>,
    copy_cache: HashMap<TyId, bool>,
}

#[derive(Clone, Copy)]
struct UnknownName {
    diagnostic: usize,
    span: Span,
}

impl<'a> Context<'a> {
    fn new(
        ast: &'a Ast,
        sources: &'a SourceMap,
        symbols: &'a Interner,
        diagnostics: &'a mut Vec<Diagnostic>,
        providers: &ModuleProviders<'a>,
    ) -> Self {
        Self {
            navigation: None,
            bundled: providers.bundled,
            verified_modules: providers.verified,
            ast,
            sources,
            symbols,
            diagnostics,
            warnings: None,
            unresolved_names: HashMap::new(),
            program: hir::Program {
                cell: None,
                thread_executor: None,
                local_spawner: None,
                supervisor: None,
                observation: None,
                local_key: None,
                select_op: None,
                select_result: None,
                sender: None,
                receiver: None,
                mutex: None,
                mutex_guard: None,
                condvar: None,
                arc: None,
                weak: None,
                atomic: None,
                atomic_ordering: None,
                owned: None,
                vector: None,
                owned_string: None,
                option: None,
                modular: crate::modular::Declarations::default(),
                tasks: crate::tasks::Declarations::default(),
                contracts: crate::contracts::Declarations::default(),
                constants: crate::ctfe::Program::default(),
                stage: hir::ValidationStage::Types,
                modules: Vec::new(),
                definitions: Vec::new(),
                types: TypeContext::new(),
                records: Vec::new(),
                enums: Vec::new(),
                functions: Vec::new(),
                closures: Vec::new(),
                traits: Vec::new(),
                associated: Default::default(),
                specialized_drops: Default::default(),
                obligations: Default::default(),
                implementations: Default::default(),
                vtables: Vec::new(),
            },
            module_lookup: ModuleLookup::default(),
            item_definitions: vec![None; ast.items.len()],
            item_modules: vec![None; ast.items.len()],
            generics: HashMap::new(),
            const_parameter_types: HashMap::new(),
            constant_assertions: HashSet::new(),
            variants: HashMap::new(),
            record_indices: Vec::new(),
            aliases: Vec::new(),
            alias_depth: 0,
            type_depth: 0,
            region_binders: Vec::new(),
            result_item: None,
            option_item: None,
            constant_queries: constants::Queries::default(),
            trait_state: traits::State::default(),
            debug_plan: None,
            partial_eq: None,
            structural_cache: None,
            drop_effect_cursor: None,
            copy_cache: HashMap::new(),
        }
    }

    fn structural(&mut self) -> Rc<Structural> {
        if let Some(cached) = &self.structural_cache
            && cached.covers(&self.program)
        {
            return Rc::clone(cached);
        }
        let updated = match self.structural_cache.take().map(Rc::try_unwrap) {
            Some(Ok(mut properties)) => {
                properties.sync(&mut self.program);
                Rc::new(properties)
            }
            _ => Rc::new(Structural::compute(&mut self.program)),
        };
        self.structural_cache = Some(Rc::clone(&updated));
        updated
    }

    fn is_copy(&mut self, ty: TyId) -> bool {
        if let Some(&copy) = self.copy_cache.get(&ty) {
            return copy;
        }
        let copy = hir::traits::is_copy(&mut self.program, ty);
        self.copy_cache.insert(ty, copy);
        copy
    }
}

#[derive(Clone, Copy)]
enum AliasState {
    NotAlias,
    Unresolved(ast::TypeId),
    Resolving,
    Resolved(TyId),
}

impl Context<'_> {
    fn resolve_declarations(
        &mut self,
        bundled: &BTreeSet<crate::source::FileId>,
        derives: &crate::derive::Expansion,
    ) -> bool {
        self.check_source_names();
        if !self.diagnostics.is_empty() {
            return false;
        }
        self.collect();
        if !self.resolve_effect_aliases() {
            return false;
        }
        self.collect_trait_members();
        self.record_indices
            .resize(self.program.definitions.len(), None);
        self.prepare_implementations();
        self.prepare_associated_types();
        self.signatures();
        self.register_task_roles();
        self.register_owned_role();
        self.register_vector_role();
        self.register_owned_string_role();
        self.register_atomic_roles();
        self.register_cell_role();
        self.register_shared_roles();
        self.register_lock_roles();
        self.register_channel_roles();
        self.register_local_key();
        self.register_supervised();
        self.result_item = body::result_item(self);
        self.option_item = body::option_item(self);
        self.program.tasks.result = self.result_item;
        self.program.option = self.option_item;
        self.register_select_roles();
        self.register_contract_roles(bundled);
        self.validate_task_intrinsics();
        self.validate_owned_intrinsics();
        self.validate_vector_intrinsics();
        self.check_constant_declarations();
        self.check_attribute_constants();
        self.check_enum_discriminants();
        self.validate_implementations();
        self.validate_local_snapshots();
        self.validate_cell_cleanup();
        self.validate_shared_cleanup();
        self.validate_lock_cleanup();
        self.validate_channel_cleanup();
        self.check_api_visibility();
        self.validate_debug_implementations(derives);
        self.bind_core_derives(derives);
        self.register_modular_contracts();
        self.bind_callable_contracts();
        self.bind_verified_modules();
        self.record_cycles();
        self.enable_layout_constants();
        self.check_assert_declarations();
        true
    }

    fn check_bodies(
        &mut self,
        omitted: Option<&BTreeSet<crate::source::FileId>>,
        cancel: Option<&AtomicBool>,
    ) -> Result<(), Cancelled> {
        let ast = self.ast;
        for (index, item) in ast.items.iter().enumerate() {
            if omitted.is_some_and(|files| files.contains(&item.span.file)) {
                continue;
            }
            Cancelled::checkpoint(cancel)?;
            self.check_item_body(index);
        }
        Ok(())
    }

    fn check_editor_bodies(&mut self, edited: &HashSet<Span>) {
        for (index, item) in self.ast.items.iter().enumerate() {
            // Const evaluation and contract lookup may need these bodies even
            // when checking a subset of ordinary functions.
            if item.name.is_some_and(|name| edited.contains(&name.span))
                || matches!(&item.kind, ItemKind::Function(f) if f.constant)
                || matches!(item.kind, ItemKind::Contract { .. })
            {
                self.check_item_body(index);
            }
        }
    }

    fn check_item_body(&mut self, index: usize) {
        let item = &self.ast.items[index];
        let (Some(definition), Some(module)) =
            (self.item_definitions[index], self.item_modules[index])
        else {
            return;
        };
        match &item.kind {
            ItemKind::Function(function) => {
                if let Some(body) = &function.body {
                    let checked = body::check_function(self, module, definition, function, body);
                    self.program.functions.push(checked);
                } else {
                    body::check_signature(self, module, definition, function, item.span);
                }
            }
            ItemKind::Contract {
                parameters,
                requirements,
                ..
            } => {
                let checked = body::check_predicate(
                    self,
                    module,
                    definition,
                    parameters,
                    requirements,
                    item.span,
                );
                self.program
                    .contracts
                    .predicates
                    .get_mut(&definition)
                    .expect("registered predicate")
                    .body = Some(checked);
            }
            _ => {}
        }
    }

    fn error(&mut self, code: &'static str, message: impl Into<String>, span: Span) {
        report(self.diagnostics, Diagnostic::error(code, message, span));
    }
    fn unsupported(&mut self, feature: &str, span: Span) {
        self.error(
            "E-FRONTEND-STAGE",
            format!(
                "{feature} is parsed but its semantic pass is not implemented in this foundation"
            ),
            span,
        );
    }
    fn definition(&self, id: DefId) -> &hir::Definition {
        &self.program.definitions[id]
    }
    fn finish(self) -> hir::Program {
        if let Some(navigation) = self.navigation {
            navigation.module_lookup = self.module_lookup;
        }
        self.program
    }

    fn collect(&mut self) {
        let ast = self.ast;
        let mut module_ids = Vec::new();
        for module in &ast.modules {
            let path: Vec<_> = if module.name.is_empty() {
                vec![
                    self.symbols
                        .lookup("main")
                        .expect("parser interns the standalone module name"),
                ]
            } else {
                module.name.iter().map(|name| name.symbol).collect()
            };
            let id = if let Some(&id) = self.module_lookup.paths.get(&path) {
                id
            } else {
                let id = ModuleId(self.program.modules.len() as u32);
                self.program.modules.push(hir::Module {
                    path: path.clone(),
                    definitions: Vec::new(),
                });
                self.module_lookup.names.push(HashMap::new());
                self.module_lookup.imports.push(HashMap::new());
                self.module_lookup.paths.insert(path, id);
                id
            };
            if let Some(navigation) = &mut self.navigation {
                navigation.record_module(module.file, id);
            }
            module_ids.push(id);
            for &item in &module.items {
                self.collect_item(item, id, None);
            }
        }
        for (module, &id) in ast.modules.iter().zip(&module_ids) {
            for import in &module.imports {
                let path: Vec<_> = import.path.iter().map(|name| name.symbol).collect();
                if let Some(&target) = self.module_lookup.paths.get(&path) {
                    if let Some(last) = path.last()
                        && self.module_lookup.imports[id.0 as usize]
                            .insert(
                                *last,
                                ImportBinding {
                                    module: target,
                                    explicit: true,
                                },
                            )
                            .is_some()
                    {
                        self.error("E-NAME-DUPLICATE", "duplicate import alias", import.span);
                    }
                } else {
                    self.error(
                        "E-NAME-MODULE",
                        format!(
                            "module '{}' was not supplied to the frontend",
                            self.path_name(&import.path)
                        ),
                        import.span,
                    );
                }
            }
        }
        self.collect_std_imports();
    }

    fn collect_std_imports(&mut self) {
        let Some(std) = self.symbols.lookup("std") else {
            return;
        };
        let aliases: Vec<_> = self
            .program
            .modules
            .iter()
            .enumerate()
            .filter_map(|(index, module)| match module.path.as_slice() {
                [root, name] if *root == std && self.symbols.get(*name) != "prelude" => {
                    Some((*name, ModuleId(index as u32)))
                }
                _ => None,
            })
            .collect();
        for imports in &mut self.module_lookup.imports {
            for &(name, module) in &aliases {
                imports.entry(name).or_insert(ImportBinding {
                    module,
                    explicit: false,
                });
            }
        }
    }
    fn collect_item(&mut self, item_id: ast::ItemId, module: ModuleId, foreign_abi: Option<&str>) {
        let ast = self.ast;
        let item = ast.item(item_id);
        self.item_modules[item_id.0 as usize] = Some(module);
        if let ItemKind::Extern { abi, items } = &item.kind {
            let value = self.sources.file(item.span.file).slice(ast.expr(*abi).span);
            let abi = literal::decode_quoted(value).unwrap_or_default();
            if abi != "C" {
                self.error("E-ABI-001", "only extern \"C\" is supported", item.span);
            }
            for &child in items {
                self.collect_item(child, module, Some(&abi));
            }
            return;
        }
        if matches!(item.kind, ItemKind::Impl { .. }) {
            self.collect_implementation(item_id, module);
            return;
        }
        let Some(name) = item.name else {
            return;
        };
        if let Some(previous) = self.module_lookup.definition(module, name.symbol) {
            report(
                self.diagnostics,
                Diagnostic::error(
                    "E-NAME-DUPLICATE",
                    format!("duplicate definition '{}'", self.symbols.get(name.symbol)),
                    name.span,
                )
                .label(self.definition(previous).span, "first definition"),
            );
            return;
        }
        if self
            .program
            .types
            .builtin(self.symbols.get(name.symbol))
            .is_some()
            || self.symbols.get(name.symbol) == "ptr"
        {
            self.error(
                "E-NAME-RESERVED",
                "a definition cannot shadow a primitive type",
                name.span,
            );
        }
        let kind = match item.kind {
            ItemKind::Function(_) => D::Function,
            ItemKind::TypeAlias { .. } => D::TypeAlias,
            ItemKind::EffectAlias(_) => D::EffectAlias,
            ItemKind::Record { union: false, .. } => D::Record,
            ItemKind::Record { union: true, .. } => D::Union,
            ItemKind::Enum { .. } => D::Enum,
            ItemKind::Trait { .. } => D::Trait,
            ItemKind::Contract { .. } => D::Contract,
            ItemKind::Global(_) => D::Global,
            // Assertions create no value/type definition; their module is
            // retained above for the dedicated constant-assertion phase.
            ItemKind::StaticAssert(_) => return,
            ItemKind::Extern { .. } | ItemKind::Impl { .. } | ItemKind::AssociatedType(_) => {
                unreachable!()
            }
        };
        let definition = self.add_definition(name, module, kind, item.visibility, foreign_abi);
        if let ItemKind::Function(function) = &item.kind {
            self.program.definitions[definition].const_origin =
                function.constant.then_some(definition);
            self.program.definitions[definition].declaration_clauses = function
                .clauses
                .iter()
                .map(|c| (c.kind, self.ast.expr(c.predicate).span))
                .collect();
        }
        self.program.definitions[definition].attributes = item
            .attributes
            .iter()
            .map(|attribute| hir::Attribute {
                constant: None,
                name: attribute.name.symbol,
                arguments: attribute.arguments.clone(),
                span: attribute.span,
            })
            .collect();
        self.module_lookup.names[module.0 as usize].insert(name.symbol, definition);
        self.program.modules[module].definitions.push(definition);
        self.item_definitions[item_id.0 as usize] = Some(definition);
        if let ItemKind::TypeAlias { target, .. } = item.kind {
            self.aliases[definition.0 as usize] = AliasState::Unresolved(target);
        }
        let generics = match &item.kind {
            ItemKind::Function(f) => &f.generics,
            ItemKind::TypeAlias { generics, .. }
            | ItemKind::Record { generics, .. }
            | ItemKind::Enum { generics, .. }
            | ItemKind::Trait { generics, .. }
            | ItemKind::Contract { generics, .. } => generics,
            _ => return,
        };
        self.collect_generic_parameters(definition, generics, true);
        if self.definition(definition).lifetime_parameters.len() > 64 {
            self.error(
                "E-REGION-LIMIT",
                "a declaration exceeds the lifetime parameter limit",
                item.span,
            );
        }
        if let ItemKind::Enum { variants, .. } = &item.kind {
            let mut children = Vec::new();
            for (index, variant) in variants.iter().enumerate() {
                if self
                    .variants
                    .contains_key(&(definition, variant.name.symbol))
                {
                    self.error(
                        "E-NAME-DUPLICATE",
                        "duplicate enum variant",
                        variant.name.span,
                    );
                    continue;
                }
                let child = self.add_definition(
                    variant.name,
                    module,
                    D::Variant {
                        parent: definition,
                        index: index as u32,
                    },
                    item.visibility,
                    None,
                );
                self.variants
                    .insert((definition, variant.name.symbol), child);
                children.push(child);
            }
            self.program.enums.push(hir::Enum {
                definition,
                named_fields: children
                    .iter()
                    .map(|id| {
                        let D::Variant { index, .. } = self.definition(*id).kind else {
                            unreachable!()
                        };
                        variants[index as usize]
                            .named_fields
                            .as_ref()
                            .map(|fields| fields.iter().map(|f| f.name.symbol).collect())
                    })
                    .collect(),
                discriminants: (0..children.len())
                    .map(|index| self.program.types.const_value(index as u64))
                    .collect(),
                variants: children,
            });
        }
    }
    fn add_definition(
        &mut self,
        name: Name,
        module: ModuleId,
        kind: D,
        visibility: Visibility,
        foreign: Option<&str>,
    ) -> DefId {
        let id = DefId(self.program.definitions.len() as u32);
        self.program.definitions.push(hir::Definition {
            const_origin: None,
            name: name.symbol,
            module,
            visibility,
            kind,
            ty: TyId::ERROR,
            span: name.span,
            attributes: Vec::new(),
            foreign_abi: foreign.map(str::to_owned),
            c_variadic: false,
            lifetime_parameters: Vec::new(),
            type_parameter_count: 0,
            generic_parameter_kinds: Vec::new(),
            declaration_clauses: Vec::new(),
            bounds: Vec::new(),
        });
        self.aliases.push(AliasState::NotAlias);
        id
    }
    fn signatures(&mut self) {
        let ast = self.ast;
        for (index, item) in ast.items.iter().enumerate() {
            let (Some(definition), Some(module)) =
                (self.item_definitions[index], self.item_modules[index])
            else {
                continue;
            };
            let parameters = self.parameters(definition);
            self.validate_const_parameters(definition);
            match &item.kind {
                ItemKind::TypeAlias { .. } => {
                    self.resolve_alias(definition, item.span);
                }
                ItemKind::Function(function) => {
                    let args = function
                        .parameters
                        .iter()
                        .map(|p| {
                            let ty = self.resolve_type(p.ty, module, definition, &parameters);
                            if ty == TyId::VOID && self.definition(definition).foreign_abi.is_some()
                            {
                                self.error(
                                    "E-C-ABI-VOID",
                                    "C ABI void is a return type, not a parameter value type",
                                    p.name.span,
                                );
                            }
                            if ty == TyId::STR
                                || matches!(
                                    self.program.types.get(ty),
                                    Ty::Slice(_) | Ty::Dynamic { .. }
                                )
                            {
                                self.error(
                                    "E-TYPE-SIZED",
                                    "parameters require a sized value type",
                                    p.name.span,
                                );
                            }
                            ty
                        })
                        .collect();
                    let result =
                        self.resolve_type(function.result, module, definition, &parameters);
                    if result == TyId::STR
                        || matches!(
                            self.program.types.get(result),
                            Ty::Slice(_) | Ty::Dynamic { .. }
                        )
                    {
                        self.error("E-TYPE-SIZED", "return type must be sized", item.span);
                    }
                    let ty = self.program.types.intern(Ty::Function {
                        effects: Default::default(),
                        parameters: args,
                        result,
                    });
                    self.program.definitions[definition].ty = ty;
                    if function.variadic {
                        if self.definition(definition).foreign_abi.as_deref() != Some("C")
                            || function.body.is_some()
                            || function.parameters.is_empty()
                        {
                            self.error("E-C-ABI-VARIADIC", "variadic declarations require an extern C prototype and at least one fixed parameter", item.span);
                        } else {
                            self.program.definitions[definition].c_variadic = true;
                        }
                    }
                }
                ItemKind::Record { union, fields, .. } => {
                    let args = self.parameter_arguments(definition);
                    let ty = self.program.types.intern(Ty::Named {
                        definition,
                        arguments: args,
                    });
                    self.program.definitions[definition].ty = ty;
                    let mut names = HashSet::new();
                    let mut checked = fields
                        .iter()
                        .map(|field| {
                            if !names.insert(field.name.symbol) {
                                self.error("E-NAME-DUPLICATE", "duplicate field", field.name.span);
                            }
                            let ty = self.resolve_type(field.ty, module, definition, &parameters);
                            if ty == TyId::STR
                                || matches!(
                                    self.program.types.get(ty),
                                    Ty::Slice(_) | Ty::Dynamic { .. }
                                )
                            {
                                self.error(
                                    "E-TYPE-SIZED",
                                    "fields must have a sized value type",
                                    field.name.span,
                                );
                            }
                            hir::Field {
                                name: field.name.symbol,
                                ty,
                                visibility: field.visibility,
                                span: field.name.span,
                            }
                        })
                        .collect();
                    let bitfield = self.bitfield(definition, item, fields, &mut checked);
                    self.record_indices[definition.0 as usize] = Some(self.program.records.len());
                    self.program.records.push(hir::Record {
                        definition,
                        parameters: self.generics.get(&definition).cloned().unwrap_or_default(),
                        fields: checked,
                        bitfield,
                    });
                    let _ = union; // Field accesses are checked in the contract domain.
                }
                ItemKind::Enum { variants, .. } => {
                    let args = self.parameter_arguments(definition);
                    let result = self.program.types.intern(Ty::Named {
                        definition,
                        arguments: args,
                    });
                    self.program.definitions[definition].ty = result;
                    for variant in variants {
                        let Some(&child) = self.variants.get(&(definition, variant.name.symbol))
                        else {
                            continue;
                        };
                        let fields = self.enum_payload_types(
                            variant,
                            const_generics::TypeScope {
                                module,
                                owner: definition,
                                parameters: &parameters,
                            },
                        );
                        if let (Some(navigation), Some(named)) =
                            (&mut self.navigation, &variant.named_fields)
                        {
                            navigation.declare_variant_fields(
                                child,
                                named
                                    .iter()
                                    .zip(&fields)
                                    .map(|(field, &ty)| (field.name.span, ty)),
                            );
                        }
                        let ty = if fields.is_empty() && variant.named_fields.is_none() {
                            result
                        } else {
                            self.program.types.intern(Ty::Function {
                                effects: Default::default(),
                                parameters: fields,
                                result,
                            })
                        };
                        self.program.definitions[child].ty = ty;
                    }
                }
                ItemKind::Trait { .. } => self.program.definitions[definition].ty = TyId::VOID,
                ItemKind::Contract { parameters, .. } => {
                    self.contract_signature(definition, parameters)
                }
                ItemKind::Global(_) => {
                    if let Err(error) = self.declared_constant_type(definition) {
                        self.report_constant(error);
                    }
                }
                _ => {}
            }
        }
    }
    fn resolve_alias(&mut self, definition: DefId, span: Span) -> TyId {
        let target = match self.aliases[definition.0 as usize] {
            AliasState::Resolved(ty) => return ty,
            AliasState::Resolving => {
                report(
                    self.diagnostics,
                    Diagnostic::error(
                        "E-TYPE-ALIAS-CYCLE",
                        "type alias expansion is recursive",
                        span,
                    )
                    .label(self.definition(definition).span, "alias being expanded"),
                );
                return TyId::ERROR;
            }
            AliasState::Unresolved(target) => target,
            AliasState::NotAlias => unreachable!("only aliases have expansion templates"),
        };
        if self.alias_depth >= 128 {
            self.error(
                "E-TYPE-DEPTH",
                "type alias dependencies exceed 128 levels",
                span,
            );
            return TyId::ERROR;
        }
        self.aliases[definition.0 as usize] = AliasState::Resolving;
        self.alias_depth += 1;
        let parameters = self.parameters(definition);
        // Alias templates are resolved in their declaration scope, even when a
        // forward use occurs inside a callable's lifetime binder.
        let caller_binders = std::mem::take(&mut self.region_binders);
        let mut ty = self.resolve_type(
            target,
            self.definition(definition).module,
            definition,
            &parameters,
        );
        self.region_binders = caller_binders;
        self.alias_depth -= 1;
        if self.program.types.nesting(ty) > 128 {
            self.error(
                "E-TYPE-ALIAS-LIMIT",
                "expanded alias type exceeds 128 levels",
                span,
            );
            ty = TyId::ERROR;
        }
        self.aliases[definition.0 as usize] = AliasState::Resolved(ty);
        self.program.definitions[definition].ty = ty;
        ty
    }
    fn resolve_type(
        &mut self,
        id: ast::TypeId,
        module: ModuleId,
        owner: DefId,
        parameters: &HashMap<Symbol, TyId>,
    ) -> TyId {
        self.resolve_type_with_bindings(
            id,
            module,
            owner,
            parameters,
            &constants::ConstBindings::new(),
        )
    }
    fn resolve_type_with_bindings(
        &mut self,
        id: ast::TypeId,
        module: ModuleId,
        owner: DefId,
        parameters: &HashMap<Symbol, TyId>,
        bindings: &constants::ConstBindings,
    ) -> TyId {
        if self.type_depth >= 128 {
            self.error(
                "E-TYPE-DEPTH",
                "type resolution nesting exceeds 128 levels",
                self.ast.ty(id).span,
            );
            return TyId::ERROR;
        }
        self.type_depth += 1;
        let ty = self.resolve_type_inner(id, module, owner, parameters, bindings);
        self.type_depth -= 1;
        let ty = self
            .program
            .types
            .close_callable_elision(ty)
            .unwrap_or_else(|| {
                self.error(
                    "E-REGION-LIMIT",
                    "callable lifetime closure exceeds its resource limit",
                    self.ast.ty(id).span,
                );
                TyId::ERROR
            });
        if self.type_depth == 0 {
            self.prepare_drop_effects();
        }
        ty
    }
    fn resolve_type_inner(
        &mut self,
        id: ast::TypeId,
        module: ModuleId,
        owner: DefId,
        parameters: &HashMap<Symbol, TyId>,
        bindings: &constants::ConstBindings,
    ) -> TyId {
        let ast = self.ast;
        let node = ast.ty(id);
        let ty = match &node.kind {
            TypeKind::CallableBound { .. } => {
                self.error(
                    "E-TYPE-CALLABLE-BOUND",
                    "Fn, FnMut and FnOnce signatures belong in generic bounds",
                    node.span,
                );
                return TyId::ERROR;
            }
            TypeKind::Path { path, arguments } => {
                return self.resolve_path_type(
                    path,
                    arguments,
                    const_generics::TypeScope {
                        module,
                        owner,
                        parameters,
                    },
                    bindings,
                    node.span,
                );
            }
            TypeKind::Reference {
                lifetime,
                mutable,
                inner,
            } => {
                let region = match lifetime {
                    Some(name) if self.symbols.get(name.symbol) == "static" => Region::Static,
                    Some(name) => {
                        if let Some((depth, index)) =
                            self.region_binders.iter().rev().enumerate().find_map(
                                |(depth, names)| {
                                    names
                                        .iter()
                                        .position(|&n| n == name.symbol)
                                        .map(|index| (depth, index))
                                },
                            )
                        {
                            let inner = self.resolve_type_with_bindings(
                                *inner, module, owner, parameters, bindings,
                            );
                            return self.program.types.intern(Ty::Reference {
                                region: Region::Bound {
                                    depth: depth as u16,
                                    index: index as u16,
                                },
                                mutable: *mutable,
                                inner,
                            });
                        }
                        if !self
                            .definition(owner)
                            .lifetime_parameters
                            .contains(&name.symbol)
                        {
                            self.error(
                                "E-REGION-NAME",
                                format!("undeclared lifetime '{}", self.symbols.get(name.symbol)),
                                name.span,
                            );
                        }
                        Region::Named {
                            owner,
                            name: name.symbol,
                        }
                    }
                    None => self.program.types.fresh_region(),
                };
                let inner =
                    self.resolve_type_with_bindings(*inner, module, owner, parameters, bindings);
                Ty::Reference {
                    region,
                    mutable: *mutable,
                    inner,
                }
            }
            TypeKind::Slice(inner) => Ty::Slice(
                self.resolve_type_with_bindings(*inner, module, owner, parameters, bindings),
            ),
            TypeKind::Array { inner, length } => {
                let inner =
                    self.resolve_type_with_bindings(*inner, module, owner, parameters, bindings);
                let length = match self.const_length(module, owner, *length, bindings) {
                    Ok(length) => length,
                    Err(error) => {
                        self.report_constant(error);
                        return TyId::ERROR;
                    }
                };
                return match self.program.types.array_type(inner, length) {
                    Ok(ty) => ty,
                    Err(error) => {
                        self.error("E-CONST-EVAL", error.to_string(), node.span);
                        TyId::ERROR
                    }
                };
            }
            TypeKind::Function {
                lifetimes,
                parameters: args,
                result,
                attributes,
            } => {
                if !lifetimes.is_empty() {
                    let mut names = Vec::new();
                    for name in lifetimes {
                        if self.symbols.get(name.symbol) == "static" || names.contains(&name.symbol)
                        {
                            self.error(
                                "E-REGION-NAME",
                                "callable lifetime binders must be unique and cannot bind 'static",
                                name.span,
                            );
                        }
                        names.push(name.symbol);
                    }
                    if names.len() > 64 {
                        self.error(
                            "E-REGION-LIMIT",
                            "callable lifetime binder exceeds 64 parameters",
                            node.span,
                        );
                        return TyId::ERROR;
                    }
                    self.region_binders.push(names);
                }
                let effects = self.callable_effects(owner, attributes);
                let args = args
                    .iter()
                    .map(|&arg| {
                        self.resolve_type_with_bindings(arg, module, owner, parameters, bindings)
                    })
                    .collect();
                let result =
                    self.resolve_type_with_bindings(*result, module, owner, parameters, bindings);
                let inner = self.program.types.intern(Ty::Function {
                    effects,
                    parameters: args,
                    result,
                });
                let inner=self.program.types.elide_callable_result(inner).unwrap_or_else(||{
                    self.error("E-REGION-ELISION","callable return lifetime requires exactly one reference input or an explicit lifetime",node.span);TyId::ERROR
                });
                if !lifetimes.is_empty() {
                    self.region_binders.pop();
                    return self.program.types.intern(Ty::ForAll {
                        parameters: lifetimes.len() as u16,
                        inner,
                    });
                }
                return inner;
            }
            TypeKind::Const(_) => {
                self.error(
                    "E-TYPE-QUALIFIER",
                    "const type qualifier is only valid inside ptr<const T>",
                    node.span,
                );
                return TyId::ERROR;
            }
            TypeKind::Dynamic(bounds) => {
                return self.resolve_dynamic(bounds, module, owner, parameters, node.span);
            }
            TypeKind::Lifetime(_) => {
                self.unsupported("explicit lifetime argument checking", node.span);
                return TyId::ERROR;
            }
            TypeKind::Infer => {
                self.error("E-TYPE-INFER", "this type must be explicit", node.span);
                return TyId::ERROR;
            }
            TypeKind::Error => return TyId::ERROR,
        };
        self.program.types.intern(ty)
    }
    fn resolve(&mut self, module: ModuleId, path: &[Name]) -> Option<DefId> {
        let definition = self.lookup(module, path);
        let span = path.first()?.span.join(path.last()?.span);
        let Some(definition) = definition else {
            self.unknown_name(module, path, span);
            return None;
        };
        self.use_definition(module, path, definition)
    }

    fn use_definition(
        &mut self,
        module: ModuleId,
        path: &[Name],
        definition: DefId,
    ) -> Option<DefId> {
        let span = path.first()?.span.join(path.last()?.span);
        let found = self.definition(definition);
        if !self.visible(found.visibility, found.module, module) {
            report(
                self.diagnostics,
                Diagnostic::error(
                    "E-NAME-PRIVATE",
                    format!("'{}' is private", self.path_name(path)),
                    span,
                )
                .label(found.span, "private declaration"),
            );
            return None;
        }
        if found.kind == D::EffectAlias {
            report(
                self.diagnostics,
                Diagnostic::error(
                    "E-EFFECT-DECL",
                    "an effect alias can only appear in an effect row",
                    span,
                )
                .label(found.span, "effect alias declared here"),
            );
            return None;
        }
        if let Some(navigation) = &mut self.navigation {
            navigation.definitions.insert(path.last()?.span, definition);
        }
        Some(definition)
    }

    fn unknown_name(&mut self, module: ModuleId, path: &[Name], span: Span) {
        let absent_root = path.len() > 1
            && self.lookup(module, &path[..1]).is_none()
            && !self.is_namespace(module, &path[..1]);
        let prefix = if absent_root { &path[..1] } else { path };
        let key = (module, prefix.iter().map(|name| name.symbol).collect());
        if let Some(previous) = self.unresolved_names.get(&key).copied()
            && let Some(diagnostic) = self.diagnostics.get_mut(previous.diagnostic)
            && diagnostic.code == "E-NAME-UNKNOWN"
            && diagnostic.primary == previous.span
        {
            // Suppress a repeated missing root only while its real diagnostic
            // still exists. Error recovery must never erase the root rejection.
            if diagnostic.labels.len() < 4
                && span != diagnostic.primary
                && !diagnostic.labels.iter().any(|label| label.span == span)
            {
                diagnostic.labels.push(crate::diagnostic::Label {
                    span,
                    message: "same unresolved name used here".into(),
                });
            }
            return;
        }
        let name = self.path_name(path);
        let index = self.diagnostics.len();
        let mut diagnostic =
            Diagnostic::error("E-NAME-UNKNOWN", format!("unknown name '{name}'"), span)
                .primary_label(format!("'{name}' is not defined in this scope"));
        let root = self.symbols.get(path[0].symbol);
        if absent_root
            && crate::stdlib::IMPORTED
                .iter()
                .any(|&(module, _, _)| module == root)
        {
            diagnostic = diagnostic.help(format!(
                "`{root}` is a bundled module that loads on import; add `import std::{root};`"
            ));
        }
        report(self.diagnostics, diagnostic);
        if self.diagnostics.len() > index {
            self.unresolved_names.insert(
                key,
                UnknownName {
                    diagnostic: index,
                    span,
                },
            );
        }
    }

    fn visible(&self, visibility: Visibility, owner: ModuleId, requester: ModuleId) -> bool {
        visible_from(&self.program, self.symbols, visibility, owner, requester)
    }
    fn field_visible(
        &self,
        definition: DefId,
        visibility: Visibility,
        requester: ModuleId,
    ) -> bool {
        !self.program.tasks.captures.contains(&definition)
            && self.visible(visibility, self.definition(definition).module, requester)
    }

    fn field_reference(&mut self, span: Span, definition: Span, ty: TyId) {
        if let Some(navigation) = &mut self.navigation {
            navigation.reference_field(span, definition, ty);
        }
    }

    fn field_shorthand(&mut self, label: Span, value: Span, kind: FieldShorthand) {
        if label == value
            && let Some(navigation) = &mut self.navigation
        {
            navigation.shorthands.insert(label, kind);
        }
    }

    fn package(&self, module: ModuleId) -> Option<Symbol> {
        package_identity(&self.program, self.symbols, module)
    }
    fn lookup(&self, module: ModuleId, path: &[Name]) -> Option<DefId> {
        if path.len() == 1 {
            return self
                .module_lookup
                .definition(module, path[0].symbol)
                .or_else(|| self.prelude_name(path[0].symbol));
        }
        if let Some(definition) = self.qualified_member(module, path) {
            return definition;
        }
        let parent = self.lookup(module, &path[..path.len() - 1])?;
        let parent = path_member_owner(&self.program, parent);
        self.variants
            .get(&(parent, path.last()?.symbol))
            .copied()
            .or_else(|| self.lookup_associated(parent, path.last().expect("nonempty path").symbol))
    }
    fn qualified_member(&self, module: ModuleId, path: &[Name]) -> Option<Option<DefId>> {
        let (name, qualifier) = path.split_last()?;
        let targets = self.qualified_module(module, qualifier)?;
        Some(
            self.module_lookup
                .member(&self.program, self.symbols, module, targets, name.symbol),
        )
    }
    fn qualified_module(&self, module: ModuleId, path: &[Name]) -> Option<QualifiedModules> {
        let mut short = [Symbol(0); 4];
        let long;
        let keys: &[Symbol] = if let Some(slots) = short.get_mut(..path.len()) {
            for (slot, name) in slots.iter_mut().zip(path) {
                *slot = name.symbol;
            }
            slots
        } else {
            long = path.iter().map(|name| name.symbol).collect::<Vec<_>>();
            &long
        };
        self.module_lookup
            .qualified(&self.program, self.symbols, module, keys)
    }
    fn prelude_name(&self, name: Symbol) -> Option<DefId> {
        let module = self.module_lookup.prelude(self.symbols)?;
        let definition = self.module_lookup.definition(module, name).or_else(|| {
            [self.program.option, self.program.tasks.result]
                .into_iter()
                .flatten()
                .filter(|&owner| self.definition(owner).module == module)
                .find_map(|owner| self.variants.get(&(owner, name)).copied())
        })?;
        (self.definition(definition).visibility == Visibility::Public).then_some(definition)
    }
    fn is_namespace(&self, module: ModuleId, path: &[Name]) -> bool {
        if let Some(definition) = self.lookup(module, path) {
            return matches!(
                self.definition(definition).kind,
                D::Record | D::Union | D::Enum | D::TypeAlias | D::Trait
            );
        }
        self.qualified_module(module, path).is_some()
            || matches!(path, [name] if {
                let name = self.symbols.get(name.symbol);
                name == "ptr" || crate::types::builtin_kind(name).is_some()
            })
    }
    fn path_name(&self, path: &[Name]) -> String {
        path.iter()
            .map(|name| {
                let part = self.symbols.get(name.symbol);
                crate::packages::package_qualifier(part).map_or(part, |(_, import)| import)
            })
            .collect::<Vec<_>>()
            .join("::")
    }
    fn enum_payload_types(
        &mut self,
        variant: &ast::Variant,
        scope: const_generics::TypeScope<'_>,
    ) -> Vec<TyId> {
        if let Some(fields) = &variant.named_fields {
            let mut names = HashSet::new();
            for field in fields {
                if !names.insert(field.name.symbol) {
                    self.error(
                        "E-NAME-DUPLICATE",
                        "duplicate named payload field",
                        field.name.span,
                    );
                }
                if field.visibility != Visibility::Private {
                    self.error(
                        "E-VISIBILITY-TARGET",
                        "enum payload labels are public and take no visibility modifier",
                        field.name.span,
                    );
                }
            }
        }
        variant
            .fields
            .iter()
            .copied()
            .chain(variant.named_fields.iter().flatten().map(|f| f.ty))
            .map(|syntax| {
                let ty = self.resolve_type(syntax, scope.module, scope.owner, scope.parameters);
                if ty == TyId::STR
                    || matches!(
                        self.program.types.get(ty),
                        Ty::Slice(_) | Ty::Dynamic { .. }
                    )
                {
                    self.error(
                        "E-TYPE-SIZED",
                        "enum payloads require sized value types",
                        self.ast.ty(syntax).span,
                    );
                }
                ty
            })
            .collect()
    }

    fn record_cycles(&mut self) {
        layout::check(self);
    }
}
