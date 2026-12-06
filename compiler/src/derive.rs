//! Compiler-owned syntax expansion. Generated implementations reenter the normal
//! declaration, coherence, body, borrow and effect checks; this grants no trait role.
mod build;
mod clone;
mod comparison;
mod data;
mod debug;
mod hash;

use crate::{
    diagnostic::{Diagnostic, report},
    source::{FileId, Span},
    symbol::Interner,
    syntax::{ast::*, token::TokenKind},
};
use std::collections::{BTreeMap, BTreeSet, HashSet};

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum DerivedTrait {
    PartialEq,
    Eq,
    Clone,
    TryClone,
    Hash,
    Copy,
}
impl DerivedTrait {
    const ALL: [Self; 6] = [
        Self::PartialEq,
        Self::Eq,
        Self::Clone,
        Self::TryClone,
        Self::Hash,
        Self::Copy,
    ];
    fn named(name: &str) -> Option<Self> {
        Self::ALL.into_iter().find(|kind| kind.name() == name)
    }
    pub(crate) fn name(self) -> &'static str {
        match self {
            Self::PartialEq => "PartialEq",
            Self::Eq => "Eq",
            Self::Clone => "Clone",
            Self::TryClone => "TryClone",
            Self::Hash => "Hash",
            Self::Copy => "Copy",
        }
    }
}

#[derive(Default)]
struct Requested {
    debug: Option<Span>,
    core: BTreeMap<DerivedTrait, Span>,
}

#[derive(Debug, Default)]
pub(crate) struct Expansion {
    processed: HashSet<ItemId>,
    pub generated: HashSet<ItemId>,
    pub providers: HashSet<ItemId>,
    pub traits: HashSet<ItemId>,
    pub plan: Option<ItemId>,
    pub core_traits: BTreeMap<DerivedTrait, ItemId>,
    pub core_generated: Vec<(ItemId, DerivedTrait)>,
}

impl Expansion {
    pub fn expand(
        &mut self,
        ast: &mut Ast,
        symbols: &mut Interner,
        standard_files: &BTreeSet<FileId>,
        diagnostics: &mut Vec<Diagnostic>,
    ) {
        self.collect_providers(ast, symbols, standard_files);
        self.collect_core_traits(ast, symbols, standard_files);
        let modules: Vec<_> = ast.modules.iter().map(|m| m.items.clone()).collect();
        for (module, items) in modules.into_iter().enumerate() {
            for id in items {
                if !self.processed.insert(id) {
                    continue;
                }
                let requested = requests(ast.item(id), symbols, diagnostics);
                validate_fields(
                    ast.item(id),
                    requested.debug.is_some(),
                    symbols,
                    diagnostics,
                );
                if let Some(origin) = requested.debug
                    && let Some(generated) =
                        self.expand_debug(ast, symbols, id, origin, diagnostics)
                {
                    ast.modules[module].items.push(generated);
                }
                for (kind, origin) in requested.core {
                    if let Some(generated) =
                        self.expand_core(ast, symbols, id, kind, origin, diagnostics)
                    {
                        ast.modules[module].items.push(generated);
                    }
                }
            }
        }
    }

    fn expand_debug(
        &mut self,
        ast: &mut Ast,
        symbols: &mut Interner,
        id: ItemId,
        origin: Span,
        diagnostics: &mut Vec<Diagnostic>,
    ) -> Option<ItemId> {
        if self.traits.is_empty() {
            report(
                diagnostics,
                Diagnostic::error(
                    "E-DERIVE-STD",
                    "@derive(Debug) requires the bundled std::fmt::Debug trait",
                    origin,
                ),
            );
            return None;
        }
        let generated = debug::expand(ast, symbols, id, origin, diagnostics)?;
        self.generated.insert(generated);
        Some(generated)
    }

    fn expand_core(
        &mut self,
        ast: &mut Ast,
        symbols: &mut Interner,
        id: ItemId,
        kind: DerivedTrait,
        origin: Span,
        diagnostics: &mut Vec<Diagnostic>,
    ) -> Option<ItemId> {
        if !self.core_traits.contains_key(&kind) {
            report(
                diagnostics,
                Diagnostic::error(
                    "E-DERIVE-STD",
                    "this derive requires its bundled standard trait",
                    origin,
                ),
            );
            return None;
        }
        let generated = match kind {
            DerivedTrait::PartialEq => comparison::expand(ast, symbols, id, origin, diagnostics),
            DerivedTrait::Eq | DerivedTrait::Copy => {
                data::expand_marker(ast, symbols, id, kind, origin, diagnostics)
            }
            DerivedTrait::Clone | DerivedTrait::TryClone => {
                clone::expand(ast, symbols, id, kind, origin, diagnostics)
            }
            DerivedTrait::Hash => hash::expand(ast, symbols, id, origin, diagnostics),
        }?;
        self.core_generated.push((generated, kind));
        Some(generated)
    }

    fn collect_core_traits(&mut self, ast: &Ast, symbols: &Interner, files: &BTreeSet<FileId>) {
        for module in &ast.modules {
            if !files.contains(&module.file)
                || !module
                    .name
                    .iter()
                    .map(|n| symbols.get(n.symbol))
                    .eq(["std", "prelude"])
            {
                continue;
            }
            for &id in &module.items {
                let item = ast.item(id);
                if !matches!(item.kind, ItemKind::Trait { .. }) {
                    continue;
                }
                if let Some(kind) = item
                    .name
                    .and_then(|n| DerivedTrait::named(symbols.get(n.symbol)))
                {
                    self.core_traits.insert(kind, id);
                }
            }
        }
    }

    fn collect_providers(&mut self, ast: &Ast, symbols: &Interner, files: &BTreeSet<FileId>) {
        for module in &ast.modules {
            if !files.contains(&module.file)
                || !module
                    .name
                    .iter()
                    .map(|n| symbols.get(n.symbol))
                    .eq(["std", "fmt"])
            {
                continue;
            }
            for &id in &module.items {
                let item = ast.item(id);
                if matches!(item.kind, ItemKind::Record { .. })
                    && item
                        .name
                        .is_some_and(|n| symbols.get(n.symbol) == "DebugArguments")
                {
                    self.plan = Some(id);
                }
                if matches!(item.kind, ItemKind::Trait { .. })
                    && item
                        .name
                        .is_some_and(|n| matches!(symbols.get(n.symbol), "Debug" | "FormatPlan"))
                {
                    self.traits.insert(id);
                }
                if matches!(item.kind, ItemKind::Impl { .. }) {
                    self.providers.insert(id);
                }
            }
        }
    }
}

fn requests(item: &Item, symbols: &Interner, diagnostics: &mut Vec<Diagnostic>) -> Requested {
    let mut requested = Requested::default();
    for attribute in &item.attributes {
        if symbols.get(attribute.name.symbol) != "derive" {
            continue;
        }
        for name in request_names(attribute, diagnostics).unwrap_or_default() {
            let repeated = if symbols.get(name.symbol) == "Debug" {
                requested.debug.replace(attribute.span).is_some()
            } else if let Some(kind) = DerivedTrait::named(symbols.get(name.symbol)) {
                requested.core.insert(kind, attribute.span).is_some()
            } else {
                report(diagnostics, Diagnostic::error("E-DERIVE-TRAIT", "this trait cannot be derived", name.span)
                    .help("supported derives are Debug, PartialEq, Eq, Clone, TryClone, Hash and Copy; transfer traits require explicit checked declarations"));
                false
            };
            if repeated {
                report(
                    diagnostics,
                    Diagnostic::error(
                        "E-DERIVE-DUPLICATE",
                        "this derive was requested more than once",
                        name.span,
                    ),
                );
            }
        }
    }
    if requested.core.contains_key(&DerivedTrait::Clone)
        && requested.core.contains_key(&DerivedTrait::TryClone)
    {
        report(
            diagnostics,
            Diagnostic::error(
                "E-DERIVE-CLONE-CONFLICT",
                "derive either Clone or TryClone for one type",
                item.span,
            ),
        );
    }
    requested
}

fn request_names(attribute: &Attribute, diagnostics: &mut Vec<Diagnostic>) -> Option<Vec<Name>> {
    if attribute.arguments.is_empty() {
        report(
            diagnostics,
            Diagnostic::error(
                "E-DERIVE-SYNTAX",
                "derive requires a trait name",
                attribute.span,
            ),
        );
        return None;
    }
    let mut names = Vec::new();
    let mut expect_name = true;
    for token in &attribute.arguments {
        match token.kind {
            TokenKind::Ident(symbol) if expect_name => {
                names.push(Name {
                    symbol,
                    span: token.span,
                });
                expect_name = false;
            }
            TokenKind::Comma if !expect_name => expect_name = true,
            _ => {
                report(
                    diagnostics,
                    Diagnostic::error(
                        "E-DERIVE-SYNTAX",
                        "derive expects a comma-separated list of trait names",
                        token.span,
                    ),
                );
                return None;
            }
        }
    }
    Some(names)
}

pub(super) fn skipped(field: &Field, symbols: &Interner) -> bool {
    field
        .attributes
        .iter()
        .any(|a| symbols.get(a.name.symbol) == "debug")
}

fn validate_fields(
    item: &Item,
    derived: bool,
    symbols: &Interner,
    diagnostics: &mut Vec<Diagnostic>,
) {
    let (record, variants): (&[Field], &[Variant]) = match &item.kind {
        ItemKind::Record { fields, .. } => (fields, &[]),
        ItemKind::Enum { variants, .. } => (&[], variants),
        _ => return,
    };
    for field in record.iter().chain(
        variants
            .iter()
            .flat_map(|variant| variant.named_fields.iter().flatten()),
    ) {
        let mut seen = false;
        for a in &field.attributes {
            if symbols.get(a.name.symbol) != "debug" {
                continue;
            }
            let valid = derived
                && !seen
                && matches!(a.arguments.as_slice(),
                [token] if matches!(token.kind, TokenKind::Ident(n) if symbols.get(n) == "skip"));
            if !valid {
                report(
                    diagnostics,
                    Diagnostic::error(
                        "E-DEBUG-ATTRIBUTE",
                        "use @debug(skip) once on a field of a @derive(Debug) type",
                        a.span,
                    ),
                );
            }
            seen = true;
        }
    }
}
