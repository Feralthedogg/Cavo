//! Prove that a previously typed MIR body is an input to the same analysis.
//! File identities, declaration inputs and generated IDs are checked separately
//! from the MIR itself. The source proof is limited to an ordinary body edit.

use crate::{
    hir::{self, DefId},
    source::{FileId, SourceMap, Span},
    symbol::{Interner, Symbol},
    syntax::ast::Visibility,
    types::{GenericArg, Region, TyId, TypeContext},
};
use std::{collections::BTreeMap, ops::Range, path::PathBuf};

pub(super) struct Inputs {
    files: Vec<(PathBuf, String)>,
    editable: BTreeMap<DefId, Span>,
    types: TypeContext,
    shape: Shape,
    signatures: BTreeMap<DefId, hir::Function>,
    predicates: BTreeMap<DefId, crate::contracts::PredicateDefinition>,
}

impl Inputs {
    pub fn new(sources: &SourceMap, hir: &hir::Program) -> Self {
        let files = sources
            .files()
            .iter()
            .map(|f| (f.path.clone(), f.text().to_owned()))
            .collect();
        Self {
            files,
            editable: editable_bodies(hir),
            types: hir.types.clone(),
            shape: Shape::new(hir),
            signatures: hir.contracts.signatures.clone(),
            predicates: hir.contracts.predicates.clone(),
        }
    }

    pub fn compare(&self, next: &Self) -> Result<SpanMap, &'static str> {
        let spans = self.source_edit(next).ok_or("sources")?;
        if self.types != next.types {
            return Err("types");
        }
        if self.shape != next.shape {
            return Err("declarations");
        }
        if !self.same_contracts(next, &spans) {
            return Err("signatures");
        }
        Ok(spans)
    }

    fn same_contracts(&self, next: &Self, spans: &SpanMap) -> bool {
        self.signatures.len() == next.signatures.len()
            && self.signatures.iter().all(|(id, source)| {
                next.signatures
                    .get(id)
                    .is_some_and(|current| spans.same_signature(source.clone(), current))
            })
            && self.predicates.len() == next.predicates.len()
            && self.predicates.iter().all(|(id, predicate)| {
                next.predicates.get(id).is_some_and(|current| {
                    predicate.memory == current.memory
                        && match (&predicate.body, &current.body) {
                            (Some(old), Some(new)) => spans.same_hir(old.clone(), new),
                            (None, None) => true,
                            _ => false,
                        }
                })
            })
    }

    fn source_edit(&self, next: &Self) -> Option<SpanMap> {
        if self.files.len() != next.files.len() {
            return None;
        }
        let mut change = None;
        for (index, ((path, old), (new_path, new))) in
            self.files.iter().zip(&next.files).enumerate()
        {
            if path != new_path {
                return None;
            }
            if old == new {
                continue;
            }
            if change.is_some() {
                return None;
            }
            let edit = Edit::between(FileId(index as u32), old, new);
            let (&owner, &body) = self.editable.iter().find(|(_, span)| edit.inside(**span))?;
            let current = *next.editable.get(&owner)?;
            if current.file != body.file
                || current.start != body.start
                || i64::from(current.end) != i64::from(body.end) + edit.delta()
            {
                return None;
            }
            change = Some(edit);
        }
        Some(SpanMap { edit: change })
    }
}

fn editable_bodies(hir: &hir::Program) -> BTreeMap<DefId, Span> {
    hir.functions
        .iter()
        .filter_map(|f| {
            let name = hir.definitions[f.definition].span;
            let body = f.body.span;
            (name.file == body.file
                && name.end <= body.start
                && !hir.constants.functions.contains_key(&f.definition)
                && !hir.contracts.predicates.contains_key(&f.definition)
                && f.clauses.is_empty())
            .then_some((f.definition, body))
        })
        .collect()
}

struct Edit {
    file: FileId,
    old: Range<u32>,
    new_end: u32,
}

impl Edit {
    fn between(file: FileId, old: &str, new: &str) -> Self {
        let start = old
            .bytes()
            .zip(new.bytes())
            .take_while(|(a, b)| a == b)
            .count();
        let suffix = old.as_bytes()[start..]
            .iter()
            .rev()
            .zip(new.as_bytes()[start..].iter().rev())
            .take_while(|(a, b)| a == b)
            .count();
        Self {
            file,
            old: start as u32..(old.len() - suffix) as u32,
            new_end: (new.len() - suffix) as u32,
        }
    }

    fn inside(&self, span: Span) -> bool {
        span.file == self.file && span.start < self.old.start && self.old.end < span.end
    }

    fn delta(&self) -> i64 {
        i64::from(self.new_end) - i64::from(self.old.end)
    }
}

pub(crate) struct SpanMap {
    edit: Option<Edit>,
}

impl SpanMap {
    pub fn unchanged(&self) -> bool {
        self.edit.is_none()
    }

    pub fn project(&self, old: Span) -> Option<Span> {
        let Some(edit) = &self.edit else {
            return Some(old);
        };
        if old.file != edit.file || old.end <= edit.old.start && old.start < edit.old.start {
            return Some(old);
        }
        if old.start < edit.old.end || old.start == old.end && old.start == edit.old.start {
            return None;
        }
        let shift = |offset: u32| (i64::from(offset) + edit.delta()).try_into().ok();
        Some(Span::new(old.file, shift(old.start)?, shift(old.end)?))
    }
}

pub(crate) struct Reuse {
    pub spans: SpanMap,
    pub same: Vec<bool>,
}

// For a body-only source edit, global declarations, const bodies and imported
// contracts have the same source. These are the semantic identities that an
// ordinary body can still change while checking them (for example by adding a
// closure, a vtable, an inferred reference type, or a specialized address).
#[derive(PartialEq, Eq)]
struct Shape {
    modules: Vec<Vec<Symbol>>,
    functions: Vec<DefId>,
    contracts: BTreeMap<DefId, crate::modular::Contract>,
    imports: BTreeMap<DefId, String>,
    resources: crate::obligations::Resources,
    definitions: Vec<Definition>,
    records: Vec<Record>,
    enums: Vec<hir::Enum>,
    traits: Vec<hir::traits::Trait>,
    implementations: Vec<hir::traits::Impl>,
    associated: hir::traits::AssociatedTypes,
    vtables: Vec<hir::traits::Vtable>,
    closures: Vec<hir::Closure>,
    specialized_drops: BTreeMap<TyId, hir::traits::MethodSelection>,
    scopes: Vec<(DefId, Region)>,
    captures: Vec<DefId>,
    trusted: BTreeMap<DefId, std::sync::Arc<str>>,
    forbidden: BTreeMap<DefId, std::collections::HashSet<crate::tasks::transfer::Property>>,
    intrinsics: BTreeMap<DefId, crate::contracts::Intrinsic>,
    values: BTreeMap<DefId, hir::function_values::Value>,
    callables: BTreeMap<DefId, hir::callables::Bound>,
    method_arguments: BTreeMap<DefId, Vec<GenericArg>>,
}

#[derive(PartialEq, Eq)]
struct Definition {
    name: Symbol,
    module: hir::ModuleId,
    kind: hir::DefinitionKind,
    ty: TyId,
    visibility: Visibility,
    foreign: Option<String>,
    variadic: bool,
    generic_parameters: Vec<crate::types::GenericParamKind>,
    bounds: Vec<hir::traits::TraitBound>,
}

impl From<&hir::Definition> for Definition {
    fn from(d: &hir::Definition) -> Self {
        Self {
            name: d.name,
            module: d.module,
            kind: d.kind,
            ty: d.ty,
            visibility: d.visibility,
            foreign: d.foreign_abi.clone(),
            variadic: d.c_variadic,
            generic_parameters: d.generic_parameter_kinds.clone(),
            bounds: d.bounds.clone(),
        }
    }
}

#[derive(PartialEq, Eq)]
struct Record {
    definition: DefId,
    parameters: Vec<Symbol>,
    fields: Vec<(Symbol, TyId, Visibility)>,
}

impl Shape {
    fn new(hir: &hir::Program) -> Self {
        Self {
            modules: hir
                .modules
                .iter()
                .map(|module| module.path.clone())
                .collect(),
            functions: hir.functions.iter().map(|body| body.definition).collect(),
            contracts: hir
                .modular
                .functions
                .iter()
                .map(|(&id, contract)| {
                    let mut contract = contract.clone();
                    contract.span = Span::new(FileId(0), 0, 0);
                    (id, contract)
                })
                .collect(),
            imports: hir.modular.imported.clone(),
            resources: hir.obligations.clone(),
            definitions: hir.definitions.iter().map(Definition::from).collect(),
            records: hir
                .records
                .iter()
                .map(|r| Record {
                    definition: r.definition,
                    parameters: r.parameters.clone(),
                    fields: r
                        .fields
                        .iter()
                        .map(|f| (f.name, f.ty, f.visibility))
                        .collect(),
                })
                .collect(),
            enums: hir.enums.clone(),
            traits: hir.traits.clone(),
            implementations: hir.implementations.iter().cloned().collect(),
            associated: hir.associated.clone(),
            vtables: hir.vtables.clone(),
            closures: hir.closures.clone(),
            specialized_drops: hir.specialized_drops.clone(),
            scopes: hir
                .tasks
                .scopes
                .iter()
                .map(|s| (s.owner, s.region))
                .collect(),
            captures: hir.tasks.captures.clone(),
            trusted: hir.tasks.trusted.clone(),
            forbidden: hir.tasks.forbidden.clone(),
            intrinsics: hir.contracts.intrinsics.clone(),
            values: hir.modular.function_values.clone(),
            callables: hir.modular.callables.clone(),
            method_arguments: hir.modular.method_arguments.clone(),
        }
    }
}

pub(super) fn compatible_symbols(old: &Interner, new: &Interner) -> bool {
    old.entries().all(|(id, name)| new.lookup(name) == Some(id))
}
