//! Prove that a previously typed MIR body is an input to the same analysis.
//! File identities, declaration inputs and generated IDs are checked separately
//! from the MIR itself. The source proof allows edits inside ordinary bodies.

use crate::{
    hir::{self, DefId},
    source::{
        FileId, SourceMap, Span,
        changes::{self, BodyComparison, Revision, TextEdit},
    },
    symbol::{Interner, Symbol},
    syntax::ast::Visibility,
    types::{GenericArg, Region, TyId, TypeContext},
};
use std::{cmp::Reverse, collections::BTreeMap, path::PathBuf};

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
            editable: editable_bodies(hir, sources),
            types: hir.types.editor_snapshot(),
            shape: Shape::new(hir),
            signatures: hir.contracts.signatures.clone(),
            predicates: hir.contracts.predicates.clone(),
        }
    }

    pub fn compare(&self, next: &Self) -> Result<SpanMap, &'static str> {
        let spans = self.source_edits(next).ok_or("sources")?;
        if next.types.editor_compatibility(&self.types).is_none() {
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
                            (Some(old), Some(new)) => spans.same_hir(old.clone(), new, None),
                            (None, None) => true,
                            _ => false,
                        }
                })
            })
    }

    fn source_edits(&self, next: &Self) -> Option<SpanMap> {
        if self.files.len() != next.files.len() {
            return None;
        }
        let mut edits = BTreeMap::new();
        for (index, ((path, old), (new_path, new))) in
            self.files.iter().zip(&next.files).enumerate()
        {
            if path != new_path {
                return None;
            }
            if old == new {
                continue;
            }
            let file = FileId(index as u32);
            edits.insert(file, self.file_edits(next, file, old, new)?);
        }
        Some(SpanMap { edits })
    }

    fn file_edits(&self, next: &Self, file: FileId, old: &str, new: &str) -> Option<Vec<TextEdit>> {
        let mut ordered: Vec<_> = self
            .editable
            .iter()
            .filter(|(_, body)| body.file == file)
            .map(|(&owner, &body)| (owner, body))
            .collect();
        ordered.sort_unstable_by_key(|&(owner, body)| (body.start, Reverse(body.end), owner));
        let mut comparison = BodyComparison::new(old, new);
        let mut edits = Vec::new();
        let mut end = 0;
        for (owner, body) in ordered {
            // Generated bodies within an ordinary function are covered by its
            // text comparison. Their HIR is still compared individually.
            if body.start < end {
                if body.end <= end {
                    continue;
                }
                return None;
            }
            let current = *next.editable.get(&owner)?;
            if current.file != file {
                return None;
            }
            edits.extend(comparison.next(body, current)?.edit());
            end = body.end;
        }
        comparison.finished().then_some(edits)
    }
}

fn editable_bodies(hir: &hir::Program, sources: &SourceMap) -> BTreeMap<DefId, Span> {
    hir.functions
        .iter()
        .filter_map(|f| {
            let name = hir.definitions[f.definition].span;
            let body = f.body.span;
            let source = sources.files().get(body.file.0 as usize)?.text();
            (name.file == body.file
                && name.end <= body.start
                && !hir.constants.functions.contains_key(&f.definition)
                && !hir.contracts.predicates.contains_key(&f.definition)
                && f.clauses.is_empty()
                && changes::body_interior(source, body).is_some())
            .then_some((f.definition, body))
        })
        .collect()
}

pub(crate) struct SpanMap {
    edits: BTreeMap<FileId, Vec<TextEdit>>,
}

impl SpanMap {
    pub fn unchanged(&self) -> bool {
        self.edits.is_empty()
    }

    pub(super) fn keeps_locations(&self, file: Option<FileId>) -> bool {
        self.unchanged() || file.is_some_and(|file| !self.edits.contains_key(&file))
    }

    pub fn project(&self, old: Span) -> Option<Span> {
        let Some(edits) = self.edits.get(&old.file) else {
            return Some(old);
        };
        let range = changes::translate(old.start..old.end, edits, Revision::Baseline)?;
        Some(Span::new(old.file, range.start, range.end))
    }
}

pub(crate) struct Reuse {
    pub spans: SpanMap,
    pub same: Vec<bool>,
    pub same_layout_types: bool,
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

#[cfg(test)]
mod tests {
    use super::super::spans::mir_span_file;
    use super::*;
    use crate::{Compilation, contracts, mir};

    fn inputs(sources: [&str; 2]) -> Inputs {
        let mut compilation = Compilation::default();
        for (name, source) in ["a.cavo", "b.cavo"].into_iter().zip(sources) {
            let file = compilation.sources.add(name, source.to_owned()).unwrap();
            compilation.parse(file);
        }
        let checked = compilation
            .check_types()
            .unwrap_or_else(|| panic!("{:?}", compilation.diagnostics));
        Inputs::new(&compilation.sources, &checked)
    }

    #[test]
    fn independently_projects_unchanged_locations_after_edits_in_two_files() {
        let before = [
            "module edits; i32 first() { return 1; } i32 kept_a() { return first(); }",
            "module edits; i32 second() { return 2; } i32 kept_b() { return second(); }",
        ];
        let after = [
            "module edits; i32 first() { return 100; } i32 kept_a() { return first(); }",
            "module edits; i32 second() { return 2000; } i32 kept_b() { return second(); }",
        ];
        let map = inputs(before).compare(&inputs(after)).unwrap();
        assert!(!map.unchanged());
        for (index, (before, after)) in before.into_iter().zip(after).enumerate() {
            let file = FileId(index as u32);
            let kept = before.find("kept_").unwrap() as u32;
            let moved = after.find("kept_").unwrap() as u32;
            assert_eq!(
                map.project(Span::new(file, kept, kept + 6)),
                Some(Span::new(file, moved, moved + 6))
            );
            let body = Span::new(
                file,
                before.find('{').unwrap() as u32,
                before.find('}').unwrap() as u32 + 1,
            );
            assert!(map.project(body).is_none());
        }
    }

    #[test]
    fn mir_file_proof_includes_cross_file_contract_declarations() {
        let mut compilation = Compilation::default();
        let file = compilation
            .sources
            .add("main.cavo", "void run() {}".into())
            .unwrap();
        compilation.parse(file);
        let mut hir = compilation.check_types().unwrap();
        let mut body = mir::lower(&mut hir).unwrap().functions.remove(0);
        let other = FileId(file.0 + 1);
        let spans = SpanMap {
            edits: BTreeMap::from([(
                other,
                vec![TextEdit {
                    baseline: 2..2,
                    current: 2..5,
                }],
            )]),
        };
        assert_eq!(mir_span_file(&mut body), Some(file));
        assert!(spans.keeps_locations(Some(file)));

        let entry = body.entry.0 as usize;
        body.blocks[entry].statements.push(mir::Statement {
            span: Span::new(file, 5, 8),
            kind: mir::StatementKind::Contract(contracts::Statement {
                action: contracts::Action::Requirement,
                atom: contracts::Atom {
                    predicate: contracts::MemoryPredicate::Scalar,
                    type_arguments: Vec::new(),
                    arguments: Vec::new(),
                    declaration: Span::new(other, 6, 10),
                },
            }),
        });
        let span_file = mir_span_file(&mut body);
        assert_eq!(span_file, None);
        spans.project_mir(&mut body, span_file).unwrap();
        let statement = body.blocks[entry].statements.last().unwrap();
        let mir::StatementKind::Contract(contract) = &statement.kind else {
            panic!("expected contract statement");
        };
        assert_eq!(statement.span, Span::new(file, 5, 8));
        assert_eq!(contract.atom.declaration, Span::new(other, 9, 13));
    }
}
