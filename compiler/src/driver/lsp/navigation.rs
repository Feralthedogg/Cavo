use super::{FileId, SourceFile, Span, projects::Projects, quote, range, workspace::Workspace};
use crate::{
    hir::{self, DefId, ExprKind},
    types::{Ty, TyId},
};
use std::{
    borrow::Cow,
    collections::{BTreeMap, BTreeSet},
};

pub(super) struct Target {
    pub reference: Span,
    pub definition: Option<Span>,
    pub id: Option<DefId>,
    pub callable: Option<DefId>,
    pub ty: TyId,
}

pub(super) struct Definition<'a> {
    pub(super) uri: Cow<'a, str>,
    pub(super) source: Option<&'a SourceFile>,
    selection: String,
}

impl Definition<'_> {
    pub(super) fn reply(&self) -> String {
        format!(
            r#"{{"uri":{},"range":{}}}"#,
            quote(&self.uri),
            self.selection
        )
    }
}

pub(super) fn references(
    projects: &Projects,
    uri: &str,
    declaration: Span,
    include_declaration: bool,
) -> Option<String> {
    let workspace = projects.workspace()?;
    let source = workspace.source(workspace.file(uri)?)?;
    let mut sites = BTreeMap::new();
    for (workspace, file) in projects.analyses(uri) {
        if workspace.source(file)?.text() != source.text() {
            continue;
        }
        for (file, start, end) in
            workspace.reference_sites(uri, declaration, include_declaration)?
        {
            sites
                .entry((workspace.uri(file)?, start, end))
                .or_insert(workspace.source(file)?);
        }
    }
    let locations = sites
        .into_iter()
        .map(|((uri, start, end), source)| {
            let selection = range(source, Span::new(source.id, start, end));
            format!(r#"{{"uri":{},"range":{selection}}}"#, quote(uri))
        })
        .collect::<Vec<_>>();
    Some(format!("[{}]", locations.join(",")))
}

impl Workspace {
    pub(super) fn target_at(&self, cursor: Span) -> Option<(&Self, Target)> {
        let (view, point) = self.view(cursor);
        let target = view.reference(view.program.as_ref()?, point.file, point.start)?;
        Some((view, target))
    }

    pub(super) fn reference_sites(
        &self,
        uri: &str,
        declaration: Span,
        include_declaration: bool,
    ) -> Option<BTreeSet<(FileId, u32, u32)>> {
        let file = self.file(uri)?;
        let source = self.source(file)?;
        let name = source
            .text()
            .get(declaration.start as usize..declaration.end as usize)?;
        let mut uses = BTreeSet::new();
        for view in self.views() {
            let Some(program) = view.program.as_ref() else {
                continue;
            };
            // A shorthand can also name a field at the declaration's span.
            // Preserve the resolved binding when looking in the other view.
            let Some(definition) = self.span_in_view(view, uri, declaration) else {
                continue;
            };
            for (file, start, end) in view.uses_of(program, definition) {
                let Some((uri, _, span)) = self.project(view, Span::new(file, start, end)) else {
                    continue;
                };
                let file = self.file(uri)?;
                uses.insert((file, span.start, span.end));
            }
        }
        if include_declaration {
            uses.insert((file, declaration.start, declaration.end));
        }
        uses.retain(|&(file, start, end)| {
            self.source(file)
                .and_then(|s| s.text().get(start as usize..end as usize))
                == Some(name)
        });
        Some(uses)
    }

    fn uses_of(&self, program: &hir::Program, definition: Span) -> BTreeSet<(FileId, u32, u32)> {
        let mut uses = BTreeSet::new();
        let key = |span: Span| (span.file, span.start, span.end);
        if let Some(resolved) = &self.compilation.navigation {
            let first = Span::new(definition.file, 0, 0);
            let last = Span::new(definition.file, u32::MAX, u32::MAX);
            uses.extend(
                resolved
                    .locals
                    .range(first..=last)
                    .filter_map(|(&site, local)| {
                        (resolved.local_definition(local.definition) == definition
                            && site != definition)
                            .then_some(key(site))
                    }),
            );
            uses.extend(resolved.definitions.iter().filter_map(|(&site, &id)| {
                (program.definitions[id].span == definition && site != definition)
                    .then_some(key(site))
            }));
            uses.extend(resolved.fields.iter().filter_map(|(&site, field)| {
                (field.definition == definition).then_some(key(site))
            }));
        }
        self.expression_references(program, definition, &mut uses);
        uses
    }

    fn expression_references(
        &self,
        program: &hir::Program,
        definition: Span,
        uses: &mut BTreeSet<(FileId, u32, u32)>,
    ) {
        for function in program
            .functions
            .iter()
            .filter(|f| self.original_span(f.body.span).is_some())
        {
            for expression in &function.expressions {
                if !matches!(
                    expression.kind,
                    ExprKind::Definition(_) | ExprKind::Field { .. } | ExprKind::DynCall { .. }
                ) {
                    continue;
                }
                let site = expression.span;
                if site == definition
                    || expression_target(program, function, expression).definition
                        != Some(definition)
                {
                    continue;
                }
                // Use the exact name recorded by resolution when the HIR span includes a receiver.
                let contained_name = uses
                    .range((site.file, site.start, 0)..=(site.file, site.end, site.end))
                    .any(|(_, start, end)| *start < site.end && *end <= site.end);
                if !contained_name {
                    uses.insert((site.file, site.start, site.end));
                }
            }
        }
    }

    pub(super) fn definition(&self, cursor: Span) -> Option<Definition<'_>> {
        let (view, target) = self.target_at(cursor)?;
        let definition = target.definition?;
        if let Some((uri, source, span)) = self.project(view, definition) {
            return Some(Definition {
                uri: uri.into(),
                source: Some(source),
                selection: range(source, span),
            });
        }
        let (uri, selection) = view.standard_location(definition)?;
        Some(Definition {
            uri: uri.into(),
            source: None,
            selection,
        })
    }

    pub(super) fn hover(&self, cursor: Span) -> Option<String> {
        let (view, target) = self.target_at(cursor)?;
        let program = view.program.as_ref()?;
        let (_, source, span) = self.project(view, target.reference)?;
        let range = range(source, span);
        let symbols = &view.compilation.symbols;
        let mut hover = program
            .types
            .display(target.ty, symbols, &program.definitions);
        if let Some(id) = target.callable {
            hover = format!("{}\n{hover}", symbols.get(program.definitions[id].name));
            if let Some(report) = self
                .compilation
                .diagnostic_effects()
                .and_then(|effects| effects.get(id))
            {
                let names = report
                    .effects
                    .iter()
                    .map(|effect| effect.name())
                    .collect::<Vec<_>>()
                    .join(", ");
                hover.push_str(&format!("\nInferred effects: effect({names})"));
                if !report.unknown.is_empty() {
                    hover.push_str(&format!("\nUnresolved effects: {:?}", report.unknown));
                }
            }
            if let Some(contract) = program.modular.functions.get(&id).filter(|c| c.explicit) {
                let declaration = match contract.row {
                    Some(row) => {
                        program
                            .types
                            .display_effect_row(row, symbols, &program.definitions)
                    }
                    None => {
                        let names = contract
                            .upper
                            .iter()
                            .map(|effect| effect.name())
                            .collect::<Vec<_>>()
                            .join(", ");
                        format!("effect({names})")
                    }
                };
                hover.push_str(&format!("\nDeclared effects: {declaration}"));
            }
        }
        Some(format!(
            r#"{{"contents":{{"kind":"plaintext","value":{}}},"range":{range}}}"#,
            quote(&hover)
        ))
    }

    pub(super) fn reference(
        &self,
        program: &hir::Program,
        file: FileId,
        offset: u32,
    ) -> Option<Target> {
        if let Some((span, field)) = self.compilation.navigation.as_ref().and_then(|navigation| {
            navigation
                .fields
                .iter()
                .find(|(span, _)| contains(**span, file, offset))
        }) {
            return Some(field_target(*span, field.definition, field.ty));
        }
        if let Some(navigation) = &self.compilation.navigation
            && let Some((&span, local)) = navigation
                .locals
                .range(..=Span::new(file, offset, u32::MAX))
                .next_back()
            && contains(span, file, offset)
        {
            return Some(Target {
                reference: span,
                definition: Some(navigation.local_definition(local.definition)),
                id: None,
                callable: None,
                ty: local.ty,
            });
        }
        let typed = target(program, file, offset);
        let resolved = self.compilation.navigation.as_ref().and_then(|references| {
            references
                .definitions
                .iter()
                .filter(|(span, _)| contains(**span, file, offset))
                .min_by_key(|(span, _)| (span.end - span.start, span.start))
        });
        if let Some((&span, &id)) = resolved {
            let definition = &program.definitions[id];
            let ty = typed
                .filter(|target| target.definition == Some(definition.span))
                .map_or(definition.ty, |target| target.ty);
            return Some(named(program, id, span, ty));
        }
        typed
    }
}

pub(super) fn contains(span: Span, file: FileId, offset: u32) -> bool {
    span.file == file && span.start <= offset && offset < span.end
}

fn target(program: &hir::Program, file: FileId, offset: u32) -> Option<Target> {
    let contains = |span: Span| contains(span, file, offset);
    let declarations = program
        .definitions
        .iter()
        .enumerate()
        .filter(|(_, d)| contains(d.span))
        .map(|(index, d)| named(program, DefId(index as u32), d.span, d.ty));
    let bodies = program
        .functions
        .iter()
        .filter(|function| function.body.span.file == file);
    let fields = program
        .records
        .iter()
        .flat_map(|r| &r.fields)
        .filter(|field| contains(field.span))
        .map(|field| field_target(field.span, field.span, field.ty));
    declarations
        .chain(fields)
        .chain(bodies.flat_map(|function| {
            let locals = function
                .locals
                .iter()
                .filter(|local| contains(local.span))
                .map(|local| Target {
                    reference: local.span,
                    definition: Some(local.span),
                    id: None,
                    callable: None,
                    ty: local.ty,
                });
            let expressions = function
                .expressions
                .iter()
                .filter(|e| contains(e.span))
                .map(|expression| expression_target(program, function, expression));
            locals.chain(expressions)
        }))
        .min_by_key(|target| {
            (
                target.reference.end - target.reference.start,
                target.definition.is_none(),
            )
        })
}

fn field_target(reference: Span, definition: Span, ty: TyId) -> Target {
    Target {
        reference,
        definition: Some(definition),
        id: None,
        callable: None,
        ty,
    }
}

fn named(program: &hir::Program, id: DefId, reference: Span, ty: TyId) -> Target {
    let d = &program.definitions[id];
    let callable = matches!(d.kind, hir::DefinitionKind::Function).then_some(id);
    Target {
        reference,
        definition: Some(d.span),
        id: Some(id),
        callable,
        ty,
    }
}

fn expression_target(program: &hir::Program, function: &hir::Function, expr: &hir::Expr) -> Target {
    let mut target = Target {
        reference: expr.span,
        definition: None,
        id: None,
        callable: None,
        ty: expr.ty,
    };
    match expr.kind {
        ExprKind::Definition(id) => return named(program, id, expr.span, expr.ty),
        ExprKind::Local(id) => target.definition = Some(function.locals[id].span),
        ExprKind::Record { definition, .. } => {
            target.definition = Some(program.definitions[definition].span);
            target.id = Some(definition);
        }
        ExprKind::DynCall { trait_method, .. } => {
            target.definition = Some(program.definitions[trait_method].span);
            target.callable = Some(trait_method);
            target.id = Some(trait_method);
        }
        ExprKind::Field { base, index } => {
            target.definition = field(program, function.expressions[base].ty, index);
        }
        _ => {}
    }
    target
}

pub(super) fn field(program: &hir::Program, mut ty: TyId, index: u32) -> Option<Span> {
    loop {
        match program.types.get(ty) {
            Ty::Reference { inner, .. } | Ty::Pointer { inner, .. } => ty = *inner,
            Ty::Named { definition, .. } => {
                let record = program
                    .records
                    .iter()
                    .find(|r| r.definition == *definition)?;
                return Some(record.fields.get(index as usize)?.span);
            }
            _ => return None,
        }
    }
}
