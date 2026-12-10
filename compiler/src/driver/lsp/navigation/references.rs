//! Index references in the coordinates of one typed workspace.
use super::{FileId, Span, Workspace, expression_target};
use crate::hir::{self, ExprKind};
use std::collections::{BTreeMap, BTreeSet};

type Sites = BTreeMap<Span, BTreeSet<Span>>;

pub(in crate::driver::lsp) struct ReferenceIndex {
    // Ordered by declaration and position for a compact range lookup.
    entries: Vec<(Span, Span)>,
}

impl ReferenceIndex {
    fn build(workspace: &Workspace, program: &hir::Program) -> Self {
        let start = std::time::Instant::now();
        let mut sites = Sites::new();
        resolved_sites(workspace, program, &mut sites);
        expression_sites(workspace, program, &mut sites);
        let entries: Vec<_> = sites
            .into_iter()
            .flat_map(|(definition, uses)| uses.into_iter().map(move |site| (definition, site)))
            .collect();
        if std::env::var_os("CAVO_LSP_TRACE").is_some() {
            eprintln!(
                "cavo-lsp reference-index sites={} elapsed_ms={:.2}",
                entries.len(),
                start.elapsed().as_secs_f64() * 1_000.0,
            );
        }
        Self { entries }
    }

    fn uses_of(&self, definition: Span) -> impl Iterator<Item = Span> + '_ {
        let start = self
            .entries
            .partition_point(|&(target, _)| target < definition);
        self.entries[start..]
            .iter()
            .take_while(move |&&(target, _)| target == definition)
            .map(|&(_, site)| site)
    }
}

fn resolved_sites(workspace: &Workspace, program: &hir::Program, sites: &mut Sites) {
    let Some(resolved) = &workspace.compilation.navigation else {
        return;
    };
    let mut record = |definition, site| {
        if visible_reference(workspace, definition, site) {
            sites.entry(definition).or_default().insert(site);
        }
    };
    for (file, _) in workspace.source_files() {
        let range = Span::new(file, 0, 0)..=Span::new(file, u32::MAX, u32::MAX);
        for (&site, local) in resolved.locals.range(range) {
            let definition = resolved.local_definition(local.definition);
            if file == definition.file {
                record(definition, site);
            }
        }
    }
    for (&site, &id) in &resolved.definitions {
        record(program.definitions[id].span, site);
    }
    for (&site, field) in &resolved.fields {
        record(field.definition, site);
    }
}

fn expression_sites(workspace: &Workspace, program: &hir::Program, sites: &mut Sites) {
    for function in program
        .functions
        .iter()
        .filter(|f| workspace.original_span(f.body.span).is_some())
    {
        for expression in &function.expressions {
            if !matches!(
                expression.kind,
                ExprKind::Definition(_) | ExprKind::Field { .. } | ExprKind::DynCall { .. }
            ) {
                continue;
            }
            let site = expression.span;
            let Some(definition) = expression_target(program, function, expression).definition
            else {
                continue;
            };
            if !visible_reference(workspace, definition, site) {
                continue;
            }
            // A resolved name is more precise than a HIR span containing its receiver.
            let uses = sites.entry(definition).or_default();
            let range =
                Span::new(site.file, site.start, 0)..=Span::new(site.file, site.end, site.end);
            if !uses
                .range(range)
                .any(|name| name.start < site.end && name.end <= site.end)
            {
                uses.insert(site);
            }
        }
    }
}

fn visible_reference(workspace: &Workspace, definition: Span, site: Span) -> bool {
    // Both the declaration and the use must project into the editor workspace.
    site != definition
        && workspace.uri(site.file).is_some()
        && workspace.uri(definition.file).is_some()
}

impl Workspace {
    pub(in crate::driver::lsp) fn reference_sites(
        &self,
        uri: &str,
        declaration: Span,
        include_declaration: bool,
    ) -> Option<BTreeSet<(FileId, u32, u32)>> {
        let file = self.file(uri)?;
        let name = self
            .source(file)?
            .text()
            .get(declaration.start as usize..declaration.end as usize)?;
        let mut uses = BTreeSet::new();
        for view in self.views() {
            let Some(program) = view.program.as_ref() else {
                continue;
            };
            // Preserve the resolved binding when mapping shorthands into an older view.
            let Some(definition) = self.span_in_view(view, uri, declaration) else {
                continue;
            };
            let index = view
                .reference_index
                .get_or_init(|| ReferenceIndex::build(view, program));
            for site in index.uses_of(definition) {
                let Some((uri, _, span)) = self.project(view, site) else {
                    continue;
                };
                uses.insert((self.file(uri)?, span.start, span.end));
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
}
