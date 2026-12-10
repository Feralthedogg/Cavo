use super::{FileId, Span, projects::Projects, quote, range, workspace::Workspace};
use crate::{
    hir::{self, DefId, ExprKind},
    types::{Ty, TyId},
};
use std::collections::BTreeMap;

mod positions;
mod references;
pub(super) use positions::CursorIndex;
pub(super) use references::ReferenceIndex;

pub(super) struct Target {
    pub reference: Span,
    pub definition: Option<Span>,
    pub id: Option<DefId>,
    pub callable: Option<DefId>,
    pub ty: TyId,
    pub is_field: bool,
}

impl Target {
    fn priority(&self) -> (u32, bool) {
        (
            self.reference.end - self.reference.start,
            self.definition.is_none(),
        )
    }
}

fn location(uri: &str, selection: &str) -> String {
    format!(r#"{{"uri":{},"range":{selection}}}"#, quote(uri))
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
            location(uri, &selection)
        })
        .collect::<Vec<_>>();
    Some(format!("[{}]", locations.join(",")))
}

impl Workspace {
    pub(super) fn target_at(&self, cursor: Span) -> Option<(&Self, Target)> {
        let (view, point) = self.view(cursor);
        let target = view.reference(point)?;
        Some((view, target))
    }

    pub(super) fn definition(&self, cursor: Span) -> Option<String> {
        let (view, target) = self.target_at(cursor)?;
        let definition = target.definition?;
        if let Some((uri, source, span)) = self.project(view, definition) {
            return Some(location(uri, &range(source, span)));
        }
        let (uri, selection) = view.standard_location(definition)?;
        Some(location(&uri, &selection))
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

    fn reference(&self, point: Span) -> Option<Target> {
        let program = self.program.as_ref()?;
        let index = self.cursor_index.get_or_init(|| CursorIndex::new(self));
        if let Some(field) = index.field(point) {
            return Some(field);
        }
        let (file, offset) = (point.file, point.start);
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
                is_field: false,
            });
        }
        let typed = index.typed(self, program, point);
        if let Some((span, id)) = index.definition(point) {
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

fn function_target(
    program: &hir::Program,
    function: &hir::Function,
    point: Span,
) -> Option<Target> {
    let contains = |span: Span| contains(span, point.file, point.start);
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
            is_field: false,
        });
    let expressions = function
        .expressions
        .iter()
        .filter(|expression| contains(expression.span))
        .map(|expression| expression_target(program, function, expression));
    locals.chain(expressions).min_by_key(Target::priority)
}

fn field_target(reference: Span, definition: Span, ty: TyId) -> Target {
    Target {
        reference,
        definition: Some(definition),
        id: None,
        callable: None,
        ty,
        is_field: true,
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
        is_field: false,
    }
}

fn expression_target(program: &hir::Program, function: &hir::Function, expr: &hir::Expr) -> Target {
    let mut target = Target {
        reference: expr.span,
        definition: None,
        id: None,
        callable: None,
        ty: expr.ty,
        is_field: false,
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
            target.is_field = target.definition.is_some();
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
