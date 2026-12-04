use super::{BTreeMap, Document, Json, Span, field, lsp_position, quote, workspace::Workspace};
use crate::{diagnostic::Diagnostic, hir, syntax::ast::UnaryOp};
use std::collections::BTreeSet;

const MAX_HINTS: usize = 256;

impl Workspace {
    pub fn inlay_hints(&self, selection: Span) -> String {
        let Some(program) = &self.program else {
            return "[]".into();
        };
        let mut labels = BTreeSet::new();
        for function in program
            .functions
            .iter()
            .filter(|f| f.body.span.file == selection.file)
        {
            let definition = program.definitions[function.definition].span;
            if within(selection, definition.end)
                && let Some(label) = self.effect_hint(function.definition)
            {
                labels.insert((definition.end, label));
            }
            if overlaps(selection, function.body.span) {
                collect_ownership_hints(function, selection, &mut labels);
            }
        }
        let hints = labels
            .into_iter()
            .take(MAX_HINTS)
            .filter_map(|(end, label)| {
                let point = Span::new(selection.file, end, end);
                let (_, source, point) = self.original_span(point)?;
                let position = lsp_position(source, point.start);
                Some(format!(
                    r#"{{"position":{position},"label":{},"paddingLeft":true}}"#,
                    quote(&label)
                ))
            })
            .collect::<Vec<_>>();
        format!("[{}]", hints.join(","))
    }

    fn effect_hint(&self, definition: hir::DefId) -> Option<String> {
        let report = self.compilation.diagnostic_effects()?.get(definition)?;
        if !report.unknown.is_empty() {
            return None;
        }
        let names = report
            .effects
            .iter()
            .map(|effect| effect.name())
            .collect::<Vec<_>>();
        Some(format!("effect({})", names.join(", ")))
    }

    pub fn code_actions(
        &self,
        selection: Span,
        uri: &str,
        params: &Json,
        documents: &BTreeMap<String, Document>,
    ) -> String {
        if let Some(Json::Array(only)) = field(params, "context").and_then(|c| field(c, "only"))
            && !only
                .iter()
                .any(|kind| matches!(kind, Json::String(kind) if kind == "quickfix"))
        {
            return "[]".into();
        }
        let Some(document) = documents.get(uri) else {
            return "[]".into();
        };
        let action = self
            .compilation
            .diagnostics
            .iter()
            .find(|d| d.code == "E-MOVE-EXPLICIT" && overlaps(selection, d.primary))
            .and_then(|diagnostic| self.move_action(diagnostic, uri, document, documents));
        action.unwrap_or_else(|| "[]".into())
    }

    fn move_action(
        &self,
        diagnostic: &Diagnostic,
        uri: &str,
        document: &Document,
        documents: &BTreeMap<String, Document>,
    ) -> Option<String> {
        let (span, text, title) = self.move_edit(diagnostic)?;
        let (origin, source, original) = self.original_span(span)?;
        if origin != uri || source.text() != document.source {
            return None;
        }
        let mut revised = documents.clone();
        revised
            .get_mut(uri)?
            .source
            .replace_range(original.start as usize..original.end as usize, &text);
        let checked = Workspace::load(&self.anchor, &revised)?;
        if !checked.checked {
            return None;
        }
        let (_, range) = self.location(span)?;
        Some(format!(
            r#"[{{"title":{},"kind":"quickfix","edit":{{"documentChanges":[{{"textDocument":{{"uri":{},"version":{}}},"edits":[{{"range":{range},"newText":{}}}]}}]}}}}]"#,
            quote(title),
            quote(uri),
            document.version,
            quote(&text),
        ))
    }

    fn move_edit<'a>(&self, diagnostic: &'a Diagnostic) -> Option<(Span, String, &'a str)> {
        if let Some(suggestion) = diagnostic.suggestions.first() {
            // A replacement computed from rewritten text must preserve the
            // original namespace spelling.
            let rewritten = self.compilation.sources.file(suggestion.span.file);
            let (_, original, span) = self.original_span(suggestion.span)?;
            if rewritten.slice(suggestion.span) != original.slice(span) {
                return None;
            }
            return Some((
                suggestion.span,
                suggestion.replacement(&self.compilation.sources),
                &suggestion.message,
            ));
        }
        let span = diagnostic.primary;
        Some((
            Span::new(span.file, span.start, span.start),
            "move ".into(),
            "Insert explicit move",
        ))
    }
}

fn collect_ownership_hints(
    function: &hir::Function,
    selection: Span,
    labels: &mut BTreeSet<(u32, String)>,
) {
    for expression in function
        .expressions
        .iter()
        .filter(|e| within(selection, e.span.end))
    {
        let label = match expression.kind {
            hir::ExprKind::Unary {
                op: UnaryOp::Move, ..
            } => "move",
            hir::ExprKind::Unary {
                op: UnaryOp::Borrow,
                ..
            } => "shared borrow",
            hir::ExprKind::Unary {
                op: UnaryOp::BorrowMut,
                ..
            } => "mutable borrow",
            _ => continue,
        };
        labels.insert((expression.span.end, label.into()));
    }
}

fn within(selection: Span, byte: u32) -> bool {
    selection.start <= byte && byte < selection.end
}

fn overlaps(selection: Span, span: Span) -> bool {
    selection.file == span.file && span.start <= selection.end && selection.start < span.end
}
