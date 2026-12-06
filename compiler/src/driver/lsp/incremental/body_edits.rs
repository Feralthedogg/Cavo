use super::{BTreeMap, FileId, Span, Workspace};
use crate::{
    source::changes::{BodyComparison, TextEdit},
    syntax::ast::ItemKind,
};
use std::collections::HashSet;

#[derive(Default)]
pub(super) struct BodyEdits {
    pub(super) roots: HashSet<Span>,
    pub(super) files: BTreeMap<String, Vec<TextEdit>>,
}

impl BodyEdits {
    pub(super) fn detect(baseline: &Workspace, current: &Workspace) -> Option<Self> {
        if baseline.package_key != current.package_key
            || baseline.source_files().len() != current.source_files().len()
        {
            return None;
        }
        let mut edits = Self::default();
        for (file, uri) in current.source_files() {
            let previous_file = baseline.file(uri)?;
            if current.same_source(file, baseline, previous_file) {
                continue;
            }
            let changed = file_edits(baseline, previous_file, current, file)?;
            let file_edits = changed
                .into_iter()
                .map(|(root, edit)| {
                    edits.roots.insert(root);
                    edit
                })
                .collect();
            edits.files.insert(uri.to_owned(), file_edits);
        }
        Some(edits)
    }
}

struct Body {
    name: Span,
    original: Span,
    rewritten: Span,
}

fn bodies(workspace: &Workspace, file: FileId) -> impl Iterator<Item = Body> + '_ {
    workspace
        .compilation
        .ast
        .items
        .iter()
        .filter(move |item| item.span.file == file)
        .filter_map(move |item| {
            let ItemKind::Function(function) = &item.kind else {
                return None;
            };
            if function.constant || !function.clauses.is_empty() {
                return None;
            }
            let rewritten = function.body.as_ref()?.span;
            let (_, _, original) = workspace.original_span(rewritten)?;
            Some(Body {
                name: item.name?.span,
                original,
                rewritten,
            })
        })
}

fn file_edits(
    baseline: &Workspace,
    previous_file: FileId,
    current: &Workspace,
    file: FileId,
) -> Option<Vec<(Span, TextEdit)>> {
    let mut original = BodyComparison::new(
        baseline.source(previous_file)?.text(),
        current.source(file)?.text(),
    );
    // Package rewriting can change names at the same original source offsets.
    let mut rewritten = BodyComparison::new(
        baseline.compilation.sources.file(previous_file).text(),
        current.compilation.sources.file(file).text(),
    );
    let mut previous_bodies = bodies(baseline, previous_file);
    let mut changed = Vec::new();
    for body in bodies(current, file) {
        let previous = previous_bodies.next()?;
        let source = original.next(previous.original, body.original)?;
        let canonical = rewritten.next(previous.rewritten, body.rewritten)?;
        if source.changed() || canonical.changed() {
            changed.push((
                body.name,
                TextEdit {
                    baseline: previous.original.start..previous.original.end,
                    current: body.original.start..body.original.end,
                },
            ));
        }
    }
    (previous_bodies.next().is_none() && original.finished() && rewritten.finished())
        .then_some(changed)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::driver::lsp::Document;

    #[test]
    fn checks_declarations_between_changed_bodies_and_sealed_bodies() {
        let workspace = |source: String| {
            let uri = "untitled:edit-regions.cavo";
            let inputs = BTreeMap::from([(
                uri.to_owned(),
                Document {
                    source: source.into(),
                    version: 1,
                },
            )]);
            Workspace::inputs(uri, &inputs).unwrap()
        };
        let source = concat!(
            "void first() {}\n",
            "const i32 fixed() { return 3; }\n",
            "i32 checked() requires (true) { return 4; }\n",
            "void last() {}\n",
        );
        let baseline = workspace(source.to_owned());
        let bodies = source
            .replace("first() {}", "first() { _ = 1; }")
            .replace("last() {}", "last() { _ = 2; }");
        let edits = BodyEdits::detect(&baseline, &workspace(bodies.clone())).unwrap();
        assert_eq!(edits.roots.len(), 2);
        for rejected in [
            bodies.replace("i32 fixed()", "u32 fixed()"),
            bodies.replace("return 3;", "return 300;"),
            bodies.replace("return 4;", "return 400;"),
        ] {
            assert!(BodyEdits::detect(&baseline, &workspace(rejected)).is_none());
        }
    }
}
