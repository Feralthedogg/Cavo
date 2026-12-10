//! Source-position lookup within one immutable editor snapshot.

use super::{Target, Workspace, field_target, function_target, named};
use crate::{
    hir::{self, DefId},
    source::Span,
    types::TyId,
};
use std::cell::OnceCell;

pub(in crate::driver::lsp) struct CursorIndex {
    fields: Positions<(Span, TyId)>,
    definitions: Positions<DefId>,
    program: OnceCell<ProgramIndex>,
}

impl CursorIndex {
    pub(super) fn new(workspace: &Workspace) -> Self {
        let navigation = workspace.compilation.navigation.as_ref();
        let visible = |span: &Span| workspace.uri(span.file).is_some();
        Self {
            fields: Positions::new(
                navigation
                    .into_iter()
                    .flat_map(|resolved| &resolved.fields)
                    .filter(|(span, _)| visible(span))
                    .map(|(&span, field)| (span, (field.definition, field.ty))),
            ),
            definitions: Positions::new(
                navigation
                    .into_iter()
                    .flat_map(|resolved| &resolved.definitions)
                    .filter(|(span, _)| visible(span))
                    .map(|(&span, &id)| (span, id)),
            ),
            program: OnceCell::new(),
        }
    }

    pub(super) fn field(&self, point: Span) -> Option<Target> {
        let entry = self
            .fields
            .containing(point)
            .min_by_key(|entry| entry.specificity())?;
        let (definition, ty) = entry.value;
        Some(field_target(entry.span, definition, ty))
    }

    pub(super) fn definition(&self, point: Span) -> Option<(Span, DefId)> {
        self.definitions
            .containing(point)
            .min_by_key(|entry| entry.specificity())
            .map(|entry| (entry.span, entry.value))
    }

    pub(super) fn typed(
        &self,
        workspace: &Workspace,
        program: &hir::Program,
        point: Span,
    ) -> Option<Target> {
        self.program
            .get_or_init(|| ProgramIndex::new(workspace, program))
            .target(program, point)
    }
}

struct ProgramIndex {
    declarations: Positions<(usize, Declaration)>,
    functions: Positions<usize>,
}

#[derive(Clone, Copy)]
enum Declaration {
    Item(DefId),
    Field(TyId),
}

impl ProgramIndex {
    fn new(workspace: &Workspace, program: &hir::Program) -> Self {
        let items = program
            .definitions
            .iter()
            .enumerate()
            .map(|(index, item)| (item.span, Declaration::Item(DefId(index as u32))));
        let fields = program
            .records
            .iter()
            .flat_map(hir::Record::source_fields)
            .map(|field| (field.span, Declaration::Field(field.ty)));
        Self {
            declarations: Positions::new(
                items
                    .chain(fields)
                    .filter(|(span, _)| workspace.uri(span.file).is_some())
                    .enumerate()
                    .map(|(order, (span, declaration))| (span, (order, declaration))),
            ),
            functions: Positions::new(
                program
                    .functions
                    .iter()
                    .enumerate()
                    .map(|(index, function)| (function_extent(function), index)),
            ),
        }
    }

    fn target(&self, program: &hir::Program, point: Span) -> Option<Target> {
        let declarations = self
            .declarations
            .containing(point)
            .min_by_key(|entry| (entry.width(), entry.value.0))
            .map(|entry| match entry.value.1 {
                Declaration::Item(id) => named(program, id, entry.span, program.definitions[id].ty),
                Declaration::Field(ty) => field_target(entry.span, entry.span, ty),
            });
        let body = self
            .functions
            .containing(point)
            .filter_map(|entry| {
                let index = entry.value;
                function_target(program, &program.functions[index], point)
                    .map(|target| (index, target))
            })
            .min_by_key(|(index, target)| (target.priority(), *index))
            .map(|(_, target)| target);
        // The original search visited declarations before bodies, with
        // functions and declarations in program order on equal spans.
        declarations
            .into_iter()
            .chain(body)
            .min_by_key(Target::priority)
    }
}

fn function_extent(function: &hir::Function) -> Span {
    let body = function.body.span;
    // Parameters, captures and contract expressions can lie outside the
    // body block. Include their spans in the conservative lookup boundary.
    function
        .locals
        .iter()
        .map(|local| local.span)
        .chain(
            function
                .expressions
                .iter()
                .map(|expression| expression.span),
        )
        .filter(|span| span.file == body.file)
        .fold(body, Span::join)
}

struct Positions<T> {
    entries: Vec<Position<T>>,
}

struct Position<T> {
    span: Span,
    max_end: u32,
    value: T,
}

impl<T> Position<T> {
    fn width(&self) -> u32 {
        self.span.end - self.span.start
    }

    fn specificity(&self) -> (u32, u32) {
        (self.width(), self.span.start)
    }
}

impl<T> Positions<T> {
    fn new(entries: impl Iterator<Item = (Span, T)>) -> Self {
        let mut entries: Vec<_> = entries
            .map(|(span, value)| Position {
                span,
                max_end: span.end,
                value,
            })
            .collect();
        entries.sort_unstable_by_key(|entry| entry.span);
        let mut last = None;
        for entry in &mut entries {
            if let Some((file, end)) = last
                && file == entry.span.file
            {
                entry.max_end = std::cmp::max(end, entry.span.end);
            }
            last = Some((entry.span.file, entry.max_end));
        }
        Self { entries }
    }

    fn containing(&self, point: Span) -> impl Iterator<Item = &Position<T>> {
        let stop = self.entries.partition_point(|entry| {
            (entry.span.file, entry.span.start) <= (point.file, point.start)
        });
        self.entries[..stop]
            .iter()
            .rev()
            .take_while(move |entry| entry.span.file == point.file && point.start < entry.max_end)
            .filter(move |entry| point.start < entry.span.end)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::source::FileId;

    #[test]
    fn overlapping_ranges_and_file_boundaries_find_all_containing_spans() {
        let positions = Positions::new(
            [
                (Span::new(FileId(1), 4, 7), 1),
                (Span::new(FileId(0), 0, 20), 2),
                (Span::new(FileId(0), 9, 12), 3),
                (Span::new(FileId(0), 4, 7), 4),
            ]
            .into_iter(),
        );
        let at = |file, offset| {
            positions
                .containing(Span::new(FileId(file), offset, offset))
                .map(|entry| entry.value)
                .collect::<Vec<_>>()
        };
        assert_eq!(at(0, 4), [4, 2]);
        assert_eq!(at(0, 7), [2]);
        assert_eq!(at(0, 11), [3, 2]);
        assert_eq!(at(0, 19), [2]);
        assert!(at(0, 20).is_empty());
        assert_eq!(at(1, 5), [1]);
        assert!(at(1, 8).is_empty());
    }
}
