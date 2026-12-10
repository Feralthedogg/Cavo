use super::ModuleLookup;
use crate::{
    hir::{DefId, Local, ModuleId},
    source::{FileId, Span},
    symbol::Symbol,
    types::TyId,
};
use std::collections::{BTreeMap, BTreeSet, HashMap};

#[derive(Debug, Default)]
pub(crate) struct Navigation {
    pub definitions: HashMap<Span, DefId>,
    pub fields: HashMap<Span, FieldReference>,
    pub contextual_patterns: HashMap<Span, DefId>,
    pub locals: BTreeMap<Span, LocalReference>,
    pub shorthands: HashMap<Span, FieldShorthand>,
    pub module_lookup: ModuleLookup,
    variant_field_spans: HashMap<DefId, Vec<Span>>,
    source_files: BTreeSet<FileId>,
    file_modules: BTreeMap<FileId, ModuleId>,
    bodies: BTreeMap<FileId, Vec<LexicalBody>>,
}

impl Navigation {
    pub(crate) fn for_editor(files: impl IntoIterator<Item = FileId>) -> Self {
        Self {
            source_files: files.into_iter().collect(),
            ..Self::default()
        }
    }

    pub(super) fn clear_resolution(&mut self) {
        let source_files = std::mem::take(&mut self.source_files);
        *self = Self {
            source_files,
            ..Self::default()
        };
    }

    pub(super) fn record_module(&mut self, file: FileId, module: ModuleId) {
        if self.tracks_source(file) {
            self.file_modules.insert(file, module);
        }
    }

    pub(super) fn declare_variant_fields(
        &mut self,
        variant: DefId,
        fields: impl ExactSizeIterator<Item = (Span, TyId)>,
    ) {
        let mut spans = Vec::with_capacity(fields.len());
        for (span, ty) in fields {
            spans.push(span);
            if self.tracks_source(span.file) {
                self.reference_field(span, span, ty);
            }
        }
        self.variant_field_spans.insert(variant, spans);
    }

    pub(super) fn reference_variant_field(
        &mut self,
        variant: DefId,
        index: usize,
        span: Span,
        ty: TyId,
    ) {
        if let Some(&definition) = self
            .variant_field_spans
            .get(&variant)
            .and_then(|spans| spans.get(index))
        {
            self.reference_field(span, definition, ty);
        }
    }

    pub(super) fn reference_field(&mut self, span: Span, definition: Span, ty: TyId) {
        self.fields.insert(span, FieldReference { definition, ty });
    }

    pub(crate) fn tracks_source(&self, file: FileId) -> bool {
        self.source_files.contains(&file)
    }

    pub(crate) fn module(&self, file: FileId) -> Option<ModuleId> {
        self.file_modules.get(&file).copied()
    }

    pub fn local_definition(&self, mut span: Span) -> Span {
        // Captures point to their enclosing binding, and OR alternatives
        // point to the first alternative. Both links go backwards in source.
        while let Some(local) = self.locals.get(&span)
            && local.definition < span
        {
            span = local.definition;
        }
        span
    }

    pub(super) fn begin_body(&self, extent: Span) -> Option<EditorBody> {
        self.source_files
            .contains(&extent.file)
            .then(|| EditorBody {
                extent,
                scopes: vec![extent],
                bindings: Vec::new(),
            })
    }

    pub(super) fn finish_body(&mut self, mut body: EditorBody) {
        body.bindings.sort_by_key(|binding| binding.visible.start);
        self.bodies
            .entry(body.extent.file)
            .or_default()
            .push(LexicalBody {
                extent: body.extent,
                bindings: body.bindings,
            });
    }

    pub(crate) fn visible_locals(&self, point: Span) -> impl Iterator<Item = &VisibleLocal> {
        self.bodies
            .get(&point.file)
            .into_iter()
            .flatten()
            .filter(|body| contains(body.extent, point))
            // The innermost closure has its own capture and parameter bindings.
            .min_by_key(|body| body.extent.end - body.extent.start)
            .into_iter()
            .flat_map(|body| &body.bindings)
            .filter(move |binding| contains(binding.visible, point))
    }
}

#[derive(Clone, Copy, Debug)]
pub(crate) struct FieldReference {
    pub definition: Span,
    pub ty: TyId,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum FieldShorthand {
    Initializer,
    Pattern,
}

#[derive(Clone, Copy, Debug)]
pub(crate) struct LocalReference {
    pub definition: Span,
    pub ty: TyId,
}

#[derive(Debug)]
struct LexicalBody {
    extent: Span,
    bindings: Vec<VisibleLocal>,
}

#[derive(Debug)]
pub(crate) struct VisibleLocal {
    pub name: Symbol,
    pub ty: TyId,
    visible: Span,
}

pub(super) struct EditorBody {
    extent: Span,
    pub(super) scopes: Vec<Span>,
    bindings: Vec<VisibleLocal>,
}

impl EditorBody {
    pub(super) fn bind(&mut self, local: &Local, available: u32) {
        let scope = *self.scopes.last().expect("editor body has a source scope");
        let start = available.max(scope.start);
        if start < scope.end && local.span.file == scope.file {
            self.bindings.push(VisibleLocal {
                name: local.name,
                ty: local.ty,
                visible: Span::new(scope.file, start, scope.end),
            });
        }
    }
}

fn contains(extent: Span, point: Span) -> bool {
    extent.file == point.file && extent.start <= point.start && point.start < extent.end
}
