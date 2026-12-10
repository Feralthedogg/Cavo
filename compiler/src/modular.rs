//! Stable declaration contracts. Callers use these bounds; implementation
//! inference is retained separately and must refine every published promise.
pub mod capsule;
mod syntax;
mod verify;
pub(crate) use syntax::chunks;
pub(crate) use syntax::is_contract_attribute;
pub(crate) use syntax::{DeclaredRow, RowBound, collect};
pub(crate) use verify::analyze;
pub(crate) use verify::{Refinements, analyze_editor};

use crate::{external::ReferenceStore, hir, mir::effects::Effect, source::Span};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Debug, Default)]
pub struct Declarations {
    pub(crate) function_values: BTreeMap<hir::DefId, hir::function_values::Value>,
    pub(crate) callables: BTreeMap<hir::DefId, hir::callables::Bound>,
    pub(crate) callable_owners: BTreeMap<hir::DefId, Vec<hir::DefId>>,
    pub(crate) effect_aliases: BTreeMap<hir::DefId, BTreeSet<Effect>>,
    pub(crate) effect_alias_uses: BTreeMap<hir::DefId, Vec<EffectAliasUse>>,
    pub(crate) interface_effects: Option<capsule::EffectEdits>,
    pub(crate) method_arguments: BTreeMap<hir::DefId, Vec<crate::types::GenericArg>>,
    pub assumptions: BTreeMap<hir::DefId, BTreeSet<crate::contracts::Trust>>,
    pub functions: BTreeMap<hir::DefId, Contract>,
    pub imported: BTreeMap<hir::DefId, String>,
    /// Concrete Drop bodies whose cleanup summary was proved in this image.
    pub(crate) image_drops: BTreeSet<hir::DefId>,
}

#[derive(Clone, Copy, Debug)]
pub(crate) struct EffectAliasUse {
    pub(crate) reference: Span,
    pub(crate) declaration: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Contract {
    pub upper: BTreeSet<Effect>,
    pub row: Option<crate::types::EffectRowId>,
    pub bounded: bool,
    pub pure: bool,
    pub no_retain: bool,
    pub no_callback: bool,
    pub no_free: bool,
    pub reads: Option<Vec<String>>,
    pub writes: Option<Vec<String>>,
    pub returns: Option<Vec<String>>,
    pub normal: Vec<ReferenceStore>,
    pub panic: Vec<ReferenceStore>,
    pub cancel: Vec<ReferenceStore>,
    pub explicit: bool,
    /// The implementation uses the trait method's effect envelope.
    pub(crate) inherited_effects: bool,
    pub affinity: bool,
    pub span: Span,
}

impl Contract {
    pub(crate) fn memory_read_only(&self) -> bool {
        self.writes
            .as_ref()
            .map_or_else(|| self.upper.is_empty(), Vec::is_empty)
            && self.normal.is_empty()
            && self.panic.is_empty()
            && self.cancel.is_empty()
    }

    pub(crate) fn cleanup_safe(&self) -> bool {
        crate::mir::effects::cleanup_safe_bound(self.bounded, &self.upper)
    }
    pub(crate) fn conservative(span: Span) -> Self {
        Self {
            upper: crate::mir::effects::all_effects(),
            row: None,
            bounded: false,
            pure: false,
            no_retain: false,
            no_callback: false,
            no_free: false,
            reads: None,
            writes: None,
            returns: None,
            normal: Vec::new(),
            panic: Vec::new(),
            cancel: Vec::new(),
            explicit: false,
            inherited_effects: false,
            affinity: false,
            span,
        }
    }
}

pub(crate) fn usable(program: &hir::Program, definition: hir::DefId) -> bool {
    program.modular.callables.contains_key(&definition)
        || program.modular.function_values.contains_key(&definition)
        || program
            .functions
            .iter()
            .any(|function| function.definition == definition)
        || program.modular.imported.contains_key(&definition)
        || program.traits.iter().any(|item| {
            item.methods
                .iter()
                .any(|method| method.definition == definition)
        })
}

#[derive(Debug, Default)]
pub struct Report {
    pub diagnostics: Vec<crate::diagnostic::Diagnostic>,
}
