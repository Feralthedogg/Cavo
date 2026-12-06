//! Retain the successful glue segments and effect inputs of verified MIR.
//! A segment can only be restored at its original canonical glue prefix.

use super::{Error, Glue, GlueId, Glues, Structural, TyId, elaborate_body};
use crate::{
    hir,
    mir::{self, editor::ActiveEntries},
    types::{InternReads, TypeContext},
};
use std::collections::HashMap;

mod matching;
pub(in crate::mir) use matching::GlueMatch;

pub(in crate::mir) struct Cache {
    pub effects: EffectInputs,
    intern_reads: InternReads,
    // A previous elaboration that extended the type arena must be replayed
    // normally. A compact glue segment cannot reproduce those type writes.
    stable_types: bool,
}

#[derive(Clone, Copy)]
pub(in crate::mir) struct Previous<'a> {
    pub cache: &'a Cache,
    pub types: &'a TypeContext,
    pub properties: &'a Structural,
    pub same: &'a [bool],
}

impl Previous<'_> {
    fn same_inputs(&self, types: &TypeContext, properties: &Structural) -> bool {
        if !self.cache.stable_types {
            return false;
        }
        if self.types == types
            && (std::ptr::eq(self.properties, properties) || self.properties == properties)
        {
            return true;
        }
        let Some(compatibility) = types.editor_compatibility(self.types) else {
            return false;
        };
        if compatibility.has_retired {
            if !self.cache.intern_reads.are_active(types) {
                return false;
            }
            let active = ActiveEntries(types);
            if !self
                .cache
                .effects
                .glue
                .iter()
                .all(|entry| active.glue(entry))
            {
                return false;
            }
        }
        properties.same_drop_facts(self.properties, types, self.types)
    }
}

#[derive(Default)]
pub(in crate::mir) struct EffectInputs {
    pub glue: Vec<Glue>,
    value_glue: HashMap<TyId, GlueId>,
    functions: Vec<Function>,
    invocations: Vec<GlueId>,
}

struct Function {
    definition: hir::DefId,
    glue_end: usize,
    invocations_end: usize,
}

impl EffectInputs {
    pub fn value_glue(&self, ty: TyId) -> Option<GlueId> {
        self.value_glue.get(&ty).copied()
    }

    pub fn invocations(&self, index: usize, definition: hir::DefId) -> Option<&[GlueId]> {
        let function = self.functions.get(index)?;
        let start = self.before(index).map_or(0, |body| body.invocations_end);
        (function.definition == definition)
            .then(|| &self.invocations[start..function.invocations_end])
    }

    fn before(&self, index: usize) -> Option<&Function> {
        index
            .checked_sub(1)
            .map(|previous| &self.functions[previous])
    }

    fn segment(&self, index: usize) -> &[Glue] {
        let start = self.before(index).map_or(0, |body| body.glue_end);
        &self.glue[start..self.functions[index].glue_end]
    }

    fn record(
        &mut self,
        definition: hir::DefId,
        glue_end: usize,
        invocations: impl IntoIterator<Item = GlueId>,
    ) {
        self.invocations.extend(invocations);
        self.functions.push(Function {
            definition,
            glue_end,
            invocations_end: self.invocations.len(),
        });
    }
}

pub(in crate::mir) fn elaborate(
    core: &mir::Program,
    hir: &mut hir::Program,
    properties: &Structural,
    input_types: &TypeContext,
    previous: Option<Previous<'_>>,
) -> Result<(Cache, usize), Error> {
    let previous = previous.filter(|old| {
        old.same_inputs(input_types, properties)
            && old.same.len() == core.functions.len()
            && old
                .cache
                .effects
                .functions
                .iter()
                .map(|body| body.definition)
                .eq(core.functions.iter().map(|body| body.definition))
    });
    hir.types.record_editor_interns();
    let checked = elaborate_bodies(core, hir, properties, input_types, previous);
    let mut intern_reads = hir.types.take_editor_interns();
    let (effects, reused) = checked?;
    if reused != 0 {
        let old = previous.expect("reused cleanup has a previous cache");
        intern_reads.include(&old.cache.intern_reads);
    }
    let stable_types = &hir.types == input_types;
    Ok((
        Cache {
            effects,
            intern_reads,
            stable_types,
        },
        reused,
    ))
}

fn elaborate_bodies(
    core: &mir::Program,
    hir: &mut hir::Program,
    properties: &Structural,
    input_types: &TypeContext,
    mut previous: Option<Previous<'_>>,
) -> Result<(EffectInputs, usize), Error> {
    let mut glue = Glues::new(hir, properties);
    let mut effects = EffectInputs::default();
    let mut reused = 0;
    for (index, body) in core.functions.iter().enumerate() {
        if let Some(old) = previous
            && old.same[index]
        {
            for entry in old.cache.effects.segment(index) {
                glue.append(entry.clone());
            }
            let invocations = old
                .cache
                .effects
                .invocations(index, body.definition)
                .expect("verified cleanup body order");
            effects.record(
                body.definition,
                glue.entries.len(),
                invocations.iter().copied(),
            );
            reused += 1;
            continue;
        }
        let start = glue.entries.len();
        let lowered = elaborate_body(body, &mut glue)?;
        effects.record(
            lowered.definition,
            glue.entries.len(),
            lowered.invoked_glues(),
        );
        // Subsequent segments may use earlier IDs or budget for a first use.
        // Preserve both by requiring the same ordered delta at this boundary.
        previous = previous.filter(|old| {
            old.cache.effects.segment(index) == &glue.entries[start..]
                && &glue.hir.types == input_types
        });
    }
    effects.glue = glue.entries;
    effects.value_glue = glue.indices;
    Ok((effects, reused))
}
