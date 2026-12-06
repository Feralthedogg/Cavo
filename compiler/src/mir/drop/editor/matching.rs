//! Match only the cleanup graph used by a cached direct effect scan.

use super::{EffectInputs, Glue, GlueId, TyId};
use crate::mir::drop::GlueKind;
use std::collections::HashMap;

pub(in crate::mir) struct GlueMatch<'a> {
    previous: &'a EffectInputs,
    current: &'a EffectInputs,
    remapped: Option<Remapped>,
}

struct Remapped {
    previous: Vec<GlueId>,
    current: Vec<GlueId>,
}

impl<'a> GlueMatch<'a> {
    pub fn new(previous: &'a EffectInputs, current: &'a EffectInputs) -> Option<Self> {
        let remapped = if previous.glue == current.glue && previous.value_glue == current.value_glue
        {
            None
        } else {
            let mut shapes = HashMap::new();
            Some(Remapped {
                previous: intern_shapes(&previous.glue, &mut shapes)?,
                current: intern_shapes(&current.glue, &mut shapes)?,
            })
        };
        Some(Self {
            previous,
            current,
            remapped,
        })
    }

    pub fn function(&self, index: usize, value_reads: &[TyId]) -> bool {
        let Some(body) = self.current.functions.get(index) else {
            return false;
        };
        let (Some(previous), Some(current)) = (
            self.previous.invocations(index, body.definition),
            self.current.invocations(index, body.definition),
        ) else {
            return false;
        };
        let Some(ids) = &self.remapped else {
            return previous == current;
        };
        previous.len() == current.len()
            && previous
                .iter()
                .zip(current)
                .all(|(&before, &after)| ids.same_root(before, after))
            && value_reads.iter().all(|&ty| {
                match (self.previous.value_glue(ty), self.current.value_glue(ty)) {
                    (Some(before), Some(after)) => ids.same_root(before, after),
                    (None, None) => true,
                    _ => false,
                }
            })
    }
}

impl Remapped {
    fn same_root(&self, previous: GlueId, current: GlueId) -> bool {
        self.previous
            .get(previous.0 as usize)
            .is_some_and(|id| Some(id) == self.current.get(current.0 as usize))
    }
}

fn intern_shapes(glue: &[Glue], shapes: &mut HashMap<Glue, GlueId>) -> Option<Vec<GlueId>> {
    let mut ids = Vec::with_capacity(glue.len());
    for entry in glue {
        // Elaboration appends children before their parent. Interning the
        // complete remapped row makes equality independent of table order.
        let shape = remap_children(entry.clone(), &ids)?;
        let next = GlueId(shapes.len() as u32);
        ids.push(*shapes.entry(shape).or_insert(next));
    }
    Some(ids)
}

fn remap_children(mut glue: Glue, ids: &[GlueId]) -> Option<Glue> {
    let remap = |id: &mut GlueId| {
        *id = *ids.get(id.0 as usize)?;
        Some(())
    };
    use GlueKind as G;
    match &mut glue.kind {
        G::Record(fields) => {
            for field in fields {
                remap(&mut field.glue)?;
            }
        }
        G::Enum(variants) => {
            for id in variants.iter_mut().flat_map(|variant| &mut variant.fields) {
                remap(id)?;
            }
        }
        G::Array { element, .. }
        | G::SymbolicArray { element, .. }
        | G::Channel { element, .. }
        | G::Mutex { element }
        | G::Shared { element }
        | G::Owned { element }
        | G::Vector { element }
        | G::ArrayTail { element, .. } => remap(element)?,
        G::User { fields, .. } => remap(fields)?,
        G::TaskHandle
        | G::Supervisor
        | G::Observation
        | G::Trivial
        | G::MutexGuard
        | G::Condvar
        | G::Weak
        | G::ErasedOwned
        | G::Destructor { .. }
        | G::Parameter { .. }
        | G::Manual => {}
    }
    Some(glue)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::hir::DefId;

    const ELEMENT: TyId = TyId(7);
    const VECTOR: TyId = TyId(8);

    fn inputs(prefix: Option<Glue>, element: GlueKind, register: bool) -> EffectInputs {
        let mut glue: Vec<_> = prefix.into_iter().collect();
        let element_id = GlueId(glue.len() as u32);
        glue.push(Glue {
            ty: ELEMENT,
            kind: element,
        });
        let vector = GlueId(glue.len() as u32);
        glue.push(Glue {
            ty: VECTOR,
            kind: GlueKind::Vector {
                element: element_id,
            },
        });
        let mut inputs = EffectInputs {
            glue,
            ..EffectInputs::default()
        };
        inputs.record(DefId(0), inputs.glue.len(), [vector]);
        inputs.record(DefId(1), inputs.glue.len(), []);
        if register {
            inputs.value_glue.insert(VECTOR, vector);
        }
        inputs
    }

    #[test]
    fn roots_follow_their_children_across_ids_and_detect_changes() {
        let previous = inputs(None, GlueKind::Trivial, true);
        let shifted = inputs(
            Some(Glue {
                ty: TyId(9),
                kind: GlueKind::Condvar,
            }),
            GlueKind::Trivial,
            true,
        );
        let matched = GlueMatch::new(&previous, &shifted).unwrap();
        assert!(matched.function(0, &[]));
        assert!(matched.function(1, &[VECTOR]));

        let different_child = inputs(None, GlueKind::Weak, true);
        let matched = GlueMatch::new(&previous, &different_child).unwrap();
        assert!(!matched.function(0, &[]));
        assert!(!matched.function(1, &[VECTOR]));
    }

    #[test]
    fn a_value_lookup_observes_appearance_and_disappearance() {
        let registered = inputs(None, GlueKind::Trivial, true);
        let absent = inputs(None, GlueKind::Trivial, false);
        for (previous, current) in [(&registered, &absent), (&absent, &registered)] {
            let matched = GlueMatch::new(previous, current).unwrap();
            assert!(matched.function(0, &[]));
            assert!(!matched.function(1, &[VECTOR]));
            assert!(matched.function(1, &[TyId(9)]));
        }
    }
}
