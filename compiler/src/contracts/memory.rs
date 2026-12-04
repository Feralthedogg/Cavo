//! Finite memory facts. Joins keep only guarantees present on every incoming
//! edge; a forgotten fact is Unknown, never a definite-free witness.

use super::*;
use crate::mir::{LocalId, Place, Projection};
use std::collections::{BTreeMap, BTreeSet};
mod numeric;
mod slots;
pub(crate) use numeric::{Affine, Bounds, Comparison, Symbol};
use slots::Slots;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum AllocationId {
    Local(u32),
    Input(u32),
    Heap(u32),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Truth {
    Yes,
    No,
    Unknown,
}

impl Truth {
    pub fn join(self, other: Self) -> Self {
        if self == other { self } else { Self::Unknown }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Basis {
    pub event: EventId,
    pub span: Span,
    pub trust: BTreeSet<Trust>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Allocation {
    pub initialized_type: Option<crate::types::TyId>,
    pub raw_touched: bool,
    pub live: Truth,
    pub initialized: Truth,
    pub initialized_ranges: BTreeSet<(u64, u64, u32)>,
    pub uninitialized_ranges: BTreeSet<(u64, u64)>,
    pub symbolic_cell: Option<SymbolicCell>,
    pub extent: Option<u64>,
    pub dynamic_extent: Option<Affine>,
    pub alignment: u64,
    pub owned: Truth,
    pub basis: Basis,
    pub invalidation: Option<Basis>,
    pub active_union: Option<u32>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct SymbolicCell {
    pub offset: Affine,
    pub ty: crate::types::TyId,
    pub initialized: bool,
}

impl Allocation {
    pub fn typed_contents_intact(&self) -> bool {
        self.initialized == Truth::Yes && !self.raw_touched && self.uninitialized_ranges.is_empty()
    }

    pub fn byte_extent(&self) -> Option<Affine> {
        self.extent
            .map(Affine::constant)
            .or_else(|| self.dynamic_extent.clone())
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Pointer {
    pub owned: Truth,
    pub ancestors: BTreeSet<EventId>,
    pub raw: bool,
    pub allocation: AllocationId,
    pub offset: Option<u64>,
    pub dynamic_offset: Option<Affine>,
    pub slice_length: Option<Affine>,
    pub checked_element: Option<CheckedElement>,
    pub readable: Truth,
    pub writable: Truth,
    pub unaligned: bool,
    pub expired: bool,
    pub basis: Basis,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum CheckedElement {
    Borrow(crate::types::TyId),
    Slice(crate::types::TyId),
}

impl Pointer {
    pub fn byte_offset(&self) -> Option<Affine> {
        self.offset
            .map(Affine::constant)
            .or_else(|| self.dynamic_offset.clone())
    }

    pub fn set_offset(&mut self, offset: Option<Affine>) {
        self.offset = offset.as_ref().and_then(Affine::as_constant);
        self.dynamic_offset = offset.filter(|_| self.offset.is_none());
        self.checked_element = None;
        self.slice_length = None;
    }
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(crate) struct Value {
    pub opaque_references: bool,
    pub active_union: Option<u32>,
    pub trust: BTreeSet<Trust>,
    pub function: Option<hir::DefId>,
    pub pointer: Option<Pointer>,
    pub integer: Option<u64>,
    pub number: Option<Affine>,
    pub comparison: Option<Comparison>,
    pub boolean: Option<bool>,
    pub branch_bounds: Option<Box<[Bounds; 2]>>,
    pub fields: BTreeMap<Vec<u32>, Value>,
}

impl Value {
    pub fn amount(&self) -> Option<Affine> {
        self.integer
            .map(Affine::constant)
            .or_else(|| self.number.clone())
    }

    pub fn aggregate(fields: BTreeMap<Vec<u32>, Value>, active_union: Option<u32>) -> Self {
        let trust = fields
            .values()
            .flat_map(|value| value.trust.iter().cloned())
            .collect();
        Self {
            fields,
            active_union,
            trust,
            ..Self::default()
        }
    }
    #[cfg(test)]
    pub fn join(&mut self, other: &Self) {
        let _ = self.join_changed(other);
    }

    pub fn join_changed(&mut self, other: &Self) -> bool {
        let mut changed = self.join_branch_bounds(other);
        let opaque = self.opaque_references | other.opaque_references;
        changed |= opaque != self.opaque_references;
        self.opaque_references = opaque;
        if self.active_union != other.active_union && self.active_union.is_some() {
            self.active_union = None;
            changed = true;
        }
        let trust_before = self.trust.len();
        self.trust.extend(other.trust.iter().cloned());
        changed |= self.trust.len() != trust_before;
        if self.function != other.function && self.function.is_some() {
            self.function = None;
            changed = true;
        }
        if self.pointer != other.pointer && self.pointer.is_some() {
            self.pointer = None;
            changed = true;
        }
        if self.integer != other.integer && self.integer.is_some() {
            self.integer = None;
            changed = true;
        }
        changed |= clear_opt(&mut self.number, &other.number);
        changed |= clear_opt(&mut self.comparison, &other.comparison);
        if self.boolean != other.boolean && self.boolean.is_some() {
            self.boolean = None;
            changed = true;
        }
        let fields_before = self.fields.len();
        self.fields.retain(|path, value| {
            let Some(other) = other.fields.get(path) else {
                return false;
            };
            changed |= value.join_changed(other);
            true
        });
        changed |= self.fields.len() != fields_before;
        changed
    }

    pub fn capture_branch_bounds(&mut self, ambient: &Bounds) {
        if !self.trust.is_empty() {
            return;
        }
        let bounds = std::array::from_fn(|index| {
            let taken = index != 0;
            if self.boolean == Some(!taken) {
                return Bounds::default();
            }
            let mut facts = self.branch_facts(taken).cloned().unwrap_or_default();
            if let Some(comparison) = &self.comparison {
                comparison.refine(taken, &mut facts);
            }
            facts.extend(ambient);
            facts.limit_branch_snapshot();
            facts
        });
        if bounds.iter().any(|facts| !facts.is_empty()) {
            self.branch_bounds = Some(Box::new(bounds));
        }
    }

    pub fn branch_facts(&self, taken: bool) -> Option<&Bounds> {
        Some(&self.branch_bounds.as_ref()?[usize::from(taken)])
    }

    fn join_branch_bounds(&mut self, other: &Self) -> bool {
        if self.branch_bounds.is_none() && other.branch_bounds.is_none() {
            return false;
        }
        // Each outcome must retain only the facts shared by incoming paths
        // that can produce it. A short-circuited constant may rule out one.
        let facts = std::array::from_fn(|index| {
            let taken = index != 0;
            if self.boolean == Some(!taken) {
                return other.branch_facts(taken).cloned().unwrap_or_default();
            }
            let mut facts = self.branch_facts(taken).cloned().unwrap_or_default();
            if other.boolean != Some(!taken) {
                if let Some(other) = other.branch_facts(taken) {
                    facts.merge(other);
                } else {
                    return Bounds::default();
                }
            }
            facts
        });
        let merged = facts
            .iter()
            .any(|facts| !facts.is_empty())
            .then(|| Box::new(facts));
        if self.branch_bounds == merged {
            return false;
        }
        self.branch_bounds = merged;
        true
    }

    pub fn havoc(&mut self) {
        self.opaque_references |= self.pointer.as_ref().is_some_and(|pointer| !pointer.raw);
        self.pointer = None;
        self.function = None;
        self.integer = None;
        self.number = None;
        self.comparison = None;
        self.boolean = None;
        self.branch_bounds = None;
        self.active_union = None;
        for field in self.fields.values_mut() {
            field.havoc();
        }
    }

    pub fn expire(&mut self, allocation: AllocationId) {
        if let Some(pointer) = &mut self.pointer
            && pointer.allocation == allocation
        {
            pointer.expired = true;
        }
        for value in self.fields.values_mut() {
            value.expire(allocation);
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct State {
    pub places: Slots<Option<CapturedPlace>>,
    pub scopes: Vec<crate::mir::ScopeId>,
    pub values: Slots<Value>,
    pub allocations: BTreeMap<AllocationId, Allocation>,
    pub bounds: Bounds,
    pub assumptions: Vec<Fact>,
    pub contents: BTreeMap<(AllocationId, u64), Value>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum FieldStep {
    Field(u32),
    UnionField(u32),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum CapturedPlace {
    Local {
        local: LocalId,
        steps: Vec<FieldStep>,
    },
    Indirect {
        pointer: Pointer,
        steps: Vec<FieldStep>,
    },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Fact {
    pub permissions: Freshness,
    pub contents: Freshness,
    pub scope: crate::mir::ScopeId,
    pub predicate: MemoryPredicate,
    pub value: Value,
    pub count: Option<Affine>,
    pub ty: crate::types::TyId,
    pub basis: Basis,
    pub operands: Vec<Value>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Freshness {
    Current,
    Invalidated,
}

impl State {
    pub fn new_reference(&mut self) {
        for fact in &mut self.assumptions {
            fact.permissions = Freshness::Invalidated;
        }
    }
    pub fn memory_write(&mut self) {
        for fact in &mut self.assumptions {
            fact.contents = Freshness::Invalidated;
        }
    }
    pub fn memory_free(&mut self) {
        self.assumptions.retain(|fact| {
            matches!(
                fact.predicate,
                MemoryPredicate::Scalar | MemoryPredicate::NoRetain | MemoryPredicate::NoCallback
            )
        });
    }
    pub fn new(locals: usize) -> Self {
        Self {
            places: Slots::new(locals),
            scopes: Vec::new(),
            values: Slots::new(locals),
            allocations: BTreeMap::new(),
            bounds: Bounds::default(),
            assumptions: Vec::new(),
            contents: BTreeMap::new(),
        }
    }

    pub fn merge(&mut self, other: &Self) -> bool {
        let mut changed = self.places.join_changed(&other.places, |place, other| {
            if place != other && place.is_some() {
                *place = None;
                true
            } else {
                false
            }
        });
        changed |= self.values.join_changed(&other.values, Value::join_changed);
        changed |= self.bounds.merge(&other.bounds);
        let allocations_before = self.allocations.len();
        self.allocations.retain(|id, allocation| {
            let Some(right) = other.allocations.get(id) else {
                return false;
            };
            changed |= merge_allocation(allocation, right);
            true
        });
        changed |= self.allocations.len() != allocations_before;
        let assumptions_before = self.assumptions.len();
        self.assumptions
            .retain(|fact| other.assumptions.contains(fact));
        changed |= self.assumptions.len() != assumptions_before;
        let contents_before = self.contents.len();
        self.contents.retain(|key, value| {
            let Some(right) = other.contents.get(key) else {
                return false;
            };
            changed |= value.join_changed(right);
            true
        });
        changed |= self.contents.len() != contents_before;
        changed
    }

    pub fn expire(&mut self, id: AllocationId, basis: Basis) {
        if let Some(allocation) = self.allocations.get_mut(&id) {
            allocation.live = Truth::No;
            allocation.owned = Truth::No;
            allocation.invalidation = Some(basis);
        }
        // Expiring an allocation leaves the exact default Value unchanged.
        for value in self.values.iter_mut() {
            value.expire(id);
        }
        for capture in self.places.iter_mut() {
            if let Some(CapturedPlace::Indirect { pointer, .. }) = capture
                && pointer.allocation == id
            {
                pointer.expired = true;
            }
        }
        self.contents.retain(|(allocation, _), value| {
            value.expire(id);
            *allocation != id
        });
        self.assumptions.retain(|fact| {
            fact.value
                .pointer
                .as_ref()
                .is_none_or(|p| p.allocation != id)
        });
    }

    pub fn canonicalize(&mut self) {
        self.values.canonicalize();
        self.places.canonicalize();
    }

    pub fn local(&self, local: LocalId) -> &Value {
        &self.values[local.0 as usize]
    }
    pub fn local_mut(&mut self, local: LocalId) -> &mut Value {
        &mut self.values[local.0 as usize]
    }
    pub fn local_storage(&mut self, local: LocalId) -> (&mut Value, Option<&mut Allocation>) {
        (
            &mut self.values[local.0 as usize],
            self.allocations.get_mut(&AllocationId::Local(local.0)),
        )
    }

    pub fn read(&self, place: &Place) -> Value {
        if place.projection.first() == Some(&Projection::Deref)
            && let Some(capture) = &self.places[place.local.0 as usize]
        {
            return self.project(self.read_capture(capture), &place.projection[1..]);
        }
        let mut value = self.local(place.local).clone();
        value = self.project(value, &place.projection);
        value
    }

    pub fn read_capture(&self, place: &CapturedPlace) -> Value {
        let (mut value, steps) = match place {
            CapturedPlace::Local { local, steps } => (self.local(*local).clone(), steps),
            CapturedPlace::Indirect { pointer, steps } => {
                if pointer.expired {
                    return Value::default();
                }
                let value = match pointer.allocation {
                    AllocationId::Local(local) if pointer.offset == Some(0) => {
                        self.values[local as usize].clone()
                    }
                    _ => pointer
                        .offset
                        .and_then(|offset| self.contents.get(&(pointer.allocation, offset)))
                        .cloned()
                        .unwrap_or_default(),
                };
                (value, steps)
            }
        };
        if let CapturedPlace::Indirect { pointer, .. } = place {
            value.trust.extend(pointer.basis.trust.iter().cloned());
        }
        for step in steps {
            let inherited = value.trust.clone();
            let (FieldStep::Field(field) | FieldStep::UnionField(field)) = step;
            value = value.fields.get(&vec![*field]).cloned().unwrap_or_default();
            value.trust.extend(inherited);
        }
        value
    }

    fn project(&self, mut value: Value, projections: &[Projection]) -> Value {
        for projection in projections {
            let mut inherited = value.trust.clone();
            if let Some(pointer) = &value.pointer {
                inherited.extend(pointer.basis.trust.iter().cloned());
            }
            match projection {
                Projection::Field(field) => {
                    value = value.fields.get(&vec![*field]).cloned().unwrap_or_default()
                }
                Projection::Downcast(_) => {}
                Projection::Deref => {
                    value = value
                        .pointer
                        .as_ref()
                        .and_then(|p| {
                            if p.expired {
                                return None;
                            }
                            match p.allocation {
                                AllocationId::Local(local) if p.offset == Some(0) => {
                                    self.values.get(local as usize)
                                }
                                _ => p
                                    .offset
                                    .and_then(|offset| self.contents.get(&(p.allocation, offset))),
                            }
                        })
                        .cloned()
                        .unwrap_or_default();
                }
                Projection::Index(index) => {
                    let key = self
                        .local(*index)
                        .integer
                        .and_then(|value| u32::try_from(value).ok());
                    value = key
                        .and_then(|key| value.fields.get(&vec![key]).cloned())
                        .unwrap_or_default();
                }
            }
            value.trust.extend(inherited);
        }
        value
    }
}

fn join_truth(target: &mut Truth, right: Truth) -> bool {
    let joined = target.join(right);
    let changed = joined != *target;
    *target = joined;
    changed
}

fn clear_opt<T: PartialEq>(target: &mut Option<T>, right: &Option<T>) -> bool {
    if target != right && target.is_some() {
        *target = None;
        return true;
    }
    false
}

fn retain_set<T: Ord>(target: &mut BTreeSet<T>, right: &BTreeSet<T>) -> bool {
    let before = target.len();
    target.retain(|item| right.contains(item));
    target.len() != before
}

fn merge_allocation(allocation: &mut Allocation, right: &Allocation) -> bool {
    let mut changed = join_truth(&mut allocation.live, right.live);
    changed |= clear_opt(&mut allocation.initialized_type, &right.initialized_type);
    if right.raw_touched && !allocation.raw_touched {
        allocation.raw_touched = true;
        changed = true;
    }
    changed |= join_truth(&mut allocation.initialized, right.initialized);
    if allocation.initialized == Truth::No
        && allocation.initialized_ranges != right.initialized_ranges
    {
        allocation.initialized = Truth::Unknown;
        changed = true;
    }
    changed |= retain_set(
        &mut allocation.initialized_ranges,
        &right.initialized_ranges,
    );
    changed |= retain_set(
        &mut allocation.uninitialized_ranges,
        &right.uninitialized_ranges,
    );
    changed |= clear_opt(&mut allocation.symbolic_cell, &right.symbolic_cell);
    changed |= join_truth(&mut allocation.owned, right.owned);
    changed |= clear_opt(&mut allocation.extent, &right.extent);
    changed |= clear_opt(&mut allocation.dynamic_extent, &right.dynamic_extent);
    changed |= clear_opt(&mut allocation.active_union, &right.active_union);
    changed |= clear_opt(&mut allocation.invalidation, &right.invalidation);
    let trust_before = allocation.basis.trust.len();
    allocation
        .basis
        .trust
        .extend(right.basis.trust.iter().cloned());
    changed |= allocation.basis.trust.len() != trust_before;
    changed
}
