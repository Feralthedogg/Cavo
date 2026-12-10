use super::*;
use std::{
    cell::OnceCell,
    collections::{BTreeMap, btree_map::Entry},
    rc::Rc,
};
mod active;
mod admissions;
mod alternatives;
mod calls;
mod capture;
mod drop_uses;
pub(super) mod indices;
mod intrinsics;
mod io;
mod owned;
mod parameters;
mod slots;
mod split;
mod storage;
mod task_scopes;
mod vector;
mod writes;
use super::summary::{Step as Key, signature::ShapeCoverage};
pub(super) use active::ActiveLoans;
use active::LoanAvailability;
pub(super) use capture::CaptureError;
use slots::{SlotValue, Slots};
use storage::LiveStorage;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Root {
    Local(u32),
    External(u32),
    Static,
}
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct Location {
    root: Root,
    path: Vec<Key>,
    /// An aliasing fact only. Element storage is still tracked at its may-path.
    index: Option<(usize, LocalId)>,
}
type Locations = BTreeSet<Location>;

impl Location {
    fn root(root: Root) -> Self {
        Self {
            root,
            path: Vec::new(),
            index: None,
        }
    }
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct Value {
    empty_sequences: BTreeSet<Vec<Key>>,
    /// Must-discriminants, independent of the may-set of reference origins.
    variants: BTreeMap<Vec<Key>, hir::DefId>,
    /// Must-constant unsigned integer value (for static array/slice indexing).
    constant: Option<u64>,
    /// Exact copy of the original by-value argument, independent of later writes.
    index_parameter: Option<LocalId>,
    index_test: Option<indices::Test>,
    admission: Option<admissions::Admission>,
    admission_test: Option<admissions::Test>,
    task_fields: BTreeMap<TaskSlot, BTreeSet<Vec<Key>>>,
    task_paths: BTreeMap<TaskSlot, BTreeSet<Vec<Key>>>,
    parameters: parameters::Parameters,
    opaque: bool,
    tasks: BTreeSet<TaskSlot>,
    fields: BTreeMap<Vec<Key>, Loans>,
    unknown: bool,
    functions: BTreeSet<hir::DefId>,
    vtables: BTreeSet<u32>,
}

fn carries_parameter_origin(ty: &Ty) -> bool {
    // Scalar facts have their own representation. A primitive cannot carry
    // a loan, a task handle, a callable or an aggregate's provenance.
    !matches!(
        ty,
        Ty::Void | Ty::Bool | Ty::Char | Ty::Integer { .. } | Ty::Float { .. }
    )
}

impl SlotValue for Value {
    const CAN_JOIN_TO_DEFAULT: bool = true;

    fn has_must_facts(&self) -> bool {
        !self.empty_sequences.is_empty()
            || !self.variants.is_empty()
            || self.constant.is_some()
            || self.index_parameter.is_some()
            || self.index_test.is_some()
            || self.admission.is_some()
            || self.admission_test.is_some()
    }

    fn merge(&mut self, other: Self) -> bool {
        let mut changed = retain_set(&mut self.empty_sequences, &other.empty_sequences);
        let before = self.variants.len();
        self.variants
            .retain(|path, variant| other.variants.get(path) == Some(variant));
        changed |= self.variants.len() != before;
        // These are must-facts, unlike possible loans and callable origins.
        // A value from an unrelated/unknown branch cannot inherit an admission.
        changed |= clear_if_diff(&mut self.constant, &other.constant);
        changed |= clear_if_diff(&mut self.index_parameter, &other.index_parameter);
        changed |= clear_if_diff(&mut self.index_test, &other.index_test);
        changed |= clear_if_diff(&mut self.admission, &other.admission);
        changed |= clear_if_diff(&mut self.admission_test, &other.admission_test);
        changed |= set_or(&mut self.opaque, other.opaque);
        changed |= parameters::merge(&mut self.parameters, other.parameters);
        changed |= extend_set(&mut self.tasks, other.tasks);
        changed |= merge_set_map(&mut self.task_paths, other.task_paths);
        changed |= merge_set_map(&mut self.task_fields, other.task_fields);
        changed |= set_or(&mut self.unknown, other.unknown);
        changed |= extend_set(&mut self.functions, other.functions);
        changed |= extend_set(&mut self.vtables, other.vtables);
        changed |= merge_set_map(&mut self.fields, other.fields);
        changed
    }

    fn unchanged_from_default(&self) -> bool {
        !self.has_must_facts()
    }

    fn weight(&self) -> usize {
        self.empty_sequences
            .iter()
            .map(|path| 1 + path.len())
            .sum::<usize>()
            + self.functions.len()
            + self.vtables.len()
            + self.tasks.len()
            + self
                .fields
                .iter()
                .map(|(path, loans)| 1 + path.len() + loans.len())
                .sum::<usize>()
            + self
                .parameters
                .iter()
                .map(|(path, sources)| {
                    1 + path.len()
                        + sources
                            .iter()
                            .map(|source| 1 + source.path.len())
                            .sum::<usize>()
                })
                .sum::<usize>()
            + self
                .variants
                .keys()
                .map(|path| 1 + path.len())
                .sum::<usize>()
            + self
                .task_fields
                .values()
                .chain(self.task_paths.values())
                .map(|paths| 1 + paths.iter().map(|path| 1 + path.len()).sum::<usize>())
                .sum::<usize>()
    }

    fn bounded(&self) -> bool {
        self.tasks.len() <= ORIGIN_LIMIT
            && self.task_fields.len() <= ORIGIN_LIMIT
            && self.task_paths.len() <= ORIGIN_LIMIT
            && self
                .task_fields
                .values()
                .chain(self.task_paths.values())
                .all(|paths| {
                    paths.len() <= ORIGIN_LIMIT && paths.iter().all(|path| path.len() <= 128)
                })
            && self.parameters.len() <= ORIGIN_LIMIT
            && self.parameters.iter().all(|(path, sources)| {
                path.len() <= 128
                    && sources.len() <= ORIGIN_LIMIT
                    && sources.iter().all(|source| source.path.len() <= 128)
            })
            && self.functions.len() <= ORIGIN_LIMIT
            && self.vtables.len() <= ORIGIN_LIMIT
            && self.fields.len() <= ORIGIN_LIMIT
            && self.variants.len() <= ORIGIN_LIMIT
            && self.variants.keys().all(|path| path.len() <= 128)
            && self
                .fields
                .iter()
                .all(|(path, loans)| path.len() <= 128 && loans.len() <= ORIGIN_LIMIT)
    }
}

impl Value {
    fn loan(loan: LoanId) -> Self {
        Self {
            fields: BTreeMap::from([(Vec::new(), Loans::from([loan]))]),
            ..Self::default()
        }
    }
    fn constant(value: u64) -> Self {
        Self {
            constant: Some(value),
            ..Self::default()
        }
    }
    fn unknown() -> Self {
        Self {
            unknown: true,
            ..Self::default()
        }
    }
    fn loans(&self) -> Loans {
        self.loan_ids().collect()
    }
    fn loan_ids(&self) -> impl Iterator<Item = LoanId> + '_ {
        self.fields.values().flatten().copied()
    }
    fn field_loans<'a>(
        &self,
        field: &[Key],
        loans: &'a Loans,
    ) -> impl Iterator<Item = (LoanId, LoanAvailability)> + 'a {
        let availability = if !self.unknown && !self.opaque && field.contains(&Key::TaskResult) {
            LoanAvailability::PendingJoin
        } else {
            LoanAvailability::Accessible
        };
        loans.iter().map(move |&loan| (loan, availability))
    }
    fn project(&self, path: &[Key]) -> Self {
        // Task projections still recompute the set of carried handles.
        if path.is_empty()
            && self.tasks.is_empty()
            && self.task_paths.is_empty()
            && self.task_fields.is_empty()
        {
            return self.clone();
        }
        let mut fields: BTreeMap<Vec<Key>, Loans> = BTreeMap::new();
        for (field, loans) in &self.fields {
            if let Some(suffix) = strip_matching_prefix(field, path) {
                fields
                    .entry(suffix.to_vec())
                    .or_default()
                    .extend(loans.iter().copied());
            }
        }
        if self.unknown && !path.is_empty() {
            // An imprecise aggregate may hold a known loan in any projected
            // field. Keep it instead of turning missing shape into no origin.
            fields.entry(Vec::new()).or_default().extend(self.loans());
        }
        let task_paths = project_task_paths(&self.task_paths, path);
        Self {
            empty_sequences: self
                .empty_sequences
                .iter()
                .filter_map(|field| field.strip_prefix(path).map(<[Key]>::to_vec))
                .collect(),
            variants: self.projected_variants(path),
            constant: path.is_empty().then_some(self.constant).flatten(),
            index_parameter: path.is_empty().then_some(self.index_parameter).flatten(),
            index_test: path.is_empty().then_some(self.index_test).flatten(),
            admission: path.is_empty().then_some(self.admission).flatten(),
            admission_test: path.is_empty().then_some(self.admission_test).flatten(),
            fields,
            parameters: parameters::project(&self.parameters, path),
            opaque: self.opaque,
            tasks: task_paths.keys().copied().collect(),
            task_paths,
            task_fields: project_task_fields(&self.task_fields, path),
            unknown: self.unknown,
            functions: self.functions.clone(),
            vtables: self.vtables.clone(),
        }
    }
    fn insert(&mut self, prefix: &[Key], value: Self) {
        self.insert_empty_sequences(prefix, &value.empty_sequences);
        // Element abstracts every array element. A tag from one element cannot
        // prove another element's variant, so no must-tag crosses that boundary.
        if !prefix.contains(&Key::Element) {
            self.variants
                .extend(value.variants.into_iter().filter_map(|(suffix, variant)| {
                    must_path_fits(&suffix, prefix.len())
                        .then(|| (prefix.iter().chain(&suffix).copied().collect(), variant))
                }));
            if self.variants.len() > ORIGIN_LIMIT {
                self.variants.clear();
            }
        }
        self.constant = None;
        self.index_parameter = None;
        self.index_test = None;
        self.admission = None;
        self.admission_test = None;
        self.opaque |= value.opaque;
        parameters::insert_at(&mut self.parameters, prefix, value.parameters);
        self.tasks.extend(&value.tasks);
        for (site, paths) in value.task_paths {
            self.task_paths.entry(site).or_default().extend(
                paths
                    .into_iter()
                    .map(|path| prefix.iter().chain(&path).copied().collect()),
            );
        }
        for (site, paths) in value.task_fields {
            self.task_fields.entry(site).or_default().extend(
                paths
                    .into_iter()
                    .map(|path| prefix.iter().chain(&path).copied().collect()),
            );
        }
        self.unknown |= value.unknown;
        self.functions.extend(value.functions);
        self.vtables.extend(value.vtables);
        for (suffix, loans) in value.fields {
            let path = prefix.iter().chain(&suffix).copied().collect();
            self.fields.entry(path).or_default().extend(loans);
        }
    }
    fn clear(&mut self, path: &[Key]) {
        self.empty_sequences
            .retain(|field| !paths_may_overlap(field, path));
        self.variants
            .retain(|field, _| !paths_may_overlap(field, path));
        self.constant = None;
        self.admission = None;
        self.admission_test = None;
        if !path.is_empty()
            && self.opaque
            && self.parameters.keys().any(|ancestor| {
                ancestor.len() < path.len() && strip_matching_prefix(path, ancestor).is_some()
            })
        {
            // Only an unsplit ancestor can hide untouched sibling values.
            self.unknown = true;
        }
        self.parameters
            .retain(|field, _| !field.starts_with(path) && !path.starts_with(field));
        for paths in self.task_fields.values_mut() {
            paths.retain(|field| !field.starts_with(path));
        }
        self.task_fields.retain(|_, paths| !paths.is_empty());
        for paths in self.task_paths.values_mut() {
            paths.retain(|field| !field.starts_with(path));
        }
        self.task_paths.retain(|_, paths| !paths.is_empty());
        self.tasks.retain(|site| self.task_paths.contains_key(site));
        self.fields.retain(|field, _| !field.starts_with(path));
        if path.is_empty() {
            self.opaque = false;
            self.tasks.clear();
            self.task_fields.clear();
            self.task_paths.clear();
            self.unknown = false;
            self.functions.clear();
            self.vtables.clear();
        }
    }

    fn write(&mut self, path: &[Key], mut value: Self, update: Update) {
        if matches!(update, Update::Strong) {
            if path.is_empty() {
                *self = value.for_root_store();
                return;
            }
            self.clear(path);
        } else {
            self.empty_sequences
                .retain(|field| !paths_may_overlap(field, path));
            value.empty_sequences.clear();
            self.variants
                .retain(|field, _| !paths_may_overlap(field, path));
            value.variants.clear();
        }
        self.insert(path, value);
    }

    fn for_root_store(mut self) -> Self {
        // Exact replacement preserves scalar facts. Apply the same path and
        // count limits as insertion into an empty value.
        self.empty_sequences.retain(|path| must_path_fits(path, 0));
        if self.empty_sequences.len() > ORIGIN_LIMIT {
            self.empty_sequences.clear();
        }
        self.variants.retain(|path, _| must_path_fits(path, 0));
        if self.variants.len() > ORIGIN_LIMIT {
            self.variants.clear();
        }
        self
    }

    fn excludes_variant(&self, path: &[Key]) -> bool {
        !self.unknown
            && !self.opaque
            && path.iter().enumerate().any(|(index, key)| {
                matches!(key, Key::Variant(requested)
                if self.variants.get(&path[..index]).is_some_and(|known| known != requested))
            })
    }

    fn empty_sequence() -> Self {
        Self {
            empty_sequences: BTreeSet::from([Vec::new()]),
            ..Self::default()
        }
    }

    fn excludes_empty_element(&self, path: &[Key]) -> bool {
        !self.unknown
            && !self.opaque
            && self.empty_sequences.iter().any(|empty| {
                path.strip_prefix(empty.as_slice()).is_some_and(|suffix| {
                    matches!(suffix.first(), Some(Key::Element | Key::Index(_)))
                })
            })
    }

    fn insert_empty_sequences(&mut self, prefix: &[Key], sequences: &BTreeSet<Vec<Key>>) {
        // Element is a may-union across indices. One empty element cannot
        // establish that all other elements are empty.
        if prefix.contains(&Key::Element) {
            return;
        }
        self.empty_sequences.extend(
            sequences
                .iter()
                .filter(|suffix| must_path_fits(suffix, prefix.len()))
                .map(|suffix| prefix.iter().chain(suffix).copied().collect()),
        );
        if self.empty_sequences.len() > ORIGIN_LIMIT {
            self.empty_sequences.clear();
        }
    }

    fn projected_variants(&self, path: &[Key]) -> BTreeMap<Vec<Key>, hir::DefId> {
        self.variants
            .iter()
            .filter_map(|(field, variant)| {
                field
                    .strip_prefix(path)
                    .map(|suffix| (suffix.to_vec(), *variant))
            })
            .collect()
    }

    fn observe(&mut self, site: TaskSlot) {
        let Some(paths) = self.task_fields.remove(&site) else {
            return;
        };
        self.fields.retain(|field, _| {
            !paths
                .iter()
                .any(|path| !path.contains(&Key::Element) && field.starts_with(path))
        });
        self.parameters.retain(|field, _| {
            !paths
                .iter()
                .any(|path| !path.contains(&Key::Element) && field.starts_with(path))
        });
        self.tasks.remove(&site);
        self.task_paths.remove(&site);
    }
}

fn must_path_fits(path: &[Key], prefix_len: usize) -> bool {
    prefix_len + path.len() <= 128 && !path.contains(&Key::Element)
}

fn location_subsumes(general: &Location, specific: &Location) -> bool {
    general.root == specific.root
        && (general.index.is_none() || general.index == specific.index)
        && general.path.len() == specific.path.len()
        && general
            .path
            .iter()
            .zip(&specific.path)
            .all(|(&a, &b)| a == b || matches!((a, b), (Key::Element, Key::Index(_))))
}

fn merge_locations(target: &mut Locations, incoming: Locations) -> bool {
    // A singleton cannot contain a location subsumed by another incoming one.
    if target.is_empty() && incoming.len() == 1 {
        *target = incoming;
        return true;
    }
    let mut changed = false;
    for location in incoming {
        if target
            .iter()
            .any(|existing| location_subsumes(existing, &location))
        {
            continue;
        }
        target.retain(|existing| !location_subsumes(&location, existing));
        target.insert(location);
        changed = true;
    }
    changed
}

fn step_may_overlap(left: Key, right: Key) -> bool {
    left == right
        || matches!(
            (left, right),
            (Key::Element, Key::Index(_)) | (Key::Index(_), Key::Element)
        )
}

fn strip_matching_prefix<'a>(path: &'a [Key], prefix: &[Key]) -> Option<&'a [Key]> {
    if path.len() < prefix.len() {
        return None;
    }
    path.iter()
        .zip(prefix)
        .all(|(&a, &b)| step_may_overlap(a, b))
        .then_some(&path[prefix.len()..])
}

fn paths_may_overlap(left: &[Key], right: &[Key]) -> bool {
    left.iter()
        .zip(right)
        .all(|(&a, &b)| step_may_overlap(a, b))
}

fn project_task_paths(
    task_paths: &BTreeMap<TaskSlot, BTreeSet<Vec<Key>>>,
    path: &[Key],
) -> BTreeMap<TaskSlot, BTreeSet<Vec<Key>>> {
    task_paths
        .iter()
        .filter_map(|(site, paths)| {
            let paths: BTreeSet<_> = paths
                .iter()
                .filter_map(|field| strip_matching_prefix(field, path).map(<[Key]>::to_vec))
                .collect();
            (!paths.is_empty()).then_some((*site, paths))
        })
        .collect()
}

fn project_task_fields(
    task_fields: &BTreeMap<TaskSlot, BTreeSet<Vec<Key>>>,
    path: &[Key],
) -> BTreeMap<TaskSlot, BTreeSet<Vec<Key>>> {
    task_fields
        .iter()
        .filter_map(|(site, paths)| {
            let paths: BTreeSet<_> = paths
                .iter()
                .filter_map(|field| {
                    if let Some(rest) = strip_matching_prefix(path, field) {
                        // Future results retain payload loans, while
                        // nested handles keep their own ownership paths.
                        (!rest.contains(&Key::TaskResult)).then(Vec::new)
                    } else {
                        strip_matching_prefix(field, path).map(<[Key]>::to_vec)
                    }
                })
                .collect();
            (!paths.is_empty()).then_some((*site, paths))
        })
        .collect()
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct Resolved {
    locations: Locations,
    via: Loans,
    /// Actual reference dereferences governing this access. Loan ancestry also
    /// retains nested capabilities, which must not change a cell's permissions.
    permissions: Loans,
    unknown: bool,
}
impl SlotValue for Resolved {
    const CAN_JOIN_TO_DEFAULT: bool = false;

    fn merge(&mut self, other: Self) -> bool {
        let mut changed = merge_locations(&mut self.locations, other.locations);
        changed |= extend_set(&mut self.via, other.via);
        changed |= extend_set(&mut self.permissions, other.permissions);
        changed |= set_or(&mut self.unknown, other.unknown);
        changed
    }

    fn unchanged_from_default(&self) -> bool {
        self.locations.len() <= 1
    }

    fn weight(&self) -> usize {
        location_weight(&self.locations) + self.via.len() + self.permissions.len()
    }

    fn bounded(&self) -> bool {
        self.locations.len() <= ORIGIN_LIMIT
            && self.via.len() <= ORIGIN_LIMIT
            && self.permissions.len() <= ORIGIN_LIMIT
            && self
                .locations
                .iter()
                .all(|location| location.path.len() <= 128)
    }
}

impl Resolved {
    fn local(local: LocalId) -> Self {
        Self {
            locations: Locations::from([Location::root(Root::Local(local.0))]),
            ..Self::default()
        }
    }
    fn project(&mut self, key: Key) {
        self.locations = std::mem::take(&mut self.locations)
            .into_iter()
            .map(|mut location| {
                location.path.push(key);
                location
            })
            .collect();
    }

    fn project_dynamic_index(&mut self, parameter: LocalId) {
        self.locations = std::mem::take(&mut self.locations)
            .into_iter()
            .map(|mut location| {
                location
                    .index
                    .get_or_insert((location.path.len(), parameter));
                location.path.push(Key::Element);
                location
            })
            .collect();
    }
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct LoanState {
    targets: Locations,
    parents: Loans,
    unknown: bool,
}
impl SlotValue for LoanState {
    const CAN_JOIN_TO_DEFAULT: bool = false;

    fn merge(&mut self, other: Self) -> bool {
        let mut changed = merge_locations(&mut self.targets, other.targets);
        changed |= extend_set(&mut self.parents, other.parents);
        changed |= set_or(&mut self.unknown, other.unknown);
        changed
    }

    fn unchanged_from_default(&self) -> bool {
        self.targets.len() <= 1
    }

    fn weight(&self) -> usize {
        location_weight(&self.targets) + self.parents.len()
    }

    fn bounded(&self) -> bool {
        self.targets.len() <= ORIGIN_LIMIT
            && self.parents.len() <= ORIGIN_LIMIT
            && self.targets.iter().all(|target| target.path.len() <= 128)
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct State {
    observed_tasks: BTreeSet<summary::ParameterOrigin>,
    distinct_indices: BTreeSet<indices::Pair>,
    task_slots: BTreeMap<TaskSlot, TaskCount>,
    values: Slots<Value>,
    captures: Slots<Resolved>,
    loans: Slots<LoanState>,
    live: LiveStorage,
    memory: Slots<Value>,
    writes: writes::Writes,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct TaskSlot {
    registry: LocalId,
    spawn: BlockId,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum TaskCount {
    AtMostOne,
    MayBeMany,
}
impl State {
    pub fn initial(context: &Context<'_>) -> Self {
        let frame = context.summaries.frames[context.body.definition.0 as usize]
            .as_ref()
            .unwrap();
        let mut state = Self {
            observed_tasks: BTreeSet::new(),
            distinct_indices: BTreeSet::new(),
            task_slots: BTreeMap::new(),
            values: Slots::new(context.body.locals.len()),
            captures: Slots::new(context.body.locals.len()),
            loans: Slots::new(context.loans.len()),
            live: LiveStorage::default(),
            memory: Slots::new(frame.inputs.len()),
            writes: writes::Writes::default(),
        };
        for (index, input) in frame.inputs.iter().enumerate() {
            state.memory[index].parameters.insert(
                Vec::new(),
                Rc::from([summary::ParameterOrigin {
                    parameter: input.parameter,
                    path: input.path.iter().copied().chain([Key::Deref]).collect(),
                }]),
            );
            state.memory[index].opaque = true;
            let loan = context.sites.inputs[index];
            state.loans[loan.0 as usize]
                .targets
                .insert(Location::root(Root::External(index as u32)));
            if let summary::Storage::Pointee { input, path } = &input.storage {
                state.memory[*input as usize].insert(path, Value::loan(loan));
            }
        }
        if let Some(loan) = context.sites.static_loan {
            state.loans[loan.0 as usize]
                .targets
                .insert(Location::root(Root::Static));
        }
        state
    }
    pub fn merge(&mut self, other: Self) -> bool {
        let mut changed = self.writes.join(&other.writes);
        changed |= retain_set(&mut self.distinct_indices, &other.distinct_indices);
        let before = self.observed_tasks.len();
        // Observation releases a child only when every incoming path joined it.
        self.observed_tasks
            .retain(|origin| other.observed_tasks.contains(origin));
        changed |= before != self.observed_tasks.len();
        for (site, many) in other.task_slots {
            let old = self.task_slots.get(&site).copied();
            let merged = old.unwrap_or(TaskCount::AtMostOne).max(many);
            changed |= old != Some(merged);
            self.task_slots.insert(site, merged);
        }
        changed |= self.memory.merge(other.memory);
        changed |= self.values.merge(other.values);
        changed |= self.captures.merge(other.captures);
        changed |= self.loans.merge(other.loans);
        changed |= self.live.merge(other.live);
        changed
    }

    pub fn canonicalize(&mut self) {
        self.values.canonicalize();
        self.captures.canonicalize();
        self.loans.canonicalize();
        self.memory.canonicalize();
    }
    pub fn bounded(&self) -> bool {
        self.writes.len() <= 1024
            && self.observed_tasks.len() <= ORIGIN_LIMIT
            && self
                .observed_tasks
                .iter()
                .all(|origin| origin.path.len() <= 128)
            && self.task_slots.len() <= ORIGIN_LIMIT
            && self.values.bounded()
            && self.memory.bounded()
            && self.captures.bounded()
            && self.loans.bounded()
    }
    pub fn weight(&self) -> usize {
        1 + self.values.len()
            + self.loans.len()
            + self.captures.len()
            + self.live.units()
            + self.distinct_indices.len()
            + self.memory.capacity()
            + self.task_slots.len()
            + self
                .observed_tasks
                .iter()
                .map(|origin| 1 + origin.path.len())
                .sum::<usize>()
            + self.writes.weight()
            + self.values.weight()
            + self.memory.weight()
            + self.captures.weight()
            + self.loans.weight()
    }

    pub fn validated_slot_weight(&self) -> usize {
        self.values.validated_weight(self.values.len())
            + self.loans.validated_weight(self.loans.len())
            + self.captures.validated_weight(self.captures.len())
            + self.memory.validated_weight(self.memory.capacity())
    }

    pub fn update_retention(&self, weight: usize, retained: &mut retained::Retained, keep: bool) {
        let mut owned = weight;
        owned -= self
            .values
            .update_retention(self.values.len(), retained, keep);
        owned -= self
            .loans
            .update_retention(self.loans.len(), retained, keep);
        owned -= self
            .captures
            .update_retention(self.captures.len(), retained, keep);
        owned -= self
            .memory
            .update_retention(self.memory.capacity(), retained, keep);
        for allocation in [self.live.allocation(), self.writes.allocation()] {
            retained.update(allocation, keep);
            owned -= allocation.units;
        }
        retained.update_owned(owned, keep);
    }
}

#[derive(Clone, Copy)]
enum Update {
    Strong,
    Weak,
}

#[derive(Clone, Copy)]
enum Access {
    Read,
    Write,
    Move,
    Borrow(bool),
    End,
}
impl Access {
    fn exclusive(self) -> bool {
        matches!(
            self,
            Self::Write | Self::Move | Self::Borrow(true) | Self::End
        )
    }
}

pub(super) struct Evaluator<'a, 'b, R> {
    context: &'a Context<'a>,
    reporter: &'b mut R,
    point: Point,
    active: Option<&'b ActiveLoans>,
}

impl<'a, 'b, R: Reporter> Evaluator<'a, 'b, R> {
    pub fn new(
        context: &'a Context<'a>,
        reporter: &'b mut R,
        point: Point,
        active: Option<&'b ActiveLoans>,
    ) -> Self {
        // One operation owns all its operands until it commits. Moving an early
        // argument must not end its loan before checking a later argument.
        Self {
            context,
            reporter,
            point,
            active,
        }
    }
    fn active_loans(&self) -> &'b ActiveLoans {
        self.active
            .expect("borrow access needs pre-operation loans")
    }
    fn gap(&mut self, kind: GapKind) {
        self.gap_with_deferral(kind, false);
    }
    fn gap_with_deferral(&mut self, kind: GapKind, inherited: bool) {
        self.reporter.gap(Gap {
            kind,
            span: self.point.span,
            deferred_to_specialization: inherited
                || (kind == GapKind::CallReferenceEffects && self.at_deferred_call()),
        });
    }
    fn at_deferred_call(&self) -> bool {
        if self.point.statement.is_some() {
            return false;
        }
        // Concrete checking can supply a summary for these template calls.
        match &self.context.body.block(self.point.block).terminator {
            Terminator::DynCall { .. } => true,
            Terminator::Call { type_arguments, .. } => type_arguments
                .iter()
                .any(|argument| !matches!(argument, crate::types::GenericArg::Lifetime(_))),
            _ => false,
        }
    }
    fn finding(&mut self, kind: FindingKind, loan: Option<LoanId>) {
        self.reporter.finding(self.point, kind, loan);
    }

    fn place_type(&self, place: &Place) -> TyId {
        let local = self.context.body.local(place.local);
        let mut ty = local.ty;
        let mut variant = None;
        for (index, projection) in place.projection.iter().enumerate() {
            if index == 0 && local.kind == LocalKind::Address && *projection == Projection::Deref {
                continue;
            }
            ty = self.project_type(ty, *projection, variant);
            variant = if let Projection::Downcast(id) = projection {
                Some(*id)
            } else {
                None
            };
        }
        ty
    }
    fn project_type(&self, ty: TyId, projection: Projection, variant: Option<hir::DefId>) -> TyId {
        match projection {
            Projection::Deref => match self.context.hir.types.get(ty) {
                Ty::Reference { inner, .. } | Ty::Pointer { inner, .. } => *inner,
                _ => unreachable!("validated dereference"),
            },
            Projection::Downcast(_) => ty,
            Projection::Field(field) => {
                let fields = variant.map_or_else(
                    || self.context.properties.fields(ty),
                    |variant| self.context.properties.variant_fields(ty, variant),
                );
                fields.expect("validated field")[field as usize]
            }
            Projection::Index(_) => match self.context.hir.types.get(ty) {
                Ty::Array { inner, .. } | Ty::SymbolicArray { inner, .. } | Ty::Slice(inner) => {
                    *inner
                }
                _ => unreachable!("validated index"),
            },
        }
    }

    fn resolve(&mut self, place: &Place, state: &State) -> Resolved {
        let local = self.context.body.local(place.local);
        let mut ty = local.ty;
        let mut variant = None;
        let mut resolved = Resolved::local(place.local);
        for (index, projection) in place.projection.iter().enumerate() {
            if index == 0 && local.kind == LocalKind::Address && *projection == Projection::Deref {
                resolved = state.captures[place.local.0 as usize].clone();
                continue;
            }
            match projection {
                Projection::Deref => resolved = self.checked_dereference(resolved, ty, state),
                Projection::Downcast(variant) => resolved.project(Key::Variant(*variant)),
                Projection::Field(field) => resolved.project(Key::Field(*field)),
                Projection::Index(index) => {
                    let cell = &state.values[index.0 as usize];
                    if let Some(value) = cell.constant.filter(|_| !cell.unknown) {
                        resolved.project(Key::Index(value));
                    } else if let Some(parameter) = cell.index_parameter
                        && !cell.unknown
                        && !self.context.sites.addressed_locals.contains(index)
                    {
                        resolved.project_dynamic_index(parameter);
                    } else {
                        resolved.project(Key::Element);
                    }
                }
            }
            ty = self.project_type(ty, *projection, variant);
            variant = if let Projection::Downcast(id) = projection {
                Some(*id)
            } else {
                None
            };
        }
        if resolved.unknown {
            self.gap(GapKind::UnknownOrigin);
        }
        resolved
    }

    fn checked_dereference(&mut self, resolved: Resolved, ty: TyId, state: &State) -> Resolved {
        // Loading a reference/pointer cell is a read independently of its
        // pointee. A rejected load cannot establish a target address.
        if self.check(&resolved, Access::Read, state) {
            self.dereference(resolved, ty, state)
        } else {
            Resolved {
                unknown: true,
                ..Resolved::default()
            }
        }
    }

    fn read_extent(&mut self, place: &Place, state: &State) {
        let mut resolved = self.resolve(place, state);
        let mut ty = self.place_type(place);
        while let Ty::Reference { inner, .. } = self.context.hir.types.get(ty) {
            resolved = self.checked_dereference(resolved, ty, state);
            ty = *inner;
        }
        // The array size is static; slice/string metadata was captured while
        // forming this descriptor. Neither operation reads element contents.
    }
    fn dereference(&mut self, resolved: Resolved, ty: TyId, state: &State) -> Resolved {
        let value = self.read_value(&resolved, ty, state);
        if !value.unknown {
            // The reference cell was read even if checking its pointee fails.
            // This is diagnostic evidence, never permission to use the pointee.
            self.reporter
                .used(self.point, value.fields.values().flatten().copied());
        }
        if matches!(self.context.hir.types.get(ty), Ty::Pointer { .. }) && value.fields.is_empty() {
            self.gap(GapKind::RawPointer);
            return Resolved {
                unknown: true,
                ..Resolved::default()
            };
        }
        let mut target = Resolved {
            via: resolved.via,
            permissions: resolved.permissions,
            unknown: value.unknown,
            ..Resolved::default()
        };
        for loan in value.loans() {
            let origin = &state.loans[loan.0 as usize];
            target.locations.extend(origin.targets.iter().cloned());
            target.via.insert(loan);
            target.via.extend(&origin.parents);
            target.permissions.insert(loan);
            target.unknown |= origin.unknown;
        }
        if target.locations.is_empty() {
            target.unknown = true;
        }
        target
    }
    fn read_value(&mut self, resolved: &Resolved, ty: TyId, state: &State) -> Value {
        let mut combined: Option<Value> = None;
        for location in &resolved.locations {
            let value = location.stored(state).unwrap_or_else(|| Value {
                unknown: self.context.properties.get(ty).references,
                ..Value::default()
            });
            match &mut combined {
                Some(combined) => {
                    let _ = combined.merge(value);
                }
                None => combined = Some(value),
            }
        }
        let mut value = combined.unwrap_or_default();
        value.unknown |= resolved.unknown;
        if (value.index_parameter.is_some() || value.index_test.is_some())
            && !self.unaliased_scalar(resolved)
        {
            value.index_parameter = None;
            value.index_test = None;
        }
        if value.unknown {
            value.constant = None;
            value.index_parameter = None;
            value.index_test = None;
            value.admission = None;
            value.admission_test = None;
        }
        if !self.context.properties.carries_origins(ty)
            && !matches!(self.context.hir.types.get(ty), Ty::Pointer { .. })
        {
            value.fields.clear();
            value.tasks.clear();
            if !matches!(
                self.context.hir.types.get(ty),
                Ty::Function { .. } | Ty::ForAll { .. }
            ) {
                value.unknown = false;
            }
        }
        if !carries_parameter_origin(self.context.hir.types.get(ty)) {
            value.parameters.clear();
        }
        if matches!(self.context.hir.types.get(ty), Ty::Reference { .. })
            && value.fields.is_empty()
            && value.parameters.is_empty()
        {
            value.unknown = true;
        }
        if value.unknown {
            self.gap(GapKind::UnknownOrigin);
        }
        value
    }

    fn unaliased_scalar(&self, resolved: &Resolved) -> bool {
        resolved.locations.len() == 1
            && resolved.locations.first().is_some_and(|location| {
                matches!(location.root, Root::Local(local)
                    if location.path.is_empty()
                        && !self.context.sites.addressed_locals.contains(&LocalId(local)))
            })
    }

    fn check(&mut self, resolved: &Resolved, access: Access, state: &State) -> bool {
        let mut allowed = !resolved.unknown;
        if resolved.unknown {
            self.gap(GapKind::UnknownOrigin);
        }
        for target in &resolved.locations {
            if let Root::External(input) = target.root {
                self.external_access(input, target, access);
            }
            if let Root::Local(local) = target.root
                && !state.live.contains(local as usize)
            {
                self.reporter
                    .storage_expired(self.point, None, LocalId(local));
                allowed = false;
            }
        }
        if access.exclusive() {
            allowed &= self.check_permissions(resolved);
        }
        let expired = matches!(access, Access::End)
            .then(|| ending_storage(self.context.body, self.point))
            .flatten();
        for &loan in self.active_loans().ids() {
            if resolved.via.contains(&loan) {
                continue;
            }
            let origin = &state.loans[loan.0 as usize];
            if (access.exclusive() || self.context.loans[loan.0 as usize].mutable)
                && self.conflicts(resolved, origin, state)
            {
                if let Some(owner) = expired {
                    // A live capability outlasts the owner being released.
                    self.reporter.storage_expired(self.point, Some(loan), owner);
                    allowed = false;
                    continue;
                }
                let kind = if self.context.sites.borrow_at(self.point) == Some(loan) {
                    // This operation has not created its new loan yet. An
                    // already-active identical site is an earlier execution.
                    FindingKind::LoopConflict
                } else {
                    FindingKind::Conflict
                };
                self.reporter.finding(self.point, kind, Some(loan));
                allowed = false;
            }
        }
        if allowed {
            self.reporter.used(self.point, resolved.via.iter().copied());
        }
        allowed
    }

    fn external_access(&mut self, input: u32, location: &Location, access: Access) {
        let write = access.exclusive();
        if write {
            self.check_store_coverage(input);
        }
        self.reporter.access(summary::Access {
            target: summary::Footprint {
                input,
                path: location.storage_path().into_owned(),
            },
            write,
        });
    }

    fn check_permissions(&mut self, resolved: &Resolved) -> bool {
        for loan in &resolved.permissions {
            if !self.context.loans[loan.0 as usize].mutable {
                self.finding(FindingKind::SharedWrite, Some(*loan));
                return false;
            }
        }
        true
    }
    fn check_parent_move(&mut self, value: &Value, exact_type: Option<TyId>, state: &State) {
        // A shared descriptor can be moved independently of copies of its
        // loan. Only moving an exclusive parent can invalidate a reborrow.
        let mut parents = value.loans();
        parents.retain(|loan| self.context.loans[loan.0 as usize].mutable);
        if parents.is_empty() {
            return;
        }
        let alternatives = OnceCell::new();
        for &loan in self.active_loans().ids() {
            let origin = &state.loans[loan.0 as usize];
            if origin.parents.is_disjoint(&parents) {
                continue;
            }
            if let Some(ty) = exact_type
                && let Some(field) = alternatives
                    .get_or_init(|| self.field_alternatives(value, ty, state, false))
                    .get(&loan)
                && origin
                    .parents
                    .intersection(&parents)
                    .all(|parent| field.contains(parent))
            {
                continue;
            }
            self.reporter
                .finding(self.point, FindingKind::Conflict, Some(loan));
        }
    }

    fn consume(&mut self, operand: &Operand, state: &mut State) -> Value {
        let (place, access) = match operand {
            Operand::Copy(place) => (place, Access::Read),
            Operand::Move(place) => (place, Access::Move),
            Operand::Function { definition, .. } => {
                return Value {
                    functions: BTreeSet::from([*definition]),
                    ..Value::default()
                };
            }
            Operand::Constant { value, .. } if value.has_static_origin() => {
                return Value::loan(self.context.sites.static_loan.expect("static source site"));
            }
            Operand::Constant {
                value:
                    hir::Constant::Integer {
                        magnitude,
                        negative: false,
                    },
                ..
            } => {
                return u64::try_from(*magnitude)
                    .map(Value::constant)
                    .unwrap_or_default();
            }
            Operand::ConstTerm { value, .. } => {
                return self
                    .context
                    .hir
                    .types
                    .const_usize(*value)
                    .map(Value::constant)
                    .unwrap_or_default();
            }
            Operand::Constant { .. } | Operand::Unit => {
                return Value::default();
            }
        };
        let target = self.resolve(place, state);
        let allowed = self.check(&target, access, state);
        let ty = self.place_type(place);
        let mut value = self.read_value(&target, ty, state);
        if !allowed {
            value.admission = None;
            value.admission_test = None;
        } else if !value.unknown {
            self.reporter
                .used(self.point, value.fields.values().flatten().copied());
        }
        if matches!(access, Access::Move) {
            self.check_parent_move(&value, precise(&target).then_some(ty), state);
            clear_value(&target, state);
        }
        value
    }

    fn evaluate(&mut self, value: &Rvalue, state: &mut State) -> Value {
        match value {
            Rvalue::Use(value) | Rvalue::ArrayToSlice(value) | Rvalue::PointerToConst(value) => {
                self.consume(value, state)
            }
            Rvalue::Unary { operand, .. } | Rvalue::IntegerCast { operand, .. } => {
                self.consume(operand, state);
                Value::default()
            }
            Rvalue::Binary { op, left, right } => {
                let left = self.consume(left, state);
                let right = self.consume(right, state);
                Value {
                    index_test: indices::comparison(*op, &left, &right),
                    ..Value::default()
                }
            }
            Rvalue::Borrow { mutable, place } => self.borrow(*mutable, place, state),
            Rvalue::AddressOf(_) => unreachable!("captures have separate value semantics"),
            Rvalue::DynCoerce { value, vtable } => {
                let mut value = self.consume(value, state);
                value.vtables.insert(*vtable);
                value
            }
            Rvalue::IsVariant { place, variant } => self.admission_test(place, *variant, state),
            Rvalue::Length(place) => {
                // Extent metadata is read while resolving the descriptor;
                // array/slice element storage is not inspected for its length.
                self.read_extent(place, state);
                Value::default()
            }
            Rvalue::Record { fields, .. } => self.record(fields, state),
            Rvalue::Array(values) => self.sequence(values, Key::Element, state),
            Rvalue::Variant { definition, fields } => self.variant(*definition, fields, state),
            Rvalue::Repeat { value, count } => self.repeat_element(value, *count == 0, state),
            Rvalue::RepeatConst { value, count } => self.repeat_element(
                value,
                self.context.hir.types.const_usize(*count) == Some(0),
                state,
            ),
        }
    }

    fn repeat_element(&mut self, operand: &Operand, empty: bool, state: &mut State) -> Value {
        let element = self.consume(operand, state);
        if empty {
            return Value::empty_sequence();
        }
        let mut value = Value::default();
        value.insert(&[Key::Element], element);
        value
    }
    fn borrow(&mut self, mutable: bool, place: &Place, state: &mut State) -> Value {
        let target = self.resolve(place, state);
        if target.unknown && self.has_raw_projection(place) {
            self.finding(FindingKind::UntrackedOwner, None);
        }
        if !self.check(&target, Access::Borrow(mutable), state) {
            // A failed borrow creates no capability. Its result remains unknown
            // so later operations cannot use a rejected loan as valid evidence.
            return Value::unknown();
        }
        let loan = self
            .context
            .sites
            .borrow_at(self.point)
            .expect("borrow site");
        let ty = self.place_type(place);
        // A shared Cell borrow pins storage. Its active set follows the
        // current payload, and get/replace snapshots keep their own loans.
        let nested = if crate::cell::element(self.context.hir, ty).is_some() {
            Loans::new()
        } else {
            self.read_value(&target, ty, state).loans()
        };
        let mut parents = target.via;
        parents.extend(nested);
        self.install_loan(
            loan,
            LoanState {
                targets: target.locations,
                parents,
                unknown: target.unknown,
            },
            state,
        );
        Value::loan(loan)
    }

    fn install_loan(&mut self, loan: LoanId, origin: LoanState, state: &mut State) {
        let index = loan.0 as usize;
        // A shared loan can represent several live reads of the same abstract
        // footprint with the same ancestry. A new exclusive or differently
        // rooted generation cannot overwrite a still-live capability.
        if self.active_loans().contains(loan)
            && (self.context.loans[index].mutable
                || origin.unknown
                || origin.targets.is_empty()
                || state.loans[index] != origin)
        {
            self.gap(GapKind::BorrowGeneration);
        }
        state.loans.set(index, origin);
    }

    fn conflicts(&self, access: &Resolved, loan: &LoanState, state: &State) -> bool {
        // Sharing an ancestor does not make sibling record fields overlap.
        // Retain the ancestor barrier when either footprint is unknown instead
        // of manufacturing disjointness from incomplete provenance.
        let incomplete = access.unknown
            || loan.unknown
            || access.locations.is_empty()
            || loan.targets.is_empty();
        incomplete && !loan.parents.is_disjoint(&access.via)
            || access.locations.iter().any(|target| {
                loan.targets
                    .iter()
                    .any(|borrowed| self.overlap(target, borrowed, state))
            })
    }

    fn overlap(&self, left: &Location, right: &Location, state: &State) -> bool {
        if left.root != right.root {
            return false;
        }
        let root = Location::root(left.root);
        let distinct_depth = indices::distinct_projection(left, right, &state.distinct_indices);
        let mut ty = self.location_type(&root);
        let mut variant = None;
        for (depth, (left, right)) in left.path.iter().zip(&right.path).enumerate() {
            if matches!(left, Key::Window) || matches!(right, Key::Window) {
                return true;
            }
            if distinct_depth == Some(depth) && *left == Key::Element && *right == Key::Element {
                return false;
            }
            if left != right {
                if matches!((left, right), (Key::Index(_), Key::Index(_)))
                    || split::siblings(*left, *right)
                {
                    return false;
                }
                if matches!((left, right), (Key::Field(_), Key::Field(_)))
                    && !self.context.properties.union(ty)
                    && (self.context.properties.fields(ty).is_some()
                        || variant.is_some_and(|variant| {
                            self.context
                                .properties
                                .variant_fields(ty, variant)
                                .is_some()
                        }))
                {
                    return false;
                }
                return true;
            }
            ty = match *left {
                Key::Split { .. } | Key::Window => continue,
                Key::Owned => {
                    crate::shared::logical_element(self.context.hir, ty).unwrap_or(TyId::ERROR)
                }
                Key::TaskResult => crate::tasks::task_arguments(self.context.hir, ty)
                    .map_or(TyId::ERROR, |(_, result)| result),
                Key::Variant(id) => {
                    variant = Some(id);
                    continue;
                }
                Key::Field(field) => self.project_type(ty, Projection::Field(field), variant),
                Key::Deref => match self.context.hir.types.get(ty) {
                    Ty::Reference { inner, .. } | Ty::Pointer { inner, .. } => *inner,
                    _ => TyId::ERROR,
                },
                Key::Element | Key::Index(_) => {
                    crate::vector::sequence_element(self.context.hir, ty).unwrap_or(TyId::ERROR)
                }
            };
            variant = None;
        }
        true
    }
    fn record(&mut self, fields: &[(u32, Operand)], state: &mut State) -> Value {
        let mut value = Value::default();
        for (field, operand) in fields {
            value.insert(&[Key::Field(*field)], self.consume(operand, state));
        }
        value
    }
    fn variant(&mut self, variant: hir::DefId, values: &[Operand], state: &mut State) -> Value {
        let mut value = Value::default();
        value.variants.insert(Vec::new(), variant);
        for (index, operand) in values.iter().enumerate() {
            value.insert(
                &[Key::Variant(variant), Key::Field(index as u32)],
                self.consume(operand, state),
            );
        }
        value
    }
    fn sequence(&mut self, values: &[Operand], key: Key, state: &mut State) -> Value {
        if values.is_empty() {
            return Value::empty_sequence();
        }
        let mut value = Value::default();
        for operand in values {
            value.insert(&[key], self.consume(operand, state));
        }
        value
    }

    fn assign(&mut self, destination: &Place, value: &Rvalue, state: &mut State) {
        if let Rvalue::AddressOf(place) = value {
            state
                .captures
                .set(destination.local.0 as usize, self.resolve(place, state));
            return;
        }
        let target = self.resolve(destination, state);
        let value = self.evaluate(value, state);
        self.check(&target, Access::Write, state);
        self.store(&target, value, state);
    }
    fn store(&mut self, target: &Resolved, value: Value, state: &mut State) {
        let update = if precise(target) {
            Update::Strong
        } else {
            Update::Weak
        };
        self.store_with_update(target, value, state, update);
    }
    fn store_with_update(
        &mut self,
        target: &Resolved,
        value: Value,
        state: &mut State,
        update: Update,
    ) {
        let strong = matches!(update, Update::Strong) && precise(target);
        let update = if strong { Update::Strong } else { Update::Weak };
        let mut locations = target.locations.iter();
        if let Some(last) = locations.next_back() {
            for location in locations {
                self.store_at(location, value.clone(), state, update);
            }
            self.store_at(last, value, state, update);
        }
    }

    fn store_at(&mut self, location: &Location, value: Value, state: &mut State, update: Update) {
        match location.root {
            Root::Local(local) => {
                if local == self.context.body.return_local.0 && location.path.is_empty() {
                    self.returned_value(&value, state);
                }
                self.update_cell(&mut state.values, local as usize, location, value, update);
            }
            Root::External(input) => {
                self.check_store_region(location, &value, state);
                self.update_cell(&mut state.memory, input as usize, location, value, update);
                let strong = matches!(update, Update::Strong);
                state.writes.record(location, strong);
            }
            Root::Static => self.finding(FindingKind::SharedWrite, None),
        }
    }

    fn update_cell(
        &self,
        cells: &mut Slots<Value>,
        index: usize,
        location: &Location,
        mut value: Value,
        update: Update,
    ) {
        // Applying a callee's summary can project an entry-relative value
        // directly from the caller's aggregate without a typed MIR read.
        if !value.parameters.is_empty()
            && !carries_parameter_origin(self.context.hir.types.get(self.location_type(location)))
        {
            value.parameters.clear();
        }
        let path = location.storage_path();
        if matches!(update, Update::Strong) && path.is_empty() {
            cells.set(index, value.for_root_store());
            return;
        }
        let old = &mut cells[index];
        if matches!(update, Update::Strong) {
            self.split_entry_fields(location, old);
        }
        old.write(&path, value, update);
    }

    fn split_entry_fields(&self, location: &Location, value: &mut Value) {
        if !value.opaque || location.path.is_empty() {
            return;
        }
        let mut ty = self.location_type(&Location::root(location.root));
        // A precise record field write kills only that field. Expand the
        // entry-relative ancestor before clearing it so sibling provenance
        // survives. Aliased elements and overlapping fields stay conservative.
        for (depth, step) in location.path.iter().enumerate() {
            let Key::Field(field) = *step else { return };
            let Some(fields) = self.context.properties.fields(ty) else {
                return;
            };
            let Some(&field_ty) = fields.get(field as usize) else {
                return;
            };
            if self.context.properties.union(ty) {
                return;
            }
            let prefix = &location.path[..depth];
            if let Some(sources) = value.parameters.get(prefix).cloned() {
                let tracked = fields
                    .iter()
                    .enumerate()
                    .filter(|&(_, &ty)| carries_parameter_origin(self.context.hir.types.get(ty)));
                if value
                    .parameters
                    .len()
                    .saturating_add(tracked.clone().count())
                    > ORIGIN_LIMIT
                {
                    return;
                }
                value.parameters.remove(prefix);
                for (index, _) in tracked {
                    let step = Key::Field(index as u32);
                    let mut path = prefix.to_vec();
                    path.push(step);
                    let projected = parameters::append_path(&sources, &[step]);
                    parameters::insert(&mut value.parameters, path, projected);
                }
            }
            ty = field_ty;
        }
    }
    fn argument(&mut self, local: LocalId, state: &mut State) {
        let frame = self.context.summaries.frames[self.context.body.definition.0 as usize]
            .as_ref()
            .unwrap();
        let position =
            self.context.sites.parameter_positions[local.0 as usize].expect("parameter position");
        let ty = self
            .context
            .hir
            .types
            .get(self.context.body.local(local).ty);
        if matches!(
            ty,
            Ty::Integer {
                signed: false,
                bits: 0
            }
        ) && !self.context.sites.addressed_locals.contains(&local)
        {
            state.values[local.0 as usize].index_parameter = Some(local);
        }
        if carries_parameter_origin(ty) {
            state.values[local.0 as usize].parameters.insert(
                Vec::new(),
                Rc::from([summary::ParameterOrigin {
                    parameter: position,
                    path: Vec::new(),
                }]),
            );
        }
        for (index, input) in frame.inputs.iter().enumerate() {
            if let summary::Storage::Parameter { parameter, path } = &input.storage
                && *parameter == position
            {
                state.values[local.0 as usize]
                    .insert(path, Value::loan(self.context.sites.inputs[index]));
            }
        }
        let coverage = frame.input_coverage;
        if coverage != ShapeCoverage::Complete {
            self.gap_with_deferral(
                GapKind::UnknownOrigin,
                coverage == ShapeCoverage::GenericValue,
            );
            state.values[local.0 as usize].opaque = true;
        }
    }
    fn end_storage(&mut self, local: LocalId, state: &mut State) {
        self.check(&Resolved::local(local), Access::End, state);
        let index = local.0 as usize;
        state.values.set(index, Value::default());
        state.captures.set(index, Resolved::default());
        state.live.set(index, false);
    }
    pub fn statement(&mut self, statement: &StatementKind, state: &mut State) {
        match statement {
            StatementKind::EndDeferCapture(local) => {
                self.check(&Resolved::local(*local), Access::Read, state);
            }
            StatementKind::RegistryStart(local) => {
                state.values.set(local.0 as usize, Value::default());
            }
            StatementKind::Contract(contract) => {
                for argument in &contract.atom.arguments {
                    self.consume(argument, state);
                }
            }
            StatementKind::Assign { destination, value } => self.assign(destination, value, state),
            StatementKind::Argument(local) => self.argument(*local, state),
            StatementKind::IteratorStart { iterator, value } => {
                let value = self.consume(value, state);
                state.values.set(iterator.0 as usize, value);
            }
            StatementKind::StorageLive(local) => {
                let index = local.0 as usize;
                state.live.set(index, true);
                state.values.set(index, Value::default());
                state.captures.set(index, Resolved::default());
            }
            StatementKind::StorageDead(local) => self.end_storage(*local, state),
            StatementKind::EnterScope(_) | StatementKind::ExitScope(_) => {}
        }
    }

    pub fn terminator(
        &mut self,
        terminator: &Terminator,
        mut state: State,
    ) -> Vec<(BlockId, State)> {
        match terminator {
            Terminator::Spawn { .. } => self.spawn(terminator, state),
            Terminator::TaskDrain { registry, next, .. } => {
                self.drain(*registry, &mut state);
                if R::FOLLOW_EDGES {
                    vec![(*next, state)]
                } else {
                    Vec::new()
                }
            }
            Terminator::Call { .. } | Terminator::DynCall { .. } => self.call(terminator, state),
            Terminator::IteratorNext {
                iterator,
                destination,
                some,
                none,
            } => self.iterator_next(*iterator, destination, (*some, *none), state),
            Terminator::Checked {
                value,
                destination,
                normal,
                trap,
            } => {
                let value = self.evaluate(value, &mut state);
                let target = self.resolve(destination, &state);
                self.check(&target, Access::Write, &state);
                let failure = R::FOLLOW_EDGES.then(|| state.clone());
                self.store(&target, value, &mut state);
                failure.map_or_else(Vec::new, |failure| vec![(*normal, state), (*trap, failure)])
            }
            Terminator::Drop { place, .. } => {
                self.drop_value(place, &mut state);
                edges::<R>(terminator, state)
            }
            Terminator::Switch { .. } => self.admission_switch(terminator, state),
            Terminator::Bounds { base, index, .. } => {
                // Bounds use the captured extent, not pointee contents. The
                // actual following element operation checks its own access.
                self.read_extent(base, &state);
                self.consume(&Operand::Copy(Place::local(*index)), &mut state);
                edges::<R>(terminator, state)
            }
            Terminator::Return => {
                self.returned(&state);
                self.reporter.exit(ExitKind::Normal, self.context, state);
                Vec::new()
            }
            Terminator::Resume(reason) => {
                self.reporter.exit(*reason, self.context, state);
                Vec::new()
            }
            _ => edges::<R>(terminator, state),
        }
    }
    fn iterator_next(
        &mut self,
        iterator: LocalId,
        destination: &Place,
        exits: (BlockId, BlockId),
        mut state: State,
    ) -> Vec<(BlockId, State)> {
        let mut exhausted = state.clone();
        exhausted.values.set(iterator.0 as usize, Value::default());
        if matches!(
            self.context
                .hir
                .types
                .get(self.context.body.local(iterator).ty),
            Ty::Array { length: 0, .. }
        ) {
            return vec![(exits.1, exhausted)];
        }
        let mut value = state.values[iterator.0 as usize].project(&[Key::Element]);
        for (path, &fresh) in &self.context.sites.iterations[self.point.block.0 as usize] {
            let origins = value.project(path).loans();
            let mut target = LoanState {
                unknown: value.unknown,
                ..LoanState::default()
            };
            for loan in origins {
                target
                    .targets
                    .extend(state.loans[loan.0 as usize].targets.iter().cloned());
                target.parents.extend(&state.loans[loan.0 as usize].parents);
                target.parents.insert(loan);
            }
            if self.active_loans().contains(fresh) {
                self.gap(GapKind::BorrowGeneration);
            }
            state.loans.set(fresh.0 as usize, target);
            value.clear(path);
            value.insert(path, Value::loan(fresh));
        }
        let target = self.resolve(destination, &state);
        self.check(&target, Access::Write, &state);
        self.store(&target, value, &mut state);
        // The abstract tail keeps possible remaining origins; exhaustion clears
        // them. Escaped mutable generations cannot be merged into a proof.
        vec![(exits.0, state), (exits.1, exhausted)]
    }
    fn drop_value(&mut self, place: &Place, state: &mut State) {
        let ty = self.place_type(place);
        let target = self.resolve(place, state);
        self.check(&target, Access::End, state);
        let value = self.read_value(&target, ty, state);
        self.observe_drop(&value, ty, Some(&target), state);
        clear_value(&target, state);
    }

    fn observe_drop(&mut self, value: &Value, ty: TyId, place: Option<&Resolved>, state: &State) {
        if !self.context.properties.get(ty).may_drop {
            return;
        }
        self.check_drop_coverage(ty);
        if crate::tasks::task_arguments(self.context.hir, ty).is_some() {
            // The builtin observation drop leaves the future result in scope ownership.
            return;
        }
        let roots = drop_uses::loans(value, ty, self.context)
            .filter_map(LoanAvailability::accessible)
            .collect();
        let alternatives = place
            .filter(|place| precise(place))
            .map_or_else(BTreeMap::new, |_| {
                self.field_alternatives(value, ty, state, true)
            });
        let kind = self.drop_kind(value, ty);
        for loan in drop_loans(roots, state) {
            let group = alternatives.get(&loan).copied();
            if group.is_some_and(|group| group.first() != Some(&loan)) {
                continue;
            }
            let mut via = ancestors(loan, state);
            if let Some(group) = group {
                via.extend(group.iter().copied());
            }
            self.check_drop_access(loan, via, kind, value.unknown, state);
        }
    }

    fn check_drop_access(
        &mut self,
        loan: LoanId,
        via: Loans,
        kind: DropKind,
        unknown: bool,
        state: &State,
    ) {
        self.reporter.dropped(self.point, kind, via.iter().copied());
        let origin = &state.loans[loan.0 as usize];
        let borrowed = Resolved {
            locations: origin.targets.clone(),
            via,
            permissions: Loans::from([loan]),
            unknown: unknown || origin.unknown,
        };
        // A user destructor can write through a retained mutable reference.
        let access = if self.context.loans[loan.0 as usize].mutable {
            Access::Write
        } else {
            Access::Read
        };
        self.check(&borrowed, access, state);
    }

    fn check_drop_coverage(&mut self, ty: TyId) {
        let Some((assumptions, requires_specialization)) =
            summary::drops::coverage(ty, self.context)
        else {
            self.gap(GapKind::OpaqueDrop);
            return;
        };
        for assumption in assumptions {
            self.reporter.assumption(assumption);
        }
        if requires_specialization {
            self.gap_with_deferral(GapKind::OpaqueDrop, true);
        }
    }

    fn drop_kind(&self, value: &Value, ty: TyId) -> DropKind {
        let program = self.context.hir;
        if value.admission.is_some() {
            return DropKind::Capture;
        }
        let Ty::Named {
            definition,
            arguments,
        } = program.types.get(ty)
        else {
            return DropKind::Value;
        };
        if Some(*definition) == program.tasks.spawn_error {
            return DropKind::Capture;
        }
        // The owning match temporary can join accepted and rejected paths,
        // losing its must-fact admission tag while retaining its actual type.
        if Some(*definition) == program.tasks.result
            && let [GenericArg::Type(task), GenericArg::Type(error)] = arguments.as_slice()
            && crate::tasks::task_arguments(program, *task).is_some()
            && matches!(program.types.get(*error), Ty::Named { definition, .. }
                if Some(*definition) == program.tasks.spawn_error)
        {
            return DropKind::Capture;
        }
        DropKind::Value
    }

    fn returned(&mut self, state: &State) {
        let value = &state.values[self.context.body.return_local.0 as usize];
        self.returned_value(value, state);
    }

    fn returned_value(&mut self, value: &Value, state: &State) {
        self.check_escape(value, state);
        let frame = self.context.summaries.frames[self.context.body.definition.0 as usize]
            .as_ref()
            .unwrap();
        for requirement in &frame.result.paths {
            self.check_requirement(value, requirement, state);
        }
        let coverage = frame.result.coverage;
        if coverage != ShapeCoverage::Complete {
            self.gap_with_deferral(
                GapKind::ReturnRegion,
                coverage == ShapeCoverage::GenericValue,
            );
        }
    }

    fn check_store_coverage(&mut self, input: u32) {
        let frame = self.context.summaries.frames[self.context.body.definition.0 as usize]
            .as_ref()
            .unwrap();
        if !frame.stores[input as usize].is_complete() {
            self.gap(GapKind::ExternalReferenceStore);
        }
    }

    fn check_store_region(&mut self, location: &Location, value: &Value, state: &State) {
        self.check_escape(value, state);
        let Root::External(input) = location.root else {
            return;
        };
        // A summary can apply writes without replaying a syntactic assignment.
        self.check_store_coverage(input);
        let frame = self.context.summaries.frames[self.context.body.definition.0 as usize]
            .as_ref()
            .unwrap();
        let target = summary::Footprint {
            input,
            path: location
                .storage_path()
                .iter()
                .map(|step| match *step {
                    Key::Index(_) => Key::Element,
                    other => other,
                })
                .collect(),
        };
        if let Some(cell) = frame.reference_cell(&target) {
            for requirement in &frame.stores[cell].paths {
                self.check_requirement(value, requirement, state);
            }
        } else if !value.fields.is_empty() {
            self.gap(GapKind::ExternalReferenceStore);
        }
    }
    fn check_requirement(
        &mut self,
        value: &Value,
        requirement: &summary::Requirement,
        state: &State,
    ) {
        let mut value = value.clone();
        for &step in &requirement.path {
            if step == Key::Deref {
                let target = self.value_target(&value, state);
                value = self.read_value(&target, TyId::ERROR, state);
            } else {
                value = value.project(&[step]);
            }
        }
        self.check_region(&value, requirement.region, state);
        if requirement.invariant {
            let frame = self.context.summaries.frames[self.context.body.definition.0 as usize]
                .as_ref()
                .unwrap();
            for loan in value.loans() {
                for target in &state.loans[loan.0 as usize].targets {
                    let actual = match target.root {
                        Root::External(input) => frame.inputs[input as usize].region,
                        Root::Static => crate::types::Region::Static,
                        Root::Local(_) => continue,
                    };
                    if !frame.region_outlives(requirement.region, actual) {
                        self.finding(FindingKind::RegionMismatch, Some(loan));
                    }
                }
            }
        }
    }
    fn check_region(&mut self, value: &Value, region: crate::types::Region, state: &State) {
        if value.unknown && value.loans().is_empty() && value.parameters.is_empty() {
            self.finding(FindingKind::UnknownRegion, None);
        }
        let frame = self.context.summaries.frames[self.context.body.definition.0 as usize]
            .as_ref()
            .unwrap();
        for loan in value.loans() {
            for target in &state.loans[loan.0 as usize].targets {
                match target.root {
                    Root::External(input) if !frame.outlives(input, region) => {
                        self.finding(FindingKind::RegionMismatch, Some(loan))
                    }
                    Root::Local(local) => {
                        self.reporter.local_escape(self.point, loan, LocalId(local))
                    }
                    _ => {}
                }
            }
        }
        if value.unknown {
            self.gap(GapKind::UnknownOrigin);
        }
    }

    fn has_raw_projection(&self, place: &Place) -> bool {
        let mut ty = self.context.body.local(place.local).ty;
        let mut variant = None;
        for (index, projection) in place.projection.iter().enumerate() {
            if index == 0
                && self.context.body.local(place.local).kind == LocalKind::Address
                && *projection == Projection::Deref
            {
                continue;
            }
            if *projection == Projection::Deref
                && matches!(self.context.hir.types.get(ty), Ty::Pointer { .. })
            {
                return true;
            }
            ty = self.project_type(ty, *projection, variant);
            variant = if let Projection::Downcast(id) = projection {
                Some(*id)
            } else {
                None
            };
        }
        false
    }
    fn check_escape(&mut self, value: &Value, state: &State) {
        if !value.tasks.is_empty() {
            self.finding(FindingKind::TaskEscape, None);
        }
        for loan in value.loans() {
            for target in &state.loans[loan.0 as usize].targets {
                if let Root::Local(local) = target.root {
                    self.reporter.local_escape(self.point, loan, LocalId(local));
                }
            }
        }
    }
}

fn drop_loans(mut result: Loans, state: &State) -> Loans {
    let mut pending: Vec<_> = result.iter().copied().collect();
    while let Some(loan) = pending.pop() {
        for target in &state.loans[loan.0 as usize].targets {
            for loan in target
                .stored_loans(state)
                .filter_map(LoanAvailability::accessible)
            {
                if result.insert(loan) {
                    pending.push(loan);
                }
            }
        }
    }
    result
}

fn ancestors(loan: LoanId, state: &State) -> Loans {
    let mut result = Loans::from([loan]);
    let mut pending = vec![loan];
    while let Some(loan) = pending.pop() {
        for &parent in &state.loans[loan.0 as usize].parents {
            if result.insert(parent) {
                pending.push(parent);
            }
        }
    }
    result
}

fn precise(target: &Resolved) -> bool {
    !target.unknown
        && target.locations.len() == 1
        && target.locations.iter().all(|location| {
            !location.path.iter().any(|step| {
                matches!(
                    step,
                    Key::Element | Key::Index(_) | Key::Split { .. } | Key::Window
                )
            })
        })
}
fn location_weight(locations: &Locations) -> usize {
    locations
        .iter()
        .map(|location| location.path.len() + 1)
        .sum()
}
fn clear_value(target: &Resolved, state: &mut State) {
    if !precise(target) {
        return;
    }
    for location in &target.locations {
        match location.root {
            Root::Local(local) => state.values[local as usize].clear(&location.path),
            Root::External(input) => state.memory[input as usize].clear(&location.path),
            Root::Static => {}
        }
    }
}
fn retain_set<T: Ord>(target: &mut BTreeSet<T>, other: &BTreeSet<T>) -> bool {
    let before = target.len();
    target.retain(|item| other.contains(item));
    target.len() != before
}

fn extend_set<T: Ord>(target: &mut BTreeSet<T>, other: BTreeSet<T>) -> bool {
    if other.is_empty() {
        return false;
    }
    if target.is_empty() {
        *target = other;
        return true;
    }
    let before = target.len();
    target.extend(other);
    target.len() != before
}

fn merge_set_map<K: Ord, V: Ord>(
    target: &mut BTreeMap<K, BTreeSet<V>>,
    other: BTreeMap<K, BTreeSet<V>>,
) -> bool {
    if other.is_empty() {
        return false;
    }
    if target.is_empty() {
        *target = other;
        return true;
    }
    let mut changed = false;
    for (key, values) in other {
        match target.entry(key) {
            Entry::Vacant(slot) => {
                slot.insert(values);
                changed = true;
            }
            Entry::Occupied(mut slot) => changed |= extend_set(slot.get_mut(), values),
        }
    }
    changed
}

fn clear_if_diff<T: PartialEq>(target: &mut Option<T>, other: &Option<T>) -> bool {
    if target != other && target.is_some() {
        *target = None;
        return true;
    }
    false
}

fn set_or(target: &mut bool, incoming: bool) -> bool {
    if incoming && !*target {
        *target = true;
        return true;
    }
    false
}

fn edges<R: Reporter>(terminator: &Terminator, state: State) -> Vec<(BlockId, State)> {
    if !R::FOLLOW_EDGES {
        return Vec::new();
    }
    let mut targets = terminator.successors();
    let Some(last) = targets.next_back() else {
        return Vec::new();
    };
    let mut result = Vec::with_capacity(targets.len() + 1);
    result.extend(targets.map(|target| (target, state.clone())));
    result.push((last, state));
    result
}

#[cfg(test)]
mod variant_tests {
    use super::*;

    fn tagged(variant: u32) -> Value {
        Value {
            variants: BTreeMap::from([(Vec::new(), hir::DefId(variant))]),
            ..Value::default()
        }
    }

    #[test]
    fn variant_facts_are_intersections_and_unknown_values_cannot_exclude_payloads() {
        let path = [Key::Variant(hir::DefId(2)), Key::Field(0)];
        let mut value = tagged(1);
        assert!(value.excludes_variant(&path));
        value.merge(tagged(2));
        assert!(!value.excludes_variant(&path));
        let mut value = tagged(1);
        value.merge(Value::default());
        assert!(!value.excludes_variant(&path));
        for (unknown, opaque) in [(true, false), (false, true)] {
            let mut value = tagged(1);
            value.unknown = unknown;
            value.opaque = opaque;
            assert!(!value.excludes_variant(&path));
        }
    }

    #[test]
    fn projection_preserves_tags_but_writes_and_abstract_elements_revoke_them() {
        let path = [Key::Variant(hir::DefId(2))];
        let mut record = Value::default();
        record.insert(&[Key::Field(0)], tagged(1));
        assert!(record.project(&[Key::Field(0)]).excludes_variant(&path));
        record.write(&[Key::Field(0)], Value::unknown(), Update::Strong);
        assert!(!record.project(&[Key::Field(0)]).excludes_variant(&path));
        let mut value = tagged(1);
        value.write(&[], tagged(1), Update::Weak);
        assert!(!value.excludes_variant(&path));
        let mut array = Value::default();
        array.insert(&[Key::Element], tagged(1));
        array.insert(&[Key::Element], tagged(2));
        assert!(!array.project(&[Key::Element]).excludes_variant(&path));
    }

    #[test]
    fn empty_prefix_facts_intersect_and_do_not_cross_abstract_elements() {
        let path = [Key::Element, Key::Field(0)];
        let mut empty = Value::empty_sequence();
        empty.merge(Value::empty_sequence());
        assert!(empty.excludes_empty_element(&path));
        empty.merge(Value::default());
        assert!(!empty.excludes_empty_element(&path));
        let mut record = Value::default();
        record.insert(&[Key::Field(1)], Value::empty_sequence());
        assert!(
            record
                .project(&[Key::Field(1)])
                .excludes_empty_element(&path)
        );
        record.write(&[Key::Field(1)], Value::empty_sequence(), Update::Weak);
        assert!(
            !record
                .project(&[Key::Field(1)])
                .excludes_empty_element(&path)
        );
        let mut elements = Value::default();
        elements.insert(&[Key::Element], Value::empty_sequence());
        assert!(
            !elements
                .project(&[Key::Element])
                .excludes_empty_element(&path)
        );
        let mut unknown = Value::empty_sequence();
        unknown.unknown = true;
        assert!(!unknown.excludes_empty_element(&path));
    }

    #[test]
    fn observing_one_task_does_not_erase_other_abstract_element_origins() {
        let site = TaskSlot {
            registry: LocalId(0),
            spawn: BlockId(1),
        };
        let path = vec![Key::Element, Key::TaskResult];
        let origins = Loans::from([LoanId(0), LoanId(1)]);
        let mut value = Value::default();
        value.fields.insert(path.clone(), origins.clone());
        value
            .task_fields
            .insert(site, BTreeSet::from([vec![Key::Element]]));
        value
            .task_paths
            .insert(site, BTreeSet::from([vec![Key::Element]]));
        value.tasks.insert(site);
        value.observe(site);
        assert_eq!(value.fields.get(&path), Some(&origins));
        assert!(!value.tasks.contains(&site));
    }
}
