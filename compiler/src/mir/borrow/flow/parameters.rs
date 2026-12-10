use super::{Key, strip_matching_prefix, summary::ParameterOrigin};
use std::{
    collections::{BTreeMap, btree_map::Entry},
    ops::Bound::{Included, Unbounded},
    rc::Rc,
};

/// Sorted, distinct origins. A projected single origin needs no tree node.
type Origins = Rc<[ParameterOrigin]>;

/// Projecting or moving a field preserves the origins at that field. Share
/// their allocation until a join introduces a distinct origin at the same path.
pub(super) type Parameters = BTreeMap<Vec<Key>, Origins>;

pub(super) fn merge(target: &mut Parameters, incoming: Parameters) -> bool {
    if incoming.is_empty() {
        return false;
    }
    if target.is_empty() {
        *target = incoming;
        return true;
    }
    let mut changed = false;
    for (path, origins) in incoming {
        changed |= insert(target, path, origins);
    }
    changed
}

pub(super) fn insert(target: &mut Parameters, path: Vec<Key>, origins: Origins) -> bool {
    match target.entry(path) {
        Entry::Vacant(slot) => {
            slot.insert(origins);
            true
        }
        Entry::Occupied(mut slot) => merge_origins(slot.get_mut(), origins),
    }
}

pub(super) fn insert_at(target: &mut Parameters, prefix: &[Key], incoming: Parameters) {
    if prefix.is_empty() {
        merge(target, incoming);
        return;
    }
    for (suffix, origins) in incoming {
        let path = prefix.iter().chain(&suffix).copied().collect();
        insert(target, path, origins);
    }
}

fn merge_origins(saved: &mut Origins, incoming: Origins) -> bool {
    if Rc::ptr_eq(saved, &incoming)
        || (incoming.len() <= saved.len()
            && incoming
                .iter()
                .all(|origin| saved.binary_search(origin).is_ok()))
    {
        return false;
    }
    if saved.is_empty() {
        *saved = incoming;
        return true;
    }
    let mut merged = Vec::with_capacity(saved.len() + incoming.len());
    let mut rest = incoming.iter().peekable();
    for origin in saved.iter() {
        while let Some(next) = rest.next_if(|&next| next < origin) {
            merged.push(next.clone());
        }
        rest.next_if_eq(&origin);
        merged.push(origin.clone());
    }
    merged.extend(rest.cloned());
    *saved = merged.into();
    true
}

pub(super) fn project(parameters: &Parameters, path: &[Key]) -> Parameters {
    if path.is_empty() {
        return parameters.clone();
    }
    // Only an array index can match a different step. Up to that point,
    // matching keys are the exact ancestors and one contiguous subtree.
    let prefix_len = path
        .iter()
        .position(|step| matches!(step, Key::Index(_) | Key::Element))
        .unwrap_or(path.len());
    let entries = parameters
        .iter()
        .map(|(field, origins)| (field.as_slice(), origins));
    if prefix_len == 0 || parameters.len() <= prefix_len {
        return project_entries(entries, path);
    }
    let prefix = &path[..prefix_len];
    let ancestors = (0..prefix_len).filter_map(|length| {
        let field = &prefix[..length];
        Some((field, parameters.get(field)?))
    });
    let descendants = parameters
        .range::<[Key], _>((Included(prefix), Unbounded))
        .take_while(|(field, _)| field.starts_with(prefix))
        .map(|(field, origins)| (field.as_slice(), origins));
    project_entries(ancestors.chain(descendants), path)
}

fn project_entries<'a>(
    entries: impl Iterator<Item = (&'a [Key], &'a Origins)>,
    path: &[Key],
) -> Parameters {
    let mut result = Parameters::new();
    for (field, origins) in entries {
        if let Some(suffix) = strip_matching_prefix(field, path) {
            insert(&mut result, suffix.to_vec(), Rc::clone(origins));
        } else if let Some(suffix) = strip_matching_prefix(path, field) {
            insert(&mut result, Vec::new(), append_path(origins, suffix));
        }
    }
    result
}

pub(super) fn append_path(origins: &[ParameterOrigin], suffix: &[Key]) -> Origins {
    let mut projected: Origins = origins
        .iter()
        .map(|source| ParameterOrigin {
            parameter: source.parameter,
            path: source.path.iter().chain(suffix).copied().collect(),
        })
        .collect();
    // Appending a suffix can reorder an origin and one of its descendants.
    if projected.len() > 1 {
        Rc::make_mut(&mut projected).sort_unstable();
    }
    projected
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::BTreeSet;

    #[test]
    fn indexed_projections_match_a_full_scan() {
        let steps = [
            Key::Field(0),
            Key::Field(1),
            Key::Deref,
            Key::Index(1),
            Key::Index(2),
            Key::Element,
        ];
        let mut paths = vec![Vec::new()];
        for head in steps {
            paths.push(vec![head]);
            paths.extend(steps.map(|tail| vec![head, tail]));
        }
        let origins: Origins = Rc::from([
            ParameterOrigin {
                parameter: 2,
                path: Vec::new(),
            },
            ParameterOrigin {
                parameter: 2,
                path: vec![Key::Field(0)],
            },
        ]);
        let table = paths
            .iter()
            .cloned()
            .map(|path| (path, origins.clone()))
            .collect();
        paths.push(vec![Key::Field(1), Key::Index(1), Key::Field(0)]);
        for path in paths {
            let expected = scan(&table, &path);
            let actual = project(&table, &path);
            assert_eq!(actual.len(), expected.len(), "{path:?}");
            for (field, origins) in expected {
                assert!(actual[&field].iter().eq(&origins), "{path:?}: {field:?}");
            }
        }
    }

    fn scan(table: &Parameters, path: &[Key]) -> BTreeMap<Vec<Key>, BTreeSet<ParameterOrigin>> {
        let mut result = BTreeMap::<_, BTreeSet<_>>::new();
        for (field, origins) in table {
            if let Some(suffix) = strip_matching_prefix(field, path) {
                result
                    .entry(suffix.to_vec())
                    .or_default()
                    .extend(origins.iter().cloned());
            } else if let Some(suffix) = strip_matching_prefix(path, field) {
                let projected = origins.iter().cloned().map(|mut origin| {
                    origin.path.extend_from_slice(suffix);
                    origin
                });
                result.entry(Vec::new()).or_default().extend(projected);
            }
        }
        result
    }

    #[test]
    fn projection_shares_origins_until_wildcard_indices_join() {
        let first = ParameterOrigin {
            parameter: 2,
            path: vec![Key::Deref],
        };
        let second = ParameterOrigin {
            parameter: 3,
            path: vec![Key::Deref],
        };
        let table = Parameters::from([
            (vec![Key::Index(1)], Rc::from([first.clone()])),
            (vec![Key::Index(3)], Rc::from([second.clone()])),
        ]);

        let mut one = project(&table, &[Key::Index(1)]);
        let path = Vec::new();
        assert!(Rc::ptr_eq(&one[&path], &table[&vec![Key::Index(1)]]));
        let all = project(&table, &[Key::Element]);
        assert_eq!(*all[&path], [first.clone(), second]);
        assert!(merge(&mut one, all));
        assert_eq!(*table[&vec![Key::Index(1)]], [first]);
        let same = one.clone();
        assert!(!merge(&mut one, same));
    }
}
