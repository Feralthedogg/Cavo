use super::Use;
use std::{collections::BTreeMap, ops::Deref, rc::Rc};

type Locals = BTreeMap<usize, Use>;
static EMPTY: Locals = BTreeMap::new();

/// A logical liveness set. Consecutive points and unchanged edges can share
/// their map, while a transfer that changes a use detaches its own copy.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(crate) struct Live(Option<Rc<Locals>>);

impl Live {
    pub(super) fn include(&mut self, local: usize, usage: Use) {
        // An ordinary read requires the entire value, including on a join
        // with a path that only runs Drop.
        if self
            .get(&local)
            .is_some_and(|old| *old == Use::Access || *old == usage)
        {
            return;
        }
        let map = self.0.get_or_insert_with(|| Rc::new(Locals::new()));
        Rc::make_mut(map).insert(local, usage);
    }

    pub(super) fn remove(&mut self, local: &usize) {
        let Some(map) = self.0.as_mut().filter(|map| map.contains_key(local)) else {
            return;
        };
        if map.len() == 1 {
            self.0 = None;
        } else {
            Rc::make_mut(map).remove(local);
        }
    }

    pub(super) fn merge(&mut self, incoming: Self) {
        let Some(incoming) = incoming.0 else {
            return;
        };
        let Some(current) = self.0.as_ref() else {
            self.0 = Some(incoming);
            return;
        };
        if Rc::ptr_eq(current, &incoming) {
            return;
        }
        for (&local, &usage) in incoming.iter() {
            self.include(local, usage);
        }
    }
}

impl Deref for Live {
    type Target = Locals;

    fn deref(&self) -> &Locals {
        self.0.as_deref().unwrap_or(&EMPTY)
    }
}

impl<'a> IntoIterator for &'a Live {
    type Item = (&'a usize, &'a Use);
    type IntoIter = std::collections::btree_map::Iter<'a, usize, Use>;

    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn unchanged_points_share_storage_and_branch_updates_are_independent() {
        let mut original = Live::default();
        original.include(2, Use::Access);
        original.include(5, Use::Drop);
        let mut branch = original.clone();
        branch.remove(&4);
        branch.include(2, Use::Drop);
        branch.merge(original.clone());
        assert!(Rc::ptr_eq(
            original.0.as_ref().unwrap(),
            branch.0.as_ref().unwrap()
        ));

        branch.include(5, Use::Access);
        branch.remove(&2);
        assert_eq!(original.get(&5), Some(&Use::Drop));
        assert_eq!(original.get(&2), Some(&Use::Access));
        assert_eq!(branch.get(&5), Some(&Use::Access));
        assert_eq!(branch.get(&2), None);
        branch.remove(&5);
        assert_eq!(branch, Live::default());
    }
}
