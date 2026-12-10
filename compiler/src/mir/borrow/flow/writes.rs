use super::{Location, retained::Allocation};
use std::{borrow::Cow, collections::BTreeMap, rc::Rc};

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(super) struct Writes(Rc<WriteMap>);

#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct WriteMap {
    locations: BTreeMap<Location, bool>,
    weight: usize,
}

impl Writes {
    pub fn record(&mut self, location: &Location, definite: bool) {
        // Summaries describe updates to entry storage. The caller's loan
        // selects its slice, while callee-local split/window sites do not
        // name storage and must not compound on recursive calls.
        let normalized;
        let (location, definite) = match location.storage_path() {
            Cow::Borrowed(_) => (location, definite),
            Cow::Owned(path) => {
                normalized = Location {
                    root: location.root,
                    path,
                    index: None,
                };
                (&normalized, false)
            }
        };
        match self.0.locations.get(location) {
            Some(&previous) if definite && !previous => {
                Rc::make_mut(&mut self.0)
                    .locations
                    .insert(location.clone(), true);
            }
            Some(_) => {}
            None => Rc::make_mut(&mut self.0).insert(location, definite),
        }
    }

    pub fn join(&mut self, other: &Self) -> bool {
        if Rc::ptr_eq(&self.0, &other.0) {
            return false;
        }
        let incoming = &other.0.locations;
        let weakens = self
            .iter()
            .any(|(location, &definite)| definite && incoming.get(location) != Some(&true));
        let adds = incoming
            .keys()
            .any(|location| !self.0.locations.contains_key(location));
        if !weakens && !adds {
            return false;
        }
        let writes = Rc::make_mut(&mut self.0);
        if weakens {
            for (location, definite) in &mut writes.locations {
                *definite &= incoming.get(location) == Some(&true);
            }
        }
        if adds {
            for location in incoming.keys() {
                if !writes.locations.contains_key(location) {
                    writes.insert(location, false);
                }
            }
        }
        true
    }

    pub fn len(&self) -> usize {
        self.0.locations.len()
    }

    pub fn iter(&self) -> impl Iterator<Item = (&Location, &bool)> {
        self.0.locations.iter()
    }

    pub fn weight(&self) -> usize {
        self.0.weight
    }

    pub fn allocation(&self) -> Allocation {
        Allocation::new(&self.0, self.weight())
    }
}

impl WriteMap {
    fn insert(&mut self, location: &Location, definite: bool) {
        self.locations.insert(location.clone(), definite);
        self.weight += 1 + location.path.len();
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::mir::borrow::{
        flow::{Key, Root},
        retained::Retained,
    };

    #[test]
    fn joined_writes_share_storage_until_their_facts_change() {
        let first = Location::root(Root::External(0));
        let mut second = Location::root(Root::External(0));
        second.path.push(Key::Field(1));
        let mut left = Writes::default();
        left.record(&first, true);
        let mut right = left.clone();
        right.record(&first, false);
        assert!(!left.join(&right));

        let mut retained = Retained::new(0);
        retained.update(left.allocation(), true);
        retained.update(right.allocation(), true);
        assert_eq!(retained.units, 1);
        retained.update(right.allocation(), false);

        right.record(&second, true);
        assert_eq!(right.weight(), 3);
        assert!(left.join(&right));
        assert_eq!(
            left.iter().collect::<Vec<_>>(),
            [(&first, &true), (&second, &false)]
        );
        assert!(right.join(&Writes::default()));
        assert_eq!(
            right.iter().collect::<Vec<_>>(),
            [(&first, &false), (&second, &false)]
        );
        assert_eq!(left.iter().next(), Some((&first, &true)));
    }

    #[test]
    fn writes_to_nested_views_share_one_weak_storage_update() {
        let split = |right| Key::Split {
            body: crate::hir::DefId(0),
            block: crate::mir::BlockId(3),
            right,
        };
        let view = |path| Location {
            root: Root::External(0),
            path,
            index: None,
        };
        let mut writes = Writes::default();
        writes.record(&view(vec![split(false), Key::Index(1)]), true);
        writes.record(&view(vec![split(true), split(false), Key::Index(1)]), false);
        assert_eq!(
            writes.iter().collect::<Vec<_>>(),
            [(&view(vec![Key::Element]), &false)]
        );
    }
}
