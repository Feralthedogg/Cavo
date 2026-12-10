use std::{
    collections::{HashMap, hash_map::Entry},
    rc::Rc,
};

/// The address identifies a retained allocation and is never dereferenced.
/// Its owner removes its charge before changing or dropping the allocation.
#[derive(Clone, Copy)]
pub(super) struct Allocation {
    address: *const (),
    pub units: usize,
}

impl Allocation {
    pub fn new<T>(value: &Rc<T>, units: usize) -> Self {
        Self {
            address: Rc::as_ptr(value).cast(),
            units,
        }
    }
}

pub(super) struct Retained {
    pub units: usize,
    references: HashMap<*const (), usize>,
}

impl Retained {
    pub fn new(units: usize) -> Self {
        Self {
            units,
            references: HashMap::new(),
        }
    }

    /// Return whether this is the first retain or last release. The owning
    /// allocation's references to its children change only at those boundaries.
    pub fn update(&mut self, allocation: Allocation, keep: bool) -> bool {
        if allocation.units == 0 {
            return false;
        }
        match self.references.entry(allocation.address) {
            Entry::Occupied(mut slot) => {
                if keep {
                    *slot.get_mut() += 1;
                } else if *slot.get() == 1 {
                    slot.remove();
                    self.units -= allocation.units;
                    return true;
                } else {
                    *slot.get_mut() -= 1;
                }
                false
            }
            Entry::Vacant(slot) => {
                if keep {
                    slot.insert(1);
                    self.units += allocation.units;
                    true
                } else {
                    unreachable!("charge removed from an untracked allocation");
                }
            }
        }
    }

    pub fn update_owned(&mut self, units: usize, keep: bool) {
        if keep {
            self.units += units;
        } else {
            self.units -= units;
        }
    }
}
