//! Normal-return memory transformers relative to a function's entry inputs.
use crate::hir;

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct MemoryPlace {
    pub input: usize,
    pub fields: Vec<u32>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum MemoryLoan {
    Input(usize),
    Fresh(u32),
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum MemoryOrigin {
    Reference {
        place: MemoryPlace,
        precise: bool,
        mutable: bool,
        loan: MemoryLoan,
    },
    Opaque(usize),
    Static,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct MemoryValue {
    pub origins: Vec<MemoryOrigin>,
    pub fields: Option<Vec<MemoryValue>>,
    pub functions: Vec<hir::DefId>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MemoryWrite {
    pub target: MemoryPlace,
    pub value: MemoryValue,
    pub definite: bool,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct MemorySummary {
    pub normal_return: bool,
    pub writes: Vec<MemoryWrite>,
    pub returned: MemoryValue,
    /// Transitive ancestry of each fresh, exported loan. Internal loans that
    /// cannot outlive the call are removed; entry and other exported loans stay.
    pub loans: Vec<Vec<MemoryLoan>>,
}

impl MemorySummary {
    pub(crate) fn valid(&self, inputs: usize, definitions: usize) -> bool {
        if !self.normal_return {
            return self == &Self::default();
        }
        if self.writes.len() > 1024 || self.loans.len() > 128 {
            return false;
        }
        let place = |p: &MemoryPlace| p.input < inputs && p.fields.len() <= 128;
        let loan = |l: &MemoryLoan| match *l {
            MemoryLoan::Input(i) => i < inputs,
            MemoryLoan::Fresh(i) => (i as usize) < self.loans.len(),
        };
        let mut pending = vec![&self.returned];
        for write in &self.writes {
            if !place(&write.target) {
                return false;
            }
            pending.push(&write.value);
        }
        let mut remaining = 4096usize;
        while let Some(value) = pending.pop() {
            let Some(next) = remaining.checked_sub(1 + value.origins.len() + value.functions.len())
            else {
                return false;
            };
            remaining = next;
            if value.origins.len() > 64
                || value.functions.len() > 64
                || value.functions.windows(2).any(|p| p[0] >= p[1])
                || value.functions.iter().any(|d| d.0 as usize >= definitions)
            {
                return false;
            }
            for origin in &value.origins {
                let valid = match origin {
                    MemoryOrigin::Reference {
                        place: p, loan: l, ..
                    } => place(p) && loan(l),
                    MemoryOrigin::Opaque(i) => *i < inputs,
                    MemoryOrigin::Static => true,
                };
                if !valid {
                    return false;
                }
            }
            if let Some(fields) = &value.fields {
                pending.extend(fields);
            }
        }
        for (index, parents) in self.loans.iter().enumerate() {
            if parents.len() > 128
                || parents.windows(2).any(|p| p[0] >= p[1])
                || parents
                    .iter()
                    .any(|l| !loan(l) || *l == MemoryLoan::Fresh(index as u32))
            {
                return false;
            }
        }
        let mut resolved = vec![false; self.loans.len()];
        for _ in 0..self.loans.len() {
            let mut progress = false;
            for (index, parents) in self.loans.iter().enumerate() {
                if !resolved[index]
                    && parents.iter().all(|l| match *l {
                        MemoryLoan::Input(_) => true,
                        MemoryLoan::Fresh(i) => resolved[i as usize],
                    })
                {
                    resolved[index] = true;
                    progress = true;
                }
            }
            if !progress {
                break;
            }
        }
        if resolved.iter().any(|&r| !r) {
            return false;
        }
        true
    }
}
