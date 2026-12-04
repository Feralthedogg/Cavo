use crate::{mir::LocalId, syntax::ast::BinaryOp};
use std::collections::{BTreeMap, BTreeSet};

/// These symbols name immutable entry values, even if the argument local is
/// subsequently assigned. A MIR site alone cannot identify a value in a loop.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum Symbol {
    Argument(LocalId),
    SliceLength(LocalId),
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) struct Affine {
    constant: i128,
    terms: Box<[(Symbol, i128)]>,
}

impl Affine {
    pub fn constant(value: u64) -> Self {
        Self {
            constant: value.into(),
            terms: Box::new([]),
        }
    }

    pub fn symbol(symbol: Symbol) -> Self {
        Self {
            constant: 0,
            terms: Box::new([(symbol, 1)]),
        }
    }

    pub fn as_constant(&self) -> Option<u64> {
        if self.terms.is_empty() {
            self.constant.try_into().ok()
        } else {
            None
        }
    }

    pub fn add(&self, other: &Self) -> Option<Self> {
        let mut terms = BTreeMap::from_iter(self.terms.iter().copied());
        for &(symbol, coefficient) in &other.terms {
            let term = terms.entry(symbol).or_default();
            *term = term.checked_add(coefficient)?;
        }
        terms.retain(|_, coefficient| *coefficient != 0);
        (terms.len() <= 4).then_some(())?;
        Some(Self {
            constant: self.constant.checked_add(other.constant)?,
            terms: terms.into_iter().collect(),
        })
    }

    pub fn scale(&self, multiplier: i128) -> Option<Self> {
        if multiplier == 0 {
            return Some(Self::constant(0));
        }
        Some(Self {
            constant: self.constant.checked_mul(multiplier)?,
            terms: self
                .terms
                .iter()
                .map(|&(symbol, coefficient)| Some((symbol, coefficient.checked_mul(multiplier)?)))
                .collect::<Option<_>>()?,
        })
    }

    pub fn difference(&self, other: &Self) -> Option<Self> {
        self.add(&other.scale(-1)?)
    }

    /// True when every possible offset is aligned, false when the offset has
    /// a fixed nonzero remainder, and unknown for a varying remainder.
    pub fn aligned(&self, alignment: u64) -> Option<bool> {
        let alignment = i128::from(alignment);
        self.terms
            .iter()
            .all(|&(_, c)| c % alignment == 0)
            .then_some(self.constant % alignment == 0)
    }

    fn nonpositive(&self) -> bool {
        self.constant <= 0 && self.terms.iter().all(|&(_, c)| c <= 0)
    }

    fn after_bound(&self, bound: &Self) -> Option<Self> {
        let (coefficient, query) = self.shared_coefficient(bound)?;
        // If a scaled query minus a positive multiple of an established
        // bound is nonpositive, the original query is nonpositive as well.
        coefficient
            .checked_abs()
            .and_then(|factor| self.scale(factor))
            .zip(query.checked_abs().and_then(|factor| bound.scale(factor)))
            .and_then(|(query, bound)| query.difference(&bound))
    }

    fn shared_coefficient(&self, bound: &Self) -> Option<(i128, i128)> {
        bound.terms.iter().find_map(|&(symbol, coefficient)| {
            self.terms
                .iter()
                .find(|&&(term, query)| term == symbol && query.signum() == coefficient.signum())
                .map(|&(_, query)| (coefficient, query))
        })
    }
}

/// Each stored expression is <= 0 on every path reaching this state.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(crate) struct Bounds(BTreeSet<Affine>);

impl Bounds {
    pub fn merge(&mut self, other: &Self) -> bool {
        super::retain_set(&mut self.0, &other.0)
    }

    pub fn add(&mut self, inequality: Option<Affine>) {
        if self.0.len() < 64
            && let Some(inequality) = inequality
            && !inequality.nonpositive()
        {
            self.0.insert(inequality);
        }
    }

    pub fn extend(&mut self, other: &Self) {
        for inequality in &other.0 {
            if self.0.len() == 64 {
                break;
            }
            self.0.insert(inequality.clone());
        }
    }

    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    pub fn limit_branch_snapshot(&mut self) {
        const LIMIT: usize = 8;
        while self.0.len() > LIMIT {
            self.0.pop_last();
        }
    }

    pub fn at_most(&self, left: &Affine, right: &Affine) -> bool {
        left.difference(right)
            .is_some_and(|query| self.proves(&query))
    }

    fn proves(&self, query: &Affine) -> bool {
        if query.nonpositive() || self.directly_proves(query) {
            return true;
        }
        // Chase one intermediate bound for small expressions such as
        // index < middle <= length. Facts and proof depth remain bounded.
        query.terms.len() <= 2
            && self.0.iter().any(|bound| {
                query
                    .after_bound(bound)
                    .is_some_and(|rest| rest.terms.len() <= 2 && self.directly_proves(&rest))
            })
    }

    fn directly_proves(&self, query: &Affine) -> bool {
        self.0.iter().any(|bound| {
            query
                .after_bound(bound)
                .is_some_and(|rest| rest.nonpositive())
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn next(state: &mut u64, limit: u64) -> u64 {
        *state = state.wrapping_mul(6364136223846793005).wrapping_add(1);
        (*state >> 32) % limit
    }

    fn sample(state: &mut u64) -> Affine {
        let constant = i128::from(next(state, 65)) - 32;
        let terms = (0..3)
            .filter_map(|local| {
                let coefficient = i128::from(next(state, 7)) - 3;
                (coefficient != 0).then_some((Symbol::Argument(LocalId(local)), coefficient))
            })
            .collect();
        Affine { constant, terms }
    }

    fn evaluate(expression: &Affine, values: &[i128; 3]) -> i128 {
        expression.constant
            + expression
                .terms
                .iter()
                .map(|&(symbol, coefficient)| {
                    let Symbol::Argument(local) = symbol else {
                        unreachable!()
                    };
                    coefficient * values[local.0 as usize]
                })
                .sum::<i128>()
    }

    #[test]
    fn generated_proofs_agree_with_concrete_integer_assignments() {
        let mut seed = 0x6a09e667f3bcc909;
        let mut proven = 0;
        for case in 0..16_384 {
            let values = std::array::from_fn(|_| i128::from(next(&mut seed, 256)));
            let mut bounds = Bounds::default();
            for _ in 0..5 {
                let left = sample(&mut seed);
                let right = sample(&mut seed);
                let taken = evaluate(&left, &values) < evaluate(&right, &values);
                Comparison {
                    op: BinaryOp::Less,
                    left,
                    right,
                }
                .refine(taken, &mut bounds);
            }
            for _ in 0..4 {
                let left = sample(&mut seed);
                let right = sample(&mut seed);
                if bounds.at_most(&left, &right) {
                    proven += 1;
                    assert!(
                        evaluate(&left, &values) <= evaluate(&right, &values),
                        "case {case}, values {values:?}, bounds {bounds:?}, {left:?} <= {right:?}"
                    );
                }
            }
        }
        assert!(proven > 256, "campaign must exercise positive proofs");
        eprintln!("65536 affine queries checked against concrete assignments ({proven} proofs)");
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Comparison {
    pub op: BinaryOp,
    pub left: Affine,
    pub right: Affine,
}

impl Comparison {
    pub fn refine(&self, taken: bool, bounds: &mut Bounds) {
        use BinaryOp::*;
        let (left, right, strict) = match (self.op, taken) {
            (Less, true) | (GreaterEqual, false) => (&self.left, &self.right, true),
            (LessEqual, true) | (Greater, false) => (&self.left, &self.right, false),
            (Greater, true) | (LessEqual, false) => (&self.right, &self.left, true),
            (GreaterEqual, true) | (Less, false) => (&self.right, &self.left, false),
            (Equal, true) | (NotEqual, false) => {
                bounds.add(self.left.difference(&self.right));
                bounds.add(self.right.difference(&self.left));
                return;
            }
            _ => return,
        };
        bounds.add(
            left.difference(right)
                .and_then(|difference| difference.add(&Affine::constant(u64::from(strict)))),
        );
    }
}
