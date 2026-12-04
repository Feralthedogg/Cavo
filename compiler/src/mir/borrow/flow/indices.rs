use super::*;
use crate::syntax::ast::BinaryOp;

pub(in crate::mir::borrow) fn addressed_locals(body: &Body) -> BTreeSet<LocalId> {
    body.blocks
        .iter()
        .flat_map(|block| &block.statements)
        .filter_map(|statement| match &statement.kind {
            StatementKind::Assign {
                value: Rvalue::Borrow { place, .. } | Rvalue::AddressOf(place),
                ..
            } => Some(place.local),
            _ => None,
        })
        .collect()
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) struct Pair(LocalId, LocalId);

impl Pair {
    pub(super) fn new(left: LocalId, right: LocalId) -> Self {
        Self(left.min(right), left.max(right))
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Test {
    pub pair: Pair,
    pub distinct_on_true: bool,
}

pub(super) fn comparison(op: BinaryOp, left: &Value, right: &Value) -> Option<Test> {
    let left = left.index_parameter?;
    let right = right.index_parameter?;
    if left == right {
        return None;
    }
    let distinct_on_true = match op {
        BinaryOp::NotEqual | BinaryOp::Less | BinaryOp::Greater => true,
        BinaryOp::Equal => false,
        _ => return None,
    };
    Some(Test {
        pair: Pair::new(left, right),
        distinct_on_true,
    })
}

pub(super) fn distinct_projection(
    left: &Location,
    right: &Location,
    distinct: &BTreeSet<Pair>,
) -> Option<usize> {
    let ((a_depth, a), (b_depth, b)) = (left.index?, right.index?);
    (a_depth == b_depth && distinct.contains(&Pair::new(a, b))).then_some(a_depth)
}
