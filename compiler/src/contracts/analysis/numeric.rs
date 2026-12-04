use super::*;
use crate::syntax::ast::BinaryOp;

/// Keep only direct scalar sources. Indirect stores need not update the
/// symbolic value cached in an aliased local.
pub(super) fn address_taken(body: &Body) -> BTreeSet<LocalId> {
    let statements = || body.blocks.iter().flat_map(|block| &block.statements);
    // Lowering captures ordinary assignment targets too. A handle used
    // only to store into its local does not expose that local to aliasing.
    let captures: HashMap<_, _> = statements()
        .filter_map(|statement| match &statement.kind {
            StatementKind::Assign {
                destination,
                value: Rvalue::AddressOf(place),
            } => Some((destination.local, place)),
            _ => None,
        })
        .collect();
    statements()
        .filter_map(|statement| match &statement.kind {
            StatementKind::Assign {
                value: Rvalue::Borrow { place, .. },
                ..
            } => borrowed_root(place, &captures),
            _ => None,
        })
        .collect()
}

fn borrowed_root(place: &Place, captures: &HashMap<LocalId, &Place>) -> Option<LocalId> {
    let mut place = place;
    for _ in 0..=captures.len() {
        match place
            .projection
            .iter()
            .position(|step| *step == Projection::Deref)
        {
            None => return Some(place.local),
            Some(0) => place = captures.get(&place.local)?,
            Some(_) => return None,
        }
    }
    None
}

impl Engine<'_> {
    pub(super) fn unsigned(&self, ty: TyId) -> bool {
        matches!(
            self.context.hir.types.get(ty),
            Ty::Integer { signed: false, .. }
        )
    }

    pub(super) fn refine(&self, condition: &Value, taken: bool, state: &mut State) {
        if condition.trust.is_empty() {
            if let Some(comparison) = &condition.comparison {
                comparison.refine(taken, &mut state.bounds);
            }
            if let Some(bounds) = condition.branch_facts(taken) {
                state.bounds.extend(bounds);
            }
        }
    }

    pub(super) fn checked_number(&self, value: &Rvalue, evaluated: &mut Value, state: &mut State) {
        use BinaryOp::*;
        let number = match value {
            Rvalue::Binary { op, left, right } if self.unsigned(self.operand_type(left)) => {
                let left = self.operand(left, state);
                let right = self.operand(right, state);
                left.number
                    .zip(right.number)
                    .and_then(|(left, right)| match op {
                        Add => left.add(&right),
                        Subtract => left.difference(&right),
                        Multiply => product(&left, &right),
                        _ => None,
                    })
            }
            Rvalue::IntegerCast { operand, target }
                if self.unsigned(*target) && self.unsigned(self.operand_type(operand)) =>
            {
                self.operand(operand, state).number
            }
            _ => None,
        };
        // A successful checked unsigned operation establishes nonnegativity
        // even for a subtraction with negative coefficients.
        if evaluated.trust.is_empty() {
            state
                .bounds
                .add(number.as_ref().and_then(|number| number.scale(-1)));
            evaluated.number = number;
        }
    }

    pub(super) fn compare(&self, op: BinaryOp, left: &Value, right: &Value) -> Option<Comparison> {
        use BinaryOp::*;
        if matches!(
            op,
            Equal | NotEqual | Less | LessEqual | Greater | GreaterEqual
        ) {
            Some(Comparison {
                op,
                left: left.number.clone()?,
                right: right.number.clone()?,
            })
        } else {
            None
        }
    }

    pub(super) fn sequence_length(&self, ty: TyId, pointer: Option<&Pointer>) -> Option<Affine> {
        match self.context.hir.types.get(ty) {
            Ty::Array { length, .. } => Some(Affine::constant(*length)),
            Ty::SymbolicArray { length, .. } => self
                .context
                .hir
                .types
                .const_usize(*length)
                .map(Affine::constant),
            Ty::Slice(_) => pointer.filter(|p| !p.expired)?.slice_length.clone(),
            _ => None,
        }
    }

    pub(super) fn sequence_element(&self, ty: TyId) -> Option<TyId> {
        match self.context.hir.types.get(ty) {
            Ty::Array { inner, .. } | Ty::SymbolicArray { inner, .. } | Ty::Slice(inner) => {
                Some(*inner)
            }
            _ => None,
        }
    }

    pub(super) fn length_value(&self, ty: TyId, pointer: Option<&Pointer>) -> Value {
        let number = self.sequence_length(ty, pointer);
        Value {
            integer: number.as_ref().and_then(Affine::as_constant),
            number,
            trust: pointer.map(|p| p.basis.trust.clone()).unwrap_or_default(),
            ..Value::default()
        }
    }

    pub(super) fn array_to_slice(&self, operand: &Operand, state: &State) -> Value {
        let mut value = self.operand(operand, state);
        if let Some(pointer) = &mut value.pointer
            && let Ty::Reference { inner, .. } =
                self.context.hir.types.get(self.operand_type(operand))
        {
            pointer.slice_length = self.sequence_length(*inner, None);
        }
        value
    }
}

fn product(left: &Affine, right: &Affine) -> Option<Affine> {
    if let Some(constant) = left.as_constant() {
        right.scale(constant.into())
    } else {
        left.scale(right.as_constant()?.into())
    }
}

pub(super) fn negate_comparison(value: &mut Comparison) {
    use BinaryOp::*;
    value.op = match value.op {
        Equal => NotEqual,
        NotEqual => Equal,
        Less => GreaterEqual,
        LessEqual => Greater,
        Greater => LessEqual,
        GreaterEqual => Less,
        _ => unreachable!("numeric comparison"),
    };
}
