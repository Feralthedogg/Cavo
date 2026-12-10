use super::*;
use crate::hir::BitRange;

impl Builder<'_> {
    pub(super) fn extract_bits(
        &mut self,
        bits: Operand,
        word: TyId,
        field: TyId,
        range: BitRange,
        span: Span,
    ) -> Result<Operand, LowerError> {
        let bits = self.shift_bits(BinaryOp::ShiftRight, bits, word, range.offset, span)?;
        let bits = if range.mask() == self.word_mask(word) {
            bits
        } else {
            self.bit_op(
                BinaryOp::BitAnd,
                bits,
                integer(word, range.mask()),
                word,
                span,
            )?
        };
        if field == TyId::BOOL {
            return self.bit_op(BinaryOp::NotEqual, bits, integer(word, 0), field, span);
        }
        self.resize_bits(bits, word, field, span)
    }

    pub(super) fn pack_bits(
        &mut self,
        bits: Operand,
        field: TyId,
        word: TyId,
        range: BitRange,
        span: Span,
    ) -> Result<Operand, LowerError> {
        if let Operand::Constant { value, .. } = &bits {
            let constant = match value {
                hir::Constant::Bool(value) => Some(u128::from(*value)),
                hir::Constant::Integer {
                    magnitude,
                    negative: false,
                } if *magnitude <= range.mask() => Some(*magnitude),
                _ => None,
            };
            if let Some(constant) = constant {
                return Ok(integer(word, constant << range.offset));
            }
        }
        if field == TyId::BOOL {
            return self.pack_flag(bits, word, range.offset, span);
        }
        if range.mask() != self.word_mask(field) {
            let valid = self.bit_op(
                BinaryOp::LessEqual,
                bits.clone(),
                integer(field, range.mask()),
                TyId::BOOL,
                span,
            )?;
            let normal = self.new_block(span, None)?;
            self.terminate(Terminator::Switch {
                condition: valid,
                yes: normal,
                no: self.abort,
            });
            self.current = Some(normal);
        }
        let bits = self.resize_bits(bits, field, word, span)?;
        self.shift_bits(BinaryOp::ShiftLeft, bits, word, range.offset, span)
    }

    fn pack_flag(
        &mut self,
        condition: Operand,
        word: TyId,
        offset: u16,
        span: Span,
    ) -> Result<Operand, LowerError> {
        let local = self.local(word, LocalKind::Temporary, None, span)?;
        let yes = self.new_block(span, None)?;
        let no = self.new_block(span, None)?;
        let done = self.new_block(span, None)?;
        self.terminate(Terminator::Switch { condition, yes, no });
        for (block, bits) in [(yes, 1 << offset), (no, 0)] {
            self.current = Some(block);
            self.assign(Place::local(local), Rvalue::Use(integer(word, bits)), span);
            self.terminate(Terminator::Goto(done));
        }
        self.current = Some(done);
        Ok(Operand::Copy(Place::local(local)))
    }

    pub(super) fn assign_bits(
        &mut self,
        storage: hir::ExprId,
        range: BitRange,
        field: TyId,
        op: Option<BinaryOp>,
        value: hir::ExprId,
        span: Span,
    ) -> Result<(), LowerError> {
        self.enter(span)?;
        let word = self.source.expressions[storage].ty;
        let place = self.place(storage)?;
        let destination = self.capture(place, word, span)?;
        let old = op
            .map(|_| {
                self.extract_bits(Operand::Copy(destination.clone()), word, field, range, span)
            })
            .transpose()?;
        let value = self.eval(value)?;
        let value = match (op, old) {
            (Some(op), Some(left)) => self.bit_op(op, left, value, field, span)?,
            _ => value,
        };
        let packed = self.pack_bits(value, field, word, range, span)?;
        let keep = self.word_mask(word) ^ (range.mask() << range.offset);
        let value = if keep == 0 {
            packed
        } else {
            // Re-read after RHS evaluation so updates to sibling bits survive.
            let other = self.bit_op(
                BinaryOp::BitAnd,
                Operand::Copy(destination.clone()),
                integer(word, keep),
                word,
                span,
            )?;
            self.bit_op(BinaryOp::BitOr, other, packed, word, span)?
        };
        self.assign(destination, Rvalue::Use(value), span);
        self.leave(span)
    }

    fn shift_bits(
        &mut self,
        op: BinaryOp,
        value: Operand,
        word: TyId,
        offset: u16,
        span: Span,
    ) -> Result<Operand, LowerError> {
        if offset == 0 {
            return Ok(value);
        }
        self.bit_op(op, value, integer(word, u128::from(offset)), word, span)
    }

    fn resize_bits(
        &mut self,
        value: Operand,
        source: TyId,
        target: TyId,
        span: Span,
    ) -> Result<Operand, LowerError> {
        if source == target {
            return Ok(value);
        }
        self.operation(
            target,
            Rvalue::IntegerCast {
                operand: value,
                target,
            },
            span,
        )
    }

    fn bit_op(
        &mut self,
        op: BinaryOp,
        left: Operand,
        right: Operand,
        ty: TyId,
        span: Span,
    ) -> Result<Operand, LowerError> {
        self.operation(ty, Rvalue::Binary { op, left, right }, span)
    }

    fn word_mask(&self, ty: TyId) -> u128 {
        let Ty::Integer {
            signed: false,
            bits,
        } = *self.program.types.get(ty)
        else {
            unreachable!("validated unsigned bitfield type")
        };
        u128::MAX >> (128 - bits)
    }
}

fn integer(ty: TyId, magnitude: u128) -> Operand {
    Operand::Constant {
        ty,
        value: hir::Constant::Integer {
            magnitude,
            negative: false,
        },
    }
}
