use super::*;
use crate::arena::Access as _;

impl Evaluator<'_> {
    pub(super) fn eval(&mut self, id: ExprId, frame: &mut Frame<'_>) -> EvalResult<Value> {
        let expressions = frame.expressions;
        let expression = expressions.get_id(id).ok_or_else(|| {
            Error::new(
                "E-CONST-CONTEXT",
                "invalid constant expression ID",
                Span::new(crate::source::FileId(0), 0, 0),
            )
        })?;
        self.charge(1, 0, expression.span)?;
        if self.expression_depth >= 256 {
            return Err(limit(expression.span).into());
        }
        self.expression_depth += 1;
        let result = self.eval_inner(expression, frame);
        self.expression_depth -= 1;
        result
    }
    fn eval_inner(&mut self, expression: &Expr, frame: &mut Frame<'_>) -> EvalResult<Value> {
        match &expression.kind {
            ExprKind::IntegerCast(value) => self.cast_value(*value, expression, frame),
            ExprKind::IntegerToFloat(operand) => {
                let value = self.eval(*operand, frame)?;
                Ok(integer::to_float(
                    &self.program.types,
                    value,
                    expression.ty,
                    expression.span,
                )?)
            }
            ExprKind::If { condition, yes, no } => {
                self.if_value(*condition, *yes, *no, expression.span, frame)
            }
            ExprKind::Block {
                body,
                value,
                locals,
                ..
            } => self.block_value(body, *value, locals, expression.span, frame),
            ExprKind::IntegerBound { maximum } => Ok(integer::bound(
                &self.program.types,
                expression.ty,
                *maximum,
                self.limits.pointer_bits,
                expression.span,
            )?),
            ExprKind::Value(value) => self.literal_value(value, expression.span),
            ExprKind::Local(local) => self.local_value(*local, expression.span, frame),
            ExprKind::Global(definition) => Ok(self.global(*definition)?),
            ExprKind::ConstParameter { owner, index } => {
                Ok(self.constant_parameter(*owner, *index, &frame.bindings, expression.span)?)
            }
            ExprKind::Unary { op, operand } => self.unary(*op, *operand, frame, expression.span),
            ExprKind::Binary { op, left, right } => {
                self.binary(*op, *left, *right, frame, expression.span)
            }
            ExprKind::Call {
                function,
                generics,
                arguments,
            } => self.evaluate_call(*function, generics, arguments, frame),
            ExprKind::Old(inner) => self.old_value(*inner, frame),
            ExprKind::Result => frame
                .result
                .clone()
                .ok_or_else(|| {
                    Error::new(
                        "E-CONST-CONTRACT",
                        "result is unavailable before const return",
                        expression.span,
                    )
                })
                .map_err(Into::into),
            ExprKind::Array(values) => self.array(values, expression.ty, frame, expression.span),
            ExprKind::Repeat { value, count } => {
                self.repeat(*value, *count, expression.ty, frame, expression.span)
            }
            ExprKind::Index { base, index } => self.index(*base, *index, frame, expression),
        }
    }
    fn local_value(&self, local: u32, span: Span, frame: &Frame<'_>) -> EvalResult<Value> {
        frame
            .locals
            .get(local as usize)
            .cloned()
            .flatten()
            .ok_or_else(|| {
                Error::new(
                    "E-CONST-CONTEXT",
                    "constant reads an uninitialized local",
                    span,
                )
            })
            .map_err(Into::into)
    }

    fn cast_value(
        &mut self,
        value: ExprId,
        expression: &Expr,
        frame: &mut Frame<'_>,
    ) -> EvalResult<Value> {
        let value = self.eval(value, frame)?;
        Ok(integer::cast(
            &self.program.types,
            value,
            expression.ty,
            self.limits.pointer_bits,
            expression.span,
        )?)
    }

    fn if_value(
        &mut self,
        condition: ExprId,
        yes: ExprId,
        no: ExprId,
        span: Span,
        frame: &mut Frame<'_>,
    ) -> EvalResult<Value> {
        let condition = self.eval(condition, frame)?.boolean().ok_or_else(|| {
            Error::new("E-CONST-CONTEXT", "constant condition must be bool", span)
        })?;
        self.eval(if condition { yes } else { no }, frame)
    }

    fn block_value(
        &mut self,
        body: &[Statement],
        value: Option<ExprId>,
        locals: &[(u32, TyId)],
        span: Span,
        frame: &mut Frame<'_>,
    ) -> EvalResult<Value> {
        let count = locals
            .iter()
            .map(|(index, _)| *index as usize + 1)
            .max()
            .unwrap_or(0);
        let additional = count.saturating_sub(frame.locals.len());
        self.charge(0, additional as u64 * 16, span)?;
        frame.locals.resize(frame.locals.len().max(count), None);
        match self.block(body, frame)? {
            control::Flow::Next => match value {
                Some(value) => self.eval(value, frame),
                None => Ok(Value {
                    ty: TyId::VOID,
                    kind: ValueKind::Unit,
                }),
            },
            flow => Err(Interrupt::Flow(flow)),
        }
    }

    fn old_value(&mut self, inner: ExprId, frame: &mut Frame<'_>) -> EvalResult<Value> {
        let span = frame.expressions[inner].span;
        let bytes = frame.entry.iter().flatten().try_fold(
            frame.entry.len() as u64 * 16,
            |sum, value| {
                sum.checked_add(value_cost(value, span)?)
                    .ok_or_else(|| limit(span))
            },
        )?;
        self.charge(0, bytes, span)?;
        let current = std::mem::replace(&mut frame.locals, frame.entry.clone());
        let saved_result = frame.result.take();
        let value = self.eval(inner, frame);
        frame.locals = current;
        frame.result = saved_result;
        value
    }
    fn literal_value(&mut self, value: &Value, span: Span) -> EvalResult<Value> {
        integer::validate(&self.program.types, value, self.limits.pointer_bits, span)?;
        self.charge(0, value_cost(value, span)?, span)?;
        Ok(value.clone())
    }
    fn unary(
        &mut self,
        op: UnaryOp,
        operand: ExprId,
        frame: &mut Frame<'_>,
        span: Span,
    ) -> EvalResult<Value> {
        let value = self.eval(operand, frame)?;
        Ok(integer::unary(
            &self.program.types,
            op,
            value,
            self.limits.pointer_bits,
            span,
        )?)
    }
    pub(in crate::ctfe) fn constant_parameter(
        &self,
        owner: hir::DefId,
        index: u32,
        bindings: &Bindings,
        span: Span,
    ) -> Result<Value, Error> {
        if bindings.owner == Some(owner)
            && let Some(Binding::Const(value)) = bindings.values.get(index as usize)
        {
            return Ok(value.clone());
        }
        Err(Error::new(
            "E-CONST-CONTEXT",
            "constant parameter is not concretely instantiated",
            span,
        ))
    }
    fn binary(
        &mut self,
        op: BinaryOp,
        left: ExprId,
        right: ExprId,
        frame: &mut Frame<'_>,
        span: Span,
    ) -> EvalResult<Value> {
        let left = self.eval(left, frame)?;
        if matches!(op, BinaryOp::And | BinaryOp::Or) {
            let left = left.boolean().ok_or_else(|| {
                Error::new(
                    "E-CONST-CONTEXT",
                    "logical const operands must be bool",
                    span,
                )
            })?;
            if left == (op == BinaryOp::Or) {
                return Ok(Value {
                    ty: TyId::BOOL,
                    kind: ValueKind::Bool(left),
                });
            }
            return self.eval(right, frame);
        }
        let right = self.eval(right, frame)?;
        Ok(integer::binary(
            &self.program.types,
            op,
            left,
            right,
            self.limits.pointer_bits,
            span,
        )?)
    }
    fn evaluate_call(
        &mut self,
        definition: hir::DefId,
        generics: &[GenericArg],
        arguments: &[ExprId],
        frame: &mut Frame<'_>,
    ) -> EvalResult<Value> {
        let bindings = self.resolve_bindings(definition, generics, &frame.bindings)?;
        let mut values = Vec::with_capacity(arguments.len());
        for &argument in arguments {
            values.push(self.eval(argument, frame)?);
        }
        Ok(self.invoke(definition, bindings, values)?)
    }
    fn array(
        &mut self,
        expressions: &[ExprId],
        ty: TyId,
        frame: &mut Frame<'_>,
        span: Span,
    ) -> EvalResult<Value> {
        self.charge(0, expressions.len() as u64 * 16, span)?;
        let mut values = Vec::with_capacity(expressions.len());
        for &expression in expressions {
            values.push(self.eval(expression, frame)?);
        }
        Ok(Value {
            ty,
            kind: ValueKind::Array(values),
        })
    }
    fn repeat(
        &mut self,
        value: ExprId,
        count: ExprId,
        ty: TyId,
        frame: &mut Frame<'_>,
        span: Span,
    ) -> EvalResult<Value> {
        let value = self.eval(value, frame)?;
        let count = self.eval(count, frame)?.usize_value().ok_or_else(|| {
            Error::new(
                "E-CONST-CONTEXT",
                "constant repeat length must be usize",
                span,
            )
        })?;
        let bytes = value_cost(&value, span)?
            .checked_mul(count)
            .ok_or_else(|| limit(span))?;
        self.charge(0, bytes, span)?;
        let count = usize::try_from(count).map_err(|_| limit(span))?;
        Ok(Value {
            ty,
            kind: ValueKind::Array(vec![value; count]),
        })
    }
    fn index(
        &mut self,
        base: ExprId,
        index: ExprId,
        frame: &mut Frame<'_>,
        expression: &Expr,
    ) -> EvalResult<Value> {
        let span = expression.span;
        let base = self.eval(base, frame)?;
        let index = self
            .eval(index, frame)?
            .usize_value()
            .ok_or_else(|| Error::new("E-CONST-CONTEXT", "constant index must be usize", span))?;
        let index = usize::try_from(index).unwrap_or(usize::MAX);
        let result = match base.kind {
            ValueKind::Array(values) => values.get(index).cloned(),
            ValueKind::Bytes(bytes) => bytes.get(index).map(|&byte| Value {
                ty: expression.ty,
                kind: ValueKind::Integer {
                    magnitude: byte.into(),
                    negative: false,
                },
            }),
            _ => {
                return Err(Error::new(
                    "E-CONST-CONTEXT",
                    "constant indexing requires an array or byte string",
                    span,
                )
                .into());
            }
        };
        Ok(result
            .ok_or_else(|| Error::new("E-CONST-EVAL", "constant index is out of bounds", span))?)
    }
}

pub(super) fn value_cost(value: &Value, span: Span) -> Result<u64, Error> {
    let mut pending = vec![value];
    let mut cost = 0u64;
    while let Some(value) = pending.pop() {
        cost = cost.checked_add(16).ok_or_else(|| limit(span))?;
        if cost > 1_048_576 {
            return Err(limit(span));
        }
        let bytes = match &value.kind {
            ValueKind::String(text) => text.len(),
            ValueKind::Bytes(bytes) => bytes.len(),
            ValueKind::Array(values) | ValueKind::Record { fields: values, .. } => {
                if pending.len().saturating_add(values.len()) > 65_536 {
                    return Err(limit(span));
                }
                pending.extend(values);
                0
            }
            _ => 0,
        };
        cost = cost.checked_add(bytes as u64).ok_or_else(|| limit(span))?;
    }
    Ok(cost)
}
