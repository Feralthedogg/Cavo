use super::*;
use crate::hir::{BindingMode, Pattern, PatternKind};

struct Binding {
    local: hir::LocalId,
    mode: BindingMode,
    place: Place,
    span: Span,
}

impl Builder<'_> {
    pub(super) fn match_value(
        &mut self,
        subject: hir::ExprId,
        temporary: hir::LocalId,
        arms: &[hir::MatchArm],
        ty: TyId,
        span: Span,
    ) -> Result<Operand, LowerError> {
        let result = self.local(ty, LocalKind::Temporary, None, span)?;
        self.enter(span)?;
        let owner = self.source_local(temporary, LocalKind::Temporary)?;
        let value = self.eval(subject)?;
        self.assign(Place::local(owner), Rvalue::Use(value), span);
        let mut place = Place::local(owner);
        let subject_ty = self.source.expressions[subject].ty;
        if let Some(pattern_ty) = arms.first().map(|arm| arm.pattern.ty)
            && subject_ty != pattern_ty
            && matches!(self.program.types.get(subject_ty),Ty::Reference { inner, .. } if *inner == pattern_ty)
        {
            // Only inspect_match's internal view is projected. A source &T
            // matched as a reference remains &T throughout testing and binding.
            place = place.project(Projection::Deref);
        }
        let join = self.new_block(span, None)?;
        for arm in arms {
            let next = self.new_block(arm.pattern.span, None)?;
            self.match_arm(arm, place.clone(), result, join, next)?;
            self.current = Some(next);
        }
        self.terminate(Terminator::Unreachable);
        self.current = Some(join);
        self.leave(span)?;
        Ok(self.take(Place::local(result), ty))
    }

    fn match_arm(
        &mut self,
        arm: &hir::MatchArm,
        place: Place,
        result: LocalId,
        join: BlockId,
        next: BlockId,
    ) -> Result<(), LowerError> {
        if !has_binding_or(&arm.pattern) {
            return self.match_alternative(&arm.pattern, arm, place, result, (join, next, next));
        }
        let alternatives = hir::patterns::alternatives(&arm.pattern).ok_or_else(|| LowerError {
            span: arm.pattern.span,
            message: "pattern alternatives exceed the lowering budget".into(),
        })?;
        let count = alternatives.len();
        for (index, pattern) in alternatives.into_iter().enumerate() {
            let failed = if index + 1 == count {
                next
            } else {
                self.new_block(pattern.span, None)?
            };
            self.match_alternative(&pattern, arm, place.clone(), result, (join, failed, next))?;
            if failed != next {
                self.current = Some(failed);
            }
        }
        Ok(())
    }

    fn match_alternative(
        &mut self,
        pattern: &Pattern,
        arm: &hir::MatchArm,
        place: Place,
        result: LocalId,
        targets: (BlockId, BlockId, BlockId),
    ) -> Result<(), LowerError> {
        let (join, failed, next) = targets;
        let span = arm.pattern.span;
        let depth = self.scopes.len();
        self.enter(span)?;
        let matched = self.new_block(span, None)?;
        self.test_pattern(pattern, place.clone(), matched, failed, depth)?;
        self.current = Some(matched);
        let mut bindings = Vec::new();
        collect_bindings(pattern, place, &mut bindings);
        self.preview_bindings(&mut bindings)?;
        if let Some(guard) = arm.guard {
            self.pattern_guard(guard, next, depth)?;
        }
        self.commit_bindings(&bindings)?;
        let value = self.eval(arm.value)?;
        self.assign(Place::local(result), Rvalue::Use(value), span);
        self.leave(span)?;
        self.goto(join);
        Ok(())
    }

    fn test_pattern(
        &mut self,
        pattern: &Pattern,
        place: Place,
        yes: BlockId,
        no: BlockId,
        depth: usize,
    ) -> Result<(), LowerError> {
        self.charge(pattern.span)?;
        match &pattern.kind {
            PatternKind::Record(fields) => self.test_fields(fields, place, yes, no, depth)?,
            PatternKind::Range {
                start,
                end,
                inclusive,
            } => {
                self.test_range(pattern, place, start, end, *inclusive, (yes, no, depth))?;
            }
            PatternKind::Or(choices) => self.test_or(choices, place, yes, no, depth)?,
            PatternKind::Wildcard | PatternKind::Binding { .. } => {
                self.terminate(Terminator::Goto(yes))
            }
            PatternKind::Literal(value) => {
                let condition = self.materialize(
                    TyId::BOOL,
                    Rvalue::Binary {
                        op: BinaryOp::Equal,
                        left: Operand::Copy(place),
                        right: Operand::Constant {
                            value: value.clone(),
                            ty: pattern.ty,
                        },
                    },
                    pattern.span,
                )?;
                let no = self.cleanup_to(depth, no, ExitKind::Normal)?;
                self.terminate(Terminator::Switch { condition, yes, no });
            }
            PatternKind::Variant { definition, fields } => {
                let entered = self.new_block(pattern.span, None)?;
                let condition = self.materialize(
                    TyId::BOOL,
                    Rvalue::IsVariant {
                        place: place.clone(),
                        variant: *definition,
                    },
                    pattern.span,
                )?;
                let failed = self.cleanup_to(depth, no, ExitKind::Normal)?;
                self.terminate(Terminator::Switch {
                    condition,
                    yes: entered,
                    no: failed,
                });
                self.current = Some(entered);
                self.test_fields(
                    fields,
                    place.project(Projection::Downcast(*definition)),
                    yes,
                    no,
                    depth,
                )?;
            }
        }
        Ok(())
    }

    fn test_or(
        &mut self,
        choices: &[Pattern],
        place: Place,
        yes: BlockId,
        no: BlockId,
        depth: usize,
    ) -> Result<(), LowerError> {
        let count = choices.len();
        let or_depth = self.scopes.len();
        for (index, choice) in choices.iter().enumerate() {
            let is_last = index + 1 == count;
            let next = if is_last {
                no
            } else {
                self.new_block(choice.span, None)?
            };
            let matched = self.new_block(choice.span, None)?;
            self.enter(choice.span)?;
            let fail_depth = if is_last { depth } else { or_depth };
            self.test_pattern(choice, place.clone(), matched, next, fail_depth)?;
            self.current = Some(matched);
            let done = self.cleanup_to(or_depth, yes, ExitKind::Normal)?;
            self.terminate(Terminator::Goto(done));
            self.scopes.pop();
            if !is_last {
                self.current = Some(next);
            }
        }
        Ok(())
    }

    fn test_fields(
        &mut self,
        fields: &[Pattern],
        place: Place,
        yes: BlockId,
        no: BlockId,
        depth: usize,
    ) -> Result<(), LowerError> {
        for (index, field) in fields.iter().enumerate() {
            let next = self.new_block(field.span, None)?;
            self.test_pattern(
                field,
                place.clone().project(Projection::Field(index as u32)),
                next,
                no,
                depth,
            )?;
            self.current = Some(next);
        }
        self.terminate(Terminator::Goto(yes));
        Ok(())
    }

    fn test_range(
        &mut self,
        pattern: &Pattern,
        place: Place,
        start: &hir::Constant,
        end: &hir::Constant,
        inclusive: bool,
        targets: (BlockId, BlockId, usize),
    ) -> Result<(), LowerError> {
        let (yes, no, depth) = targets;
        let upper = self.new_block(pattern.span, None)?;
        for (value, op, yes) in [
            (start, BinaryOp::GreaterEqual, upper),
            (
                end,
                if inclusive {
                    BinaryOp::LessEqual
                } else {
                    BinaryOp::Less
                },
                yes,
            ),
        ] {
            let condition = self.materialize(
                TyId::BOOL,
                Rvalue::Binary {
                    op,
                    left: Operand::Copy(place.clone()),
                    right: Operand::Constant {
                        value: value.clone(),
                        ty: pattern.ty,
                    },
                },
                pattern.span,
            )?;
            let failed = self.cleanup_to(depth, no, ExitKind::Normal)?;
            self.terminate(Terminator::Switch {
                condition,
                yes,
                no: failed,
            });
            self.current = Some(upper);
        }
        self.current = None;
        Ok(())
    }

    fn preview_bindings(&mut self, bindings: &mut [Binding]) -> Result<(), LowerError> {
        for binding in bindings {
            let ty = self.source.locals[binding.local].ty;
            if binding.mode == BindingMode::Move {
                // Freeze the tested payload address, not its value. Guard calls
                // cannot cause us to re-evaluate an index or stale discriminant.
                binding.place = self.capture(binding.place.clone(), ty, binding.span)?;
                self.pattern_bindings
                    .insert(binding.local, binding.place.clone());
                continue;
            }
            let local = self.source_local(binding.local, LocalKind::Source)?;
            let value = match binding.mode {
                BindingMode::Copy => Rvalue::Use(Operand::Copy(binding.place.clone())),
                BindingMode::Shared | BindingMode::Mutable => Rvalue::Borrow {
                    mutable: binding.mode == BindingMode::Mutable,
                    place: binding.place.clone(),
                },
                BindingMode::Move => unreachable!("deferred ownership commit"),
            };
            self.assign(Place::local(local), value, binding.span);
        }
        Ok(())
    }

    fn pattern_guard(
        &mut self,
        guard: hir::ExprId,
        next: BlockId,
        depth: usize,
    ) -> Result<(), LowerError> {
        let span = self.source.expressions[guard].span;
        self.enter(span)?;
        let condition = self.eval(guard)?;
        let committed = self.new_block(span, None)?;
        let yes = self.cleanup_to(self.scopes.len() - 1, committed, ExitKind::Normal)?;
        let no = self.cleanup_to(depth, next, ExitKind::Normal)?;
        self.terminate(Terminator::Switch { condition, yes, no });
        self.scopes.pop();
        self.current = Some(committed);
        Ok(())
    }

    fn commit_bindings(&mut self, bindings: &[Binding]) -> Result<(), LowerError> {
        for binding in bindings {
            if binding.mode != BindingMode::Move {
                continue;
            }
            self.pattern_bindings.remove(&binding.local);
            let local = self.source_local(binding.local, LocalKind::Source)?;
            self.assign(
                Place::local(local),
                Rvalue::Use(Operand::Move(binding.place.clone())),
                binding.span,
            );
        }
        Ok(())
    }

    pub(super) fn block_value(
        &mut self,
        body: &hir::Block,
        value: Option<hir::ExprId>,
        ty: TyId,
        span: Span,
    ) -> Result<Operand, LowerError> {
        let result = self.local(ty, LocalKind::Temporary, None, span)?;
        self.enter(body.span)?;
        for &statement in &body.statements {
            self.statement(statement)?;
        }
        if self.current.is_some() {
            let value = match value {
                Some(value) => self.eval(value)?,
                None => Operand::Unit,
            };
            self.assign(Place::local(result), Rvalue::Use(value), span);
        }
        self.leave(span)?;
        if self.current.is_none() {
            // The continuation is structurally typed but unreachable: a block
            // that returns from the function never manufactures a value.
            self.current = Some(self.new_block(span, None)?);
        }
        Ok(self.take(Place::local(result), ty))
    }
}

fn has_binding_or(root: &Pattern) -> bool {
    let mut pending = vec![(root, false)];
    while let Some((pattern, inside_or)) = pending.pop() {
        match &pattern.kind {
            PatternKind::Binding { .. } if inside_or => return true,
            PatternKind::Or(choices) => {
                for choice in choices {
                    pending.push((choice, true));
                }
            }
            PatternKind::Variant { fields, .. } | PatternKind::Record(fields) => {
                for field in fields {
                    pending.push((field, inside_or));
                }
            }
            _ => {}
        }
    }
    false
}

fn collect_bindings(pattern: &Pattern, place: Place, output: &mut Vec<Binding>) {
    match &pattern.kind {
        PatternKind::Binding { local, mode } => output.push(Binding {
            local: *local,
            mode: *mode,
            place,
            span: pattern.span,
        }),
        PatternKind::Variant { definition, fields } => {
            let place = place.project(Projection::Downcast(*definition));
            for (index, field) in fields.iter().enumerate() {
                collect_bindings(
                    field,
                    place.clone().project(Projection::Field(index as u32)),
                    output,
                );
            }
        }
        PatternKind::Record(fields) => {
            for (index, field) in fields.iter().enumerate() {
                collect_bindings(
                    field,
                    place.clone().project(Projection::Field(index as u32)),
                    output,
                );
            }
        }
        _ => {}
    }
}
