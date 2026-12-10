use super::*;

impl Body<'_, '_> {
    fn packed_record(&self, ty: TyId) -> Option<&hir::Record> {
        let Ty::Named { definition, .. } = *self.type_kind(ty) else {
            return None;
        };
        let index = self.context.record_indices[definition.0 as usize]?;
        let record = &self.context.program.records[index];
        record.bitfield.as_ref().map(|_| record)
    }

    pub(super) fn packed_associated_call(
        &mut self,
        ty: TyId,
        name: ast::Name,
        explicit: &[ast::GenericArg],
        arguments: &[ast::ExprId],
        span: Span,
    ) -> Option<ExprId> {
        if self.context.symbols.get(name.symbol) != "from_bits" {
            return None;
        }
        let record = self.packed_record(ty)?;
        let (definition, word) = (record.definition, record.fields[0].ty);
        let [value] = arguments else {
            return Some(self.packed_call_error(arguments, span));
        };
        if !explicit.is_empty() {
            return Some(self.packed_call_error(arguments, span));
        }
        let word = self.expression(*value, Some(word));
        Some(self.add_expr(
            H::Record {
                definition,
                fields: vec![(0, word)],
            },
            ty,
            span,
        ))
    }

    pub(super) fn packed_method_call(
        &mut self,
        receiver: ExprId,
        target: TyId,
        name: ast::Name,
        explicit: &[ast::GenericArg],
        arguments: &[ast::ExprId],
        span: Span,
    ) -> Option<ExprId> {
        let spelling = self.context.symbols.get(name.symbol);
        let record = self.packed_record(target)?;
        let word = record.fields[0].ty;
        if spelling == "to_bits" {
            if !arguments.is_empty() || !explicit.is_empty() {
                return Some(self.packed_call_error(arguments, span));
            }
            let storage = self.add_expr(
                H::Field {
                    base: receiver,
                    index: 0,
                },
                word,
                span,
            );
            return Some(self.add_expr(
                H::Unary {
                    op: U::Positive,
                    operand: storage,
                },
                word,
                span,
            ));
        }
        let field_name = spelling.strip_prefix("try_set_")?;
        let (field, range) = record
            .bitfield
            .as_ref()?
            .fields
            .iter()
            .find(|(field, _)| self.context.symbols.get(field.name) == field_name)?;
        let (field, range, owner) = (field.clone(), *range, record.definition);
        if !self
            .context
            .field_visible(owner, field.visibility, self.module)
        {
            self.context
                .error("E-NAME-PRIVATE", "bitfield member is private", name.span);
        }
        let [argument] = arguments else {
            return Some(self.packed_call_error(arguments, span));
        };
        if !explicit.is_empty() {
            return Some(self.packed_call_error(arguments, span));
        }
        Some(self.try_set_bits(receiver, word, field.ty, range, *argument, span))
    }

    fn try_set_bits(
        &mut self,
        receiver: ExprId,
        word: TyId,
        field: TyId,
        range: hir::BitRange,
        argument: ast::ExprId,
        span: Span,
    ) -> ExprId {
        let Some((result, ok, err)) = self.packed_result(field, span) else {
            return self.add_expr(H::Error, TyId::ERROR, span);
        };
        let reference = self.packed_receiver(receiver, span);
        let (receiver, bind_receiver) = self.packed_temporary(reference, span);
        let argument = self.expression(argument, Some(field));
        let (value, bind_value) = self.packed_temporary(argument, span);
        let target = self.packed_target(receiver, word, field, range, span);
        let store = self.add_stmt(
            S::Assign {
                target,
                op: None,
                value,
            },
            span,
        );
        let unit = self.unit_value(span);
        let success = self.result_value(ok, unit, result, span);
        let success = self.packed_block(vec![store], success, span);
        let failure = self.result_value(err, value, result, span);
        let test = self.packed_fits(value, range, span);
        let temporary = self.pattern_temporary(TyId::BOOL, span);
        let result_value =
            self.conditional_value(test, temporary, [(success, false), (failure, false)], span);
        self.packed_block(vec![bind_receiver, bind_value], result_value, span)
    }

    fn packed_result(&mut self, field: TyId, span: Span) -> Option<(TyId, DefId, DefId)> {
        use crate::types::GenericArg;
        let Some(result_item) = self.context.result_item else {
            self.context.error(
                "E-TRY-RESULT",
                "try_set requires the Result language item",
                span,
            );
            return None;
        };
        let result = self.context.program.types.intern(Ty::Named {
            definition: result_item,
            arguments: vec![GenericArg::Type(TyId::VOID), GenericArg::Type(field)],
        });
        let (ok, err) = self.result_variants(result, span)?;
        Some((result, ok, err))
    }

    fn packed_target(
        &mut self,
        receiver: ExprId,
        word: TyId,
        field: TyId,
        range: hir::BitRange,
        span: Span,
    ) -> ExprId {
        let storage = self.add_expr(
            H::Field {
                base: receiver,
                index: 0,
            },
            word,
            span,
        );
        self.add_expr(H::PackedField { storage, range }, field, span)
    }

    fn packed_block(&mut self, statements: Vec<StmtId>, value: ExprId, span: Span) -> ExprId {
        self.add_expr(
            H::BlockValue {
                body: hir::Block { statements, span },
                value: Some(value),
            },
            self.ty(value),
            span,
        )
    }

    fn packed_fits(&mut self, value: ExprId, range: hir::BitRange, span: Span) -> ExprId {
        let field = self.ty(value);
        if field == TyId::BOOL {
            self.add_expr(H::Constant(hir::Constant::Bool(true)), TyId::BOOL, span)
        } else {
            let limit = self.add_expr(H::Constant(packed_integer(range.mask())), field, span);
            self.add_expr(
                H::Binary {
                    op: B::LessEqual,
                    left: value,
                    right: limit,
                },
                TyId::BOOL,
                span,
            )
        }
    }

    fn packed_receiver(&mut self, mut receiver: ExprId, span: Span) -> ExprId {
        let mut ty = self.ty(receiver);
        if let Ty::Reference { inner, .. } = *self.type_kind(ty) {
            ty = inner;
            receiver = self.add_expr(
                H::Unary {
                    op: U::Dereference,
                    operand: receiver,
                },
                ty,
                span,
            );
        }
        if !self.mutable_place(receiver) {
            self.context.error(
                "E-BORROW-MUTABLE",
                "try_set requires a mutable bitfield",
                span,
            );
        }
        let region = self.context.program.types.fresh_region();
        let reference = self.context.program.types.intern(Ty::Reference {
            region,
            inner: ty,
            mutable: true,
        });
        self.add_expr(
            H::Unary {
                op: U::BorrowMut,
                operand: receiver,
            },
            reference,
            span,
        )
    }

    fn packed_temporary(&mut self, value: ExprId, span: Span) -> (ExprId, StmtId) {
        let ty = self.ty(value);
        let local = self.pattern_temporary(ty, span);
        let binding = self.add_stmt(
            S::Declare {
                local,
                initializer: Some(value),
            },
            span,
        );
        (self.add_expr(H::Local(local), ty, span), binding)
    }

    fn packed_call_error(&mut self, arguments: &[ast::ExprId], span: Span) -> ExprId {
        self.context.error(
            "E-CALL-ARITY",
            "invalid arguments for a bitfield operation",
            span,
        );
        for &argument in arguments {
            self.expression(argument, None);
        }
        self.add_expr(H::Error, TyId::ERROR, span)
    }

    pub(super) fn packed_member(
        &mut self,
        record: usize,
        base: ExprId,
        name: ast::Name,
    ) -> Option<(H, TyId)> {
        let record = &self.context.program.records[record];
        let bitfield = record.bitfield.as_ref()?;
        let (definition, word) = (record.definition, record.fields[0].ty);
        let Some((field, range)) = bitfield.fields.iter().find(|(f, _)| f.name == name.symbol)
        else {
            self.context
                .error("E-TYPE-FIELD", "unknown bitfield member", name.span);
            return Some((H::Error, TyId::ERROR));
        };
        let (ty, visibility, span, range) = (field.ty, field.visibility, field.span, *range);
        if !self
            .context
            .field_visible(definition, visibility, self.module)
        {
            self.context
                .error("E-NAME-PRIVATE", "bitfield member is private", name.span);
        }
        self.context.field_reference(name.span, span, ty);
        let storage = self.add_expr(H::Field { base, index: 0 }, word, name.span);
        Some((H::PackedField { storage, range }, ty))
    }

    pub(super) fn packed_literal(
        &mut self,
        definition: DefId,
        fields: &[(ast::Name, ast::ExprId)],
        span: Span,
    ) -> Option<ExprId> {
        let index = self.context.record_indices[definition.0 as usize]?;
        let record = &self.context.program.records[index];
        let logical = record.bitfield.as_ref()?.fields.clone();
        let word = record.fields[0].ty;
        let ty = self.context.definition(definition).ty;
        let mut packed = self.add_expr(H::Constant(packed_integer(0)), word, span);
        let mut initialized = HashSet::new();
        for &(name, value) in fields {
            let Some((field, range)) = logical.iter().find(|(f, _)| f.name == name.symbol) else {
                self.context
                    .error("E-TYPE-FIELD", "unknown bitfield member", name.span);
                self.expression(value, None);
                continue;
            };
            if !initialized.insert(name.symbol) {
                self.context.error(
                    "E-FIELD-DUPLICATE",
                    "field initialized more than once",
                    name.span,
                );
            }
            if !self
                .context
                .field_visible(definition, field.visibility, self.module)
            {
                self.context
                    .error("E-NAME-PRIVATE", "bitfield member is private", name.span);
            }
            self.context
                .field_reference(name.span, field.span, field.ty);
            let source = value;
            let value = self.expression(source, Some(field.ty));
            self.check_packed_constant(source, value, *range);
            let bits = self.add_expr(
                H::PackBits {
                    value,
                    range: *range,
                },
                word,
                name.span,
            );
            packed = self.add_expr(
                H::Binary {
                    op: B::BitOr,
                    left: packed,
                    right: bits,
                },
                word,
                span,
            );
        }
        Some(self.add_expr(
            H::Record {
                definition,
                fields: vec![(0, packed)],
            },
            ty,
            span,
        ))
    }

    pub(super) fn check_packed_constant(
        &mut self,
        source: ast::ExprId,
        mut value: ExprId,
        range: hir::BitRange,
    ) {
        while let H::Group(inner) = self.expr(value).kind {
            value = inner;
        }
        let ty = self.ty(value);
        let known = match self.expr(value).kind {
            H::Constant(ref value) => Some(value.clone()),
            _ if self.context.program.types.integer(ty) => {
                let bindings = self.constant_bindings();
                self.context
                    .eval_constant(self.module, self.definition, source, ty, &bindings)
                    .ok()
                    .and_then(|value| value.scalar())
            }
            _ => None,
        };
        if let Some(hir::Constant::Integer {
            magnitude,
            negative,
        }) = known
            && (negative || magnitude > range.mask())
        {
            self.context.error(
                "E-BITFIELD-RANGE",
                "constant exceeds the bitfield member's range",
                self.expr(value).span,
            );
        }
    }
}

fn packed_integer(magnitude: u128) -> hir::Constant {
    hir::Constant::Integer {
        magnitude,
        negative: false,
    }
}
