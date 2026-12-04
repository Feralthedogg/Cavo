use super::{
    body::{Emitter, iterator_cursor},
    *,
};

impl Emitter<'_, '_> {
    pub fn core_exit(
        &mut self,
        source: mir::BlockId,
        targets: &[mir::drop::BlockId],
    ) -> Result<(), Error> {
        let labels = targets
            .iter()
            .map(|target| format!("b{}", target.0))
            .collect::<Vec<_>>();
        match &self.core.blocks[source].terminator {
            mir::Terminator::Poll { reason, .. } => self.poll(*reason, &labels)?,
            mir::Terminator::Goto(_) => self.ir.line(format!("br label %{}", labels[0])),
            mir::Terminator::Switch { condition, .. } => {
                let (_, value) = self.scalar(condition)?;
                let test = self.ir.temp(format!("icmp ne i8 {value}, 0"));
                self.ir.line(format!(
                    "br i1 {test}, label %{}, label %{}",
                    labels[0], labels[1]
                ));
            }
            mir::Terminator::Checked {
                value, destination, ..
            } => self.checked(value, destination, &labels[0], &labels[1])?,
            mir::Terminator::Bounds { base, index, .. } => self.bounds(base, *index, &labels)?,
            mir::Terminator::Call { .. } | mir::Terminator::DynCall { .. } => self.call(
                &self.core.blocks[source].terminator,
                &labels,
                self.core.blocks[source].span,
            )?,
            mir::Terminator::IteratorNext {
                iterator,
                destination,
                ..
            } => self.iterator_next(*iterator, destination, &labels)?,
            mir::Terminator::Return => {
                self.copy_value(
                    "%out",
                    &format!("%l{}", self.core.return_local.0),
                    self.core.result,
                )?;
                self.ir.line("ret i32 0".into());
            }
            mir::Terminator::Resume(kind) => self.ir.line(format!(
                "ret i32 {}",
                if *kind == mir::ExitKind::Panic { 1 } else { 2 }
            )),
            mir::Terminator::Abort => self.abort()?,
            mir::Terminator::Unreachable => self.ir.line("unreachable".into()),
            mir::Terminator::Spawn { .. } => {
                self.spawn(&self.core.blocks[source].terminator, &labels)?
            }
            mir::Terminator::TaskDrain { .. } => {
                self.task_drain(&self.core.blocks[source].terminator, &labels)?
            }
            mir::Terminator::Drop { .. } => {
                return Err(self.error("unelaborated drop reached native code generation"));
            }
        }
        Ok(())
    }

    fn bounds(
        &mut self,
        base: &mir::Place,
        index: mir::LocalId,
        labels: &[String],
    ) -> Result<(), Error> {
        let length = self.length(base)?;
        let (ty, index) = self.scalar(&mir::Operand::Copy(mir::Place::local(index)))?;
        let index = self.integer_to_i64(ty, index)?;
        let valid = self.ir.temp(format!("icmp ult i64 {index}, {length}"));
        self.ir.line(format!(
            "br i1 {valid}, label %{}, label %{}",
            labels[0], labels[1]
        ));
        Ok(())
    }

    fn iterator_next(
        &mut self,
        iterator: mir::LocalId,
        destination: &mir::Place,
        labels: &[String],
    ) -> Result<(), Error> {
        let ty = self.core.locals[iterator].ty;
        let layout = self.module.layout(ty)?;
        let layout::Kind::Array {
            element,
            count,
            stride,
        } = layout.kind
        else {
            return Err(self.error("owned iterator has no concrete array layout"));
        };
        let cursor = self
            .ir
            .offset(&format!("%l{}", iterator.0), iterator_cursor(layout.size));
        let index = self.ir.temp(format!("load i64, ptr {cursor}, align 1"));
        let present = self.ir.temp(format!("icmp ult i64 {index}, {count}"));
        let take = self.ir.fresh("iterator_take");
        self.ir.line(format!(
            "br i1 {present}, label %{take}, label %{}",
            labels[1]
        ));
        self.ir.start(&take);
        let bytes = self.ir.temp(format!("mul i64 {index}, {stride}"));
        let pointer = self.ir.temp(format!(
            "getelementptr i8, ptr %l{}, i64 {bytes}",
            iterator.0
        ));
        let destination = self.address(destination)?;
        self.copy(
            &destination.pointer,
            &pointer,
            self.module.layout(element)?.size,
        )?;
        let next = self.ir.temp(format!("add i64 {index}, 1"));
        self.ir
            .line(format!("store i64 {next}, ptr {cursor}, align 1"));
        self.ir.line(format!("br label %{}", labels[0]));
        Ok(())
    }

    fn call(
        &mut self,
        terminator: &mir::Terminator,
        labels: &[String],
        span: Span,
    ) -> Result<(), Error> {
        let mir::Terminator::Call {
            callee,
            arguments,
            parameter_types,
            destination,
            ..
        } = terminator
        else {
            return self.dynamic_call(terminator, labels);
        };
        if let mir::Operand::Function { definition, .. } = callee {
            if let Some(&role) = self.module.program.hir.contracts.intrinsics.get(definition) {
                return self.intrinsic(role, arguments, destination, labels, span);
            }
            if let Some(name) = self
                .module
                .bindings
                .and_then(|bindings| bindings.imports.get(definition))
            {
                let name = name.clone();
                let callee =
                    self.module
                        .package_callee(&mut self.ir, &name, parameter_types.len())?;
                let slots = self.argument_slots(arguments, parameter_types)?;
                let destination = self.address(destination)?;
                return if self.module.runtime == Runtime::Llam {
                    self.invoke_with_attributes(
                        &callee,
                        &destination.pointer,
                        &slots,
                        labels,
                        " nomerge",
                    )
                } else {
                    self.invoke(&callee, &destination.pointer, &slots, labels)
                };
            }
            if self.module.program.hir.definitions[*definition]
                .foreign_abi
                .is_some()
                && !self.module.local_functions.contains(definition)
            {
                let name = self.module.c_abi.import_symbol(*definition);
                if self.module.managed_blocking_import(*definition).is_some() {
                    let slots = self.argument_slots(arguments, parameter_types)?;
                    let destination = self.address(destination)?;
                    return self.invoke(&format!("@{name}"), &destination.pointer, &slots, labels);
                }
                let parameters = ", ptr".repeat(parameter_types.len());
                self.module
                    .declare(&name, format!("declare i32 @{name}(ptr, ptr{parameters})"))?;
                if self.module.program.external.iter().any(|summary| {
                    summary.function == *definition
                        && summary.status == crate::external::SummaryStatus::Assumed
                        && summary.effects.bounded == Some(true)
                        && summary.effects.no_block == Some(true)
                        && summary.effects.no_suspend == Some(true)
                }) {
                    self.module
                        .annotations
                        .insert((name.clone(), "llam-foreign-fast".into()));
                }
                let slots = self.argument_slots(arguments, parameter_types)?;
                let destination = self.address(destination)?;
                return self.invoke(&format!("@{name}"), &destination.pointer, &slots, labels);
            }
            if !self.module.local_functions.contains(definition) {
                return Err(self.error("this declaration has no linked native implementation; rebuild the package source graph instead of an interface-only capsule"));
            }
        }
        if let mir::Operand::Function { definition, .. } = callee {
            let slots = self.argument_slots(arguments, parameter_types)?;
            let destination = self.address(destination)?;
            let callee = self.module.function(*definition);
            return self.invoke(&callee, &destination.pointer, &slots, labels);
        }
        let (ty, callee) = self.scalar(callee)?;
        let slots = self.argument_slots(arguments, parameter_types)?;
        let destination = self.address(destination)?;
        if self.module.runtime == Runtime::Llam {
            let targets = self.function_targets(ty)?;
            return self.guarded_invoke(&callee, &destination.pointer, &slots, &targets, labels);
        }
        self.invoke(&callee, &destination.pointer, &slots, labels)
    }

    pub fn argument_slots(
        &mut self,
        arguments: &[mir::Operand],
        types: &[TyId],
    ) -> Result<Vec<String>, Error> {
        arguments
            .iter()
            .zip(types)
            .map(|(argument, &ty)| {
                let layout = self.module.layout(ty)?;
                let (bytes, alignment) = (layout.size, layout.alignment);
                let slot = self.ir.alloca(bytes, alignment);
                self.copy_operand(&slot, argument, ty)?;
                Ok(slot)
            })
            .collect()
    }

    pub fn invoke(
        &mut self,
        callee: &str,
        destination: &str,
        arguments: &[String],
        labels: &[String],
    ) -> Result<(), Error> {
        self.invoke_with_attributes(callee, destination, arguments, labels, "")
    }

    fn invoke_with_attributes(
        &mut self,
        callee: &str,
        destination: &str,
        arguments: &[String],
        labels: &[String],
        attributes: &str,
    ) -> Result<(), Error> {
        let arguments = arguments
            .iter()
            .map(|argument| format!(", ptr {argument}"))
            .collect::<String>();
        let status = self.ir.temp(format!(
            "call i32 {callee}(ptr %context, ptr {destination}{arguments}){attributes}"
        ));
        self.status(&status, labels)
    }

    pub fn status(&mut self, status: &str, labels: &[String]) -> Result<(), Error> {
        if labels.len() != 3 {
            return Err(self.error("native call has incomplete normal, panic or cancel successors"));
        }
        let bad = self.ir.fresh("invalid_status");
        self.ir.line(format!("switch i32 {status}, label %{bad} [i32 0, label %{} i32 1, label %{} i32 2, label %{}]",labels[0],labels[1],labels[2]));
        self.ir.start(&bad);
        self.abort()
    }

    fn dynamic_call(
        &mut self,
        terminator: &mir::Terminator,
        labels: &[String],
    ) -> Result<(), Error> {
        let mir::Terminator::DynCall {
            receiver,
            trait_method,
            arguments,
            parameter_types,
            destination,
            ..
        } = terminator
        else {
            unreachable!("dynamic call");
        };
        let receiver = match receiver {
            mir::Operand::Copy(place) | mir::Operand::Move(place) => self.address(place)?,
            _ => return Err(self.error("dynamic receiver has no native storage")),
        };
        let program = &self.module.program.hir;
        let Ty::Reference { inner, .. } = program.types.get(receiver.ty) else {
            return Err(self.error("dynamic receiver is not a reference"));
        };
        let Ty::Dynamic {
            trait_definition, ..
        } = program.types.get(*inner)
        else {
            return Err(self.error("dynamic receiver has no trait interface"));
        };
        let slot = hir::traits::dynamic_methods(program, *trait_definition)
            .map_err(|error| self.error(error.to_string()))?
            .iter()
            .position(|declaration| declaration == trait_method)
            .ok_or_else(|| self.error("dynamic method has no vtable position"))?;
        let data = self
            .ir
            .temp(format!("load ptr, ptr {}, align 1", receiver.pointer));
        let metadata = self.ir.offset(&receiver.pointer, 8);
        let table = self.ir.temp(format!("load ptr, ptr {metadata}, align 1"));
        let pointer = self.ir.offset(&table, slot as u64 * 8);
        let callee = self.ir.temp(format!("load ptr, ptr {pointer}, align 1"));
        let concrete = self.ir.alloca(8, 8);
        self.ir
            .line(format!("store ptr {data}, ptr {concrete}, align 1"));
        let mut slots = vec![concrete];
        slots.extend(self.argument_slots(arguments, parameter_types)?);
        let destination = self.address(destination)?;
        if self.module.runtime == Runtime::Llam {
            let targets = self.dynamic_targets(*trait_method)?;
            self.guarded_invoke(&callee, &destination.pointer, &slots, &targets, labels)
        } else {
            self.invoke(&callee, &destination.pointer, &slots, labels)
        }
    }

    pub fn abort(&mut self) -> Result<(), Error> {
        self.module.runtime_import(
            "cavo_rt_abort",
            "declare void @cavo_rt_abort() cold noreturn nounwind",
        )?;
        self.ir.line("call void @cavo_rt_abort()".into());
        self.ir.line("unreachable".into());
        Ok(())
    }
}
