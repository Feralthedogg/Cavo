use super::*;
use crate::mir::effects::{Boundedness, Effect};

impl Module<'_> {
    /// The SDK only allows bounded managed code with no intervening blocking,
    /// foreign, allocation or suspension operation in a public region.
    pub(super) fn emit_preempt_boundary(
        &mut self,
        core: &mir::Body,
    ) -> Result<Option<String>, Error> {
        let declaration = &self.program.hir.definitions[core.definition];
        if self.runtime != Runtime::Llam
            || !declaration
                .attributes
                .iter()
                .any(|attribute| self.symbols.get(attribute.name) == "nopreempt")
        {
            return Ok(None);
        }
        let qualified = self
            .program
            .analysis
            .effects
            .functions
            .iter()
            .find(|summary| summary.definition == core.definition)
            .is_some_and(|summary| {
                summary.bounded == Boundedness::Established
                    && summary.unknown.is_empty()
                    && summary.assumptions.is_empty()
                    && summary
                        .effects
                        .iter()
                        .all(|effect| *effect == Effect::MemoryWrite)
            });
        if !qualified || declaration.foreign_abi.is_some() {
            return Err(Error {
                code: "E-CODEGEN-NOPREEMPT",
                span: declaration.span,
                message: "a managed @nopreempt body requires an independently bounded memory-only effect closure and managed entry".into(),
            });
        }
        let body = format!("__cavo_preempt_body_{}", core.definition.0);
        self.preempt_wrapper(core, &body)?;
        Ok(Some(body))
    }

    fn preempt_wrapper(&mut self, core: &mir::Body, body: &str) -> Result<(), Error> {
        for name in ["llam_preempt_region_enter", "llam_preempt_region_leave"] {
            self.declare(name, format!("declare i32 @{name}()"))?;
        }
        self.runtime_import(
            "cavo_rt_abort",
            "declare void @cavo_rt_abort() cold noreturn nounwind",
        )?;
        let parameters = core
            .locals
            .iter()
            .filter(|local| local.kind == mir::LocalKind::Parameter)
            .enumerate()
            .map(|(index, _)| format!(", ptr %arg{index}"))
            .collect::<String>();
        let entry = self.function(core.definition);
        let linkage = if self.exported(core.definition) {
            "hidden"
        } else {
            "internal"
        };
        // The called body and the wrapper are non-inline. Its entire normal
        // computation and cleanup stay within the runtime-owned region.
        let _ = writeln!(
            self.output,
            r#"define {linkage} i32 {entry}(ptr %context, ptr %out{parameters}) #2 {{
entry:
  %entered = call i32 @llam_preempt_region_enter()
  %ready = icmp eq i32 %entered, 0
  br i1 %ready, label %run, label %invalid
run:
  %status = call i32 @{body}(ptr %context, ptr %out{parameters})
  %left = call i32 @llam_preempt_region_leave()
  %restored = icmp eq i32 %left, 0
  br i1 %restored, label %return, label %invalid
return:
  ret i32 %status
invalid:
  call void @cavo_rt_abort()
  unreachable
}}
"#
        );
        Ok(())
    }
}
