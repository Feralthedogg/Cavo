//! Package emission owns the concrete inputs from verification through codegen.
//! The driver can inspect the program and choose bindings without replacing a
//! body, declaration, or analysis. Type queries may intern auxiliary types.

use super::*;
use crate::{hir::properties::Structural, tasks};
use std::ops::Deref;

pub(crate) struct PackageProgram(mono::Program);

impl PackageProgram {
    pub(crate) fn specialize(
        source: &hir::Program,
        roots: &[mono::InstanceKey],
        context: mono::Context<'_>,
        linked: &BTreeSet<hir::DefId>,
        provider: Option<&mono::InstanceProvider<'_>>,
        liveness: Option<&mir::LivenessSeed>,
    ) -> Result<Self, mono::Error> {
        let concrete = mono::prepare_concrete(
            source,
            roots,
            &context,
            mono::Options::default(),
            linked,
            provider,
        )?;
        concrete
            .into_program(context, mir::ReportLifetime::Borrowed, liveness)
            .map(Self)
    }

    pub(crate) fn emit(
        &mut self,
        symbols: &Interner,
        triple: &str,
        runtime: Runtime,
        executable: bool,
        bindings: &UnitBindings,
    ) -> Result<Artifact, Error> {
        self.verify_guards().map_err(|message| Error {
            code: "E-CODEGEN-INPUT",
            span: input_span(&self.0),
            message,
        })?;
        emit_checked(
            &mut self.0,
            symbols,
            triple,
            runtime,
            Emission {
                executable,
                shared: false,
                bindings: Some(bindings),
                managed_artifacts: &[],
            },
        )
    }

    pub(crate) fn independent_frames(
        &mut self,
        symbols: &Interner,
    ) -> Result<tasks::FrameEvidence, String> {
        self.verify_guards()?;
        tasks::collect_independent_frames(
            &self.0.mir,
            &mut self.0.hir,
            symbols,
            &self.0.analysis.effects.functions,
            &self.0.analysis.contracts.frame_permissions,
        )
    }

    pub(crate) fn checked_image_destructors(
        &mut self,
        destructors: &BTreeSet<hir::DefId>,
    ) -> BTreeSet<hir::DefId> {
        self.0
            .analysis
            .borrows
            .checked_image_destructors(&mut self.0.hir, destructors)
    }

    pub(crate) fn structural_properties(&mut self) -> Structural {
        Structural::compute(&mut self.0.hir)
    }

    fn verify_guards(&self) -> Result<(), String> {
        self.analysis.contracts.verify_guards(&self.mir, &self.hir)
    }
}

impl Deref for PackageProgram {
    type Target = mono::Program;

    fn deref(&self) -> &Self::Target {
        &self.0
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::Compilation;

    fn guarded_program() -> (Compilation, hir::Program, Vec<mono::InstanceKey>) {
        let mut compilation = Compilation::with_std();
        let file = compilation
            .sources
            .add(
                "package-codegen.cavo",
                r#"
                T keep<T: Copy>(T value) { return value; }
                i32 get(&[i32] values, usize index) {
                    contract { return ptr::read(ptr::slice_at(values, index)); }
                }
                i32 main() { return keep(get(&[42, 7], 0)); }
            "#
                .into(),
            )
            .unwrap();
        compilation.parse(file);
        let hir = compilation.check_package_templates().unwrap();
        let roots = mono::default_roots(&hir)
            .into_iter()
            .filter(|root| {
                compilation
                    .symbols
                    .get(hir.definitions[root.definition].name)
                    == "main"
            })
            .collect();
        (compilation, hir, roots)
    }

    #[test]
    fn fresh_package_and_detached_program_emit_the_same_guarded_code() {
        let (compilation, hir, roots) = guarded_program();
        let context = || mono::Context {
            symbols: &compilation.symbols,
            sources: &compilation.sources,
            external: &[],
        };
        let mut detached =
            mono::instantiate(&hir, &roots, context(), mono::Options::default()).unwrap();
        let mut package =
            PackageProgram::specialize(&hir, &roots, context(), &BTreeSet::new(), None, None)
                .unwrap();
        let bindings = UnitBindings::default();
        let triple = "aarch64-apple-darwin";
        let expected = emit_inner(
            &mut detached,
            &compilation.symbols,
            triple,
            Runtime::Llam,
            Emission {
                executable: true,
                shared: false,
                bindings: Some(&bindings),
                managed_artifacts: &[],
            },
        )
        .unwrap();
        let actual = package
            .emit(&compilation.symbols, triple, Runtime::Llam, true, &bindings)
            .unwrap();
        assert_eq!(actual.llvm_ir, expected.llvm_ir);
        assert_eq!(actual.c_bridge, expected.c_bridge);
        assert_eq!(actual.entry, expected.entry);
        assert!(!package.analysis.contracts.guards.is_empty());
        assert_same_frames(&mut package, &mut detached, &compilation.symbols);
    }

    fn assert_same_frames(
        package: &mut PackageProgram,
        detached: &mut mono::Program,
        symbols: &Interner,
    ) {
        let previous = tasks::independent_frames(
            &detached.mir,
            &mut detached.hir,
            symbols,
            &detached.analysis.effects.functions,
            &detached.analysis.contracts,
        )
        .unwrap();
        let fresh = package.independent_frames(symbols).unwrap();
        assert_eq!(previous.established, fresh.established);
        assert_eq!(previous.assumptions, fresh.assumptions);
        assert_eq!(previous.problems, fresh.problems);
    }
}
