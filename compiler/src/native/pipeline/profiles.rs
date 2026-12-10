use super::{Error, InstructionSelector, Optimization, Tools};

#[derive(Clone, Copy, Default)]
pub(super) struct CodegenProfile {
    pub ir: IrProfile,
    scalarize_narrow_vectors: bool,
}

#[derive(Clone, Copy, Default, PartialEq, Eq)]
pub(super) enum IrProfile {
    #[default]
    Default,
    X86FloatSelect,
    Aarch64EarlyExit,
}

impl IrProfile {
    pub fn opt_argument(self) -> Option<&'static str> {
        match self {
            Self::Default => None,
            Self::X86FloatSelect => Some("-vectorize-slp=false"),
            Self::Aarch64EarlyExit => Some("-enable-early-exit-vectorization=false"),
        }
    }
}

impl CodegenProfile {
    pub fn retry(
        &mut self,
        tools: &Tools,
        optimization: Optimization,
        error: &Error,
    ) -> Option<&'static str> {
        let opcode = rejected_machine_opcode(error)?;
        if is_aarch64(&tools.target) {
            return self.retry_aarch64(optimization, opcode);
        }
        if self.ir == IrProfile::Default
            && tools.target.starts_with("x86_64-")
            && tools.selector != InstructionSelector::Global
            && matches!(
                opcode,
                "MINSDrr"
                    | "MINSDrm"
                    | "MINSSrr"
                    | "MINSSrm"
                    | "MAXSDrr"
                    | "MAXSDrm"
                    | "MAXSSrr"
                    | "MAXSSrm"
            )
        {
            self.ir = IrProfile::X86FloatSelect;
            return Some("float-select-reselection");
        }
        None
    }

    fn retry_aarch64(&mut self, optimization: Optimization, opcode: &str) -> Option<&'static str> {
        if !self.scalarize_narrow_vectors && narrow_integer_comparison(opcode) {
            self.scalarize_narrow_vectors = true;
            return Some("narrow-vector-scalarization");
        }
        // The early-exit mask for a two-lane search lowers to a pairwise
        // maximum that the pinned LLAM machine profile does not admit.
        if self.ir == IrProfile::Default
            && optimization == Optimization::O2
            && opcode == "UMAXPv2i32"
        {
            self.ir = IrProfile::Aarch64EarlyExit;
            return Some("early-exit-revectorization");
        }
        None
    }

    pub fn qualification_passes(self) -> &'static str {
        // Both callers pass an intermediate verified at the end of its opt
        // invocation. Verify again after the LLAM pass and CFG cleanup.
        if self.scalarize_narrow_vectors {
            // Split narrow vectors after the main optimizer. Full-width NEON
            // operations can still be selected from the same optimized IR.
            "always-inline,globaldce,function(scalarizer<min-bits=128>,instcombine),llam-managed,simplifycfg,verify"
        } else {
            "always-inline,globaldce,llam-managed,simplifycfg,verify"
        }
    }
}

fn narrow_integer_comparison(opcode: &str) -> bool {
    let Some((operation, suffix)) = opcode.split_once("v1i64") else {
        return false;
    };
    matches!(suffix, "" | "rz")
        && matches!(
            operation,
            "CMEQ" | "CMGE" | "CMGT" | "CMHI" | "CMHS" | "CMLT" | "CMLE" | "CMTST"
        )
}

pub(super) fn is_aarch64(target: &str) -> bool {
    matches!(target.split('-').next(), Some("aarch64" | "arm64"))
}

pub(super) fn rejected_machine_opcode(error: &Error) -> Option<&str> {
    if error.code != "E-LLVM-QUALIFICATION" {
        return None;
    }
    let reason = error
        .message
        .strip_prefix("LLAM final-machine state is unqualified in ")?;
    reason.rsplit_once(": ").map(|(_, opcode)| opcode)
}
