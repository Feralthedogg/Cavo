use super::{Error, failure};
use std::fmt::Write as _;
use std::{fs, path::Path};

pub(super) fn legalize_managed_x86(path: &Path, windows: bool) -> Result<(), Error> {
    let original =
        fs::read_to_string(path).map_err(|error| failure("E-LLVM-TOOL", error.to_string()))?;
    let encodings = reencode_x86(&original);
    let windows = if windows {
        let input = encodings.as_deref().unwrap_or(&original);
        let probes = inline_windows_stack_probes(input)?;
        windows_abort_padding(probes.as_deref().unwrap_or(input)).or(probes)
    } else {
        None
    };
    if let Some(qualified) = windows.or(encodings) {
        fs::write(path, qualified).map_err(|error| failure("E-LLVM-TOOL", error.to_string()))?;
    }
    Ok(())
}

const WINDOWS_PROBE: &str = "frame-setup CALL64pcrel32 &___chkstk_ms,";
const STACK_PAGE: u32 = 4096;

fn inline_windows_stack_probes(input: &str) -> Result<Option<String>, Error> {
    if !input.contains(WINDOWS_PROBE) {
        return Ok(None);
    }
    let mut lines = input.split_inclusive('\n');
    let mut output = String::with_capacity(input.len());
    let mut previous = "";
    while let Some(line) = lines.next() {
        if line.trim_start().starts_with(WINDOWS_PROBE) {
            let mut prologue = lines.clone();
            let size = windows_stack_allocation(previous, prologue.next(), prologue.next())
                .ok_or_else(|| {
                    failure("E-LLVM-MACHINE", "unsupported Win64 stack probe prologue")
                })?;
            // Touch every intervening guard page and the final stack address.
            // RAX, the succeeding stack allocation and its unwind record stay intact.
            for offset in (STACK_PAGE..size)
                .step_by(STACK_PAGE as usize)
                .chain([size])
            {
                let _ = writeln!(
                    output,
                    "    frame-setup TEST8mi $rsp, 1, $noreg, -{offset}, $noreg, 0, implicit-def dead $eflags :: (volatile load (s8))"
                );
            }
        } else {
            output.push_str(line);
        }
        previous = line;
    }
    Ok(Some(output))
}

fn windows_stack_allocation(
    load: &str,
    subtract: Option<&str>,
    unwind: Option<&str>,
) -> Option<u32> {
    let (bytes, _) = load
        .trim_start()
        .strip_prefix("$eax = frame-setup MOV32ri ")?
        .split_once(',')?;
    let size = bytes.parse().ok()?;
    if !subtract?
        .trim_start()
        .starts_with("$rsp = frame-setup SUB64rr $rsp, $rax,")
        || unwind?.trim().strip_prefix("frame-setup SEH_StackAlloc ")? != bytes
    {
        return None;
    }
    (STACK_PAGE..=super::sdk::LLAM_DEFAULT_STACK_BYTES as u32)
        .contains(&size)
        .then_some(size)
}

fn windows_abort_padding(input: &str) -> Option<String> {
    const ABORT: &str = "CALL64pcrel32 @__llam.bridge.cavo_rt_abort,";
    if !input.contains(ABORT) {
        return None;
    }
    let mut output = String::with_capacity(input.len());
    let mut machine_body = false;
    let mut after_abort = false;
    let mut changed = false;
    for line in input.split_inclusive('\n') {
        let trimmed = line.trim();
        if after_abort && (trimmed == "..." || trimmed.starts_with("bb.")) {
            // Win64 needs an instruction at the hardware return PC. Supply the
            // one-byte trap before LLAM labels the noreturn call and its padding.
            output.push_str("    INT3\n");
            changed = true;
        }
        if !trimmed.is_empty() {
            if !line.starts_with([' ', '\t']) {
                machine_body = line.starts_with("body:");
            }
            after_abort = machine_body && trimmed.starts_with(ABORT);
        }
        output.push_str(line);
    }
    changed.then_some(output)
}

fn reencode_x86(input: &str) -> Option<String> {
    if !["MOVLPSmr ", " = MOVLHPSrr ", " = MOVSX32rr16 "]
        .iter()
        .any(|opcode| input.contains(opcode))
    {
        return None;
    }
    let mut output = String::with_capacity(input.len());
    let mut body = false;
    let mut changed = false;
    for line in input.split_inclusive('\n') {
        let trimmed = line.trim_start_matches([' ', '\t']);
        if line.len() == trimmed.len() && !line.trim().is_empty() {
            body = line.starts_with("body:");
        }
        if body {
            // MOVSDmr stores the same low 64 bits without an alignment requirement.
            if let Some(rest) = trimmed.strip_prefix("MOVLPSmr ") {
                output.push_str(&line[..line.len() - trimmed.len()]);
                output.push_str("MOVSDmr ");
                output.push_str(rest);
                changed = true;
                continue;
            }
            // Both encodings return [first.low, second.low] without reading MXCSR.
            if let Some((result, operands)) = line.split_once(" = MOVLHPSrr ") {
                output.push_str(result);
                output.push_str(" = PUNPCKLQDQrr ");
                output.push_str(operands);
                changed = true;
                continue;
            }
            if expand_accumulator_sign_extension(line, &mut output) {
                changed = true;
                continue;
            }
        }
        output.push_str(line);
    }
    changed.then_some(output)
}

fn expand_accumulator_sign_extension(line: &str, output: &mut String) -> bool {
    let Some((result, source)) = line.split_once(" = MOVSX32rr16 ") else {
        return false;
    };
    if result.split_whitespace().last() != Some("$eax")
        || source.split_whitespace().last() != Some("$ax")
    {
        return false;
    }
    // LLVM's encoder shortens MOVSX from AX to EAX to the cwtl opcode.
    // The 64-bit sign extension followed by a 32-bit write preserves the
    // value, cleared upper bits and flags using qualified encodings.
    let indent = &line[..line.len() - line.trim_start().len()];
    let _ = writeln!(output, "{indent}$rax = MOVSX64rr16 {}", source.trim_end());
    let _ = writeln!(
        output,
        "{result} = MOV32rr killed $eax, implicit killed $rax"
    );
    true
}

#[cfg(test)]
mod tests {
    use super::{inline_windows_stack_probes, reencode_x86, windows_abort_padding};

    #[test]
    fn managed_x86_reencodes_low_lane_stores_and_packs() {
        let mir = concat!(
            "--- |\n",
            "  ; MOVLPSmr inside embedded IR\n",
            "  ; $xmm0 = MOVLHPSrr inside embedded IR\n",
            "...\n",
            "---\n",
            "name: test\n",
            "body: |\n",
            "  bb.0:\n",
            "    MOVLPSmr %stack.1, 1, $noreg, 0, $noreg, killed $xmm0 :: (store (s64))\n",
            "    $xmm1 = MOVLPSrm %stack.2, 1, $noreg, 0, $noreg\n",
            "    renamable $xmm0 = MOVLHPSrr killed $xmm0, killed $xmm1\n",
            "    $xmm2 = MOVHLPSrr $xmm2, $xmm1\n",
            "    MOVHPSmr %stack.3, 1, $noreg, 0, $noreg, $xmm1\n",
            "...\n",
        );
        let rewritten = reencode_x86(mir).unwrap();
        let expected = mir.replace("    MOVLPSmr ", "    MOVSDmr ").replace(
            "renamable $xmm0 = MOVLHPSrr ",
            "renamable $xmm0 = PUNPCKLQDQrr ",
        );
        assert_eq!(rewritten, expected);
        assert!(reencode_x86(&rewritten).is_none());
    }

    #[test]
    fn accumulator_sign_extension_retains_the_32_bit_write() {
        let mir = concat!(
            "body: |\n",
            "  bb.0:\n",
            "    renamable $eax = MOVSX32rr16 killed renamable $ax\n",
            "    $edx = MOVSX32rr16 $ax\n",
        );
        let expected = concat!(
            "body: |\n",
            "  bb.0:\n",
            "    $rax = MOVSX64rr16 killed renamable $ax\n",
            "    renamable $eax = MOV32rr killed $eax, implicit killed $rax\n",
            "    $edx = MOVSX32rr16 $ax\n",
        );
        assert_eq!(reencode_x86(mir).as_deref(), Some(expected));
    }

    #[test]
    fn win64_terminal_abort_keeps_a_qualified_return_address() {
        let mir = concat!(
            "---\nname: probe\nbody: |\n",
            "  bb.0:\n",
            "    CALL64pcrel32 @returns, csr_win64\n",
            "\n  bb.1:\n",
            "    CALL64pcrel32 @__llam.bridge.cavo_rt_abort, csr_win64\n",
            "...\n",
        );
        let rewritten = windows_abort_padding(mir).unwrap();
        assert_eq!(rewritten, mir.replace("...\n", "    INT3\n...\n"));
        assert!(windows_abort_padding(&rewritten).is_none());
    }

    #[test]
    fn win64_stack_probe_preserves_unwind_and_touches_every_page() {
        let prologue = concat!(
            "    $eax = frame-setup MOV32ri 8248, implicit-def $rax\n",
            "    frame-setup CALL64pcrel32 &___chkstk_ms, implicit $rax\n",
            "    $rsp = frame-setup SUB64rr $rsp, $rax, implicit-def $eflags\n",
            "    frame-setup SEH_StackAlloc 8248\n",
        );
        let inline = inline_windows_stack_probes(prologue).unwrap().unwrap();
        for address in [4096, 8192, 8248] {
            assert!(inline.contains(&format!("TEST8mi $rsp, 1, $noreg, -{address},")));
        }
        assert!(inline.ends_with("    frame-setup SEH_StackAlloc 8248\n"));
        assert!(inline_windows_stack_probes(&inline).unwrap().is_none());
        assert!(
            inline_windows_stack_probes(&prologue.replace("StackAlloc 8248", "StackAlloc 8240"))
                .is_err()
        );
    }
}
