use super::{Error, failure};
use std::{fs, path::Path};

pub(super) fn legalize_managed_x86_stores(path: &Path) -> Result<(), Error> {
    let original =
        fs::read_to_string(path).map_err(|error| failure("E-LLVM-TOOL", error.to_string()))?;
    if let Some(qualified) = lower_low_lane_stores(&original) {
        fs::write(path, qualified).map_err(|error| failure("E-LLVM-TOOL", error.to_string()))?;
    }
    Ok(())
}

fn lower_low_lane_stores(input: &str) -> Option<String> {
    if !input.contains("MOVLPSmr ") {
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
        // MOVSDmr is the admitted SSE2 encoding for the same unaligned
        // 64-bit store from the low lane. Preserve the register and memory
        // operands. Loads and high-lane stores have different semantics.
        if body && let Some(rest) = trimmed.strip_prefix("MOVLPSmr ") {
            output.push_str(&line[..line.len() - trimmed.len()]);
            output.push_str("MOVSDmr ");
            output.push_str(rest);
            changed = true;
        } else {
            output.push_str(line);
        }
    }
    changed.then_some(output)
}

#[cfg(test)]
mod tests {
    use super::lower_low_lane_stores;

    #[test]
    fn managed_x86_only_reencodes_low_lane_stores() {
        let mir = concat!(
            "--- |\n",
            "  ; MOVLPSmr inside embedded IR\n",
            "...\n",
            "---\n",
            "name: test\n",
            "body: |\n",
            "  bb.0:\n",
            "    MOVLPSmr %stack.1, 1, $noreg, 0, $noreg, killed $xmm0 :: (store (s64))\n",
            "    $xmm1 = MOVLPSrm %stack.2, 1, $noreg, 0, $noreg\n",
            "    MOVHPSmr %stack.3, 1, $noreg, 0, $noreg, $xmm1\n",
            "...\n",
        );
        let rewritten = lower_low_lane_stores(mir).unwrap();
        assert_eq!(rewritten, mir.replace("    MOVLPSmr ", "    MOVSDmr "));
        assert!(lower_low_lane_stores(&rewritten).is_none());
    }
}
