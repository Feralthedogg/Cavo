use super::{Error, Path, Tools};

pub(super) fn annotate_section_limit(
    tools: &Tools,
    artifact: &Path,
    limit: u64,
    error: &mut Error,
) {
    if !error
        .message
        .contains("metadata section permissions or size are unqualified")
    {
        return;
    }
    let args = vec!["--section-headers".into(), artifact.as_os_str().to_owned()];
    let Some(bytes) = tools
        .invoke("llvm-objdump", args, false)
        .ok()
        .and_then(|headers| section_size(&headers))
        .filter(|&bytes| bytes > limit)
    else {
        return;
    };
    error.notes.push(format!(
        "the LLPM v2 section contains {bytes} bytes, exceeding the {limit}-byte section limit"
    ));
}

fn section_size(headers: &str) -> Option<u64> {
    let mut size = None;
    for line in headers.lines() {
        let mut columns = line.split_whitespace();
        let [Some(index), Some(name), Some(length)] =
            [columns.next(), columns.next(), columns.next()]
        else {
            continue;
        };
        if index.parse::<u32>().is_err()
            || !matches!(name, "__llam_managed" | ".llam.managed" | ".llamm")
        {
            continue;
        }
        if size.is_some() {
            return None;
        }
        size = Some(u64::from_str_radix(length, 16).ok()?);
    }
    size
}

#[cfg(test)]
mod tests {
    use super::section_size;

    #[test]
    fn reads_one_managed_section_size_from_llvm_headers() {
        for name in ["__llam_managed", ".llam.managed", ".llamm"] {
            let row = format!("  5 {name} 00810000 0000000000000800 DATA\n");
            let headers =
                format!("Sections:\nIdx Name Size VMA Type\n  4 .text 1000 0800 TEXT\n{row}");
            assert_eq!(section_size(&headers), Some(0x0081_0000));
            assert_eq!(section_size(&format!("{headers}{row}")), None);
        }
        assert_eq!(section_size("5 __llam_managed unknown 0800 DATA"), None);
        assert_eq!(section_size("5 .text 00810000 0800 TEXT"), None);
    }
}
