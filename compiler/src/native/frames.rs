//! Managed code runs on fixed LLAM task stacks that never grow or move. Inline
//! stack probes turn an oversized frame into a guard-page fault, and that fault
//! aborts the process. Measure each machine frame after prologue/epilogue
//! insertion and reject a frame that would take most of a task stack.
use super::*;

const CODE: &str = "E-NATIVE-STACK-FRAME";

/// One frame may use half of the default task stack. The other half holds its
/// callers, its callees and the LLAM runtime calls made on the same stack.
pub(super) const FRAME_LIMIT: u64 = sdk::LLAM_DEFAULT_STACK_BYTES / 2;

/// Machine facts for the largest oversized frame. The pipeline knows only
/// symbols; [`attribute`] maps them back to Cavo source afterwards.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Frame {
    symbol: String,
    bytes: u64,
    /// The largest named local stack object, as (IR value name, bytes).
    object: Option<(String, u64)>,
}

pub(super) fn check(text: &str) -> Result<(), Error> {
    match oversized(text, FRAME_LIMIT) {
        Some(frame) => Err(overflow(frame)),
        None => Ok(()),
    }
}

fn oversized(text: &str, limit: u64) -> Option<Frame> {
    frames(text)
        .into_iter()
        .filter(|frame| frame.bytes > limit)
        .max_by(|a, b| a.bytes.cmp(&b.bytes).then_with(|| b.symbol.cmp(&a.symbol)))
}

fn overflow(frame: Frame) -> Error {
    let mut error = failure(CODE, message(&frame.symbol, frame.bytes));
    error.notes.push(format!(
        "a managed task stack has {} usable bytes and never grows; overflowing it faults on the guard page and aborts the process",
        sdk::LLAM_DEFAULT_STACK_BYTES
    ));
    error.helps.push(
        "keep large data in heap storage such as `Vec` (for bytes, `vec::zeroed_bytes(n)`) instead of a stack local"
            .into(),
    );
    error.stack_frame = Some(Box::new(frame));
    error
}

fn message(function: &str, bytes: u64) -> String {
    format!(
        "`{function}` needs a {bytes}-byte stack frame, over the {FRAME_LIMIT}-byte limit for managed frames"
    )
}

/// Names the Cavo function and, when the frame is dominated by one of its own
/// locals, points at that local's declaration.
pub(super) fn attribute(mut error: Error, program: &mono::Program, symbols: &Interner) -> Error {
    let Some(frame) = error.stack_frame.take() else {
        return error;
    };
    let base = frame.symbol.split('.').next().unwrap_or(&frame.symbol);
    let Some(definition) = base
        .strip_prefix("__cavo_f_")
        .or_else(|| base.strip_prefix("__cavo_preempt_body_"))
        .and_then(|index| index.parse::<u32>().ok())
        .map(crate::hir::DefId)
        .filter(|definition| (definition.0 as usize) < program.hir.definitions.len())
    else {
        return error;
    };
    let function = &program.hir.definitions[definition];
    error.message = message(symbols.get(function.name), frame.bytes);
    error.span = Some(function.span);
    let local = frame
        .object
        .as_ref()
        .and_then(|(object, bytes)| own_local(program, definition, object, *bytes));
    if let Some((local, bytes)) = local {
        use crate::mir::LocalKind;
        error.span = Some(local.span);
        let subject = match (local.kind, local.name) {
            (LocalKind::Source | LocalKind::Parameter, Some(name)) => {
                format!("`{}`", symbols.get(name))
            }
            (LocalKind::Return, _) => "the return value".to_owned(),
            _ => "this temporary value".to_owned(),
        };
        error
            .notes
            .insert(0, format!("{subject} occupies {bytes} bytes of the frame"));
    }
    error
}

fn own_local<'a>(
    program: &'a mono::Program,
    definition: crate::hir::DefId,
    object: &str,
    bytes: u64,
) -> Option<(&'a crate::mir::Local, u64)> {
    let index = local_index(object)?;
    let body = program
        .mir
        .functions
        .iter()
        .find(|body| body.definition == definition)?;
    let local = body.locals.get(index)?;
    let size = program.layouts.get(local.ty)?.size;
    (size >= bytes).then_some((local, bytes))
}

/// Codegen names local storage `%l<index>`; SROA keeps that prefix for the
/// parts it splits off. Any other suffix (e.g. `.i`) marks an inlined callee.
fn local_index(object: &str) -> Option<usize> {
    let digits = object.strip_prefix('l')?;
    let (index, rest) = digits.split_once('.').unwrap_or((digits, ""));
    let own = rest.is_empty() || (rest.starts_with("sroa.") && !rest.contains(".i"));
    own.then(|| index.parse().ok()).flatten()
}

/// Reads `frameInfo.stackSize` and the named fixed-size stack objects of each
/// machine function in LLVM's MIR serialization.
fn frames(text: &str) -> Vec<Frame> {
    let mut frames = Vec::new();
    let mut current: Option<Frame> = None;
    let mut section = "";
    let mut entry = String::new();
    for line in text.lines() {
        if line.starts_with("---") || line == "..." {
            frames.extend(current.take());
            section = "";
            continue;
        }
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        if !line.starts_with(' ') {
            let (key, value) = line.split_once(':').unwrap_or((line, ""));
            section = key;
            if key == "name" {
                frames.extend(current.take());
                current = Some(Frame {
                    symbol: unquote(value.trim()).to_owned(),
                    bytes: 0,
                    object: None,
                });
            }
            continue;
        }
        let Some(frame) = current.as_mut() else {
            continue;
        };
        match section {
            "frameInfo" => {
                if let Some(value) = line.strip_prefix("  stackSize:") {
                    frame.bytes = value.trim().parse().unwrap_or(0);
                }
            }
            "stack" => {
                let piece = line.trim();
                if piece.starts_with("- {") {
                    entry.clear();
                }
                entry.push_str(piece);
                entry.push(' ');
                if piece.ends_with('}') {
                    record(frame, &entry);
                    entry.clear();
                }
            }
            _ => {}
        }
    }
    frames.extend(current);
    frames
}

fn record(frame: &mut Frame, entry: &str) {
    // The compact LLVM MIR printer omits the default object type.
    if !matches!(field(entry, "type"), None | Some("default")) {
        return;
    }
    let (Some(name), Some(size)) = (
        field(entry, "name").filter(|name| !name.is_empty()),
        field(entry, "size").and_then(|size| size.parse::<u64>().ok()),
    ) else {
        return;
    };
    if frame
        .object
        .as_ref()
        .is_none_or(|(_, largest)| size > *largest)
    {
        frame.object = Some((name.to_owned(), size));
    }
}

/// Returns one value of a flow mapping such as `- { id: 0, name: l2, size: 8 }`.
fn field<'a>(entry: &'a str, key: &str) -> Option<&'a str> {
    let mut rest = entry.trim().strip_prefix("- {")?;
    loop {
        rest = rest.trim_start();
        let (name, value) = rest.split_once(':')?;
        let value = value.trim_start();
        let (value, after) = if let Some(quoted) = value.strip_prefix('\'') {
            let end = quoted.find('\'')?;
            (&quoted[..end], &quoted[end + 1..])
        } else {
            let end = value.find([',', '}']).unwrap_or(value.len());
            (value[..end].trim_end(), &value[end..])
        };
        if name.trim() == key {
            return Some(value);
        }
        rest = after.trim_start().strip_prefix(',')?;
    }
}

fn unquote(value: &str) -> &str {
    value
        .strip_prefix('\'')
        .and_then(|value| value.strip_suffix('\''))
        .or_else(|| {
            value
                .strip_prefix('"')
                .and_then(|value| value.strip_suffix('"'))
        })
        .unwrap_or(value)
}

#[cfg(test)]
mod tests {
    use super::*;

    const MACHINE: &str = "--- |\n  ; ModuleID = 'program'\n  define i32 @small() {\n    ret i32 0\n  }\n...\n---\nname:            small\nframeInfo:\n  isFrameAddressTaken: false\n  stackSize:       48\n  maxCallFrameSize: 0\nstack:\n  - { id: 0, name: l0, type: default, offset: -48, size: 4, alignment: 4, \n      stack-id: default, callee-saved-register: '', callee-saved-restored: true, \n      debug-info-variable: '', debug-info-expression: '', debug-info-location: '' }\nbody:             |\n  bb.0:\n    stackSize: 99999\n...\n---\nname:            __cavo_f_550.llam.body\nframeInfo:\n  stackSize:       65600\n  localFrameSize:  65536\nfixedStack:      []\nstack:\n  - { id: 0, name: l2, type: default, offset: -65600, size: 65536, alignment: 1, \n      stack-id: default, callee-saved-register: '', callee-saved-restored: true, \n      local-offset: -65536, debug-info-variable: '', debug-info-expression: '', \n      debug-info-location: '' }\n  - { id: 1, name: '', type: spill-slot, offset: -8, size: 8, alignment: 8, \n      stack-id: default, callee-saved-register: '$lr', callee-saved-restored: true, \n      debug-info-variable: '', debug-info-expression: '', debug-info-location: '' }\n  - { id: 2, name: 'l3.sroa.0', type: default, offset: -16, size: 70000, alignment: 8, \n      stack-id: default, callee-saved-register: '', callee-saved-restored: true }\nbody:             |\n  bb.0:\n    RET_ReallyLR\n...\n";

    #[test]
    fn reads_final_frame_sizes_and_the_largest_named_local_object() {
        let frames = frames(MACHINE);
        assert_eq!(
            frames,
            [
                Frame {
                    symbol: "small".into(),
                    bytes: 48,
                    object: Some(("l0".into(), 4)),
                },
                Frame {
                    symbol: "__cavo_f_550.llam.body".into(),
                    bytes: 65600,
                    object: Some(("l3.sroa.0".into(), 70000)),
                },
            ]
        );
        assert_eq!(oversized(MACHINE, 65600), None);
        assert_eq!(
            oversized(MACHINE, 64).map(|frame| frame.symbol),
            Some("__cavo_f_550.llam.body".into())
        );
    }

    #[test]
    fn compact_named_objects_are_read_and_spills_are_ignored() {
        let mut frame = Frame {
            symbol: "f".into(),
            bytes: 0,
            object: None,
        };
        record(
            &mut frame,
            "- { id: 1, name: '', type: default, offset: -8, size: 4096 }",
        );
        record(
            &mut frame,
            "- { id: 2, name: l9, type: spill-slot, offset: -16, size: 8192 }",
        );
        assert_eq!(frame.object, None);
        record(
            &mut frame,
            "- { id: 3, name: 'l1', type: default, offset: -24, size: 16 }",
        );
        assert_eq!(frame.object, Some(("l1".into(), 16)));
        record(
            &mut frame,
            "- { id: 4, name: l13.sroa.0, offset: -8192, size: 8192, alignment: 16 }",
        );
        assert_eq!(frame.object, Some(("l13.sroa.0".into(), 8192)));
        assert_eq!(field("- { a: 'x, y', b: 2 }", "b"), Some("2"));
        assert_eq!(field("- { a: 1 }", "missing"), None);
    }

    #[test]
    fn only_a_functions_own_local_storage_names_a_source_local() {
        assert_eq!(local_index("l2"), Some(2));
        assert_eq!(local_index("l13.sroa.0"), Some(13));
        for object in [
            "l2.i",
            "l2.sroa.0.i",
            "l4.i7",
            "scratch7",
            "flag0",
            "l",
            "lx",
        ] {
            assert_eq!(local_index(object), None, "{object}");
        }
    }
}
