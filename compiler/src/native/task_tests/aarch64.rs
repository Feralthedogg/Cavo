use super::{qualification::*, *};

#[test]
fn first_match_search_keeps_other_loops_vectorized() {
    let Some(image) = Image::new(Optimization::O2) else {
        return;
    };
    let source = r#"
        import std::env;
        i32 find(&u64[200] data, u64 threshold) {
            for (usize i = 0; i < 200; i += 1) {
                if (data[i] > threshold) { return i as i32; }
            }
            return -1;
        }
        i32 main() {
            usize seed = env::args_len();
            u64[200] data = [0; 200];
            for (usize i = 0; i < 200; i += 1) {
                data[i] = ((i ^ seed) & 127) as u64;
            }
            return find(&data, if (seed < 4) { 100 } else { 128 });
        }
    "#;
    let artifact = image.artifact(source);
    let executable = image.qualify(&artifact, &fixture_host("", "", ""));
    for seed in 1..=5 {
        let threshold = if seed < 4 { 100 } else { 128 };
        let expected = (0..200)
            .find(|i| ((i ^ seed) & 127) > threshold)
            .unwrap_or(255);
        let result = image.run_qualified(&executable, &vec!["arg"; seed as usize - 1]);
        assert_eq!(result.status.code(), Some(expected), "{seed}: {result:?}");
    }
    let ir = std::fs::read_to_string(image.scratch.file("optimized.ll")).unwrap();
    assert!(ir.contains("store <2 x i64>"), "{ir}");
}

#[test]
fn one_lane_integer_comparisons_keep_full_width_neon() {
    let Some(image) = Image::new(Optimization::O2) else {
        return;
    };
    let mut artifact = image.artifact("i32 main() { return 42; }");
    artifact.llvm_ir = replace_once(
        &artifact.llvm_ir,
        "  store i32 42, ptr",
        "  %compare_status = call i32 @check_comparisons()\n  store i32 %compare_status, ptr",
    );
    artifact.llvm_ir.push_str(NARROW_COMPARISONS);
    let executable = image.qualify(&artifact, &fixture_host("", "", ""));
    let result = image.run_qualified(&executable, &[]);
    assert_eq!(result.status.code(), Some(42), "{result:?}");
    let mir = std::fs::read_to_string(image.scratch.file("program.mir")).unwrap();
    assert!(mir.contains("ADDv2i64"), "{mir}");
}

const NARROW_COMPARISONS: &str = r#"
@left = private global <1 x i64> <i64 -7>, align 8
@right = private global <1 x i64> <i64 4>, align 8
@signed_mask = private global <1 x i64> zeroinitializer, align 8
@unsigned_mask = private global <1 x i64> zeroinitializer, align 8
@wide_input = private global <2 x i64> <i64 12, i64 27>, align 16
@wide_output = private global <2 x i64> zeroinitializer, align 16

define internal i32 @check_comparisons() noinline {
  %a = load volatile <1 x i64>, ptr @left, align 8
  %b = load volatile <1 x i64>, ptr @right, align 8
  %s = icmp sgt <1 x i64> %a, %b
  %u = icmp ugt <1 x i64> %a, %b
  %sm = sext <1 x i1> %s to <1 x i64>
  %um = sext <1 x i1> %u to <1 x i64>
  store volatile <1 x i64> %sm, ptr @signed_mask, align 8
  store volatile <1 x i64> %um, ptr @unsigned_mask, align 8
  %wide = load volatile <2 x i64>, ptr @wide_input, align 16
  %sum = add <2 x i64> %wide, <i64 1, i64 2>
  store volatile <2 x i64> %sum, ptr @wide_output, align 16
  %s0 = extractelement <1 x i64> %sm, i32 0
  %u0 = extractelement <1 x i64> %um, i32 0
  %wide1 = extractelement <2 x i64> %sum, i32 1
  %signed_ok = icmp eq i64 %s0, 0
  %unsigned_ok = icmp eq i64 %u0, -1
  %wide_ok = icmp eq i64 %wide1, 29
  %compared = and i1 %signed_ok, %unsigned_ok
  %valid = and i1 %compared, %wide_ok
  %exit = select i1 %valid, i32 42, i32 1
  ret i32 %exit
}
"#;
