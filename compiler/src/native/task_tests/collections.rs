use super::*;

#[test]
fn map_hash_round_sums_match_the_rust_wrapping_oracle() {
    let source = wrapping_sum_fixture();
    for optimization in [Optimization::O0, Optimization::O2] {
        let Some(image) = Image::new(optimization) else {
            return;
        };
        image.execute(collections_probe(&image, &source), 0);
    }
}

fn wrapping_sum_fixture() -> String {
    let edges = [0, 1, u64::from(u32::MAX), 1 << 32, 1 << 63, u64::MAX];
    let boundaries = edges
        .into_iter()
        .flat_map(|left| edges.into_iter().map(move |right| (left, right)));
    let mut state = 0x6a09_e667_f3bc_c909u64;
    let samples = (0..256).map(|_| {
        state = state
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1);
        (state, state.rotate_left(11) ^ 0xbb67_ae85_84ca_a73b)
    });
    let mut left_inputs = String::new();
    let mut right_inputs = String::new();
    let mut expected = String::new();
    for (left, right) in boundaries.chain(samples) {
        write!(left_inputs, "{left}u64, ").unwrap();
        write!(right_inputs, "{right}u64, ").unwrap();
        write!(expected, "{}u64, ", left.wrapping_add(right)).unwrap();
    }
    let count = edges.len() * edges.len() + 256;
    format!(
        r#"module std::collections;
        i32 main() {{
            u64[{count}] left = [{left_inputs}];
            u64[{count}] right = [{right_inputs}];
            u64[{count}] sums = [{expected}];
            for (usize i = 0; i < {count}; i += 1) {{
                if (add_word(left[i], right[i]) != sums[i]) {{ return 1; }}
            }}
            return 0;
        }}"#
    )
}

fn collections_probe(image: &Image, source: &str) -> codegen::Artifact {
    let mut compilation = crate::Compilation::with_std();
    let &(module, name, text) = crate::stdlib::IMPORTED
        .iter()
        .find(|&&(module, _, _)| module == "collections")
        .unwrap();
    compilation.stdlib_imported.insert(module);
    compilation.load_bundled(name, text);
    let fixture = compilation
        .sources
        .add(image.scratch.file("sum.cavo"), source.into())
        .unwrap();
    compilation.stdlib_files.insert(fixture);
    compilation.parse(fixture);
    let mut program = compilation
        .check_executable()
        .unwrap_or_else(|| panic!("{:#?}", compilation.diagnostics));
    managed_frames(&mut program, &compilation.symbols).unwrap();
    codegen::emit(&mut program, &compilation.symbols, image.compiler.target()).unwrap()
}

#[test]
fn collections_failed_growth_returns_key_and_value_with_entries_intact() {
    let source = r#"
        import std::collections;
        @derive(PartialEq, Eq, Hash)
        struct Key { i32 id; }
        struct Parcel { i32 id; }
        i32 main() {
            auto map = collections::HashMap::<Key, Parcel>::with_seed(1, 2);
            for (i32 id = 0; id < 6; id += 1) {
                if (map.insert(Key { id }, Parcel { id: id + 20 }).is_err()) { return 90; }
            }
            match (map.insert(Key { id: 6 }, Parcel { id: 42 })) {
                Result::Err(error) => {
                    if (error.key.id != 6 || error.value.id != 42) { return 91; }
                },
                Result::Ok(_) => { return 51; }
            };
            if (map.len() != 6 || map.get(&Key { id: 6 }).is_some()) { return 92; }
            for (i32 id = 0; id < 6; id += 1) {
                match (map.get(&Key { id })) {
                    Option::Some(parcel) => { if (parcel.id != id + 20) { return 93; } },
                    Option::None => { return 94; }
                };
            }
            return 42;
        }
    "#;
    let Some(image) = Image::new(Optimization::O2) else {
        return;
    };
    image.run(source, |ir| ir, 51);
    image.run(source, |ir| vector::fail_allocation_number(ir, 4), 42);
}
