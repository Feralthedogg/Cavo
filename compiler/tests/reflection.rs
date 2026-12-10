use cavo_compiler::native::Optimization;

#[allow(dead_code)]
#[path = "support/sync_native.rs"]
mod support;

#[test]
fn concrete_layout_and_public_descriptors_agree_in_generic_calls() {
    let source = r#"
    import std::mem;
    import std::meta;
    import std::str;

    @derive(Copy)
    struct Packet<T> {
        pub u8 tag;
        u32 private_counter;
        pub T payload;
    }
    enum Event { Start, Stop }
    static_assert(mem::size_of::<Packet<u32>>() == 12);
    static_assert(mem::align_of::<Packet<u32>>() == 4);

    i32 inspect<T>(usize ordinal, &str field_type) {
        auto info = meta::type_info::<Packet<T>>();
        if (info.size != 12 || info.alignment != 4 || info.field_count != 2) { return 1; }
        if (std::str::cmp(info.name, "Packet") != 0) { return 2; }
        auto fields = meta::fields::<Packet<T>>();
        if (fields.len() != 2 || fields.at(2).is_some()) { return 3; }
        auto field = match (fields.at(ordinal)) {
            .Some(value) => value,
            .None => { return 4; },
        };
        if (std::str::cmp(field.name, "payload") != 0 || std::str::cmp(field.type_name, field_type) != 0) {
            return 5;
        }
        if (field.byte_offset != 8 || field.bit_offset != 0 || field.bit_width != 0) { return 6; }
        return 0;
    }

    i32 main() {
        i32 answer = inspect::<u32>(1, "u32");
        if (answer != 0) { return answer; }
        if (meta::variant_count::<Event>() != 2 || std::str::cmp(meta::variant_name::<Event>(1), "Stop") != 0) {
            return 7;
        }
        if (meta::attribute_count::<Packet<u32>>() != 1
            || std::str::cmp(meta::attribute_name::<Packet<u32>>(0), "derive") != 0) { return 8; }
        return 0;
    }
    "#;
    let image = support::Image::new();
    for level in [Optimization::O0, Optimization::O2] {
        if image.build(source, level) {
            image.run();
        } else {
            support::accepts(source);
        }
    }
}
