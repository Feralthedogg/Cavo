use super::header::Header;
use crate::{
    c_abi::Interface,
    hir::Program,
    symbol::Interner,
    types::{Ty, TyId},
};
use std::fmt::Write as _;

pub(super) fn render(
    header: &Header,
    abi: &Interface,
    hir: &Program,
    symbols: &Interner,
) -> String {
    let mut output =
        String::from("/* Compile with the original C header passed to clang -include. */\n");
    for name in header.functions.keys() {
        let _ = writeln!(output, "#define {name} __cavo_bindgen_{name}");
    }
    output.push_str(&abi.header);
    for name in header.functions.keys() {
        let _ = writeln!(output, "#undef {name}");
    }
    for (name, record) in &header.records {
        if record.fields.is_empty() {
            continue;
        }
        let emitted = hir
            .types
            .values()
            .iter()
            .enumerate()
            .find_map(|(index, ty)| {
                let Ty::Named { definition, .. } = ty else {
                    return None;
                };
                if symbols.get(hir.definitions[*definition].name) != record.cavo {
                    return None;
                }
                abi.type_name(TyId(index as u32))
            });
        if let Some(emitted) = emitted {
            record_layout(&mut output, name, emitted, &record.fields);
        }
    }
    output
}

fn record_layout(output: &mut String, original: &str, cavo: &str, fields: &[(String, String)]) {
    let _ = writeln!(
        output,
        "_Static_assert(sizeof(struct {original}) == sizeof({cavo}), \"C size mismatch for {original}\");"
    );
    let _ = writeln!(
        output,
        "_Static_assert(_Alignof(struct {original}) == _Alignof({cavo}), \"C alignment mismatch for {original}\");"
    );
    for (index, (field, _)) in fields.iter().enumerate() {
        let _ = writeln!(
            output,
            "_Static_assert(offsetof(struct {original}, {field}) == offsetof({cavo}, f{index}), \"C offset mismatch for {original}.{field}\");"
        );
    }
}
