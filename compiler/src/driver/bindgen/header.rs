use crate::external::json::{Json, parse_rpc};
use std::{collections::BTreeMap, fmt::Write as _, io, path::Path};

pub(super) struct Header {
    pub records: BTreeMap<String, Record>,
    pub functions: BTreeMap<String, Function>,
    aliases: BTreeMap<String, String>,
    constants: BTreeMap<String, i32>,
}

pub(super) struct Record {
    pub cavo: String,
    pub fields: Vec<(String, String)>,
    complete: bool,
}

#[derive(PartialEq, Eq)]
pub(super) struct Function {
    result: String,
    parameters: Vec<String>,
}

impl Header {
    pub fn read(ast: &str, macros: &str, path: &Path) -> io::Result<Self> {
        let ast = parse_rpc(ast, 16 * 1024 * 1024, 1_000_000).map_err(io::Error::other)?;
        let root = items(&ast);
        let mut header = Self {
            records: BTreeMap::new(),
            functions: BTreeMap::new(),
            aliases: BTreeMap::new(),
            constants: BTreeMap::new(),
        };
        let owned = primary_items(root, path);
        let sizes = sizes(macros)?;
        let aliases = root
            .iter()
            .filter(|item| kind(item) == "TypedefDecl")
            .filter_map(|item| Some((string(item, "name")?, spelling(item)?)))
            .collect();
        header.declare_records(&owned)?;
        let types = Types {
            sizes,
            aliases,
            records: &header.records,
        };
        let declarations = declarations(&types, &owned)?;
        for (name, fields) in declarations.fields {
            header
                .records
                .get_mut(&name)
                .expect("declared record")
                .fields = fields;
        }
        header.functions = declarations.functions;
        header.aliases = declarations.aliases;
        header.constants = declarations.constants;
        if header.functions.is_empty() {
            return Err(io::Error::other(
                "header has no supported external C functions",
            ));
        }
        Ok(header)
    }

    fn declare_records(&mut self, items: &[&Json]) -> io::Result<()> {
        for node in items
            .iter()
            .copied()
            .filter(|node| kind(node) == "RecordDecl")
        {
            let name = name(node)?;
            if string(node, "tagUsed") != Some("struct") {
                return Err(unsupported("record kind", name));
            }
            let entry = self.records.entry(name.into()).or_insert_with(|| Record {
                cavo: format!("CavoBind_{name}"),
                fields: Vec::new(),
                complete: false,
            });
            entry.complete |= flag(node, "completeDefinition");
        }
        Ok(())
    }

    pub fn cavo(&self) -> String {
        let mut source = String::from("module bindings;\n\n");
        for record in self.records.values() {
            let _ = writeln!(source, "@repr(C) pub struct {} {{", record.cavo);
            for (name, ty) in &record.fields {
                let _ = writeln!(source, "    pub {ty} {name};");
            }
            source.push_str("}\n\n");
        }
        for (name, ty) in &self.aliases {
            let _ = writeln!(source, "pub type {name} = {ty};");
        }
        for (name, value) in &self.constants {
            let _ = writeln!(source, "pub const i32 {name} = {value};");
        }
        source.push_str("\nextern \"C\" {\n");
        for (name, function) in &self.functions {
            let args = function
                .parameters
                .iter()
                .enumerate()
                .map(|(i, ty)| format!("{ty} arg{i}"))
                .collect::<Vec<_>>()
                .join(", ");
            let _ = writeln!(
                source,
                "    @effects(*) pub {} {name}({args});",
                function.result
            );
        }
        source.push_str("}\n");
        source
    }
}

#[derive(Default)]
struct Declarations {
    fields: BTreeMap<String, Vec<(String, String)>>,
    functions: BTreeMap<String, Function>,
    aliases: BTreeMap<String, String>,
    constants: BTreeMap<String, i32>,
}

fn declarations(types: &Types<'_>, nodes: &[&Json]) -> io::Result<Declarations> {
    let mut out = Declarations::default();
    for &node in nodes {
        match kind(node) {
            "RecordDecl" if flag(node, "completeDefinition") => {
                out.fields.insert(name(node)?.into(), fields(types, node)?);
            }
            "FunctionDecl" if external_prototype(node) => {
                let name = name(node)?;
                let function = function(types, node, name)?;
                if let Some(old) = out.functions.get(name) {
                    if old != &function {
                        return Err(unsupported("conflicting prototype", name));
                    }
                } else {
                    out.functions.insert(name.into(), function);
                }
            }
            "TypedefDecl" => {
                let ty = spelling(node).ok_or_else(|| unsupported("typedef", ""))?;
                out.aliases
                    .insert(name(node)?.into(), types.cavo(ty, true, 0)?);
            }
            "EnumDecl" => enum_constants(node, &mut out.constants)?,
            "VarDecl" => return Err(unsupported("global variable", name(node)?)),
            _ => {}
        }
    }
    Ok(out)
}

fn fields(types: &Types<'_>, record: &Json) -> io::Result<Vec<(String, String)>> {
    items(record)
        .iter()
        .map(|field| {
            if kind(field) != "FieldDecl" || flag(field, "isBitfield") || !items(field).is_empty() {
                return Err(unsupported(
                    "record layout, bitfield or field attribute",
                    name(record)?,
                ));
            }
            let name = name(field)?;
            let raw = spelling(field).ok_or_else(|| unsupported("field type", name))?;
            Ok((name.into(), types.cavo(raw, false, 0)?))
        })
        .collect()
}

fn external_prototype(node: &Json) -> bool {
    string(node, "storageClass") != Some("static")
        && !items(node)
            .iter()
            .any(|child| kind(child) == "CompoundStmt")
}

fn function(types: &Types<'_>, node: &Json, name: &str) -> io::Result<Function> {
    let signature = spelling(node).ok_or_else(|| unsupported("function type", name))?;
    let (result, arguments) = signature
        .split_once('(')
        .ok_or_else(|| unsupported("function type", name))?;
    if flag(node, "variadic")
        || !arguments.ends_with(')')
        || arguments == ")"
        || items(node).iter().any(|item| kind(item) != "ParmVarDecl")
    {
        return Err(unsupported(
            "variadic, non-prototype or attributed function",
            name,
        ));
    }
    Ok(Function {
        result: types.cavo(result, false, 0)?,
        parameters: items(node)
            .iter()
            .map(|parameter| {
                let raw = spelling(parameter).ok_or_else(|| unsupported("parameter type", name))?;
                types.cavo(raw, false, 0)
            })
            .collect::<io::Result<_>>()?,
    })
}

fn enum_constants(node: &Json, out: &mut BTreeMap<String, i32>) -> io::Result<()> {
    let mut next = Some(0);
    for member in items(node) {
        let name = name(member)?;
        if kind(member) != "EnumConstantDecl" {
            return Err(unsupported("enum attribute", name));
        }
        let number = match items(member).first() {
            Some(expr) => string(expr, "value").and_then(|value| value.parse().ok()),
            None => next,
        }
        .ok_or_else(|| unsupported("non-i32 enum constant", name))?;
        out.insert(name.into(), number);
        next = number.checked_add(1);
    }
    Ok(())
}

struct Types<'a> {
    sizes: BTreeMap<&'a str, &'a str>,
    aliases: BTreeMap<&'a str, &'a str>,
    records: &'a BTreeMap<String, Record>,
}

impl Types<'_> {
    fn cavo(&self, raw: &str, behind_pointer: bool, depth: u8) -> io::Result<String> {
        let raw = raw.trim();
        if depth >= 32 {
            return Err(unsupported("type nesting", raw));
        }
        if let Some((element, length)) = raw.strip_suffix(']').and_then(|r| r.rsplit_once('[')) {
            let length = length
                .parse::<u32>()
                .ok()
                .filter(|&len| len != 0)
                .ok_or_else(|| unsupported("array length", raw))?;
            return Ok(format!(
                "{}[{length}]",
                self.cavo(element, false, depth + 1)?
            ));
        }
        if let Some(pointee) = raw.strip_suffix('*').map(str::trim) {
            let (base, constant) = self.pointer_target(pointee, depth + 1)?;
            let ty = self.cavo(base, true, depth + 1)?;
            return Ok(format!("ptr<{}{ty}>", if constant { "const " } else { "" }));
        }
        let (raw, _) = qualify(raw);
        if let Some(base) = self.aliases.get(raw) {
            return self.cavo(base, behind_pointer, depth + 1);
        }
        if let Some(record) = raw
            .strip_prefix("struct ")
            .and_then(|name| self.records.get(name))
            && (record.complete || behind_pointer)
        {
            return Ok(record.cavo.clone());
        }
        self.scalar(raw).ok_or_else(|| unsupported("C type", raw))
    }

    fn pointer_target<'a>(&'a self, pointee: &'a str, depth: u8) -> io::Result<(&'a str, bool)> {
        if depth >= 32 {
            return Err(unsupported("type nesting", pointee));
        }
        let (base, constant) = qualify(pointee);
        if let Some(&alias) = self.aliases.get(base) {
            let (base, aliased_const) = self.pointer_target(alias, depth + 1)?;
            return Ok((base, constant || aliased_const));
        }
        Ok((base, constant))
    }

    fn scalar(&self, name: &str) -> Option<String> {
        let (prefix, width) = match name {
            "void" => return Some("void".into()),
            "_Bool" | "bool" => return Some("bool".into()),
            "float" if self.sizes.get("__SIZEOF_FLOAT__") == Some(&"4") => {
                return Some("f32".into());
            }
            "double" if self.sizes.get("__SIZEOF_DOUBLE__") == Some(&"8") => {
                return Some("f64".into());
            }
            "char" if self.sizes.contains_key("__CHAR_UNSIGNED__") => ("u", "1"),
            "char" | "signed char" => ("i", "1"),
            "unsigned char" => ("u", "1"),
            _ => {
                let (prefix, base) = name.strip_prefix("unsigned ").map_or(
                    ("i", name.strip_prefix("signed ").unwrap_or(name)),
                    |base| ("u", base),
                );
                let width = match base {
                    "short" | "short int" => "__SIZEOF_SHORT__",
                    "int" => "__SIZEOF_INT__",
                    "long" | "long int" => "__SIZEOF_LONG__",
                    "long long" | "long long int" => "__SIZEOF_LONG_LONG__",
                    "__int128" => "__SIZEOF_INT128__",
                    _ => return None,
                };
                (prefix, *self.sizes.get(width)?)
            }
        };
        let bits = match width {
            "1" => 8,
            "2" => 16,
            "4" => 32,
            "8" => 64,
            "16" => 128,
            _ => return None,
        };
        Some(format!("{prefix}{bits}"))
    }
}

fn qualify(raw: &str) -> (&str, bool) {
    raw.strip_prefix("const ")
        .or_else(|| raw.strip_suffix(" const"))
        .map_or((raw, false), |base| (base.trim(), true))
}

fn sizes(macros: &str) -> io::Result<BTreeMap<&str, &str>> {
    let values: BTreeMap<_, _> = macros
        .lines()
        .filter_map(|line| line.strip_prefix("#define ")?.split_once(' '))
        .collect();
    if values.get("__SIZEOF_POINTER__") != Some(&"8") || values.get("__CHAR_BIT__") != Some(&"8") {
        return Err(io::Error::other(
            "bindgen requires a Cavo 64-bit target with 8-bit bytes",
        ));
    }
    Ok(values)
}

fn primary_items<'a>(root: &'a [Json], path: &Path) -> Vec<&'a Json> {
    let mut primary = false;
    root.iter()
        .filter(|item| {
            let Some(loc) = field(item, "loc") else {
                return false;
            };
            let loc = field(loc, "expansionLoc").unwrap_or(loc);
            if let Some(file) = string(loc, "file") {
                primary = Path::new(file) == path;
            } else if field(loc, "includedFrom").is_some() {
                primary = false;
            }
            primary && field(loc, "offset").is_some()
        })
        .collect()
}

fn field<'a>(node: &'a Json, key: &str) -> Option<&'a Json> {
    let Json::Object(values) = node else {
        return None;
    };
    values.get(key)
}

fn flag(node: &Json, key: &str) -> bool {
    matches!(field(node, key), Some(Json::Bool(true)))
}

fn string<'a>(node: &'a Json, key: &str) -> Option<&'a str> {
    let Json::String(text) = field(node, key)? else {
        return None;
    };
    Some(text)
}

fn items(node: &Json) -> &[Json] {
    match field(node, "inner") {
        Some(Json::Array(items)) => items,
        _ => &[],
    }
}

fn kind(node: &Json) -> &str {
    string(node, "kind").unwrap_or("")
}

fn name(node: &Json) -> io::Result<&str> {
    string(node, "name")
        .filter(|name| {
            !name.is_empty() && name.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
        })
        .ok_or_else(|| unsupported("declaration name", kind(node)))
}

fn spelling(node: &Json) -> Option<&str> {
    let ty = field(node, "type")?;
    string(ty, "desugaredQualType").or_else(|| string(ty, "qualType"))
}

fn unsupported(feature: &str, declaration: &str) -> io::Error {
    io::Error::other(format!(
        "unsupported {feature} in {declaration:?}; use an explicit C wrapper"
    ))
}
