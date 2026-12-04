//! Platform C classification belongs to the pinned Clang, while this module
//! checks the source representations and generates the status-ABI adapters.
mod render;
mod types;

use crate::{
    external::{Digest, digest::sha256},
    hir, layout,
    source::Span,
    symbol::Interner,
    types::{Ty, TyId},
};
use std::collections::{BTreeMap, BTreeSet, HashMap};

pub const INTERNAL_ABI: u32 = 1;

pub(crate) struct TypedSource<'a> {
    pub hir: &'a mut hir::Program,
    pub symbols: &'a Interner,
    pub sources: &'a crate::source::SourceMap,
}

pub(crate) fn source_interface(source: TypedSource<'_>, target: &str) -> Result<Interface> {
    let functions = collect_functions(source.hir, source.symbols)?;
    let properties = crate::local::properties::Properties::compute(source.hir);
    let mut pending: Vec<_> = functions
        .iter()
        .flat_map(|function| function.parameters.iter().copied().chain([function.result]))
        .collect();
    let mut seen = std::collections::HashSet::new();
    let mut roots = Vec::new();
    while let Some(ty) = pending.pop() {
        if !seen.insert(ty) {
            continue;
        }
        if seen.len() > 4096 {
            return Err(error(
                source.hir.definitions[functions[0].definition].span,
                "C interface layout closure exceeds its type budget",
            ));
        }
        match source.hir.types.get(ty) {
            Ty::Str | Ty::Slice(_) | Ty::Dynamic { .. } => continue,
            Ty::Pointer { inner, .. } | Ty::Reference { inner, .. } => pending.push(*inner),
            _ => {}
        }
        if let Some(fields) = properties.fields(ty) {
            pending.extend(fields);
        }
        roots.push(ty);
    }
    let layouts = layout::compute(
        source.hir,
        layout::TargetLayout::LP64,
        source.symbols,
        source.sources,
        &roots,
    )
    .map_err(|problem| {
        error(
            problem
                .span
                .unwrap_or(Span::new(crate::source::FileId(0), 0, 0)),
            problem.message,
        )
    })?;
    Interface::collect(source.hir, &layouts, source.symbols, target)
}

#[derive(Clone, Debug)]
pub struct Error {
    pub span: Span,
    pub message: String,
}
impl std::fmt::Display for Error {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter.write_str(&self.message)
    }
}
impl std::error::Error for Error {}
type Result<T> = std::result::Result<T, Error>;

#[derive(Clone, Debug)]
pub struct Function {
    pub definition: hir::DefId,
    pub name: String,
    pub parameters: Vec<TyId>,
    pub result: TyId,
    pub implementation: Option<hir::DefId>,
}

#[derive(Clone, Debug)]
pub struct Interface {
    pub header: String,
    pub identity: Digest,
    pub target: String,
    pub functions: Vec<Function>,
    names: HashMap<TyId, String>,
}

impl Interface {
    pub fn collect(
        hir: &hir::Program,
        layouts: &layout::Table,
        symbols: &Interner,
        target: &str,
    ) -> Result<Self> {
        let functions = collect_functions(hir, symbols)?;
        let mut types = types::Types::new(hir, layouts, symbols);
        for function in &functions {
            for &parameter in &function.parameters {
                types.argument(parameter, false)?;
            }
            types.argument(function.result, true)?;
        }
        let reserved = functions
            .iter()
            .map(|function| function.name.as_str())
            .collect();
        let (definitions, names) = types.finish(&reserved);
        let header = render::header(&definitions, &functions, &names);
        let identity = sha256(format!("cavo.c-abi.1/{target}/{header}").as_bytes());
        Ok(Self {
            header,
            identity,
            target: target.into(),
            functions,
            names,
        })
    }

    pub fn type_name(&self, ty: TyId) -> Option<&str> {
        self.names.get(&ty).map(String::as_str)
    }

    pub(crate) fn bridge_source(
        &self,
        hir: &hir::Program,
        external: &[crate::external::SummaryReport],
        managed: bool,
        shared: bool,
        managed_artifacts: &[crate::external::Digest],
    ) -> Result<String> {
        render::bridges(self, hir, external, managed, shared, managed_artifacts)
    }

    pub(crate) fn import_symbol(&self, definition: hir::DefId) -> String {
        format!("__cavo_c_import_{}", definition.0)
    }
}

pub(crate) fn referenced_imports(hir: &hir::Program) -> std::collections::BTreeSet<hir::DefId> {
    hir.functions
        .iter()
        .flat_map(|function| &function.expressions)
        .filter_map(|expression| match expression.kind {
            hir::ExprKind::Definition(definition) => Some(definition),
            _ => None,
        })
        .collect()
}

fn collect_functions(hir: &hir::Program, symbols: &Interner) -> Result<Vec<Function>> {
    let bodies: BTreeSet<_> = hir.functions.iter().map(|body| body.definition).collect();
    let mut functions = BTreeMap::<String, Function>::new();
    for (index, declaration) in hir.definitions.iter().enumerate() {
        if declaration.foreign_abi.as_deref() != Some("C")
            || declaration.kind != hir::DefinitionKind::Function
        {
            continue;
        }
        let function = declared_function(hir, hir::DefId(index as u32), symbols, &bodies)?;
        if let Some(previous) = functions.get(&function.name) {
            if previous.parameters.len() != function.parameters.len()
                || previous
                    .parameters
                    .iter()
                    .zip(&function.parameters)
                    .any(|(&left, &right)| !hir.types.compatible(left, right))
                || !hir.types.compatible(previous.result, function.result)
            {
                return Err(error(
                    declaration.span,
                    "one C symbol has incompatible declarations",
                ));
            }
            if previous.implementation.is_some() && function.implementation.is_none() {
                continue;
            }
        }
        functions.insert(function.name.clone(), function);
    }
    Ok(functions.into_values().collect())
}

fn declared_function(
    hir: &hir::Program,
    definition: hir::DefId,
    symbols: &Interner,
    bodies: &BTreeSet<hir::DefId>,
) -> Result<Function> {
    let declaration = &hir.definitions[definition];
    if declaration.c_variadic {
        return Err(error(
            declaration.span,
            "variadic C adapter generation is not connected yet; use a fixed typed C wrapper until its argument protocol is qualified",
        ));
    }
    let name = symbols.get(declaration.name);
    if !identifier(name)
        || name == "main"
        || name.starts_with("__cavo_")
        || name.starts_with("cavo_rt_")
        || name == "cavo_program_entry"
    {
        return Err(error(
            declaration.span,
            "the exported C symbol is reserved or is not a C identifier",
        ));
    }
    if declaration
        .generic_parameter_kinds
        .iter()
        .any(|kind| *kind != crate::types::GenericParamKind::Lifetime)
    {
        return Err(error(
            declaration.span,
            "C declarations cannot have type or const parameters",
        ));
    }
    let Ty::Function {
        parameters, result, ..
    } = hir.types.get(declaration.ty)
    else {
        return Err(error(declaration.span, "C declaration is not a function"));
    };
    Ok(Function {
        definition,
        name: name.into(),
        parameters: parameters.clone(),
        result: *result,
        implementation: bodies.contains(&definition).then_some(definition),
    })
}

fn error(span: Span, message: impl Into<String>) -> Error {
    Error {
        span,
        message: message.into(),
    }
}

fn identifier(name: &str) -> bool {
    let mut bytes = name.bytes();
    bytes
        .next()
        .is_some_and(|byte| byte.is_ascii_alphabetic() || byte == b'_')
        && bytes.all(|byte| byte.is_ascii_alphanumeric() || byte == b'_')
        && !matches!(
            name,
            "auto"
                | "break"
                | "case"
                | "char"
                | "const"
                | "continue"
                | "default"
                | "do"
                | "double"
                | "else"
                | "enum"
                | "extern"
                | "float"
                | "for"
                | "goto"
                | "if"
                | "inline"
                | "int"
                | "long"
                | "register"
                | "restrict"
                | "return"
                | "short"
                | "signed"
                | "sizeof"
                | "static"
                | "struct"
                | "switch"
                | "typedef"
                | "union"
                | "unsigned"
                | "void"
                | "volatile"
                | "while"
        )
}
