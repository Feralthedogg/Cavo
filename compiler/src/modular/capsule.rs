//! Deterministic front-end modules. A capsule carries a recheckable source
//! witness and a separate interface hash. It is not a native object or a trust bit.
mod effects;
mod native;
mod package;
pub(crate) use effects::EffectEdits;
pub(crate) use native::NativeView;
pub(crate) use package::{CheckedInterface, PackageProof};

use crate::contracts::Trust;
use crate::{
    Compilation,
    external::{
        Digest,
        digest::sha256,
        json::{self, Json},
    },
    hir,
    source::FileId,
    syntax::{
        ast::{GenericParam, ItemKind, Visibility},
        lexer,
    },
};
use std::{
    collections::{BTreeMap, BTreeSet},
    fmt::Write,
    path::{Component, Path},
};

const MAX_BYTES: usize = 16 * 1024 * 1024;
const SCHEMA: u64 = 1;
const STD_SCHEMA: u64 = 2;
const TARGET: &str = "cavo-portable-mir-lp64";

#[derive(Clone, Debug)]
pub struct Source {
    pub name: String,
    pub text: String,
}

#[derive(Debug)]
pub struct Module {
    standard_library: Option<Digest>,
    interface: Digest,
    implementation: Digest,
    sources: Vec<Source>,
    headers: Vec<Header>,
    trust: BTreeSet<Trust>,
}

#[derive(Clone, Debug)]
pub(crate) struct VerifiedImport {
    pub certified_offsets: BTreeSet<u32>,
    pub identity: Digest,
    pub assumptions: BTreeSet<Trust>,
}

#[derive(Debug)]
pub(crate) struct Header {
    pub(crate) source: Source,
    pub(crate) certified_offsets: BTreeSet<u32>,
}

pub fn build(sources: Vec<Source>) -> Result<Module, String> {
    build_inner(sources, false)
}

pub fn build_with_std(sources: Vec<Source>) -> Result<Module, String> {
    build_inner(sources, true)
}

fn with_dependency(fingerprint: Digest, standard_library: Option<Digest>) -> Digest {
    standard_library.map_or(fingerprint, |standard_library| {
        sha256(format!("cavo.module.std.1/{fingerprint}/{standard_library}").as_bytes())
    })
}

fn decode_dependency(object: &mut BTreeMap<String, Json>) -> Result<bool, String> {
    match object.remove("schema") {
        Some(Json::Number(SCHEMA)) => Ok(false),
        Some(Json::Number(STD_SCHEMA)) => {
            let identity = take_string(object, "standard_library")?;
            if identity != crate::stdlib::identity().to_string() {
                return Err("incompatible standard library identity".into());
            }
            Ok(true)
        }
        _ => Err("incompatible module schema".into()),
    }
}

fn canonical_trust(
    trust: BTreeSet<Trust>,
    compilation: &Compilation,
    implementation: Digest,
    standard_library: Option<Digest>,
) -> BTreeSet<Trust> {
    trust
        .into_iter()
        .map(|trust| match trust {
            Trust::Source {
                file,
                start,
                reason,
            }
            | Trust::TrustedImpl {
                file,
                start,
                reason,
            } => {
                let file = FileId(file);
                let digest = if compilation.stdlib_files.contains(&file) {
                    standard_library.expect("bundled source dependency")
                } else {
                    implementation
                };
                Trust::Module {
                    digest,
                    source: compilation
                        .sources
                        .file(file)
                        .path
                        .to_string_lossy()
                        .into_owned()
                        .into(),
                    start,
                    reason,
                }
            }
            other => other,
        })
        .collect()
}

fn build_inner(sources: Vec<Source>, standard_library: bool) -> Result<Module, String> {
    validate_sources(&sources)?;
    let mut compilation = parse_sources(&sources, standard_library)?;
    compilation.capture_interface_effects = true;
    let (mut hir, mir) = compilation
        .check_mir()
        .ok_or_else(|| errors(&compilation))?;
    let frames = crate::tasks::independent_frames(
        &mir,
        &mut hir,
        &compilation.symbols,
        &compilation
            .mir_analysis
            .as_ref()
            .expect("checked MIR analysis")
            .effects
            .functions,
        &compilation
            .mir_analysis
            .as_ref()
            .expect("checked MIR analysis")
            .contracts,
    )?;
    let (headers, interface) = headers(&compilation, &hir, &frames.established)?;
    let mut trust: BTreeSet<_> = compilation
        .mir_analysis
        .as_ref()
        .expect("checked MIR analysis")
        .contracts
        .dependencies
        .values()
        .flatten()
        .cloned()
        .collect();
    for definition in frames.assumptions {
        let span = hir.definitions[definition].span;
        trust.insert(Trust::TrustedImpl {
            file: span.file.0,
            start: span.start,
            reason: hir.tasks.trusted[&definition].clone(),
        });
    }
    let standard_library = standard_library.then(crate::stdlib::identity);
    let mut implementation = Vec::new();
    for source in &sources {
        fingerprint_source(&mut implementation, &source.name, &source.text);
    }
    let implementation = with_dependency(sha256(&implementation), standard_library);
    let trust = canonical_trust(trust, &compilation, implementation, standard_library);
    Ok(Module {
        standard_library,
        interface: with_dependency(interface, standard_library),
        implementation,
        sources,
        headers,
        trust,
    })
}

impl Module {
    pub fn interface(&self) -> Digest {
        self.interface
    }
    pub fn implementation(&self) -> Digest {
        self.implementation
    }
    pub fn sources(&self) -> &[Source] {
        &self.sources
    }
    pub fn encode(&self) -> String {
        let schema = if self.standard_library.is_some() {
            STD_SCHEMA
        } else {
            SCHEMA
        };
        let dependency = self
            .standard_library
            .map(|identity| {
                format!(
                    ",\"standard_library\":{}",
                    json::quote(&identity.to_string())
                )
            })
            .unwrap_or_default();
        let mut output = format!(
            "{{\"format\":\"cavo-module\",\"schema\":{schema},\"syntax_revision\":{},\"compiler\":{},\"target\":{},\"interface\":{},\"implementation\":{}{dependency},\"sources\":[",
            json::quote(crate::syntax::REVISION),
            json::quote(env!("CARGO_PKG_VERSION")),
            json::quote(TARGET),
            json::quote(&self.interface.to_string()),
            json::quote(&self.implementation.to_string())
        );
        for (index, source) in self.sources.iter().enumerate() {
            if index > 0 {
                output.push(',');
            }
            let _ = write!(
                output,
                "{{\"name\":{},\"text\":{}}}",
                json::quote(&source.name),
                json::quote(&source.text)
            );
        }
        output.push_str("]}\n");
        output
    }

    pub fn decode(text: &str) -> Result<Self, String> {
        let Json::Object(mut object) = json::parse_bounded(text, MAX_BYTES, 8192)? else {
            return Err("module capsule must be an object".into());
        };
        let standard_library = decode_dependency(&mut object)?;
        if take_string(&mut object, "syntax_revision").ok().as_deref()
            != Some(crate::syntax::REVISION)
        {
            return Err(format!(
                "incompatible or missing module syntax revision: expected {}",
                crate::syntax::REVISION
            ));
        }
        if take_string(&mut object, "format")? != "cavo-module"
            || take_string(&mut object, "compiler")? != env!("CARGO_PKG_VERSION")
            || take_string(&mut object, "target")? != TARGET
        {
            return Err("incompatible module format, compiler or target".into());
        }
        let interface = take_string(&mut object, "interface")?;
        let implementation = take_string(&mut object, "implementation")?;
        let sources = decode_sources(object.remove("sources"))?;
        if !object.is_empty() {
            return Err("unknown module capsule member".into());
        }
        let module = build_inner(sources, standard_library)?;
        if module.interface.to_string() != interface
            || module.implementation.to_string() != implementation
        {
            return Err("module capsule content or interface fingerprint mismatch".into());
        }
        Ok(module)
    }

    pub fn load_into(&self, compilation: &mut Compilation) -> Result<(), String> {
        if self.standard_library.is_some() {
            if self.standard_library != Some(crate::stdlib::identity()) {
                return Err("incompatible standard library identity".into());
            }
            compilation.load_std();
        }
        let assumptions = self.imported_assumptions();
        for header in &self.headers {
            header.load_into(compilation, self.implementation, &assumptions)?;
        }
        if !compilation.diagnostics.is_empty() {
            return Err(errors(compilation));
        }
        Ok(())
    }

    fn imported_assumptions(&self) -> BTreeSet<Trust> {
        self.trust.clone()
    }
}

impl Header {
    fn load_into(
        &self,
        compilation: &mut Compilation,
        identity: Digest,
        assumptions: &BTreeSet<Trust>,
    ) -> Result<(), String> {
        let id = compilation
            .sources
            .add(&self.source.name, self.source.text.clone())
            .map_err(str::to_owned)?;
        compilation.verified_modules.insert(
            id,
            VerifiedImport {
                certified_offsets: self.certified_offsets.clone(),
                identity,
                assumptions: assumptions.clone(),
            },
        );
        compilation.parse(id);
        Ok(())
    }
}

pub fn export(compilation: &mut Compilation) -> Result<Module, String> {
    let files: BTreeSet<_> = compilation
        .ast
        .modules
        .iter()
        .filter(|module| !compilation.stdlib_files.contains(&module.file))
        .map(|module| module.file)
        .collect();
    if !compilation.verified_modules.is_empty() {
        return Err(
            "export the package source graph rather than flattening imported headers".into(),
        );
    }
    let mut sources = Vec::new();
    for file in files {
        let source = compilation.sources.file(file);
        let path = if source.path.is_absolute() {
            source
                .path
                .file_name()
                .map(Path::new)
                .ok_or("module source has no file name")?
        } else {
            &source.path
        };
        let name = path
            .to_str()
            .ok_or("module source requires a UTF-8 file name")?;
        sources.push(Source {
            name: name.into(),
            text: source.text().into(),
        });
    }
    sources.sort_by(|a, b| a.name.cmp(&b.name));
    build_inner(sources, compilation.stdlib_loaded)
}

fn parse_sources(sources: &[Source], standard_library: bool) -> Result<Compilation, String> {
    let mut compilation = if standard_library {
        Compilation::with_std()
    } else {
        Compilation::default()
    };
    for source in sources {
        let file = compilation
            .sources
            .add(&source.name, source.text.clone())
            .map_err(str::to_owned)?;
        compilation.parse(file);
    }
    if !compilation.diagnostics.is_empty() {
        return Err(errors(&compilation));
    }
    compilation
        .require_explicit_module_declarations()
        .ok_or_else(|| errors(&compilation))?;
    Ok(compilation)
}

fn validate_sources(sources: &[Source]) -> Result<(), String> {
    if sources.is_empty() || sources.len() > 1024 {
        return Err("module source count must be 1..1024".into());
    }
    let mut names = BTreeSet::new();
    let mut bytes = 0usize;
    for source in sources {
        bytes = bytes
            .checked_add(source.text.len().saturating_add(source.name.len()))
            .ok_or("module byte count overflow")?;
        let path = Path::new(&source.name);
        if source.name.is_empty()
            || source.name.len() > 4096
            || path.components().count() > 64
            || path
                .components()
                .any(|c| !matches!(c, Component::Normal(_)))
            || source.name.contains('\\')
            || !names.insert(&source.name)
            || bytes > MAX_BYTES / 2
        {
            return Err(
                "module sources must have unique relative names and fit the source byte budget"
                    .into(),
            );
        }
    }
    Ok(())
}

#[derive(Clone, Copy)]
struct RemovedBody {
    span: crate::source::Span,
    name: Option<u32>,
}

impl RemovedBody {
    fn replacement(self) -> &'static str {
        if self.name.is_some() { ";" } else { "" }
    }
}

fn headers(
    compilation: &Compilation,
    hir: &hir::Program,
    frames: &BTreeSet<hir::DefId>,
) -> Result<(Vec<Header>, Digest), String> {
    let removals = header_removals(compilation, hir, frames, true)?;
    render_headers(compilation, hir, &removals, |file| {
        !compilation.stdlib_files.contains(&file)
    })
}

fn render_headers(
    compilation: &Compilation,
    hir: &hir::Program,
    removals: &BTreeMap<FileId, Vec<RemovedBody>>,
    include: impl Fn(FileId) -> bool,
) -> Result<(Vec<Header>, Digest), String> {
    let mut headers = Vec::new();
    let mut fingerprint = Vec::new();
    for source in compilation
        .sources
        .files()
        .iter()
        .filter(|source| include(source.id))
    {
        let removals = removals.get(&source.id).map(Vec::as_slice).unwrap_or(&[]);
        let header = render_header(source, removals)?;
        let effects = hir
            .modular
            .interface_effects
            .as_ref()
            .expect("capsule effect rows");
        let canonical = effects.render(source, removals)?;
        let text = normalized(canonical.as_deref().unwrap_or(&header.source.text))?;
        fingerprint_source(&mut fingerprint, &header.source.name, &text);
        headers.push(header);
    }
    Ok((headers, sha256(&fingerprint)))
}

fn header_removals(
    compilation: &Compilation,
    hir: &hir::Program,
    frames: &BTreeSet<hir::DefId>,
    strict: bool,
) -> Result<BTreeMap<FileId, Vec<RemovedBody>>, String> {
    certified_removals(
        compilation,
        hir,
        frames,
        strict,
        &BTreeSet::new(),
        &BTreeSet::new(),
    )
}

fn certified_removals(
    compilation: &Compilation,
    hir: &hir::Program,
    frames: &BTreeSet<hir::DefId>,
    strict: bool,
    private_files: &BTreeSet<FileId>,
    concrete: &BTreeSet<hir::DefId>,
) -> Result<BTreeMap<FileId, Vec<RemovedBody>>, String> {
    let excluded = excluded_header_methods(compilation);
    let drop_methods = if strict {
        BTreeSet::new()
    } else {
        drop_impl_methods(hir)
    };
    let exportable: std::collections::HashMap<_, _> = hir
        .definitions
        .iter()
        .enumerate()
        .filter(|(index, definition)| {
            let id = hir::DefId(*index as u32);
            definition.kind == hir::DefinitionKind::Function
                && (definition.visibility == Visibility::Public
                    || private_files.contains(&definition.span.file))
                && !drop_methods.contains(&id)
                && definition
                    .generic_parameter_kinds
                    .iter()
                    .all(|kind| *kind == crate::types::GenericParamKind::Lifetime)
        })
        .map(|(index, definition)| (definition.span, hir::DefId(index as u32)))
        .collect();
    let analysis = compilation
        .mir_analysis
        .as_ref()
        .ok_or("module export requires MIR analysis")?;
    let complete: BTreeSet<_> = analysis
        .borrows
        .summaries
        .iter()
        .filter(|summary| summary.complete && !summary.limited)
        .map(|summary| summary.definition)
        .collect();
    let mut removals: BTreeMap<FileId, Vec<RemovedBody>> = BTreeMap::new();
    for (index, item) in compilation.ast.items.iter().enumerate() {
        let Some((definition, removed)) = header_candidate(index, item, &exportable, &excluded)
        else {
            continue;
        };
        // Keep a body whose worker-frame properties depend on the eventual
        // task context. Importing it must repeat those checks in the caller.
        if !frames.contains(&definition) {
            continue;
        }
        // In package `.cavi` mode, only strip a body if callers can also
        // summarize the call cleanly from its declared signature alone.
        if !strict
            && !concrete.contains(&definition)
            && !analysis.borrows.declared_complete.contains(&definition)
        {
            continue;
        }
        let span = crate::source::Span {
            start: removed.name.expect("public declaration"),
            end: removed.name.expect("public declaration"),
            ..removed.span
        };
        if let Some(problem) = export_contract_failure(
            hir,
            definition,
            complete.contains(&definition) || concrete.contains(&definition),
            span,
        ) {
            if strict {
                return Err(problem.render(&compilation.sources));
            }
            continue;
        }
        removals.entry(removed.span.file).or_default().push(removed);
    }
    Ok(removals)
}

fn excluded_header_methods(compilation: &Compilation) -> BTreeSet<u32> {
    let mut excluded: BTreeSet<u32> = compilation
        .ast
        .items
        .iter()
        .filter_map(|item| match &item.kind {
            ItemKind::Trait { methods, .. } => Some(methods.as_slice()),
            _ => None,
        })
        .flatten()
        .map(|id| id.0)
        .collect();
    for id in derived_item_ids(compilation) {
        excluded.insert(id.0);
        if let ItemKind::Impl { methods, .. } = &compilation.ast.item(id).kind {
            excluded.extend(methods.iter().map(|method| method.0));
        }
    }
    excluded
}

fn derived_item_ids(
    compilation: &Compilation,
) -> std::collections::HashSet<crate::syntax::ast::ItemId> {
    compilation
        .derives
        .generated
        .iter()
        .copied()
        .chain(compilation.derives.core_generated.iter().map(|&(id, _)| id))
        .collect()
}

pub(crate) fn drop_impl_methods(hir: &hir::Program) -> BTreeSet<hir::DefId> {
    let drop_traits: BTreeSet<hir::DefId> = hir
        .traits
        .iter()
        .filter(|trait_| trait_.language_item == Some(hir::traits::LanguageItem::Drop))
        .map(|trait_| trait_.definition)
        .collect();
    // Keep Drop::drop bodies in `.cavi` headers so callers retain exact
    // destructor field-write summaries without `OpaqueDrop` gaps.
    hir.implementations
        .iter()
        .filter(|implementation| {
            implementation
                .trait_ref
                .as_ref()
                .is_some_and(|reference| drop_traits.contains(&reference.definition))
        })
        .flat_map(|implementation| &implementation.methods)
        .map(|method| method.implementation)
        .collect()
}

pub(crate) fn checked_frames(
    compilation: &Compilation,
    hir: &mut hir::Program,
    mir: &crate::mir::Program,
) -> Result<BTreeSet<hir::DefId>, String> {
    let analysis = compilation.mir_analysis.as_ref().expect("checked MIR");
    if hir.tasks.scopes.is_empty() {
        let frames = crate::tasks::independent_frames(
            mir,
            hir,
            &compilation.symbols,
            &analysis.effects.functions,
            &analysis.contracts,
        )?;
        if !frames.assumptions.is_empty() {
            return Err("package has trusted task frames".into());
        }
        return Ok(frames.established);
    }

    // With scoped tasks, MIR analysis already checked every function's frame.
    // The caller has rejected diagnostics and must keep deferred bodies visible.
    if !analysis.tasks.assumptions.is_empty() {
        return Err("package has trusted task frames".into());
    }
    let deferred: BTreeSet<_> = analysis.tasks.deferred.iter().map(|&(id, _)| id).collect();
    Ok(mir
        .functions
        .iter()
        .map(|body| body.definition)
        .filter(|definition| !deferred.contains(definition))
        .collect())
}

pub(crate) fn bundled_exports(
    compilation: &Compilation,
    hir: &mut hir::Program,
    mir: &crate::mir::Program,
    files: &BTreeSet<FileId>,
    concrete: Option<&BTreeSet<hir::DefId>>,
) -> Result<BTreeSet<hir::DefId>, String> {
    let frames = checked_frames(compilation, hir, mir)?;
    let removable = if let Some(concrete) = concrete {
        certified_removals(compilation, hir, &frames, false, files, concrete)?
    } else {
        header_removals(compilation, hir, &frames, false)?
    };
    // A consumer may need a concrete local body for a vtable slot.
    let trait_methods: BTreeSet<_> = hir
        .implementations
        .iter()
        .filter(|implementation| implementation.trait_ref.is_some())
        .flat_map(|implementation| &implementation.methods)
        .map(|method| method.implementation)
        .collect();
    let offsets = removable
        .iter()
        .filter(|(file, _)| files.contains(file))
        .flat_map(|(&file, bodies)| {
            bodies
                .iter()
                .filter_map(move |body| body.name.map(|start| (file, start)))
        })
        .collect::<BTreeSet<_>>();
    Ok(hir
        .definitions
        .iter()
        .enumerate()
        .filter_map(|(index, definition)| {
            let id = hir::DefId(index as u32);
            (definition.kind == hir::DefinitionKind::Function
                && offsets.contains(&(definition.span.file, definition.span.start))
                && !trait_methods.contains(&id))
            .then_some(id)
        })
        .collect())
}

fn export_contract_failure(
    hir: &hir::Program,
    definition: hir::DefId,
    complete: bool,
    span: crate::source::Span,
) -> Option<crate::diagnostic::Diagnostic> {
    use crate::diagnostic::Diagnostic;
    if !complete {
        return Some(Diagnostic::error("E-MODULE-COVERAGE",
            "cannot export an interface with incomplete ownership or region coverage", span)
            .note("the implementation must establish its signature guarantees before its body can be hidden"));
    }
    if hir
        .modular
        .functions
        .get(&definition)
        .is_none_or(|contract| !contract.explicit)
    {
        return Some(
            Diagnostic::error(
                "E-MODULE-CONTRACT",
                "hiding a public implementation requires an explicit effect contract",
                span,
            )
            .help("declare @effects(...) with the effect and memory bounds callers may rely on"),
        );
    }
    None
}

fn header_candidate(
    index: usize,
    item: &crate::syntax::ast::Item,
    public: &std::collections::HashMap<crate::source::Span, hir::DefId>,
    methods: &BTreeSet<u32>,
) -> Option<(hir::DefId, RemovedBody)> {
    let ItemKind::Function(function) = &item.kind else {
        return None;
    };
    let (Some(name), Some(body)) = (item.name, &function.body) else {
        return None;
    };
    let &definition = public.get(&name.span)?;
    if function.constant
        || function
            .generics
            .iter()
            .any(|g| !matches!(g, GenericParam::Lifetime(_)))
        || methods.contains(&(index as u32))
    {
        return None;
    }
    Some((
        definition,
        RemovedBody {
            span: body.span,
            name: Some(name.span.start),
        },
    ))
}

fn render_header(
    source: &crate::source::SourceFile,
    removals: &[RemovedBody],
) -> Result<Header, String> {
    let mut removals = removals.to_vec();
    removals.sort_by_key(|body| body.span.start);
    let mut removed = 0;
    let mut certified_offsets = BTreeSet::new();
    for body in &removals {
        if let Some(name) = body.name {
            certified_offsets.insert(name - removed);
        }
        removed += body.span.end - body.span.start - body.replacement().len() as u32;
    }
    let mut text = source.text().to_owned();
    for body in removals.iter().rev() {
        text.replace_range(
            body.span.start as usize..body.span.end as usize,
            body.replacement(),
        );
    }
    let name = source
        .path
        .to_str()
        .ok_or("module path is not UTF-8")?
        .to_owned();
    Ok(Header {
        source: Source { name, text },
        certified_offsets,
    })
}

fn fingerprint_source(bytes: &mut Vec<u8>, name: &str, text: &str) {
    bytes.extend_from_slice(&(name.len() as u64).to_le_bytes());
    bytes.extend_from_slice(name.as_bytes());
    bytes.extend_from_slice(&(text.len() as u64).to_le_bytes());
    bytes.extend_from_slice(text.as_bytes());
}

fn normalized(text: &str) -> Result<String, String> {
    let mut compilation = Compilation::default();
    let id = compilation
        .sources
        .add("interface", text.into())
        .map_err(str::to_owned)?;
    let source = compilation.sources.file(id);
    let tokens = lexer::lex(
        source,
        &mut compilation.symbols,
        &mut compilation.diagnostics,
    );
    if !compilation.diagnostics.is_empty() {
        return Err(errors(&compilation));
    }
    let mut output = String::new();
    for token in tokens {
        output.push_str(source.slice(token.span));
        output.push('\0');
    }
    Ok(output)
}

fn decode_sources(value: Option<Json>) -> Result<Vec<Source>, String> {
    let Some(Json::Array(values)) = value else {
        return Err("module sources must be an array".into());
    };
    values
        .into_iter()
        .map(|value| {
            let Json::Object(mut value) = value else {
                return Err("module source must be an object".into());
            };
            let name = take_string(&mut value, "name")?;
            let text = take_string(&mut value, "text")?;
            if !value.is_empty() {
                return Err("unknown module source member".into());
            }
            Ok(Source { name, text })
        })
        .collect()
}

fn take_string(object: &mut BTreeMap<String, Json>, name: &str) -> Result<String, String> {
    match object.remove(name) {
        Some(Json::String(value)) => Ok(value),
        _ => Err(format!("module member `{name}` must be a string")),
    }
}

fn errors(compilation: &Compilation) -> String {
    compilation
        .diagnostics
        .iter()
        .map(|d| d.render(&compilation.sources))
        .collect::<Vec<_>>()
        .join("\n")
}
