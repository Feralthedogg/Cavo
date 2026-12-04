use super::{
    frontend::dependencies,
    identity,
    native::{Build, bundled::Bundled},
    receipt::Action,
    timing, trace,
};
use crate::{
    Compilation,
    codegen::UnitBindings,
    external::{Digest, interface::qualified},
    hir,
    modular::capsule::NativeView,
    mono::{
        self,
        native::{Request, Scalar},
    },
    native::{PackageObject, PackageSession},
    symbol::Interner,
    types::{GenericArg, GenericParamKind},
};
use std::{collections::BTreeSet, time::Instant};

pub(super) fn linkable<'a>(
    hir: &hir::Program,
    symbols: &Interner,
    views: impl Iterator<Item = &'a NativeView>,
) -> BTreeSet<hir::DefId> {
    let names = views.flat_map(NativeView::names).collect::<BTreeSet<_>>();
    if names.is_empty() {
        return BTreeSet::new();
    }
    hir.definitions
        .iter()
        .enumerate()
        .filter_map(|(index, def)| {
            if def.generic_parameter_kinds.is_empty()
                || def
                    .generic_parameter_kinds
                    .iter()
                    .any(|&kind| kind != GenericParamKind::Type)
                || def.kind != hir::DefinitionKind::Function
            {
                return None;
            }
            let id = hir::DefId(index as u32);
            names
                .contains(qualified(hir, symbols, id).as_str())
                .then_some(id)
        })
        .collect()
}

pub(super) fn requests(
    program: &mono::Program,
    symbols: &Interner,
    linked: &BTreeSet<hir::DefId>,
    bindings: &mut UnitBindings,
) -> Result<BTreeSet<Request>, String> {
    let mut requests = BTreeSet::new();
    for instance in program
        .instances
        .iter()
        .filter(|instance| linked.contains(&instance.key.definition))
    {
        let demand = Request::from_instance(&program.hir, symbols, &instance.key)
            .ok_or("generic argument has no scalar separate-object identity")?;
        bindings
            .imports
            .insert(instance.definition, demand.symbol());
        requests.insert(demand);
    }
    Ok(requests)
}

pub(super) fn build(
    build: &Build<'_>,
    session: &PackageSession<'_>,
    bundled: &Bundled<'_>,
    ready: &[NativeView],
    requests: &BTreeSet<Request>,
    root: Option<&NativeView>,
) -> Result<Vec<PackageObject>, String> {
    let mut objects = Vec::with_capacity(requests.len());
    let mut prepared = None;
    for request in requests {
        let provider = Provider::find(build, ready, root, &request.template)?;
        let key = provider.key(build, request)?;
        let name = request.symbol();
        let action_path = session.action_path(&name);
        if let Some(object) = Action::read(&action_path, key)
            .filter(|action| action.data.is_empty())
            .and_then(|action| session.object(&name, action.object))
        {
            trace_instance(request, "hit");
            objects.push(object);
            continue;
        }
        if prepared
            .as_ref()
            .is_none_or(|program: &Prepared<'_>| program.template != request.template)
        {
            prepared = Some(provider.prepare(build.no_std, &request.template, bundled)?);
        }
        let program = prepared.as_mut().expect("prepared template");
        let artifact = program.specialize(build, request)?;
        let object = session
            .compile(&name, &artifact)
            .map_err(|error| error.to_string())?;
        Action {
            object: object.key(),
            data: Vec::new(),
        }
        .write(&action_path, key);
        trace_instance(request, "built");
        objects.push(object);
    }
    Ok(objects)
}

pub(super) fn verify_unused(
    build: &Build<'_>,
    session: &PackageSession<'_>,
    bundled: &Bundled<'_>,
    view: &NativeView,
    object: Digest,
    used: &BTreeSet<Request>,
) -> Result<(), String> {
    if view.names().next().is_none() {
        return Ok(());
    }
    let path = session.action_path("root-templates");
    let key = identity(
        "cavo.native.root-templates.v1",
        &[&object.0, &build.toolchain.0],
    );
    let old = Action::read(&path, key).filter(|record| record.object == object);
    let provider = Provider {
        view,
        dependencies: Vec::new(),
    };
    let used: BTreeSet<_> = used
        .iter()
        .map(|request| request.template.as_str())
        .collect();
    let mut data = Vec::new();
    for name in view.names() {
        let (body, _) = view.template_key(name).ok_or("missing template body")?;
        if !used.contains(name)
            && !old
                .as_ref()
                .is_some_and(|record| record.data.as_chunks::<32>().0.contains(&body.0))
        {
            provider.prepare(build.no_std, name, bundled)?;
            if trace() {
                eprintln!("cavo cache: root body {name} checked");
            }
        }
        data.extend_from_slice(&body.0);
    }
    if old.is_none_or(|record| record.data != data) {
        Action { object, data }.write(&path, key);
    }
    Ok(())
}

struct Provider<'a> {
    view: &'a NativeView,
    dependencies: Vec<&'a NativeView>,
}

impl<'a> Provider<'a> {
    fn find(
        build: &Build<'_>,
        ready: &'a [NativeView],
        root: Option<&'a NativeView>,
        name: &str,
    ) -> Result<Self, String> {
        if let Some(view) = root.filter(|view| view.template_key(name).is_some()) {
            return Ok(Self {
                view,
                dependencies: Vec::new(),
            });
        }
        let namespace = name
            .split("::")
            .next()
            .ok_or("generic request has no package")?;
        let index = build
            .graph
            .packages
            .iter()
            .position(|package| package.namespace == namespace)
            .ok_or("generic request has no provider")?;
        let view = &ready[index];
        let dependencies = dependencies(build.graph, &build.graph.packages[index])
            .into_iter()
            .map(|index| &ready[index])
            .collect();
        Ok(Self { view, dependencies })
    }

    fn key(&self, build: &Build<'_>, request: &Request) -> Result<Digest, String> {
        let (template, closed) = self
            .view
            .template_key(&request.template)
            .ok_or("generic template is absent")?;
        let std = [u8::from(!build.no_std)];
        let root = [u8::from(self.view.is_root())];
        let symbol = request.symbol();
        let mut fields = vec![
            template.0.as_slice(),
            build.toolchain.0.as_slice(),
            &std,
            &root,
            symbol.as_bytes(),
        ];
        if !closed {
            fields.push(&self.view.abi.0);
            fields.extend(self.dependencies.iter().map(|view| view.abi.0.as_slice()));
        }
        Ok(identity("cavo.native.generic-action.v2", &fields))
    }

    fn prepare<'b>(
        &self,
        no_std: bool,
        name: &'b str,
        bundled: &Bundled<'_>,
    ) -> Result<Prepared<'b>, String> {
        let (compilation, (), hir) = bundled.check(
            name,
            || {
                self.inputs(no_std, name)
                    .map(|compilation| (compilation, ()))
            },
            |compilation, _| {
                let checked = if self.view.is_root() {
                    compilation.check_cached_interface().map(|(hir, _)| hir)
                } else {
                    compilation.check_types()
                };
                let hir = checked.ok_or("cannot rehydrate checked function body")?;
                if !compilation.warnings.is_empty() {
                    return Err(
                        "a generic instance has diagnostics that require a whole-source check"
                            .into(),
                    );
                }
                Ok(hir)
            },
        )?;
        let definition = hir
            .functions
            .iter()
            .find(|function| qualified(&hir, &compilation.symbols, function.definition) == name)
            .ok_or("checked generic body is missing")?
            .definition;
        Ok(Prepared {
            template: name,
            compilation,
            hir,
            definition,
        })
    }

    fn inputs(&self, no_std: bool, name: &str) -> Result<Compilation, String> {
        let mut compilation = if no_std {
            Compilation::default()
        } else {
            Compilation::with_std()
        };
        if self.view.is_root() {
            let source = self
                .view
                .root_source(name)
                .ok_or("isolated function source is missing")?;
            let file = compilation.sources.add(source.name, source.text)?;
            compilation.parse(file);
            return Ok(compilation);
        }
        for dependency in &self.dependencies {
            dependency.load(&mut compilation, None)?;
        }
        self.view.load(&mut compilation, Some(name))?;
        Ok(compilation)
    }
}

struct Prepared<'a> {
    template: &'a str,
    compilation: Compilation,
    hir: hir::Program,
    definition: hir::DefId,
}

impl Prepared<'_> {
    fn specialize(
        &mut self,
        build: &Build<'_>,
        request: &Request,
    ) -> Result<crate::codegen::Artifact, String> {
        let started = Instant::now();
        let arguments = request
            .arguments
            .iter()
            .map(|value| self.hir.types.builtin(value.name()).map(GenericArg::Type))
            .collect::<Option<_>>()
            .ok_or("unsupported generic scalar argument")?;
        let root = mono::InstanceKey {
            definition: self.definition,
            arguments,
        };
        let mut program = mono::instantiate(
            &self.hir,
            &[root],
            mono::Context {
                symbols: &self.compilation.symbols,
                sources: &self.compilation.sources,
                external: &[],
            },
            mono::Options::default(),
        )
        .map_err(|error| error.to_string())?;
        let name = request.to_string();
        timing("mono", &name, started.elapsed());
        let started = Instant::now();
        let mut bindings = UnitBindings::default();
        let concrete = program.instances[program.roots[0].0 as usize].definition;
        bindings.exports.insert(concrete, request.symbol());
        let artifact = build
            .compiler
            .emit_package_unit(&mut program, &self.compilation.symbols, false, &bindings)
            .map_err(|error| error.to_string())?;
        timing("ir", &name, started.elapsed());
        Ok(artifact)
    }
}

fn trace_instance(request: &Request, outcome: &str) {
    if trace() {
        if request.arguments.is_empty() {
            eprintln!("cavo cache: native function {} {outcome}", request.template);
        } else {
            eprintln!("cavo cache: native instance {request} {outcome}");
        }
    }
}

pub(super) fn encode(requests: &BTreeSet<Request>) -> Option<Vec<u8>> {
    let mut bytes = (u16::try_from(requests.len()).ok()?).to_le_bytes().to_vec();
    for request in requests {
        bytes.extend_from_slice(&(u16::try_from(request.template.len()).ok()?).to_le_bytes());
        bytes.extend_from_slice(request.template.as_bytes());
        bytes.push(u8::try_from(request.arguments.len()).ok()?);
        bytes.extend(request.arguments.iter().map(|arg| arg.byte()));
    }
    Some(bytes)
}

pub(super) fn decode(mut bytes: &[u8]) -> Option<BTreeSet<Request>> {
    let count = usize::from(u16::from_le_bytes(take(&mut bytes, 2)?.try_into().ok()?));
    let mut requests = BTreeSet::new();
    for _ in 0..count {
        let len = usize::from(u16::from_le_bytes(take(&mut bytes, 2)?.try_into().ok()?));
        let template = std::str::from_utf8(take(&mut bytes, len)?).ok()?.to_owned();
        let len = usize::from(take(&mut bytes, 1)?[0]);
        if len > 8 {
            return None;
        }
        let arguments = take(&mut bytes, len)?
            .iter()
            .map(|&byte| Scalar::decode(byte))
            .collect::<Option<_>>()?;
        if !requests.insert(Request {
            template,
            arguments,
        }) {
            return None;
        }
    }
    bytes.is_empty().then_some(requests)
}

fn take<'a>(bytes: &mut &'a [u8], len: usize) -> Option<&'a [u8]> {
    let (head, tail) = bytes.split_at_checked(len)?;
    *bytes = tail;
    Some(head)
}
