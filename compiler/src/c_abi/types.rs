use super::*;

pub(super) struct Types<'a> {
    hir: &'a hir::Program,
    layouts: &'a layout::Table,
    symbols: &'a Interner,
    names: HashMap<TyId, String>,
    forward: BTreeMap<String, String>,
    complete: BTreeSet<String>,
    active: std::collections::HashSet<TyId>,
    definitions: Vec<String>,
    depth: usize,
}

impl<'a> Types<'a> {
    pub fn new(hir: &'a hir::Program, layouts: &'a layout::Table, symbols: &'a Interner) -> Self {
        Self {
            hir,
            layouts,
            symbols,
            names: HashMap::new(),
            forward: BTreeMap::new(),
            complete: BTreeSet::new(),
            active: std::collections::HashSet::new(),
            definitions: Vec::new(),
            depth: 0,
        }
    }

    pub fn argument(&mut self, ty: TyId, result: bool) -> Result<String> {
        if ty == TyId::VOID && !result
            || matches!(
                self.hir.types.get(ty),
                Ty::Array { .. } | Ty::SymbolicArray { .. }
            )
        {
            return Err(self.failure("C function arguments and results require values; use a pointer or a repr(C) wrapper for arrays"));
        }
        self.name(ty)
    }

    fn name(&mut self, ty: TyId) -> Result<String> {
        if self.depth >= 128 || self.names.len() >= 4096 {
            return Err(self.failure("C type expansion exceeds its resource budget"));
        }
        self.depth += 1;
        let result = self.name_inner(ty);
        self.depth -= 1;
        if let Ok(name) = &result {
            self.names.insert(ty, name.clone());
        }
        result
    }

    fn name_inner(&mut self, ty: TyId) -> Result<String> {
        match self.hir.types.get(ty).clone() {
            Ty::Void => Ok("void".into()),
            Ty::Bool => Ok("_Bool".into()),
            Ty::Char => Ok("uint32_t".into()),
            Ty::Integer { signed, bits } => Ok(match bits {
                0 => {
                    if signed {
                        "intptr_t".into()
                    } else {
                        "uintptr_t".into()
                    }
                }
                128 => {
                    if signed {
                        "__int128".into()
                    } else {
                        "unsigned __int128".into()
                    }
                }
                _ => format!("{}int{bits}_t", if signed { "" } else { "u" }),
            }),
            Ty::Float { bits: 32 } => Ok("float".into()),
            Ty::Float { bits: 64 } => Ok("double".into()),
            Ty::Pointer { inner, constant } => self.pointer(ty, inner, constant),
            Ty::Reference { inner, mutable, .. } => self.pointer(ty, inner, !mutable),
            Ty::Named { definition, .. } => self.record(ty, definition),
            Ty::Array { inner, length } => self.array(ty, inner, length),
            _ => Err(self.failure("this type has no qualified C ABI representation")),
        }
    }

    fn pointer(&mut self, ty: TyId, inner: TyId, constant: bool) -> Result<String> {
        if !matches!(
            self.layouts.get(ty).map(|layout| &layout.kind),
            Some(layout::Kind::Pointer { words: 1 })
        ) {
            return Err(self.failure("fat references and pointers cannot cross the C ABI"));
        }
        let inner = if let Ty::Named { definition, .. } = self.hir.types.get(inner) {
            if !self.active.contains(&inner)
                && self
                    .layouts
                    .get(inner)
                    .is_some_and(|layout| layout.c_compatible)
            {
                self.name(inner)?
            } else {
                self.forward_name(inner, *definition)?
            }
        } else {
            self.name(inner)?
        };
        Ok(format!(
            "{}{} *",
            if constant { "const " } else { "" },
            inner
        ))
    }

    fn forward_name(&mut self, ty: TyId, definition: hir::DefId) -> Result<String> {
        let descriptor = self.descriptor(ty, 0)?;
        let name = format!(
            "__cavo_type_{}",
            sha256(descriptor.as_bytes())
                .to_string()
                .trim_start_matches("sha256:")
        );
        let union = self.hir.definitions[definition].kind == hir::DefinitionKind::Union;
        self.forward.entry(name.clone()).or_insert_with(|| {
            format!(
                "typedef {} {name} {name};",
                if union { "union" } else { "struct" }
            )
        });
        self.names.insert(ty, name.clone());
        Ok(name)
    }

    fn record(&mut self, ty: TyId, definition: hir::DefId) -> Result<String> {
        let layout = self
            .layouts
            .get(ty)
            .ok_or_else(|| self.failure("C aggregate layout is missing"))?
            .clone();
        if !layout.c_compatible {
            return Err(self.failure("C aggregate values require @repr(C) and compatible fields"));
        }
        let name = self.forward_name(ty, definition)?;
        if self.complete.contains(&name) {
            return Ok(name);
        }
        self.active.insert(ty);
        let (fields, union, packed) = match layout.kind {
            layout::Kind::Record { fields, packed } => (fields, false, packed),
            layout::Kind::Union { fields } => (fields, true, false),
            _ => {
                return Err(self.failure(
                    "tagged enums require an explicit repr(C) struct/union at a C boundary",
                ));
            }
        };
        let mut members = Vec::new();
        for field in &fields {
            members.push(format!("    {} f{};", self.name(field.ty)?, field.index));
        }
        let mut text = format!(
            "{} __attribute__(({}aligned({}))) {name} {{\n{}\n}};\n",
            if union { "union" } else { "struct" },
            if packed { "packed," } else { "" },
            layout.alignment,
            members.join("\n")
        );
        text.push_str(&format!("_Static_assert(sizeof({name}) == {}, \"Cavo C size mismatch\");\n_Static_assert(_Alignof({name}) == {}, \"Cavo C alignment mismatch\");\n", layout.size, layout.alignment));
        for field in &fields {
            text.push_str(&format!(
                "_Static_assert(offsetof({name}, f{}) == {}, \"Cavo C field offset mismatch\");\n",
                field.index, field.offset
            ));
        }
        self.definitions.push(text);
        self.complete.insert(name.clone());
        self.active.remove(&ty);
        Ok(name)
    }

    fn array(&mut self, ty: TyId, inner: TyId, length: u64) -> Result<String> {
        let descriptor = self.descriptor(ty, 0)?;
        let name = format!(
            "__cavo_array_{}",
            sha256(descriptor.as_bytes())
                .to_string()
                .trim_start_matches("sha256:")
        );
        if self.complete.contains(&name) {
            return Ok(name);
        }
        let element = self.name(inner)?;
        self.definitions
            .push(format!("typedef {element} {name}[{length}];"));
        self.complete.insert(name.clone());
        Ok(name)
    }

    fn descriptor(&self, ty: TyId, depth: usize) -> Result<String> {
        if depth > 128 {
            return Err(self.failure("C type descriptor exceeds its depth budget"));
        }
        Ok(match self.hir.types.get(ty) {
            Ty::Named {
                definition,
                arguments,
            } => {
                let mut parts = Vec::new();
                for argument in arguments {
                    match argument {
                        crate::types::GenericArg::Type(ty) => {
                            parts.push(self.descriptor(*ty, depth + 1)?)
                        }
                        crate::types::GenericArg::Const(value) => {
                            let value = self.hir.types.const_usize(*value).ok_or_else(|| {
                                self.failure("C ABI constant arguments must be normalized values")
                            })?;
                            parts.push(format!("const:{value}"))
                        }
                        crate::types::GenericArg::Lifetime(_) => {}
                        crate::types::GenericArg::Effect(_) => {
                            return Err(self.failure(
                                "C ABI declarations cannot carry effect generic arguments",
                            ));
                        }
                    }
                }
                format!(
                    "{}<{}>",
                    crate::external::interface::qualified(self.hir, self.symbols, *definition),
                    parts.join(",")
                )
            }
            Ty::Pointer { inner, constant } => {
                format!("ptr:{constant}:{}", self.descriptor(*inner, depth + 1)?)
            }
            Ty::Reference { inner, mutable, .. } => {
                format!("ref:{mutable}:{}", self.descriptor(*inner, depth + 1)?)
            }
            Ty::Array { inner, length } => {
                format!("array:{length}:{}", self.descriptor(*inner, depth + 1)?)
            }
            other => format!("{other:?}"),
        })
    }

    pub fn finish(self, reserved: &BTreeSet<&str>) -> (String, HashMap<TyId, String>) {
        let mut aliases = BTreeMap::<&str, BTreeSet<&str>>::new();
        for (ty, name) in &self.names {
            let Ty::Named { definition, .. } = self.hir.types.get(*ty) else {
                continue;
            };
            let alias = self.symbols.get(self.hir.definitions[*definition].name);
            if identifier(alias) && !reserved.contains(alias) {
                aliases.entry(alias).or_default().insert(name);
            }
        }
        let aliases = aliases
            .into_iter()
            .filter_map(|(alias, names)| {
                (names.len() == 1)
                    .then(|| format!("typedef {} {alias};", names.first().expect("one alias")))
            })
            .collect::<Vec<_>>();
        (
            self.forward
                .into_values()
                .chain(self.definitions)
                .chain(aliases)
                .collect::<Vec<_>>()
                .join("\n"),
            self.names,
        )
    }

    fn failure(&self, message: &str) -> Error {
        error(
            self.hir
                .definitions
                .first()
                .expect("C interface declaration")
                .span,
            message,
        )
    }
}
