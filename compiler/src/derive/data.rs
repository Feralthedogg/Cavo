use super::{build::Builder, *};

pub(super) struct Data {
    pub name: Name,
    pub generics: Vec<GenericParam>,
    pub predicates: Vec<WherePredicate>,
    pub shape: Shape,
}
pub(super) enum Shape {
    Record(Vec<(Name, TypeId)>),
    Enum(Vec<(Name, Payload)>),
}
pub(super) enum Payload {
    Unit,
    Positional(Vec<TypeId>),
    Named(Vec<(Name, TypeId)>),
}

pub(super) fn expand_marker(
    ast: &mut Ast,
    symbols: &mut Interner,
    id: ItemId,
    kind: DerivedTrait,
    origin: Span,
    diagnostics: &mut Vec<Diagnostic>,
) -> Option<ItemId> {
    let mut data = Data::describe(ast, id, origin, diagnostics)?;
    let mut builder = Builder {
        ast,
        symbols,
        origin,
    };
    let trait_type = builder.path_type(&["std", "prelude", kind.name()], Vec::new());
    data.constrain_fields(trait_type, origin);
    let target = builder.target(data.name, &data.generics);
    Some(builder.implementation(
        data.generics,
        target,
        trait_type,
        Vec::new(),
        data.predicates,
    ))
}

impl Data {
    pub fn describe(
        ast: &Ast,
        id: ItemId,
        origin: Span,
        diagnostics: &mut Vec<Diagnostic>,
    ) -> Option<Self> {
        let item = ast.item(id);
        let (generics, shape) = match &item.kind {
            ItemKind::Record {
                union: false,
                generics,
                fields,
                ..
            } => (
                generics.clone(),
                Shape::Record(fields.iter().map(|f| (f.name, f.ty)).collect()),
            ),
            ItemKind::Enum { generics, variants } => (
                generics.clone(),
                Shape::Enum(
                    variants
                        .iter()
                        .map(|v| {
                            let payload = if let Some(fields) = &v.named_fields {
                                Payload::Named(fields.iter().map(|f| (f.name, f.ty)).collect())
                            } else if v.fields.is_empty() {
                                Payload::Unit
                            } else {
                                Payload::Positional(v.fields.clone())
                            };
                            (v.name, payload)
                        })
                        .collect(),
                ),
            ),
            _ => {
                report(
                    diagnostics,
                    Diagnostic::error(
                        "E-DERIVE-TARGET",
                        "this derive requires a struct or enum",
                        origin,
                    ),
                );
                return None;
            }
        };
        Some(Self {
            name: item.name?,
            generics,
            predicates: item.where_clause.clone(),
            shape,
        })
    }

    pub fn constrain_fields(&mut self, trait_type: TypeId, origin: Span) {
        let mut add = |ty| {
            self.predicates.push(WherePredicate {
                subject: WhereSubject::Type(ty),
                bounds: vec![WhereBound::Type(trait_type)],
                span: origin,
            })
        };
        match &self.shape {
            Shape::Record(fields) => {
                for (_, ty) in fields {
                    add(*ty);
                }
            }
            Shape::Enum(variants) => {
                for (_, payload) in variants {
                    payload.visit_types(&mut add);
                }
            }
        }
    }
}

impl Payload {
    fn visit_types(&self, visit: &mut impl FnMut(TypeId)) {
        match self {
            Self::Unit => {}
            Self::Positional(fields) => {
                for ty in fields {
                    visit(*ty);
                }
            }
            Self::Named(fields) => {
                for (_, ty) in fields {
                    visit(*ty);
                }
            }
        }
    }

    pub fn bindings(
        &self,
        b: &mut Builder<'_>,
        owner: Name,
        variant: Name,
        prefix: &str,
    ) -> (Pattern, Vec<Name>) {
        let count = match self {
            Self::Unit => 0,
            Self::Positional(fields) => fields.len(),
            Self::Named(fields) => fields.len(),
        };
        let bindings: Vec<_> = (0..count)
            .map(|index| b.name(&format!("__cavo_{prefix}_{index}")))
            .collect();
        let fields: Vec<_> = bindings
            .iter()
            .map(|name| Pattern {
                kind: PatternKind::Ref {
                    name: *name,
                    mutable: false,
                },
                span: b.origin,
            })
            .collect();
        let path = vec![owner, variant];
        let kind = match self {
            Self::Named(names) => PatternKind::Record {
                path,
                contextual: false,
                fields: names
                    .iter()
                    .zip(fields)
                    .map(|((name, _), value)| (*name, value))
                    .collect(),
                rest: false,
            },
            _ => PatternKind::Path {
                path,
                fields: (!fields.is_empty()).then_some(fields),
            },
        };
        (
            Pattern {
                kind,
                span: b.origin,
            },
            bindings,
        )
    }
}
