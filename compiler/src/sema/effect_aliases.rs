use super::*;
use crate::{
    ctfe,
    mir::effects::Effect,
    types::{EffectRow, EffectTerm, GenericParamKind},
};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Copy)]
pub(super) enum EffectName {
    Builtin(Effect),
    Parameter(EffectTerm),
    Alias(DefId),
}

struct Alias {
    definition: DefId,
    span: Span,
    fixed: BTreeSet<Effect>,
    dependencies: Vec<(usize, Span)>,
    valid: bool,
}

impl Context<'_> {
    pub(super) fn resolve_effect_aliases(&mut self) -> bool {
        let declarations: Vec<_> = self
            .ast
            .items
            .iter()
            .zip(&self.item_definitions)
            .filter_map(|(item, &definition)| match &item.kind {
                ItemKind::EffectAlias(paths) => Some((definition?, item.span, paths.as_slice())),
                _ => None,
            })
            .collect();
        if declarations.is_empty() {
            return true;
        }
        let indices: BTreeMap<_, _> = declarations
            .iter()
            .enumerate()
            .map(|(index, &(definition, _, _))| (definition, index))
            .collect();
        let aliases: Vec<_> = declarations
            .into_iter()
            .map(|(definition, span, paths)| {
                self.read_effect_alias(definition, span, paths, &indices)
            })
            .collect();
        self.expand_effect_aliases(&aliases)
    }

    fn read_effect_alias(
        &mut self,
        definition: DefId,
        span: Span,
        paths: &[Vec<Name>],
        indices: &BTreeMap<DefId, usize>,
    ) -> Alias {
        let declared = self.definition(definition);
        let module = declared.module;
        let mut alias = Alias {
            definition,
            span,
            fixed: BTreeSet::new(),
            dependencies: Vec::new(),
            valid: true,
        };
        if Effect::named(self.symbols.get(declared.name)).is_some() {
            self.error(
                "E-EFFECT-DECL",
                "an effect alias cannot redeclare a builtin effect",
                declared.span,
            );
            alias.valid = false;
        }
        for path in paths {
            match self.effect_name(module, None, path) {
                Ok(EffectName::Builtin(effect)) => {
                    alias.fixed.insert(effect);
                }
                Ok(EffectName::Alias(target)) => {
                    alias
                        .dependencies
                        .push((indices[&target], effect_path_span(path)));
                }
                Ok(EffectName::Parameter(_)) => unreachable!("an alias has no generic parameters"),
                Err(error) => {
                    self.error(error.code, error.message, error.span);
                    alias.valid = false;
                }
            }
        }
        alias
    }

    fn expand_effect_aliases(&mut self, aliases: &[Alias]) -> bool {
        let edges: Vec<_> = aliases
            .iter()
            .map(|alias| {
                alias
                    .dependencies
                    .iter()
                    .map(|&(target, _)| target)
                    .collect()
            })
            .collect();
        let mut complete = true;
        for component in crate::graph::components(&edges) {
            let index = component[0];
            if component.len() > 1 || edges[index].contains(&index) {
                report(self.diagnostics, alias_cycle(aliases, &component, self));
                complete = false;
                continue;
            }
            let alias = &aliases[index];
            // Dependencies precede their users. A rejected dependency never
            // contributes an empty row to a later alias.
            let Some(fixed) = self.closed_alias(alias, aliases) else {
                complete = false;
                continue;
            };
            if let Some(edits) = &mut self.program.modular.interface_effects {
                edits.alias(
                    alias.span,
                    &self.program.definitions[alias.definition],
                    &fixed,
                    self.symbols,
                );
            }
            // Namespace-only definitions carry the void sentinel. Their
            // effect row lives in the alias table, outside the value types.
            self.program.definitions[alias.definition].ty = TyId::VOID;
            self.program
                .modular
                .effect_aliases
                .insert(alias.definition, fixed);
        }
        complete
    }

    fn closed_alias(&self, alias: &Alias, aliases: &[Alias]) -> Option<BTreeSet<Effect>> {
        if !alias.valid {
            return None;
        }
        let mut fixed = alias.fixed.clone();
        for &(target, _) in &alias.dependencies {
            fixed.extend(
                self.program
                    .modular
                    .effect_aliases
                    .get(&aliases[target].definition)?,
            );
        }
        Some(fixed)
    }

    pub(super) fn add_effect_name(
        &self,
        row: &mut EffectRow,
        owner: DefId,
        path: &[Name],
    ) -> Result<EffectName, ctfe::Error> {
        let name = self.effect_name(self.definition(owner).module, Some(owner), path)?;
        match name {
            EffectName::Builtin(effect) => {
                row.fixed.insert(effect);
            }
            EffectName::Parameter(term) => {
                row.terms.insert(term);
            }
            EffectName::Alias(alias) => {
                let Some(fixed) = self.program.modular.effect_aliases.get(&alias) else {
                    return Err(ctfe::Error::new(
                        "E-EFFECT-DECL",
                        "this effect alias has no valid expansion",
                        effect_path_span(path),
                    ));
                };
                row.fixed.extend(fixed);
            }
        }
        Ok(name)
    }

    fn effect_name(
        &self,
        module: ModuleId,
        owner: Option<DefId>,
        path: &[Name],
    ) -> Result<EffectName, ctfe::Error> {
        if let [name] = path {
            if let Some(owner) = owner
                && let Some(index) = self
                    .program
                    .types
                    .generic_parameters(owner)
                    .iter()
                    .position(|&(symbol, kind)| {
                        symbol == name.symbol && kind == GenericParamKind::Effect
                    })
            {
                return Ok(EffectName::Parameter(EffectTerm::Parameter {
                    owner,
                    index: index as u32,
                }));
            }
            if let Some(effect) = Effect::named(self.symbols.get(name.symbol)) {
                return Ok(EffectName::Builtin(effect));
            }
        }
        let target = if path.len() == 1 {
            self.lookup(module, path)
        } else {
            self.qualified_module(module, &path[..path.len() - 1])
                .and_then(|target| {
                    self.names[target.0 as usize]
                        .get(&path.last()?.symbol)
                        .copied()
                })
        };
        let problem = match target {
            None => "unknown effect name",
            Some(target) => {
                let declaration = self.definition(target);
                if !self.visible(declaration.visibility, declaration.module, module) {
                    "effect name is private"
                } else if declaration.kind != D::EffectAlias {
                    "expected an effect alias"
                } else {
                    return Ok(EffectName::Alias(target));
                }
            }
        };
        Err(ctfe::Error::new(
            "E-EFFECT-DECL",
            format!("{problem}: `{}`", self.path_name(path)),
            effect_path_span(path),
        ))
    }
}

pub(super) fn effect_path_span(path: &[Name]) -> Span {
    path[0]
        .span
        .join(path.last().expect("nonempty effect path").span)
}

fn alias_cycle(aliases: &[Alias], component: &[usize], context: &Context<'_>) -> Diagnostic {
    let mut path = Vec::new();
    let mut visited = HashMap::new();
    let mut index = component[0];
    let repeat = loop {
        if let Some(previous) = visited.insert(index, path.len()) {
            break previous;
        }
        let &(target, span) = aliases[index]
            .dependencies
            .iter()
            .find(|(target, _)| component.binary_search(target).is_ok())
            .expect("each cyclic component member has an internal reference");
        path.push((index, span));
        index = target;
    };
    let reference = path.last().expect("cyclic alias reference").1;
    let mut diagnostic = Diagnostic::error(
        "E-EFFECT-ALIAS-CYCLE",
        "effect aliases form a cycle",
        reference,
    )
    .primary_label("this reference closes the cycle");
    for &(index, span) in &path[repeat..path.len() - 1] {
        let name = context
            .symbols
            .get(context.definition(aliases[index].definition).name);
        if diagnostic.labels.len() == 8 {
            return diagnostic.note("additional references in the cycle are omitted");
        }
        diagnostic = diagnostic.label(span, format!("`{name}` depends on this alias"));
    }
    diagnostic
}
