use super::*;
use std::{collections::HashMap, ops::Range};

struct Node {
    leaves: Range<usize>,
    fields: Vec<usize>,
    variants: HashMap<hir::DefId, usize>,
    tag: Option<usize>,
    user_drop: bool,
}

pub(super) struct Paths {
    pub roots: Vec<usize>,
    nodes: Vec<Node>,
    enum_tags: Vec<usize>,
    pub leaves: usize,
    track_obligations: bool,
}

impl Paths {
    pub fn build(
        body: &Body,
        properties: &Properties,
        track_obligations: bool,
    ) -> Result<Self, InvariantError> {
        let mut paths = Self {
            roots: Vec::with_capacity(body.locals.len()),
            nodes: Vec::new(),
            enum_tags: Vec::new(),
            leaves: 0,
            track_obligations,
        };
        for local in &body.locals {
            let root = if matches!(
                local.kind,
                LocalKind::Address | LocalKind::ArrayIterator | LocalKind::TaskRegistry
            ) {
                paths.scalar(false)?
            } else {
                paths.add(local.ty, properties, 0)?
            };
            paths.roots.push(root);
        }
        Ok(paths)
    }

    fn node(&mut self, user_drop: bool) -> Result<usize, InvariantError> {
        require(self.nodes.len() < LIMIT, "owned move-path limit exceeded")?;
        let id = self.nodes.len();
        self.nodes.push(Node {
            leaves: self.leaves..self.leaves,
            fields: Vec::new(),
            variants: HashMap::new(),
            tag: None,
            user_drop,
        });
        Ok(id)
    }

    fn scalar(&mut self, user_drop: bool) -> Result<usize, InvariantError> {
        let id = self.node(user_drop)?;
        self.leaves += 1;
        self.nodes[id].leaves.end = self.leaves;
        Ok(id)
    }

    fn add(
        &mut self,
        ty: TyId,
        properties: &Properties,
        depth: usize,
    ) -> Result<usize, InvariantError> {
        require(depth < 128, "owned move-path depth limit exceeded")?;
        let id = self.node(properties.user_drop(ty))?;
        if properties.union(ty) {
            self.leaves += 1;
            self.nodes[id].leaves.end = self.leaves;
            self.nodes[id].fields = vec![id; properties.fields(ty).map_or(0, |f| f.len())];
            return Ok(id);
        }
        if let Some(variants) = properties.enum_variants(ty) {
            self.nodes[id].tag = Some(self.leaves);
            self.enum_tags.push(self.leaves);
            self.leaves += 1;
            for &variant in variants {
                let fields = properties
                    .variant_fields(ty, variant)
                    .ok_or_else(|| InvariantError::new("missing enum field type facts".into()))?;
                let payload = self.aggregate(fields, properties, depth + 1)?;
                self.nodes[id].variants.insert(variant, payload);
            }
        } else if let Some(fields) = properties.fields(ty) {
            for &field in fields {
                let child = self.add(field, properties, depth + 1)?;
                self.nodes[id].fields.push(child);
            }
        }
        self.finish(id);
        Ok(id)
    }

    fn aggregate(
        &mut self,
        fields: &[TyId],
        properties: &Properties,
        depth: usize,
    ) -> Result<usize, InvariantError> {
        let id = self.node(false)?;
        for &field in fields {
            let child = self.add(field, properties, depth)?;
            self.nodes[id].fields.push(child);
        }
        self.finish(id);
        Ok(id)
    }

    fn finish(&mut self, id: usize) {
        if self.nodes[id].leaves.start == self.leaves {
            self.leaves += 1;
        }
        self.nodes[id].leaves.end = self.leaves;
    }

    pub fn field(&self, node: usize, field: u32) -> Result<usize, InvariantError> {
        self.nodes[node]
            .fields
            .get(field as usize)
            .copied()
            .ok_or_else(|| InvariantError::new("field has no owned initialization path".into()))
    }
    pub fn variant(&self, node: usize, variant: hir::DefId) -> Result<usize, InvariantError> {
        self.nodes[node]
            .variants
            .get(&variant)
            .copied()
            .ok_or_else(|| InvariantError::new("variant has no owned initialization path".into()))
    }
    pub fn protected(&self, node: usize) -> bool {
        self.nodes[node].user_drop
    }
    pub fn contains_tag(&self, node: usize, tag: usize) -> bool {
        self.nodes[tag]
            .tag
            .is_some_and(|tag| self.nodes[node].leaves.contains(&tag))
    }
    pub fn expose_tags(&self, access: &Access, state: &mut State) {
        // A borrow can expose the tags within its referent. Borrowing a payload
        // field does not expose the enclosing enum's discriminant.
        let Some(node) = access.node else {
            return;
        };
        let leaves = &self.nodes[node].leaves;
        let start = self.enum_tags.partition_point(|&tag| tag < leaves.start);
        let end = self.enum_tags.partition_point(|&tag| tag < leaves.end);
        for &tag in &self.enum_tags[start..end] {
            state.exposed_tags.set(tag, true);
        }
    }
    pub fn tag_exposed(&self, node: usize, state: &State) -> bool {
        self.nodes[node]
            .tag
            .is_none_or(|tag| state.exposed_tags[tag])
    }
    pub fn max_root_width(&self) -> usize {
        self.roots
            .iter()
            .map(|&node| self.nodes[node].leaves.len())
            .max()
            .unwrap_or(1)
    }
    pub fn tag_initialized(&self, node: usize, state: &State) -> bool {
        self.nodes[node]
            .tag
            .is_some_and(|tag| state.init[tag] == Init::Yes)
    }
    pub fn initialized(&self, node: usize, state: &State) -> bool {
        self.nodes[node]
            .leaves
            .clone()
            .all(|index| state.init[index] == Init::Yes)
    }
    pub fn moved_at(&self, node: usize, state: &State) -> Option<MoveCause> {
        state
            .moves
            .range(self.nodes[node].leaves.clone())
            .filter_map(|(_, cause)| cause.as_ref())
            .copied()
            // One definitely moved field makes the whole value unavailable.
            // Prefer its witness over a merely possible move of another field.
            .min_by_key(|cause| {
                (
                    cause.certainty != MoveCertainty::Definite,
                    span_key(cause.span),
                )
            })
    }
    pub fn tag_move(&self, node: usize, state: &State) -> Option<MoveCause> {
        state.moves[self.nodes[node].tag?]
    }
    pub fn moved(&self, access: &Access, state: &mut State, span: Span) {
        let Some(node) = access.node else {
            return;
        };
        let cause = MoveCause {
            span,
            certainty: if access.indexed {
                MoveCertainty::Possible
            } else {
                MoveCertainty::Definite
            },
        };
        state
            .moves
            .set_range(self.nodes[node].leaves.clone(), Some(cause));
    }
    pub fn may_live(&self, node: usize, state: &State) -> bool {
        state
            .init
            .range(self.nodes[node].leaves.clone())
            .any(|(_, init)| *init != Init::No)
    }
    pub fn may_hold_obligation(&self, node: usize, state: &State) -> bool {
        state
            .obligation_live
            .range(self.nodes[node].leaves.clone())
            .any(|(_, &live)| live)
    }
    pub fn clear_obligation_node(&self, node: usize, state: &mut State) {
        state
            .obligation_live
            .set_range(self.nodes[node].leaves.clone(), false);
    }
    pub fn keep_only_variant_obligation(&self, node: usize, active: hir::DefId, state: &mut State) {
        for (&variant, &variant_node) in &self.nodes[node].variants {
            if variant != active {
                self.clear_obligation_node(variant_node, state);
            }
        }
    }
    pub fn exclude_variant_obligation(&self, node: usize, excluded: hir::DefId, state: &mut State) {
        if let Some(&variant_node) = self.nodes[node].variants.get(&excluded) {
            self.clear_obligation_node(variant_node, state);
        }
    }
    pub fn restore_obligation_from_init(&self, node: usize, state: &mut State) {
        for index in self.nodes[node].leaves.clone() {
            if state.init[index] != Init::No {
                state.obligation_live.set(index, true);
            }
        }
    }
    pub fn set(&self, access: &Access, state: &mut State, init: Init) {
        let Some(node) = access.node else {
            return;
        };
        let leaves = self.nodes[node].leaves.clone();
        if !access.indexed {
            state.init.set_range(leaves.clone(), init);
            if self.track_obligations {
                state
                    .obligation_live
                    .set_range(leaves.clone(), init != Init::No);
            }
            state.moves.set_range(leaves, None);
            return;
        }
        for index in leaves {
            let current = match (state.init[index], init) {
                (Init::Yes, Init::Yes) => Init::Yes,
                (Init::No, Init::No) => Init::No,
                _ => Init::Maybe,
            };
            state.init.set(index, current);
            if self.track_obligations {
                state.obligation_live.set(index, current != Init::No);
            }
            // A weak indexed write cannot restore another element's value
            // or erase its move witness.
            if current == Init::Yes {
                state.moves.set(index, None);
            }
        }
    }
}
