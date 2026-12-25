use alloc::collections::BTreeSet;
use alloc::vec;
use alloc::vec::Vec;
use core::ops::Range;

use super::copies::Copies;
use super::fail::{Code, Fail};
use super::layer::Layer;
use super::source::{Source, hash_nat};
use super::table::{Interner, Memo, hash2, index, pair, split};
use crate::level::{Level, LevelArena, LevelId, NameId};
use crate::nat::Nat;

pub(super) const SCRATCH: u32 = 1 << 31;
const FAR: u32 = 1 << 31;
const UNSET: u32 = u32::MAX;
const APP: u64 = 4;
const SIZE_BITS: u32 = 8;
pub(super) const SIZE_MAX: u32 = (1 << SIZE_BITS) - 1;
const SHARED: u32 = 1 << 31;
const SEEN: u32 = 1 << 30;
const FLAGS: u32 = SHARED | SEEN;

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub struct TermId(pub(super) u32);

impl TermId {
    #[must_use]
    pub const fn is_base(self) -> bool {
        self.0 & SCRATCH == 0
    }

    #[must_use]
    #[inline]
    pub fn scratch_index(self) -> Option<usize> {
        if self.is_base() {
            None
        } else {
            Some(index(self.0 ^ SCRATCH))
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Node {
    BVar(u32),
    FVar {
        id: u32,
        level: u32,
    },
    Sort(LevelId),
    Const {
        name: NameId,
        levels: u32,
    },
    App(TermId, TermId),
    Lam(TermId, TermId),
    Pi(TermId, TermId),
    Let(TermId, TermId, TermId),
    Nat(u32),
    Str(u32),
    Bytes(u32),
    Proj {
        name: NameId,
        idx: u32,
        value: TermId,
    },
}

const _: () = assert!(core::mem::size_of::<Node>() <= 16);

#[derive(Clone, Copy, Debug)]
pub struct Term {
    pub node: Node,
    pub mask: u32,
    range: u32,
    shape: u32,
    depth: u32,
}

const INVALID: Term = Term {
    node: Node::BVar(u32::MAX),
    mask: FAR,
    range: u32::MAX,
    shape: 0,
    depth: 0,
};

impl Term {
    #[must_use]
    pub const fn params(&self) -> u32 {
        self.shape.wrapping_shr(SIZE_BITS)
    }

    #[must_use]
    pub const fn size(&self) -> u32 {
        self.shape & SIZE_MAX
    }

    #[must_use]
    pub const fn closed(&self) -> bool {
        self.range == 0
    }

    #[must_use]
    pub const fn has_local(&self) -> bool {
        self.level() != 0
    }

    #[must_use]
    pub const fn level(&self) -> u32 {
        self.depth & !FLAGS
    }

    #[must_use]
    pub const fn range(&self) -> u32 {
        self.range
    }

    #[must_use]
    pub const fn shared(&self) -> bool {
        self.depth & SHARED != 0
    }

    pub(super) const fn refer(&mut self) {
        self.depth |= SEEN | (self.depth & SEEN).wrapping_shl(1);
    }

    #[must_use]
    pub const fn uses_far(&self) -> bool {
        self.mask & FAR != 0
    }

    #[must_use]
    pub const fn uses(&self, idx: u32) -> bool {
        if idx >= 31 {
            self.range > idx
        } else {
            self.mask.wrapping_shr(idx) & 1 != 0
        }
    }
}

fn hash_node(node: Node) -> u32 {
    let (tag, a, b, c) = match node {
        Node::BVar(i) => (0, i, 0, 0),
        Node::FVar { id, .. } => (1, id, 0, 0),
        Node::Sort(l) => (2, l.0, 0, 0),
        Node::Const { name, levels } => (3, name.0, levels, 0),
        Node::App(f, x) => return hash2(pair(f.0, x.0), APP),
        Node::Lam(t, b) => (5, t.0, b.0, 0),
        Node::Pi(t, b) => (6, t.0, b.0, 0),
        Node::Let(t, v, b) => (7, t.0, v.0, b.0),
        Node::Nat(i) => (8, i, 0, 0),
        Node::Str(i) => (9, i, 0, 0),
        Node::Bytes(i) => (12, i, 0, 0),
        Node::Proj { name, idx, value } => (10, name.0, value.0, idx),
    };
    hash2(pair(a, b), pair(c, tag))
}

#[derive(Clone, Debug)]
pub struct Meta<'a> {
    lists: Layer<'a, LevelId>,
    below_params: &'a [u32],
    list_params: Vec<u32>,
    sets: Layer<'a, NameId>,
    unions: Memo,
    payload: usize,
    max_payload: usize,
    max_nodes: usize,
}

impl Meta<'static> {
    #[must_use]
    pub fn new(max_nodes: usize, max_payload: usize) -> Self {
        Self {
            lists: Layer::new(),
            below_params: &[],
            list_params: vec![0],
            sets: Layer::new(),
            unions: Memo::new(1 << 16, true),
            payload: 0,
            max_payload,
            max_nodes,
        }
    }
}

impl<'a> Meta<'a> {
    #[must_use]
    pub fn over(below: &'a Meta<'static>, caches: bool) -> Self {
        Self {
            lists: Layer::over(&below.lists),
            below_params: &below.list_params,
            list_params: Vec::new(),
            sets: Layer::over(&below.sets),
            unions: Memo::new(1 << 16, caches),
            payload: 0,
            max_payload: below.max_payload,
            max_nodes: below.max_nodes,
        }
    }

    fn forget(&mut self) {
        self.lists.forget();
        self.list_params.clear();
        self.sets.forget();
        self.unions.clear();
        self.payload = 0;
    }

    pub(super) fn charge(&mut self, bytes: usize) -> Result<(), Code> {
        let payload = self.payload.checked_add(bytes).ok_or(Fail::Nodes)?;
        if payload > self.max_payload {
            return Err(Fail::Nodes.into());
        }
        self.payload = payload;
        Ok(())
    }

    #[inline]
    pub(super) fn levels(&self, id: u32) -> &[LevelId] {
        self.lists.get(id).unwrap_or_default()
    }

    pub(super) const fn lists_len(&self) -> usize {
        self.lists.len()
    }

    #[must_use]
    pub fn params_declared(&self, term: &Term, declared: &[NameId]) -> bool {
        self.sets.get(term.params()).is_some_and(|set| {
            let declared: BTreeSet<_> = if set.is_empty() {
                BTreeSet::new()
            } else {
                declared.iter().collect()
            };
            set.iter().all(|name| declared.contains(name))
        })
    }

    pub fn level_list(&mut self, levels: &[LevelId]) -> Result<u32, Code> {
        if let Some(id) = self.lists.find(levels) {
            return Ok(id);
        }
        self.charge(levels.len().saturating_mul(4).saturating_add(24))?;
        let id = admit(self.lists.len(), self.max_nodes)?;
        self.lists.add(id, levels.to_vec());
        Ok(id)
    }

    fn param_set(&mut self, set: Vec<NameId>) -> Result<u32, Code> {
        if let Some(id) = self.sets.find(&set) {
            return Ok(id);
        }
        self.charge(set.len().saturating_mul(4).saturating_add(24))?;
        let id = admit(self.sets.len(), self.max_nodes)?;
        if id > u32::MAX.wrapping_shr(SIZE_BITS) {
            return Err(Fail::Nodes.into());
        }
        self.sets.add(id, set);
        Ok(id)
    }

    pub(super) fn union(&mut self, a: u32, b: u32) -> Result<u32, Code> {
        if a == b || b == 0 {
            return Ok(a);
        }
        if a == 0 {
            return Ok(b);
        }
        let key = pair(a, b);
        if let Some(known) = self.unions.get(key) {
            return Ok(split(known).1);
        }
        let mut set = self.sets.get(a).ok_or(Fail::Invalid)?.to_vec();
        set.extend(self.sets.get(b).ok_or(Fail::Invalid)?);
        set.sort_unstable();
        set.dedup();
        let id = self.param_set(set)?;
        self.unions.set(key, pair(0, id));
        Ok(id)
    }

    fn level_params(&mut self, arena: &LevelArena, level: LevelId) -> Result<u32, Code> {
        let mut todo = vec![level];
        let mut seen = BTreeSet::new();
        let mut set = Vec::new();
        while let Some(at) = todo.pop() {
            if !seen.insert(at) {
                continue;
            }
            match arena.get(at).ok_or(Fail::Invalid)? {
                Level::Zero => {}
                Level::Succ(inner) => todo.push(inner),
                Level::Max(a, b) | Level::IMax(a, b) => todo.extend([a, b]),
                Level::Param(name) => set.push(name),
            }
        }
        set.sort_unstable();
        set.dedup();
        self.param_set(set)
    }

    fn params_of(&mut self, arena: &LevelArena, list: u32) -> Result<u32, Code> {
        let own = index(list).checked_sub(self.lists.start());
        let known = own.map_or_else(
            || self.below_params.get(index(list)),
            |at| self.list_params.get(at),
        );
        if let Some(&known) = known
            && known != UNSET
        {
            return Ok(known);
        }
        if index(list) >= self.lists.len() {
            return Err(Fail::Invalid.into());
        }
        let mut params = 0;
        for at in 0..self.levels(list).len() {
            let level = *self.levels(list).get(at).ok_or(Fail::Invalid)?;
            let next = self.level_params(arena, level)?;
            params = self.union(params, next)?;
        }
        if let Some(at) = own {
            if self.list_params.len() <= at {
                self.list_params.resize(at.saturating_add(1), UNSET);
            }
            *self.list_params.get_mut(at).ok_or(Fail::Invalid)? = params;
        }
        Ok(params)
    }

    pub fn describe(
        &mut self,
        arena: &LevelArena,
        node: Node,
        look: impl Fn(TermId) -> Option<Term>,
    ) -> Result<Term, Code> {
        let params = match node {
            Node::Sort(level) => self.level_params(arena, level)?,
            Node::Const { levels, .. } => self.params_of(arena, levels)?,
            _ => return self.shape(node, look),
        };
        Ok(Term {
            node,
            mask: 0,
            range: 0,
            shape: params.wrapping_shl(SIZE_BITS) | 1,
            depth: 0,
        })
    }

    pub fn shape(
        &mut self,
        node: Node,
        look: impl Fn(TermId) -> Option<Term>,
    ) -> Result<Term, Code> {
        let leaf = Term {
            node,
            mask: 0,
            range: 0,
            shape: 1,
            depth: 0,
        };
        let of = |at| look(at).ok_or(Fail::Invalid);
        Ok(match node {
            Node::BVar(idx) => Term {
                mask: 1_u32.wrapping_shl(idx.min(31)),
                range: idx.checked_add(1).ok_or(Fail::Nodes)?,
                ..leaf
            },
            Node::FVar { level, .. } => Term {
                depth: if level & FLAGS == 0 {
                    level
                } else {
                    return Err(Fail::Nodes.into());
                },
                ..leaf
            },
            Node::Sort(_) | Node::Const { .. } => return Err(Fail::Invalid.into()),
            Node::App(f, x) => self.join(node, &of(f)?, &of(x)?, false)?,
            Node::Lam(ty, body) | Node::Pi(ty, body) => {
                self.join(node, &of(ty)?, &of(body)?, true)?
            }
            Node::Let(ty, value, body) => {
                let ty = of(ty)?;
                let first = self.join(node, &ty, &of(value)?, false)?;
                let second = self.join(node, &ty, &of(body)?, true)?;
                Term {
                    node,
                    mask: first.mask | second.mask,
                    range: first.range.max(second.range),
                    shape: self.joined(&first, &second)?,
                    depth: deeper(first.depth, second.depth),
                }
            }
            Node::Nat(_) | Node::Str(_) | Node::Bytes(_) => leaf,
            Node::Proj { value, .. } => {
                let info = of(value)?;
                Term {
                    node,
                    depth: info.level(),
                    ..info
                }
            }
        })
    }

    fn joined(&mut self, first: &Term, second: &Term) -> Result<u32, Code> {
        let params = self.union(first.params(), second.params())?;
        let size = first
            .size()
            .wrapping_add(second.size())
            .wrapping_add(1)
            .min(SIZE_MAX);
        Ok(params.wrapping_shl(SIZE_BITS) | size)
    }

    pub(super) fn join(
        &mut self,
        node: Node,
        first: &Term,
        second: &Term,
        binds: bool,
    ) -> Result<Term, Code> {
        let (mask, range) = if binds {
            (
                second.mask.wrapping_shr(1) | (second.mask & FAR),
                second.range.saturating_sub(1),
            )
        } else {
            (second.mask, second.range)
        };
        let range = first.range.max(range);
        let mask = first.mask | mask;
        Ok(Term {
            node,
            mask: if range <= 31 { mask & !FAR } else { mask },
            range,
            shape: self.joined(first, second)?,
            depth: deeper(first.depth, second.depth),
        })
    }

    #[inline]
    pub(super) fn applied(&mut self, base: &mut [Term], f: u32, x: u32) -> Option<Term> {
        let function = base.get_mut(index(f))?;
        function.refer();
        let (mask, range, shape) = (function.mask, function.range, function.shape);
        let arg = base.get_mut(index(x))?;
        arg.refer();
        let (mask, range) = (mask | arg.mask, range.max(arg.range));
        let shape = if (shape ^ arg.shape) <= SIZE_MAX || arg.params() == 0 {
            grown(shape, arg.size())
        } else {
            let params = self.union(shape.wrapping_shr(SIZE_BITS), arg.params());
            grown(
                params.ok()?.wrapping_shl(SIZE_BITS) | shape & SIZE_MAX,
                arg.size(),
            )
        };
        Some(Term {
            node: Node::App(TermId(f), TermId(x)),
            mask,
            range,
            shape,
            depth: 0,
        })
    }
}

#[derive(Clone, Debug)]
pub struct Terms<'a> {
    source: &'a Source,
    pub(super) base: &'a [Term],
    copies: Copies,
    meta: Meta<'a>,
    scratch: Vec<Term>,
    known_scratch: Interner,
    fresh_nats: Vec<Nat>,
    known_fresh_nats: Interner,
    fresh_payload: usize,
    max_scratch: usize,
}

impl<'a> Terms<'a> {
    #[must_use]
    pub fn new(source: &'a Source, max_scratch: u32, caches: bool) -> Self {
        Self {
            source,
            base: source.base(),
            copies: Copies::new(source.base_len()),
            meta: Meta::over(source.meta(), caches),
            scratch: Vec::new(),
            known_scratch: Interner::new(),
            fresh_nats: Vec::new(),
            known_fresh_nats: Interner::new(),
            fresh_payload: 0,
            max_scratch: index(max_scratch.min(SCRATCH - 1)),
        }
    }

    #[must_use]
    pub const fn scratch_len(&self) -> usize {
        self.scratch
            .len()
            .saturating_add(self.fresh_payload.wrapping_shr(4))
    }

    #[inline]
    pub fn first_copy(&mut self, term: TermId, info: &Term) -> TermId {
        if info.closed() {
            return term;
        }
        self.copies.first(self.base, term)
    }

    #[inline]
    pub(super) fn shared(&self, term: TermId, info: &Term) -> bool {
        info.shared() || self.copies.copied(term)
    }

    pub fn note_copies(&mut self, range: Range<usize>) {
        self.copies.note(self.base, range);
    }

    pub fn clear_scratch(&mut self) {
        self.scratch.clear();
        self.known_scratch.clear();
        self.fresh_nats.clear();
        self.known_fresh_nats.clear();
        self.fresh_payload = 0;
    }

    pub fn forget(&mut self) {
        self.clear_scratch();
        self.meta.forget();
    }

    pub(super) fn known(&self, id: TermId) -> Option<&Term> {
        find(self.base, &self.scratch, id)
    }

    pub(super) fn has_levels(&self, id: u32) -> bool {
        index(id) < self.meta.lists_len()
    }

    #[inline]
    pub(super) fn get(&self, id: TermId) -> &Term {
        if let Some(found) = self.base.get(index(id.0)) {
            return found;
        }
        if let Some(at) = id.scratch_index()
            && let Some(found) = self.scratch.get(at)
        {
            return found;
        }
        &INVALID
    }

    #[inline]
    pub(super) fn node(&self, id: TermId) -> Node {
        self.get(id).node
    }

    #[inline]
    pub(super) fn levels(&self, id: u32) -> &[LevelId] {
        self.meta.levels(id)
    }

    #[must_use]
    pub fn nat_value(&self, id: u32) -> Option<&Nat> {
        if id & SCRATCH == 0 {
            self.source.nat_value(id)
        } else {
            self.fresh_nats.get(index(id ^ SCRATCH))
        }
    }

    #[must_use]
    pub fn text(&self, id: u32) -> Option<&str> {
        self.source.text(id)
    }

    #[must_use]
    pub fn params_declared(&self, id: TermId, declared: &[NameId]) -> bool {
        self.known(id)
            .is_some_and(|term| self.meta.params_declared(term, declared))
    }

    pub fn level_list(&mut self, levels: &[LevelId]) -> Result<u32, Code> {
        self.meta.level_list(levels)
    }

    #[inline]
    pub fn app(&mut self, f: TermId, x: TermId) -> Result<TermId, Code> {
        let hash = hash2(pair(f.0, x.0), APP);
        let found = self
            .known_scratch
            .find(hash, |id| self.is_app(TermId(id | SCRATCH), f, x))
            .map(|id| id | SCRATCH);
        found.map_or_else(|| self.new_app(hash, f, x), |id| Ok(TermId(id)))
    }

    #[inline]
    fn is_app(&self, id: TermId, f: TermId, x: TermId) -> bool {
        matches!(self.get(id).node, Node::App(g, y) if g == f && y == x)
    }

    #[inline(never)]
    fn new_app(&mut self, hash: u32, f: TermId, x: TermId) -> Result<TermId, Code> {
        let first = *self.known(f).ok_or(Fail::Invalid)?;
        let second = *self.known(x).ok_or(Fail::Invalid)?;
        let term = self.meta.join(Node::App(f, x), &first, &second, false)?;
        self.insert(hash, term)
    }

    fn insert(&mut self, hash: u32, term: Term) -> Result<TermId, Code> {
        let term = Term {
            depth: term.depth | SHARED,
            ..term
        };
        let id = admit(self.scratch.len(), self.max_scratch)?;
        self.scratch.push(term);
        self.known_scratch.add(hash, id);
        Ok(TermId(id | SCRATCH))
    }

    pub fn make(&mut self, arena: &LevelArena, node: Node) -> Result<TermId, Code> {
        let hash = hash_node(node);
        if let Some(id) = self
            .known_scratch
            .find(hash, |id| self.node(TermId(id | SCRATCH)) == node)
        {
            return Ok(TermId(id | SCRATCH));
        }
        match node {
            Node::Nat(id) => self.nat_value(id).map(|_| ()).ok_or(Fail::Invalid)?,
            Node::Str(id) | Node::Bytes(id) => self.text(id).map(|_| ()).ok_or(Fail::Invalid)?,
            _ => {}
        }
        let (base, scratch) = (self.base, &self.scratch);
        let look = |id| find(base, scratch, id).copied();
        let term = self.meta.describe(arena, node, look)?;
        self.insert(hash, term)
    }

    pub fn nat(&mut self, value: Nat) -> Result<u32, Code> {
        let hash = hash_nat(&value);
        if let Some(id) = self.source.find_nat(hash, &value) {
            return Ok(id);
        }
        if let Some(id) = self
            .known_fresh_nats
            .find(hash, |id| self.fresh_nats.get(index(id)) == Some(&value))
        {
            return Ok(id | SCRATCH);
        }
        let bytes = value.as_limbs().len().saturating_mul(8);
        self.fresh_payload = self.fresh_payload.saturating_add(bytes);
        if self.fresh_payload > self.meta.max_payload {
            return Err(Fail::Nodes.into());
        }
        let id = admit(self.fresh_nats.len(), self.max_scratch)?;
        self.fresh_nats.push(value);
        self.known_fresh_nats.add(hash, id);
        Ok(id | SCRATCH)
    }
}

fn find<'t>(base: &'t [Term], scratch: &'t [Term], id: TermId) -> Option<&'t Term> {
    base.get(index(id.0))
        .or_else(|| scratch.get(id.scratch_index()?))
}

#[inline]
const fn grown(shape: u32, more: u32) -> u32 {
    let next = shape.wrapping_add(more).wrapping_add(1);
    if (next ^ shape) <= SIZE_MAX {
        next
    } else {
        shape | SIZE_MAX
    }
}

pub(super) fn admit(len: usize, cap: usize) -> Result<u32, Code> {
    if len >= cap {
        return Err(Fail::Nodes.into());
    }
    u32::try_from(len).map_err(|_| Fail::Nodes.into())
}

const fn deeper(a: u32, b: u32) -> u32 {
    let (left, right) = (a & !FLAGS, b & !FLAGS);
    if left > right { left } else { right }
}
