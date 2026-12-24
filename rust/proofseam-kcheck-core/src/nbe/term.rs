use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;

use super::copies::{Copies, Pair};
use super::fail::{Code, Fail};
use super::source::Binding;
use super::table::{Interner, Memo, hash1, hash2, index, pair, split};
use crate::level::{Level, LevelArena, LevelId, NameId};
use crate::limits::payload_limit;
use crate::nat::Nat;

const SCRATCH: u32 = 1 << 31;
const FAR: u32 = 1 << 31;
const UNSET: u32 = u32::MAX;
const APP: u64 = 4;
const SIZE_BITS: u32 = 8;
const SIZE_MAX: u32 = (1 << SIZE_BITS) - 1;
const SHARED: u32 = 1 << 31;
const SEEN: u32 = 1 << 30;
const FLAGS: u32 = SHARED | SEEN;

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub struct TermId(pub(super) u32);

impl TermId {
    pub(super) const fn is_base(self) -> bool {
        self.0 & SCRATCH == 0
    }

    #[inline]
    pub(super) fn scratch_index(self) -> Option<usize> {
        if self.is_base() {
            None
        } else {
            Some(index(self.0 ^ SCRATCH))
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Node {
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
pub(super) struct Term {
    pub(super) node: Node,
    pub(super) mask: u32,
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
    pub(super) const fn params(&self) -> u32 {
        self.shape.wrapping_shr(SIZE_BITS)
    }

    pub(super) const fn size(&self) -> u32 {
        self.shape & SIZE_MAX
    }

    pub(super) const fn missing(&self) -> bool {
        self.range == u32::MAX
    }

    pub(super) const fn closed(&self) -> bool {
        self.range == 0
    }

    pub(super) const fn has_local(&self) -> bool {
        self.level() != 0
    }

    pub(super) const fn level(&self) -> u32 {
        self.depth & !FLAGS
    }

    pub(super) const fn range(&self) -> u32 {
        self.range
    }

    pub(super) const fn shared(&self) -> bool {
        self.depth & SHARED != 0
    }

    pub(super) const fn share(&mut self) {
        self.depth |= SHARED;
    }

    const fn refer(&mut self) {
        self.depth |= SEEN | (self.depth & SEEN).wrapping_shl(1);
    }

    pub(super) const fn uses_far(&self) -> bool {
        self.mask & FAR != 0
    }

    pub(super) const fn uses(&self, idx: u32) -> bool {
        if idx >= 31 {
            self.range > idx
        } else {
            self.mask.wrapping_shr(idx) & 1 != 0
        }
    }
}

#[derive(Clone, Debug)]
pub struct Terms {
    exports: Option<Vec<TermId>>,
    copies: Copies,
    follow: bool,
    base: Vec<Term>,
    scratch: Vec<Term>,
    known_scratch: Interner,
    lists: Vec<Vec<LevelId>>,
    known_lists: Interner,
    list_params: Vec<u32>,
    sets: Vec<Vec<NameId>>,
    known_sets: Interner,
    unions: Memo,
    nats: Vec<Nat>,
    known_nats: Interner,
    fresh_nats: Vec<Nat>,
    known_fresh_nats: Interner,
    payload: usize,
    fresh_payload: usize,
    max_payload: usize,
    strings: Vec<String>,
    known_strings: Interner,
    max_nodes: usize,
    max_scratch: usize,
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

fn hash_ids(ids: impl IntoIterator<Item = u32>) -> u32 {
    ids.into_iter().fold(0, |state, id| hash1(pair(state, id)))
}

fn hash_nat(value: &Nat) -> u32 {
    let mut state = 0;
    for &limb in value.as_limbs() {
        state = hash2(pair(0, state), limb);
    }
    state
}

fn hash_text(value: &str) -> u32 {
    let mut state = 0;
    for byte in value.bytes() {
        state = hash1(pair(state, u32::from(byte)));
    }
    state
}

impl Terms {
    pub(super) fn new(max_nodes: u32, max_scratch: u32, caches: bool) -> Self {
        let mut known_lists = Interner::new();
        known_lists.add(hash_ids([]), 0);
        let mut known_sets = Interner::new();
        known_sets.add(hash_ids([]), 0);
        Self {
            exports: None,
            copies: Copies::default(),
            follow: false,
            base: Vec::new(),
            scratch: Vec::new(),
            known_scratch: Interner::new(),
            lists: vec![Vec::new()],
            known_lists,
            list_params: vec![0],
            sets: vec![Vec::new()],
            known_sets,
            unions: Memo::new(1 << 16, caches),
            nats: Vec::new(),
            known_nats: Interner::new(),
            fresh_nats: Vec::new(),
            known_fresh_nats: Interner::new(),
            payload: 0,
            fresh_payload: 0,
            max_payload: payload_limit(max_nodes),
            strings: Vec::new(),
            known_strings: Interner::new(),
            max_nodes: index(max_nodes.min(SCRATCH - 1)),
            max_scratch: index(max_scratch.min(SCRATCH - 1)),
        }
    }

    pub(super) const fn scratch_len(&self) -> usize {
        self.scratch
            .len()
            .saturating_add(self.fresh_payload.wrapping_shr(4))
    }

    #[inline]
    pub(super) fn first_copy(&self, term: TermId) -> TermId {
        self.copies.first(term)
    }

    pub(super) const fn follows_copies(&self) -> bool {
        self.follow
    }

    pub const fn follow_copies(&mut self, follow: bool) {
        self.follow = follow;
    }

    pub(super) fn follow_to(&mut self, base: &mut [Term]) -> Option<()> {
        self.copies.note(base)
    }

    pub(super) fn note_copies(&mut self) -> Result<(), Code> {
        if self.copies.len() > self.base.len() {
            return Err(Fail::Invalid.into());
        }
        self.copies
            .note(&mut self.base)
            .ok_or_else(|| Fail::Nodes.into())
    }

    pub(super) const fn exported_len(&self) -> usize {
        match &self.exports {
            None => self.base.len(),
            Some(exports) => exports.len(),
        }
    }

    #[inline]
    pub(super) fn exported(&self, id: u32) -> Option<TermId> {
        self.exports.as_ref().map_or_else(
            || (index(id) < self.base.len()).then_some(TermId(id)),
            |exports| exports.get(index(id)).copied(),
        )
    }

    pub(super) fn alias(&mut self, id: u32) -> Option<()> {
        if self.exported_len() >= self.capacity() {
            return None;
        }
        let at = self.exported(id)?;
        if self.exports.is_none() {
            let len = u32::try_from(self.base.len()).ok()?;
            self.exports = Some((0..len).map(TermId).collect());
        }
        self.exports.as_mut()?.push(at);
        Some(())
    }

    pub(super) const fn base_len(&self) -> usize {
        self.base.len()
    }

    pub(super) const fn capacity(&self) -> usize {
        self.max_nodes
    }

    fn charge(&mut self, bytes: usize) -> Result<(), Code> {
        let payload = self.payload.checked_add(bytes).ok_or(Fail::Nodes)?;
        if payload > self.max_payload {
            return Err(Fail::Nodes.into());
        }
        self.payload = payload;
        Ok(())
    }

    pub(super) fn clear_scratch(&mut self) {
        self.scratch.clear();
        self.known_scratch.clear();
        self.fresh_nats.clear();
        self.known_fresh_nats.clear();
        self.fresh_payload = 0;
    }

    #[inline]
    pub(super) fn get(&self, id: TermId) -> &Term {
        if let Some(found) = self.base.get(index(id.0)) {
            return found;
        }
        self.outside(id)
    }

    #[cold]
    #[inline(never)]
    fn outside(&self, id: TermId) -> &Term {
        id.scratch_index()
            .and_then(|at| self.scratch.get(at))
            .unwrap_or(&INVALID)
    }

    #[inline]
    pub(super) fn node(&self, id: TermId) -> Node {
        self.get(id).node
    }

    pub(super) fn levels(&self, id: u32) -> &[LevelId] {
        self.lists.get(index(id)).map_or(&[], Vec::as_slice)
    }

    pub(super) fn nat_value(&self, id: u32) -> Option<&Nat> {
        if id & SCRATCH == 0 {
            self.nats.get(index(id))
        } else {
            self.fresh_nats.get(index(id ^ SCRATCH))
        }
    }

    pub(super) fn text(&self, id: u32) -> Option<&str> {
        self.strings.get(index(id)).map(String::as_str)
    }

    pub(super) fn params_declared(&self, id: TermId, declared: &[NameId]) -> bool {
        self.sets
            .get(index(self.get(id).params()))
            .is_some_and(|set| set.iter().all(|name| declared.contains(name)))
    }

    pub(super) fn level_list(&mut self, levels: &[LevelId]) -> Result<u32, Code> {
        let hash = hash_ids(levels.iter().map(|level| level.0));
        let lists = &self.lists;
        if let Some(id) = self
            .known_lists
            .find(hash, |id| lists.get(index(id)).is_some_and(|l| l == levels))
        {
            return Ok(id);
        }
        self.charge(levels.len().saturating_mul(4).saturating_add(24))?;
        let id = self.admit(self.lists.len())?;
        self.lists.push(levels.to_vec());
        self.known_lists.add(hash, id);
        Ok(id)
    }

    fn admit(&self, len: usize) -> Result<u32, Code> {
        admit(len, self.max_nodes)
    }

    fn admit_scratch(&self, len: usize) -> Result<u32, Code> {
        admit(len, self.max_scratch)
    }

    fn param_set(&mut self, set: Vec<NameId>) -> Result<u32, Code> {
        let hash = hash_ids(set.iter().map(|name| name.0));
        if let Some(id) = self
            .known_sets
            .find(hash, |id| self.sets.get(index(id)) == Some(&set))
        {
            return Ok(id);
        }
        self.charge(set.len().saturating_mul(4).saturating_add(24))?;
        let id = self.admit(self.sets.len())?;
        if id > u32::MAX.wrapping_shr(SIZE_BITS) {
            return Err(Fail::Nodes.into());
        }
        self.sets.push(set);
        self.known_sets.add(hash, id);
        Ok(id)
    }

    fn union(&mut self, a: u32, b: u32) -> Result<u32, Code> {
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
        let mut set = self.sets.get(index(a)).ok_or(Fail::Invalid)?.clone();
        set.extend(self.sets.get(index(b)).ok_or(Fail::Invalid)?);
        set.sort_unstable();
        set.dedup();
        let id = self.param_set(set)?;
        self.unions.set(key, pair(0, id));
        Ok(id)
    }

    fn level_params(&mut self, arena: &LevelArena, level: LevelId) -> Result<u32, Code> {
        let mut todo = vec![level];
        let mut seen = Vec::new();
        let mut set = Vec::new();
        while let Some(at) = todo.pop() {
            if seen.contains(&at) {
                continue;
            }
            seen.push(at);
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
        if let Some(&known) = self.list_params.get(index(list))
            && known != UNSET
        {
            return Ok(known);
        }
        let mut params = 0;
        for at in 0..self.levels(list).len() {
            let level = *self.levels(list).get(at).ok_or(Fail::Invalid)?;
            let next = self.level_params(arena, level)?;
            params = self.union(params, next)?;
        }
        if self.list_params.len() <= index(list) {
            self.list_params.resize(self.lists.len(), UNSET);
        }
        *self.list_params.get_mut(index(list)).ok_or(Fail::Invalid)? = params;
        Ok(params)
    }

    pub(super) fn describe(&mut self, arena: &LevelArena, node: Node) -> Result<Term, Code> {
        let params = match node {
            Node::Sort(level) => self.level_params(arena, level)?,
            Node::Const { levels, .. } => self.params_of(arena, levels)?,
            _ => return self.shape(node),
        };
        Ok(Term {
            node,
            mask: 0,
            range: 0,
            shape: params.wrapping_shl(SIZE_BITS) | 1,
            depth: 0,
        })
    }

    pub(super) fn shape(&mut self, node: Node) -> Result<Term, Code> {
        let leaf = |params: u32| Term {
            node,
            mask: 0,
            range: 0,
            shape: params.wrapping_shl(SIZE_BITS) | 1,
            depth: 0,
        };
        Ok(match node {
            Node::BVar(idx) => Term {
                node,
                mask: 1_u32.wrapping_shl(idx.min(31)),
                range: idx.checked_add(1).ok_or(Fail::Nodes)?,
                shape: 1,
                depth: 0,
            },
            Node::FVar { level, .. } => Term {
                depth: if level & FLAGS == 0 {
                    level
                } else {
                    return Err(Fail::Nodes.into());
                },
                ..leaf(0)
            },
            Node::Sort(_) | Node::Const { .. } => return Err(Fail::Invalid.into()),
            Node::App(f, x) => self.join(node, f, x, false)?,
            Node::Lam(ty, body) | Node::Pi(ty, body) => self.join(node, ty, body, true)?,
            Node::Let(ty, value, body) => {
                let first = self.join(node, ty, value, false)?;
                let second = self.join(node, ty, body, true)?;
                Term {
                    node,
                    mask: first.mask | second.mask,
                    range: first.range.max(second.range),
                    shape: self.joined(&first, &second)?,
                    depth: deeper(first.depth, second.depth),
                }
            }
            Node::Nat(_) | Node::Str(_) | Node::Bytes(_) => leaf(0),
            Node::Proj { value, .. } => {
                let info = *self.get(value);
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

    fn join(&mut self, node: Node, a: TermId, b: TermId, binds: bool) -> Result<Term, Code> {
        let first = *self.get(a);
        let second = *self.get(b);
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
            shape: self.joined(&first, &second)?,
            depth: deeper(first.depth, second.depth),
        })
    }

    #[inline]
    pub(super) fn refer(&mut self, at: TermId) -> bool {
        self.base.get_mut(index(at.0)).is_some_and(|term| {
            term.refer();
            true
        })
    }

    #[inline]
    pub(super) fn append(&mut self, term: Term) -> Result<TermId, Code> {
        let id = self.admit(self.base.len())?;
        self.base.push(term);
        if let Some(exports) = &mut self.exports {
            exports.push(TermId(id));
        }
        Ok(TermId(id))
    }

    pub(super) const fn has_exports(&self) -> bool {
        self.exports.is_some()
    }

    pub(super) fn lend_base(&mut self) -> Vec<Term> {
        core::mem::take(&mut self.base)
    }

    pub(super) fn return_base(&mut self, base: Vec<Term>) {
        self.base = base;
    }

    #[inline]
    pub(super) fn applied<const FOLLOW: bool>(
        &mut self,
        base: &mut [Term],
        f: u32,
        x: u32,
    ) -> Option<Term> {
        let function = base.get_mut(index(f))?;
        function.refer();
        let (own, range, shape) = (function.mask, function.range, function.shape);
        let arg = base.get_mut(index(x))?;
        arg.refer();
        let other = arg.mask;
        let (mask, range) = (own | arg.mask, range.max(arg.range));
        let shape = if (shape ^ arg.shape) <= SIZE_MAX || arg.params() == 0 {
            grown(shape, arg.size())
        } else {
            let params = self.union(shape.wrapping_shr(SIZE_BITS), arg.params());
            grown(
                params.ok()?.wrapping_shl(SIZE_BITS) | shape & SIZE_MAX,
                arg.size(),
            )
        };
        let mut term = Term {
            node: Node::App(TermId(f), TermId(x)),
            mask,
            range,
            shape,
            depth: 0,
        };
        if FOLLOW {
            self.copies
                .join(base, &mut term, Pair::app(f, x, own, other))?;
        }
        Some(term)
    }

    #[inline(never)]
    pub(super) fn bound_term<const FOLLOW: bool>(
        &mut self,
        base: &mut [Term],
        found: Binding,
    ) -> Option<Term> {
        let domain = base.get_mut(index(found.ty))?;
        domain.refer();
        let domain = *domain;
        let inner = base.get_mut(index(found.body))?;
        inner.refer();
        let inner = *inner;
        let range = domain.range.max(inner.range.saturating_sub(1));
        let mask = domain.mask | inner.mask.wrapping_shr(1) | (inner.mask & FAR);
        let (ty, body) = (TermId(found.ty), TermId(found.body));
        let mut term = Term {
            node: if found.is_forall {
                Node::Pi(ty, body)
            } else {
                Node::Lam(ty, body)
            },
            mask: if range <= 31 { mask & !FAR } else { mask },
            range,
            shape: self.joined(&domain, &inner).ok()?,
            depth: 0,
        };
        if FOLLOW {
            let pair = Pair::binder(&found, domain.mask, inner.mask);
            self.copies.join(base, &mut term, pair)?;
        }
        Some(term)
    }

    #[inline]
    pub(super) fn app(&mut self, f: TermId, x: TermId) -> Result<TermId, Code> {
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
        let term = self.join(Node::App(f, x), f, x, false)?;
        self.insert(hash, term)
    }

    fn insert(&mut self, hash: u32, term: Term) -> Result<TermId, Code> {
        let term = Term {
            depth: term.depth | SHARED,
            ..term
        };
        let id = self.admit_scratch(self.scratch.len())?;
        self.scratch.push(term);
        self.known_scratch.add(hash, id);
        Ok(TermId(id | SCRATCH))
    }

    pub(super) fn make(&mut self, arena: &LevelArena, node: Node) -> Result<TermId, Code> {
        let hash = hash_node(node);
        if let Some(id) = self
            .known_scratch
            .find(hash, |id| self.node(TermId(id | SCRATCH)) == node)
        {
            return Ok(TermId(id | SCRATCH));
        }
        let term = self.describe(arena, node)?;
        self.insert(hash, term)
    }

    fn find_base_nat(&self, hash: u32, value: &Nat) -> Option<u32> {
        self.known_nats
            .find(hash, |id| self.nats.get(index(id)) == Some(value))
    }

    pub(super) fn base_nat(&mut self, value: Nat) -> Result<u32, Code> {
        let hash = hash_nat(&value);
        if let Some(id) = self.find_base_nat(hash, &value) {
            return Ok(id);
        }
        self.charge(value.as_limbs().len().saturating_mul(8))?;
        let id = self.admit(self.nats.len())?;
        self.nats.push(value);
        self.known_nats.add(hash, id);
        Ok(id)
    }

    pub(super) fn nat(&mut self, value: Nat) -> Result<u32, Code> {
        let hash = hash_nat(&value);
        if let Some(id) = self.find_base_nat(hash, &value) {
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
        if self.fresh_payload > self.max_payload {
            return Err(Fail::Nodes.into());
        }
        let id = self.admit_scratch(self.fresh_nats.len())?;
        self.fresh_nats.push(value);
        self.known_fresh_nats.add(hash, id);
        Ok(id | SCRATCH)
    }

    pub(super) fn string(&mut self, value: &str) -> Result<u32, Code> {
        let hash = hash_text(value);
        let strings = &self.strings;
        if let Some(id) = self.known_strings.find(hash, |id| {
            strings.get(index(id)).is_some_and(|s| s == value)
        }) {
            return Ok(id);
        }
        self.charge(value.len())?;
        let id = self.admit(self.strings.len())?;
        self.strings.push(String::from(value));
        self.known_strings.add(hash, id);
        Ok(id)
    }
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

fn admit(len: usize, cap: usize) -> Result<u32, Code> {
    if len >= cap {
        return Err(Fail::Nodes.into());
    }
    u32::try_from(len).map_err(|_| Fail::Nodes.into())
}

const fn deeper(a: u32, b: u32) -> u32 {
    let (left, right) = (a & !FLAGS, b & !FLAGS);
    if left > right { left } else { right }
}
