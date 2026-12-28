mod level_params;
pub(super) mod packed;

use alloc::collections::{BTreeMap, BTreeSet};
use alloc::vec;
use alloc::vec::Vec;
use core::ops::{Deref, Range};

use self::level_params::{LevelCache, Resolved};
pub use self::packed::Base;
use self::packed::{LOCAL, PackedTerm, Parts};
use super::copies::Copies;
use super::fail::{Code, Fail};
use super::layer::Layer;
use super::source::{Source, hash_nat};
use super::table::{Interner, Kept, Memo, hash2, index, pair, split};
use crate::level::{LevelArena, LevelId, NameId};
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
const PARAMS_MAX: u32 = (1 << 22) - 1;
const FEW: usize = 64;
const LOST: Parts = packed::parts(INVALID.node);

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
    App(TermId, TermId),
    Lam(TermId, TermId),
    Pi(TermId, TermId),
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
    Nat(u32),
    Str(u32),
    Bytes(u32),
    Let(TermId, TermId, TermId),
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
    shape: u32,
}

const _: () = assert!(core::mem::size_of::<Term>() <= 24);

#[derive(Clone, Copy, Debug)]
pub struct Measured {
    term: Term,
    range: u32,
    level: u32,
}

const INVALID: Term = Term {
    node: Node::BVar(u32::MAX),
    mask: FAR,
    shape: 0,
};

#[derive(Clone, Copy, Debug)]
pub struct Facts {
    pub mask: u32,
    marks: u32,
}

impl Facts {
    #[must_use]
    pub const fn closed(self) -> bool {
        self.mask == 0
    }

    #[must_use]
    pub const fn shared(self) -> bool {
        self.marks & SHARED != 0
    }

    #[must_use]
    pub const fn rooted(self) -> bool {
        self.marks & LOCAL != 0
    }

    #[must_use]
    pub const fn uses_far(self) -> bool {
        self.mask & FAR != 0
    }

    #[must_use]
    pub const fn uses_bound(self) -> bool {
        self.mask & 1 != 0
    }
}

impl From<&Term> for Facts {
    #[inline]
    fn from(term: &Term) -> Self {
        let rooted = if term.params() == 0 { 0 } else { LOCAL };
        Self {
            mask: term.mask,
            marks: term.shape & FLAGS | rooted,
        }
    }
}

impl From<View> for Facts {
    #[inline]
    fn from(view: View) -> Self {
        Self::from(&view.0)
    }
}

#[derive(Clone, Copy, Debug)]
pub(super) struct View(Term);

impl Deref for View {
    type Target = Term;

    #[inline]
    fn deref(&self) -> &Term {
        &self.0
    }
}

#[derive(Clone, Debug, Default)]
struct Ranges {
    far: Vec<u32>,
    marks: Vec<(u64, u32)>,
}

impl Ranges {
    #[inline]
    fn of(&self, at: u32, mask: u32) -> u32 {
        if mask & FAR != 0 {
            self.reach(at)
        } else {
            u32::BITS.wrapping_sub(mask.leading_zeros())
        }
    }

    #[inline(never)]
    fn reach(&self, at: u32) -> u32 {
        let mark = self.marks.get(index(at.wrapping_shr(6)));
        let far = mark.and_then(|&(marks, start)| {
            let own = 1_u64.wrapping_shl(at);
            if marks & own == 0 {
                return None;
            }
            let before = (marks & own.wrapping_sub(1)).count_ones();
            self.far.get(index(start.wrapping_add(before)))
        });
        far.copied().unwrap_or(u32::MAX)
    }

    #[inline]
    fn reserve(&mut self, len: usize, more: usize) -> Option<()> {
        self.far.try_reserve(more).ok()?;
        let blocks = len.saturating_add(more).wrapping_shr(6).saturating_add(1);
        let missing = blocks.saturating_sub(self.marks.len());
        self.marks.try_reserve(missing).ok()
    }

    fn mark(&mut self, at: usize, range: u32) -> Option<()> {
        let own = 1_u64.wrapping_shl(u32::try_from(at).ok()?);
        let start = u32::try_from(self.far.len()).ok()?;
        let block = at.wrapping_shr(6);
        if self.marks.len() <= block {
            self.marks.resize(block.saturating_add(1), (0, start));
        }
        self.marks.get_mut(block)?.0 |= own;
        self.far.push(range);
        Some(())
    }

    fn clear(&mut self) {
        self.far.clear();
        self.marks.clear();
    }
}

#[derive(Clone, Debug, Default)]
struct ScratchBase {
    terms: Vec<Term>,
    ranges: Ranges,
}

impl ScratchBase {
    const fn len(&self) -> usize {
        self.terms.len()
    }

    #[inline]
    fn get(&self, at: u32) -> Option<&Term> {
        self.terms.get(index(at))
    }

    fn measured(&self, at: u32) -> Option<Measured> {
        let &term = self.get(at)?;
        Some(Measured {
            term,
            range: self.ranges.of(at, term.mask),
            level: 0,
        })
    }

    fn push(&mut self, made: &Measured) -> Option<()> {
        if made.term.uses_far() {
            self.ranges.mark(self.terms.len(), made.range)?;
        }
        self.terms.push(made.term);
        Some(())
    }

    fn clear(&mut self) {
        self.terms.clear();
        self.ranges.clear();
    }
}

#[cfg(test)]
impl Base {
    pub(super) fn for_test(terms: &[Term]) -> Option<Self> {
        let mut base = Self::default();
        for &term in terms {
            base.push(&Measured {
                term,
                range: u32::MAX,
                level: 0,
            })?;
        }
        Some(base)
    }
}

impl Term {
    #[cfg(test)]
    #[must_use]
    pub(super) const fn for_test(node: Node, mask: u32) -> Self {
        Self {
            node,
            mask,
            shape: 0,
        }
    }

    #[must_use]
    pub const fn params(&self) -> u32 {
        (self.shape & !FLAGS).wrapping_shr(SIZE_BITS)
    }

    #[must_use]
    pub const fn size(&self) -> u32 {
        self.shape & SIZE_MAX
    }

    #[must_use]
    pub const fn closed(&self) -> bool {
        self.mask == 0
    }

    #[must_use]
    pub const fn shared(&self) -> bool {
        self.shape & SHARED != 0
    }

    #[must_use]
    pub const fn uses_far(&self) -> bool {
        self.mask & FAR != 0
    }

    #[must_use]
    pub const fn uses_bound(&self) -> bool {
        self.mask & 1 != 0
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
    source: Option<&'a Meta<'static>>,
    prefixes: BTreeMap<NameId, Vec<Vec<u32>>>,
    prefix_payload: usize,
    list_params: Vec<u32>,
    level_cache: LevelCache<'a>,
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
            source: None,
            prefixes: BTreeMap::new(),
            prefix_payload: 0,
            list_params: vec![0],
            level_cache: LevelCache::new(),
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
    pub const fn over(below: &'a Meta<'static>, caches: bool) -> Self {
        Self {
            lists: Layer::over(&below.lists),
            source: Some(below),
            prefixes: BTreeMap::new(),
            prefix_payload: 0,
            list_params: Vec::new(),
            level_cache: LevelCache::over(&below.level_cache, caches),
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
        self.level_cache.forget();
        self.sets.forget();
        self.unions.clear();
        self.payload = 0;
        self.prefix_payload = 0;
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
            if set.len().saturating_mul(declared.len()) <= FEW {
                return set.iter().all(|name| declared.contains(name));
            }
            let declared: BTreeSet<_> = declared.iter().collect();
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

    fn has_prefix(&self, set: &[NameId]) -> Result<bool, Code> {
        for parts in set.iter().filter_map(|p| self.prefixes.get(p)).flatten() {
            let mut found = BTreeSet::new();
            for &id in parts {
                let part = self.sets.get(id).ok_or(Fail::Invalid)?;
                if part.len() > set.len() || !part.iter().all(|p| set.binary_search(p).is_ok()) {
                    break;
                }
                found.extend(part.iter().copied());
                if found.len() == set.len() {
                    return Ok(true);
                }
            }
        }
        Ok(false)
    }

    fn param_set(&mut self, set: Vec<NameId>) -> Result<u32, Code> {
        if let Some(id) = self.sets.find(&set) {
            return Ok(id);
        }
        let bytes = set.len().saturating_mul(4).saturating_add(24);
        if let Some(source) = self.source
            && !source.prefixes.is_empty()
            && set.len() > 1
            && let Some(total) = self.prefix_payload.checked_add(bytes)
            && total <= source.max_payload.saturating_sub(source.payload)
            && source.has_prefix(&set)?
        {
            self.prefix_payload = total;
        } else {
            self.charge(bytes)?;
        }
        let id = admit(self.sets.len(), self.max_nodes)?;
        if id > PARAMS_MAX {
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

    fn resolve(&mut self, arena: &LevelArena, level: LevelId) -> Result<Resolved, Code> {
        level_params::resolve(
            arena,
            &self.sets,
            &mut self.level_cache,
            self.max_nodes,
            level,
        )
    }

    fn level_params(&mut self, arena: &LevelArena, level: LevelId) -> Result<u32, Code> {
        let id = match self.resolve(arena, level)? {
            Resolved::Set(id) => return Ok(id),
            Resolved::One(name) => self.param_set(vec![name])?,
            Resolved::Owned(set) => self.param_set(set)?,
        };
        self.level_cache.cache_set(arena, self.max_nodes, level, id);
        Ok(id)
    }

    fn list_union(&mut self, arena: &LevelArena, list: u32) -> Result<u32, Code> {
        let levels = self.lists.get(list).ok_or(Fail::Invalid)?;
        if let [level] = levels {
            return self.level_params(arena, *level);
        }
        let mut first = 0;
        let mut parts = Vec::new();
        let mut names = BTreeSet::new();
        for at in 0..levels.len() {
            let level = *self.levels(list).get(at).ok_or(Fail::Invalid)?;
            let next = if self.source.is_none() {
                self.level_params(arena, level)?
            } else {
                match self.resolve(arena, level)? {
                    Resolved::Set(id) => id,
                    Resolved::One(name) => {
                        names.insert(name);
                        continue;
                    }
                    Resolved::Owned(set) => {
                        names.extend(set);
                        continue;
                    }
                }
            };
            if next == 0 || next == first {
                continue;
            }
            if first == 0 {
                first = next;
                continue;
            }
            if self.source.is_none() && parts.is_empty() {
                names.extend(self.sets.get(first).ok_or(Fail::Invalid)?);
                parts.push(first);
            }
            let before = names.len();
            names.extend(self.sets.get(next).ok_or(Fail::Invalid)?);
            if self.source.is_none() && names.len() != before {
                parts.push(next);
            }
        }
        if names.is_empty() {
            return Ok(first);
        }
        if self.source.is_some() && first != 0 {
            names.extend(self.sets.get(first).ok_or(Fail::Invalid)?);
        }
        let id = self.param_set(names.into_iter().collect())?;
        if parts.len() > 2 {
            parts.pop();
            let key = self
                .sets
                .get(first)
                .and_then(|s| s.first())
                .ok_or(Fail::Invalid)?;
            self.prefixes.entry(*key).or_default().push(parts);
        }
        Ok(id)
    }

    fn params_of(&mut self, arena: &LevelArena, list: u32) -> Result<u32, Code> {
        let own = index(list).checked_sub(self.lists.start());
        let known = match own {
            Some(at) => self.list_params.get(at),
            None => self.source.and_then(|s| s.list_params.get(index(list))),
        };
        if let Some(&id) = known.filter(|&&id| id != UNSET) {
            return Ok(id);
        }
        let params = self.list_union(arena, list)?;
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
        look: impl Fn(TermId) -> Option<Measured>,
    ) -> Result<Measured, Code> {
        let params = match node {
            Node::Sort(level) => self.level_params(arena, level)?,
            Node::Const { levels, .. } => self.params_of(arena, levels)?,
            _ => return self.shape(node, look),
        };
        Ok(Self::leaf(node, params))
    }

    const fn leaf(node: Node, params: u32) -> Measured {
        Measured {
            term: Term {
                node,
                mask: 0,
                shape: params.wrapping_shl(SIZE_BITS) | 1,
            },
            range: 0,
            level: 0,
        }
    }

    pub fn shape(
        &mut self,
        node: Node,
        look: impl Fn(TermId) -> Option<Measured>,
    ) -> Result<Measured, Code> {
        let leaf = Self::leaf(node, 0);
        let of = |at| look(at).ok_or(Fail::Invalid);
        Ok(match node {
            Node::BVar(idx) => Measured {
                term: Term {
                    mask: 1_u32.wrapping_shl(idx.min(31)),
                    ..leaf.term
                },
                range: idx.checked_add(1).ok_or(Fail::Nodes)?,
                ..leaf
            },
            Node::FVar { level, .. } => Measured { level, ..leaf },
            Node::Sort(_) | Node::Const { .. } => return Err(Fail::Invalid.into()),
            Node::App(f, x) => self.join(node, &of(f)?, &of(x)?, false)?,
            Node::Lam(ty, body) | Node::Pi(ty, body) => {
                self.join(node, &of(ty)?, &of(body)?, true)?
            }
            Node::Let(ty, value, body) => {
                let ty = of(ty)?;
                let first = self.join(node, &ty, &of(value)?, false)?;
                let second = self.join(node, &ty, &of(body)?, true)?;
                Measured {
                    term: Term {
                        node,
                        mask: first.term.mask | second.term.mask,
                        shape: self.joined(&first.term, &second.term)?,
                    },
                    range: first.range.max(second.range),
                    level: first.level.max(second.level),
                }
            }
            Node::Nat(_) | Node::Str(_) | Node::Bytes(_) => leaf,
            Node::Proj { value, .. } => {
                let info = of(value)?;
                Measured {
                    term: Term {
                        node,
                        shape: grown(info.term.shape & !FLAGS, 0),
                        ..info.term
                    },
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
        first: &Measured,
        second: &Measured,
        binds: bool,
    ) -> Result<Measured, Code> {
        let inner = second.term.mask;
        let (mask, range) = if binds {
            (
                inner.wrapping_shr(1) | (inner & FAR),
                second.range.saturating_sub(1),
            )
        } else {
            (inner, second.range)
        };
        let range = first.range.max(range);
        let mask = first.term.mask | mask;
        Ok(Measured {
            term: Term {
                node,
                mask: if range <= 31 { mask & !FAR } else { mask },
                shape: self.joined(&first.term, &second.term)?,
            },
            range,
            level: first.level.max(second.level),
        })
    }
}

#[derive(Clone, Debug, Default)]
pub struct Spare {
    copies: Copies,
    scratch: ScratchBase,
    levels: Vec<u32>,
    known_scratch: Interner,
    fresh_nats: Vec<Nat>,
    known_fresh_nats: Interner,
}

#[cfg(test)]
impl Spare {
    pub(super) const fn copies(&self) -> &Copies {
        &self.copies
    }
}

#[derive(Clone, Debug)]
pub struct Terms<'a> {
    source: &'a Source,
    base: &'a [PackedTerm],
    copies: Copies,
    meta: Meta<'a>,
    scratch: ScratchBase,
    levels: Vec<u32>,
    known_scratch: Interner,
    fresh_nats: Vec<Nat>,
    known_fresh_nats: Interner,
    fresh_payload: usize,
    max_scratch: usize,
}

impl<'a> Terms<'a> {
    #[must_use]
    pub fn new(source: &'a Source, max_scratch: u32, caches: bool, spare: Spare) -> Self {
        let mut made = Self {
            source,
            base: source.base().words(),
            copies: spare.copies,
            meta: Meta::over(source.meta(), caches),
            scratch: spare.scratch,
            levels: spare.levels,
            known_scratch: spare.known_scratch,
            fresh_nats: spare.fresh_nats,
            known_fresh_nats: spare.known_fresh_nats,
            fresh_payload: 0,
            max_scratch: index(max_scratch.min(SCRATCH - 1)),
        };
        made.copies.fit(source.base_len());
        made.clear_scratch();
        made
    }

    #[must_use]
    pub fn retire(self) -> Spare {
        Spare {
            copies: self.copies,
            scratch: self.scratch,
            levels: self.levels,
            known_scratch: self.known_scratch,
            fresh_nats: self.fresh_nats,
            known_fresh_nats: self.known_fresh_nats,
        }
    }

    #[must_use]
    pub const fn tables_size(&self) -> usize {
        self.known_scratch
            .size()
            .saturating_add(self.known_fresh_nats.size())
    }

    #[must_use]
    pub const fn scratch_len(&self) -> usize {
        self.scratch
            .len()
            .saturating_add(self.fresh_payload.wrapping_shr(4))
    }

    #[inline]
    pub fn first_copy(&mut self, term: TermId, info: impl Into<Facts>) -> TermId {
        let info = info.into();
        if !term.is_base() || info.closed() || info.uses_far() {
            return term;
        }
        self.copies.first_known(self.source.base(), term)
    }

    #[inline]
    pub(super) fn shared(&self, term: TermId, info: impl Into<Facts>) -> bool {
        info.into().shared() || self.copies.copied(term)
    }

    pub fn note_copies(&mut self, range: Range<usize>, kept: Kept) {
        self.copies.note(self.source.base(), range, kept);
    }

    pub fn clear_scratch(&mut self) {
        self.scratch.clear();
        self.levels.clear();
        self.known_scratch.clear();
        self.fresh_nats.clear();
        self.known_fresh_nats.clear();
        self.fresh_payload = 0;
    }

    pub fn forget(&mut self) {
        self.clear_scratch();
        self.meta.forget();
    }

    #[inline]
    pub(super) fn known_facts(&self, id: TermId) -> Option<Facts> {
        if let Some(&word) = self.base.get(index(id.0)) {
            let found = self.source.base().holds(word);
            return found.then(|| word.facts());
        }
        self.scratch.get(id.0 ^ SCRATCH).map(Facts::from)
    }

    pub(super) fn known(&self, id: TermId) -> Option<Term> {
        if let Some(&word) = self.base.get(index(id.0)) {
            return self.source.base().open(id.0, word);
        }
        self.scratch.get(id.0 ^ SCRATCH).copied()
    }

    #[inline]
    pub(super) fn level(&self, id: TermId) -> u32 {
        let at = id.scratch_index().and_then(|at| self.levels.get(at));
        at.copied().unwrap_or(0)
    }

    #[inline]
    pub(super) fn range(&self, id: TermId, info: impl Into<Facts>) -> u32 {
        let info = info.into();
        if !info.uses_far() {
            return u32::BITS.wrapping_sub(info.mask.leading_zeros());
        }
        if id.is_base() {
            self.source.base().reach(id.0)
        } else {
            self.scratch.ranges.reach(id.0 ^ SCRATCH)
        }
    }

    pub(super) fn has_levels(&self, id: u32) -> bool {
        index(id) < self.meta.lists_len()
    }

    #[inline]
    pub(super) fn get(&self, id: TermId) -> View {
        let Some(&word) = self.base.get(index(id.0)) else {
            return View(self.made(id));
        };
        let base = self.source.base();
        if !base.holds(word) {
            return View(INVALID);
        }
        let params = base.params(id.0, word).unwrap_or(PARAMS_MAX);
        let size = base.size(id.0).unwrap_or(SIZE_MAX);
        View(Term {
            node: self.node(id),
            mask: word.facts().mask,
            shape: Base::shape(word, params, size),
        })
    }

    #[inline]
    pub(super) fn facts(&self, id: TermId) -> Facts {
        self.base
            .get(index(id.0))
            .map_or_else(|| Facts::from(&self.made(id)), |&word| word.facts())
    }

    #[inline]
    pub(super) fn size(&self, id: TermId) -> u32 {
        let found = self.source.base().size(id.0);
        found.unwrap_or_else(|| self.made(id).size())
    }

    #[cold]
    #[inline(never)]
    fn made(&self, id: TermId) -> Term {
        let found = id.scratch_index().and_then(|at| self.scratch.terms.get(at));
        found.copied().unwrap_or(INVALID)
    }

    #[inline]
    pub(super) fn node(&self, id: TermId) -> Node {
        let near = self.base.get(index(id.0)).and_then(|word| word.parts());
        let parts = if let Some(parts) = near {
            parts
        } else {
            self.apart(id)
        };
        packed::node(parts).unwrap_or(INVALID.node)
    }

    #[inline(never)]
    fn apart(&self, id: TermId) -> Parts {
        let found = if let Some(at) = id.scratch_index() {
            let made = self.scratch.terms.get(at);
            made.map(|term| packed::parts(term.node))
        } else {
            let word = self.base.get(index(id.0));
            word.and_then(|&word| self.source.base().beside(word))
        };
        found.unwrap_or(LOST)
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
            .is_some_and(|term| self.meta.params_declared(&term, declared))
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
        matches!(self.node(id), Node::App(g, y) if g == f && y == x)
    }

    #[inline(never)]
    fn new_app(&mut self, hash: u32, f: TermId, x: TermId) -> Result<TermId, Code> {
        let look =
            |id| find(self.source.base(), &self.scratch, &self.levels, id).ok_or(Fail::Invalid);
        let (first, second) = (look(f)?, look(x)?);
        let term = self.meta.join(Node::App(f, x), &first, &second, false)?;
        self.insert(hash, term)
    }

    fn insert(&mut self, hash: u32, made: Measured) -> Result<TermId, Code> {
        let mut made = made;
        made.term.shape |= SHARED;
        let id = admit(self.scratch.len(), self.max_scratch)?;
        self.scratch.push(&made).ok_or(Fail::Nodes)?;
        self.levels.push(made.level);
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
        let look = |id| find(self.source.base(), &self.scratch, &self.levels, id);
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

fn find(base: &Base, scratch: &ScratchBase, levels: &[u32], id: TermId) -> Option<Measured> {
    base.measured(id.0).or_else(|| {
        let at = id.scratch_index()?;
        Some(Measured {
            level: *levels.get(at)?,
            ..scratch.measured(id.0 ^ SCRATCH)?
        })
    })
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

#[cfg(test)]
mod level_params_test;
