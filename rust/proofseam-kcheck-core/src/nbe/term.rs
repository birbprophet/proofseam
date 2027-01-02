mod level_params;
mod packed;

use alloc::collections::{BTreeMap, BTreeSet};
use alloc::vec;
use alloc::vec::Vec;
use core::ops::Range;

use self::level_params::{LevelCache, Resolved};
use self::packed::PARAMS_MAX;
#[cfg(test)]
pub(super) use self::packed::SIZE_MAX;
pub(super) use self::packed::{ASIDE, FRESH, PENDING, QUEUED, SETTLED, USED};
pub use self::packed::{Node, Term};
use super::copies::origins::Origins;
use super::copies::{Copies, Spread};
use super::fail::{Code, Fail};
use super::layer::Layer;
use super::recall::WIDE;
use super::source::{Source, hash_nat};
use super::table::{Interner, Kept, Memo, hash2, index, pair};
pub use super::value::Reach;
use crate::level::{LevelArena, LevelId, NameId};
use crate::nat::Nat;

pub(super) const SCRATCH: u32 = 1 << 31;
const FAR: u32 = 1 << 31;
const UNSET: u32 = u32::MAX;
const APP: u64 = 4;
const FEW: usize = 64;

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

#[derive(Clone, Copy, Debug)]
pub struct Measured {
    term: Term,
    range: u32,
    level: Reach,
}

#[derive(Clone, Copy)]
struct Distance {
    range: u32,
    mask: u32,
    far: Option<usize>,
}

const INVALID: Term = Term::new(Node::BVar(u32::MAX), FAR, 0, 0);

#[cfg(test)]
pub(super) mod refusal {
    extern crate std;

    use core::cell::Cell;

    std::thread_local! {
        static LEFT: Cell<Option<u32>> = const { Cell::new(None) };
    }

    pub(in crate::nbe) fn arm(after: u32) {
        LEFT.with(|left| left.set(Some(after)));
    }

    pub(in crate::nbe) fn disarm() -> bool {
        LEFT.with(|left| left.take().is_some())
    }

    pub(in crate::nbe) fn due() -> bool {
        LEFT.with(|left| {
            let now = left.get();
            left.set(now.and_then(|count| count.checked_sub(1)));
            now == Some(0)
        })
    }
}

#[cold]
#[inline(never)]
fn grow<T>(buf: &mut Vec<T>, more: usize) -> Option<()> {
    #[cfg(test)]
    if refusal::due() {
        return None;
    }
    buf.try_reserve(more).ok()
}

#[inline]
pub(super) fn spare<T>(buf: &mut Vec<T>, more: usize) -> Option<()> {
    if buf.capacity().wrapping_sub(buf.len()) < more {
        grow(buf, more)
    } else {
        Some(())
    }
}

#[inline]
fn store<T>(buf: &mut Vec<T>, value: T) -> Option<()> {
    if buf.len() < buf.capacity() {
        buf.push(value);
        Some(())
    } else {
        None
    }
}

#[derive(Clone, Debug, Default)]
pub struct Base {
    terms: Vec<Term>,
    far: Vec<u32>,
    marks: Vec<u64>,
    starts: Vec<u32>,
}

impl Base {
    #[must_use]
    pub const fn len(&self) -> usize {
        self.terms.len()
    }

    #[must_use]
    pub fn all(&self) -> &[Term] {
        &self.terms
    }

    #[must_use]
    #[inline]
    pub fn get(&self, at: u32) -> Option<&Term> {
        self.terms.get(index(at))
    }

    #[must_use]
    #[inline]
    pub fn range(&self, at: u32, term: &Term) -> u32 {
        if term.uses_far() {
            self.reach(at)
        } else {
            u32::BITS.wrapping_sub(term.mask.leading_zeros())
        }
    }

    #[must_use]
    pub fn measured(&self, at: u32) -> Option<Measured> {
        let &term = self.get(at)?;
        Some(Measured {
            term,
            range: self.range(at, &term),
            level: Reach::EMPTY,
        })
    }

    #[inline(never)]
    fn reach(&self, at: u32) -> u32 {
        let far = self.far_slot(at).and_then(|(_, own)| self.far.get(own));
        far.copied().unwrap_or(u32::MAX)
    }

    #[inline]
    fn far_slot(&self, at: u32) -> Option<(bool, usize)> {
        let block = index(at.wrapping_shr(6));
        let (&marks, &start) = self.marks.get(block).zip(self.starts.get(block))?;
        let own = 1_u64.wrapping_shl(at);
        let before = (marks & own.wrapping_sub(1)).count_ones();
        Some((marks & own != 0, index(start.wrapping_add(before))))
    }

    #[inline]
    pub(super) fn far_index(&self, at: u32) -> Option<usize> {
        self.far_slot(at)
            .filter(|&(marked, _)| marked)
            .map(|(_, own)| own)
    }

    fn spare_blocks(&mut self, last: usize) -> Option<()> {
        let missing = last.saturating_add(1).saturating_sub(self.marks.len());
        spare(&mut self.starts, missing)?;
        spare(&mut self.marks, missing)
    }

    #[inline]
    pub(super) fn open(&mut self, more: usize) -> Option<()> {
        spare(&mut self.terms, more)?;
        spare(&mut self.far, more)?;
        self.spare_blocks(self.terms.len().saturating_add(more).wrapping_shr(6))
    }

    fn mark(&mut self, range: u32) -> Option<()> {
        let at = self.terms.len();
        let start = u32::try_from(self.far.len()).ok()?;
        let block = at.wrapping_shr(6);
        spare(&mut self.far, 1)?;
        if self.marks.len() <= block {
            self.spare_blocks(block)?;
            self.starts.resize(block.saturating_add(1), start);
            self.marks.resize(block.saturating_add(1), 0);
        }
        *self.marks.get_mut(block)? |= 1_u64.wrapping_shl(u32::try_from(at).ok()?);
        self.far.push(range);
        Some(())
    }

    #[inline]
    pub(super) fn gather(&self, ahead: &[[u32; 2]]) {
        let mut seen = 0;
        for at in ahead.as_flattened() {
            seen |= self.get(at & !SCRATCH).map_or(0, |term| term.mask);
        }
        core::hint::black_box(seen);
    }

    #[inline]
    pub(super) fn refer(&mut self, at: u32) -> Option<&mut Term> {
        let term = self.terms.get_mut(index(at))?;
        term.refer();
        Some(term)
    }

    fn clear(&mut self) {
        self.terms.clear();
        self.far.clear();
        self.marks.clear();
        self.starts.clear();
    }

    pub(super) fn push(&mut self, made: &Measured) -> Option<()> {
        spare(&mut self.terms, 1)?;
        if made.term.uses_far() {
            self.mark(made.range)?;
        }
        self.terms.push(made.term);
        Some(())
    }

    #[inline]
    pub(super) fn apply<const OUTLINED: bool>(
        &mut self,
        meta: &mut Meta<'_>,
        origins: &mut Origins,
        (f, x): (u32, u32),
    ) -> Option<()> {
        let function = self.refer(f)?;
        let (left, shape) = (function.mask, function.shape());
        let rank = if OUTLINED {
            origins.lead(f, function)
        } else {
            0
        };
        let arg = self.refer(x)?;
        let (right, other) = (arg.mask, arg.shape());
        let rank = if OUTLINED {
            rank.max(origins.operand(x, arg).wrapping_add(1))
        } else {
            0
        };
        let node = Node::app(TermId(f), TermId(x));
        let shape = Self::merged(meta, shape, other)?;
        let mask = left | right;
        if mask & FAR != 0 {
            return self.bridge::<OUTLINED>(origins, (node, mask, shape), rank, (f, x, false));
        }
        self.keep::<OUTLINED>(node, mask, shape, rank)
    }

    #[inline]
    pub(super) fn bind<const OUTLINED: bool>(
        &mut self,
        meta: &mut Meta<'_>,
        origins: &mut Origins,
        (ty, body, forall): (u32, u32, bool),
    ) -> Option<()> {
        let domain = self.refer(ty)?;
        let (left, shape) = (domain.mask, domain.shape());
        let rank = if OUTLINED {
            origins.operand(ty, domain)
        } else {
            0
        };
        let inner = self.refer(body)?;
        let (right, other) = (inner.mask, inner.shape());
        let rank = if OUTLINED {
            rank.max(origins.operand(body, inner)).wrapping_add(1)
        } else {
            0
        };
        let node = if forall {
            Node::pi(TermId(ty), TermId(body))
        } else {
            Node::lam(TermId(ty), TermId(body))
        };
        let shape = Self::merged(meta, shape, other)?;
        let (mask, far) = (left | right.wrapping_shr(1), (left | right) & FAR);
        if far != 0 {
            return self.bridge::<OUTLINED>(
                origins,
                (node, mask | far, shape),
                rank,
                (ty, body, true),
            );
        }
        self.keep::<OUTLINED>(node, mask, shape, rank)
    }

    #[inline]
    fn merged(meta: &mut Meta<'_>, left: u32, right: u32) -> Option<u32> {
        if Term::alike_params(left, right) {
            return Some(Term::grown(left, right));
        }
        let params = meta.union(Term::params_in(left), Term::params_in(right));
        Some(Term::grown(Term::with_params(left, params.ok()?), right))
    }

    #[inline]
    fn keep<const OUTLINED: bool>(
        &mut self,
        node: Node,
        mask: u32,
        shape: u32,
        rank: u32,
    ) -> Option<()> {
        let mut term = Term::shaped(node, mask, shape);
        if OUTLINED {
            term.assign(if mask == 0 { USED } else { PENDING | rank });
        }
        store(&mut self.terms, term)
    }

    #[inline]
    pub(super) fn assign(&mut self, id: u32, state: u32) -> bool {
        self.terms.get_mut(index(id)).is_some_and(|term| {
            term.assign(state);
            term.projects()
        })
    }

    #[inline]
    pub(super) fn mark_copied(&mut self, id: u32) {
        if let Some(term) = self.terms.get_mut(index(id)) {
            term.mark();
        }
    }

    #[inline]
    fn distance(&self, at: u32) -> Option<Distance> {
        let mask = self.get(at)?.mask;
        if mask & FAR == 0 {
            return Some(Distance {
                range: u32::BITS.wrapping_sub(mask.leading_zeros()),
                mask,
                far: None,
            });
        }
        let own = self.far_index(at);
        Some(Distance {
            range: own.and_then(|own| self.far.get(own)).copied()?,
            mask,
            far: own,
        })
    }

    #[inline(never)]
    fn bridge<const OUTLINED: bool>(
        &mut self,
        origins: &mut Origins,
        (node, mask, shape): (Node, u32, u32),
        rank: u32,
        (left, right, binds): (u32, u32, bool),
    ) -> Option<()> {
        let (first, second) = (self.distance(left)?, self.distance(right)?);
        let under = u32::from(binds);
        let range = first.range.max(second.range.saturating_sub(under));
        let near = range <= 31;
        let mut term = Term::shaped(node, if near { mask & !FAR } else { mask }, shape);
        if !near {
            self.mark(range)?;
            if OUTLINED {
                let sides = ((first.far, first.mask), (second.far, second.mask));
                origins.spread_over(sides.0, sides.1, under);
            }
        }
        if OUTLINED && origins.live() {
            term.assign(PENDING | rank);
        }
        store(&mut self.terms, term)
    }

    fn list(&mut self, origins: &mut Origins, id: u32, rank: u32) {
        origins.list(self, id);
        let Some(term) = self.terms.get_mut(index(id)) else {
            return;
        };
        if term.closed() {
            term.assign(USED);
        } else if term.projects() {
            origins.set_aside(id, rank);
        } else {
            term.assign(PENDING | rank);
        }
    }

    pub(super) fn enlist(&mut self, origins: &mut Origins, id: u32) -> Option<()> {
        let sides = match self.get(id)?.node() {
            Node::App(f, x, _) => [Some(f), Some(x), None],
            Node::Lam(a, b, _) | Node::Pi(a, b, _) => [Some(a), Some(b), None],
            Node::Let(a, b, c) => [Some(a), Some(b), Some(c)],
            Node::Proj { value, .. } => [Some(value), None, None],
            _ => [None; 3],
        };
        let leads = matches!(self.get(id)?.node(), Node::App(..));
        let mut rank = 1;
        for (place, side) in sides.into_iter().enumerate() {
            let Some(TermId(at)) = side else {
                continue;
            };
            let term = self.refer(at)?;
            if origins.live() {
                rank = rank.max(if leads && place == 0 {
                    origins.lead(at, term)
                } else {
                    origins.operand(at, term).wrapping_add(1)
                });
            }
        }
        if origins.live() {
            self.list(origins, id, rank);
        }
        Some(())
    }
}

fn hash_node(node: Node) -> u32 {
    let (tag, a, b, c) = match node {
        Node::BVar(i) => (0, i, 0, 0),
        Node::FVar { id, .. } => (1, id, 0, 0),
        Node::Sort(l) => (2, l.0, 0, 0),
        Node::Const { name, levels } => (3, name.0, levels, 0),
        Node::App(f, x, _) => return hash2(pair(f.0, x.0), APP),
        Node::Lam(t, b, _) => (5, t.0, b.0, 0),
        Node::Pi(t, b, _) => (6, t.0, b.0, 0),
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
        let mut list = Vec::new();
        list.try_reserve_exact(levels.len())
            .map_err(|_| Fail::Nodes)?;
        list.extend_from_slice(levels);
        self.lists.ready().ok_or(Fail::Nodes)?;
        self.charge(levels.len().saturating_mul(4).saturating_add(24))?;
        let id = admit(self.lists.len(), self.max_nodes)?;
        self.lists.add(id, list).ok_or(Fail::Nodes)?;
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
        self.sets.ready().ok_or(Fail::Nodes)?;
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
        self.sets.add(id, set).ok_or(Fail::Nodes)?;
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
        if let Some(known) = self.unions.find(key) {
            return Ok(known);
        }
        let mut set = self.sets.get(a).ok_or(Fail::Invalid)?.to_vec();
        set.extend(self.sets.get(b).ok_or(Fail::Invalid)?);
        set.sort_unstable();
        set.dedup();
        let id = self.param_set(set)?;
        self.unions.keep(key, id);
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
            term: Term::new(node, 0, params, 1),
            range: 0,
            level: Reach::EMPTY,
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
                term: Term::new(node, 1_u32.wrapping_shl(idx.min(31)), 0, 1),
                range: idx.checked_add(1).ok_or(Fail::Nodes)?,
                ..leaf
            },
            Node::FVar { level, .. } => Measured { level, ..leaf },
            Node::Sort(_) | Node::Const { .. } => return Err(Fail::Invalid.into()),
            Node::App(f, x, _) => self.join(node, &of(f)?, &of(x)?, false)?,
            Node::Lam(ty, body, _) | Node::Pi(ty, body, _) => {
                self.join(node, &of(ty)?, &of(body)?, true)?
            }
            Node::Let(ty, value, body) => {
                let ty = of(ty)?;
                let first = self.join(node, &ty, &of(value)?, false)?;
                let second = self.join(node, &ty, &of(body)?, true)?;
                Measured {
                    term: self.joined(
                        node,
                        first.term.mask | second.term.mask,
                        &first.term,
                        &second.term,
                    )?,
                    range: first.range.max(second.range),
                    level: first.level.max(second.level),
                }
            }
            Node::Nat(_) | Node::Str(_) | Node::Bytes(_) => leaf,
            Node::Proj { value, .. } => {
                let info = of(value)?;
                Measured {
                    term: Term::new(
                        node,
                        info.term.mask,
                        info.term.params(),
                        info.term.size().wrapping_add(1),
                    ),
                    ..info
                }
            }
        })
    }

    fn joined(&mut self, node: Node, mask: u32, first: &Term, second: &Term) -> Result<Term, Code> {
        let params = self.union(first.params(), second.params())?;
        let size = first.size().wrapping_add(second.size()).wrapping_add(1);
        Ok(Term::new(node, mask, params, size))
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
        let mask = if range <= 31 { mask & !FAR } else { mask };
        Ok(Measured {
            term: self.joined(node, mask, &first.term, &second.term)?,
            range,
            level: first.level.max(second.level),
        })
    }
}

#[derive(Clone, Debug, Default)]
pub struct Spare {
    copies: Copies,
    scratch: Base,
    levels: Vec<Reach>,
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
    base: &'a [Term],
    origins: Option<&'a Origins>,
    copies: Copies,
    meta: Meta<'a>,
    scratch: Base,
    levels: Vec<Reach>,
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
            base: source.base().all(),
            origins: None,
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
    pub fn first_copy(&mut self, term: TermId, info: &Term) -> TermId {
        if let Some(origins) = self.origins {
            return origins.first(term, info);
        }
        self.copies.first_known(self.base, term, info)
    }

    #[inline]
    pub(super) fn shared(&self, term: TermId, info: &Term) -> bool {
        info.shared()
            || if self.origins.is_some() {
                info.copied()
            } else {
                self.copies.copied(term)
            }
    }

    #[inline]
    pub(super) fn spread(&self, term: TermId, info: &Term) -> Option<Spread> {
        if info.uses_far() {
            self.spread_of(term)
        } else {
            None
        }
    }

    #[inline]
    fn spread_of(&self, term: TermId) -> Option<Spread> {
        self.origins.map_or_else(
            || self.copies.spread(term),
            |origins| origins.spread(self.source.base(), term),
        )
    }

    #[inline]
    pub(super) fn spread_at(&self, at: u32) -> u128 {
        self.origins
            .map_or_else(|| self.copies.spread_at(at), |own| own.spread_at(at))
    }

    #[inline(never)]
    pub(super) fn narrow(&self, term: TermId) -> bool {
        let own = self.spread_of(term);
        own.is_some_and(|own| index(own.mask.count_ones()) <= WIDE.saturating_sub(2))
    }

    pub fn note_copies(&mut self, range: Range<usize>, kept: Kept, exact: bool, outlined: bool) {
        let origins = self.source.origins();
        self.origins =
            (outlined && exact && kept == Kept::Every && origins.whole()).then_some(origins);
        if self.origins.is_none() {
            self.copies.note(self.base, range, kept, exact);
        }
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
    pub(super) fn known(&self, id: TermId) -> Option<&Term> {
        if let Some(found) = self.base.get(index(id.0)) {
            return Some(found);
        }
        self.scratch.get(id.0 ^ SCRATCH)
    }

    #[inline]
    pub(super) fn level(&self, id: TermId) -> Reach {
        let at = id.scratch_index().and_then(|at| self.levels.get(at));
        at.copied().unwrap_or(Reach::EMPTY)
    }

    #[inline]
    pub(super) fn range(&self, id: TermId, term: &Term) -> u32 {
        if id.is_base() {
            self.source.base().range(id.0, term)
        } else {
            self.scratch.range(id.0 ^ SCRATCH, term)
        }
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
            && let Some(found) = self.scratch.terms.get(at)
        {
            return found;
        }
        &INVALID
    }

    #[inline]
    pub(super) fn node(&self, id: TermId) -> Node {
        self.get(id).node()
    }

    #[inline]
    pub(super) const fn base(&self) -> &'a [Term] {
        self.base
    }

    #[cold]
    #[inline(never)]
    pub(super) fn outside(&self, id: TermId) -> Term {
        *self.get(id)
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
        matches!(self.node(id), Node::App(g, y, _) if g == f && y == x)
    }

    #[inline(never)]
    fn new_app(&mut self, hash: u32, f: TermId, x: TermId) -> Result<TermId, Code> {
        let look =
            |id| find(self.source.base(), &self.scratch, &self.levels, id).ok_or(Fail::Invalid);
        let (first, second) = (look(f)?, look(x)?);
        let term = self.meta.join(Node::app(f, x), &first, &second, false)?;
        self.insert(hash, term)
    }

    fn insert(&mut self, hash: u32, made: Measured) -> Result<TermId, Code> {
        let mut made = made;
        made.term.share();
        let id = admit(self.scratch.len(), self.max_scratch)?;
        spare(&mut self.levels, 1).ok_or(Fail::Nodes)?;
        self.known_scratch.ready().ok_or(Fail::Nodes)?;
        self.scratch.push(&made).ok_or(Fail::Nodes)?;
        self.levels.push(made.level);
        self.known_scratch.add(hash, id).ok_or(Fail::Nodes)?;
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
        spare(&mut self.fresh_nats, 1).ok_or(Fail::Nodes)?;
        self.known_fresh_nats.ready().ok_or(Fail::Nodes)?;
        let bytes = value.as_limbs().len().saturating_mul(8);
        self.fresh_payload = self.fresh_payload.saturating_add(bytes);
        if self.fresh_payload > self.meta.max_payload {
            return Err(Fail::Nodes.into());
        }
        let id = admit(self.fresh_nats.len(), self.max_scratch)?;
        self.known_fresh_nats.add(hash, id).ok_or(Fail::Nodes)?;
        self.fresh_nats.push(value);
        Ok(id | SCRATCH)
    }
}

fn find(base: &Base, scratch: &Base, levels: &[Reach], id: TermId) -> Option<Measured> {
    base.measured(id.0).or_else(|| {
        let at = id.scratch_index()?;
        Some(Measured {
            level: *levels.get(at)?,
            ..scratch.measured(id.0 ^ SCRATCH)?
        })
    })
}

pub(super) fn admit(len: usize, cap: usize) -> Result<u32, Code> {
    if len >= cap {
        return Err(Fail::Nodes.into());
    }
    u32::try_from(len).map_err(|_| Fail::Nodes.into())
}

#[cfg(test)]
mod level_params_test;
