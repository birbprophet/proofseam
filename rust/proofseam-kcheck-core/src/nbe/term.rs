use alloc::collections::BTreeSet;
use alloc::vec;
use alloc::vec::Vec;

use super::fail::{Code, Fail};
use super::layer::Layer;
use super::stack::{Chunks, Stack};
use super::table::{Memo, hash2, index, pair, split};
use crate::level::{Level, LevelArena, LevelId, NameId};

pub(super) const SCRATCH: u32 = 1 << 31;
const FAR: u32 = 1 << 31;
const UNSET: u32 = u32::MAX;
pub(super) const APP: u64 = 4;
const SIZE_BITS: u32 = 8;
pub(super) const SIZE_MAX: u32 = (1 << SIZE_BITS) - 1;
pub(super) const SHARED: u32 = 1 << 31;
const SEEN: u32 = 1 << 30;
const FLAGS: u32 = SHARED | SEEN;
const PARAMS_MAX: u32 = (1 << 22) - 1;
const FEW: usize = 64;
const CHUNK: usize = 1 << 20;
const MARKS: usize = 1 << 14;

pub type Held<'a> = Chunks<'a, Term, CHUNK>;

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
    pub(super) shape: u32,
}

const _: () = assert!(core::mem::size_of::<Term>() <= 24);

#[derive(Clone, Copy, Debug)]
pub struct Measured {
    pub(super) term: Term,
    pub(super) range: u32,
    pub(super) level: u32,
}

pub(super) const INVALID: Term = Term {
    node: Node::BVar(u32::MAX),
    mask: FAR,
    shape: 0,
};

#[derive(Clone, Debug, Default)]
pub struct Base {
    terms: Stack<Term, CHUNK>,
    far: Stack<u32, MARKS>,
    marks: Stack<(u64, u32), MARKS>,
    settled: usize,
}

impl Base {
    pub(super) const fn share(&mut self) {
        self.terms.share();
        self.far.share();
        self.marks.share();
    }

    pub(super) const fn settle(&mut self) {
        self.settled = self.terms.len();
    }

    #[must_use]
    pub const fn len(&self) -> usize {
        self.terms.len()
    }

    #[must_use]
    pub fn all(&self) -> Held<'_> {
        self.terms.chunks()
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
            level: 0,
        })
    }

    #[inline(never)]
    fn reach(&self, at: u32) -> u32 {
        let mark = self.marks.get(index(at.wrapping_shr(6)));
        let far = mark.and_then(|&(marks, start)| {
            let own = 1_u64.wrapping_shl(at);
            let before = (marks & own.wrapping_sub(1)).count_ones();
            self.far.get(index(start.wrapping_add(before)))
        });
        far.copied().unwrap_or(u32::MAX)
    }

    fn mark(&mut self, range: u32) -> Option<()> {
        let at = self.terms.len();
        let start = u32::try_from(self.far.len()).ok()?;
        let block = at.wrapping_shr(6);
        while self.marks.len() <= block {
            self.marks.push((0, start));
        }
        self.marks.alter(block)?.0 |= 1_u64.wrapping_shl(u32::try_from(at).ok()?);
        self.far.push(range);
        Some(())
    }

    #[inline]
    pub(super) fn gather(&self, ahead: &[[u32; 2]]) {
        let mut seen = 0;
        for at in ahead.as_flattened() {
            seen |= self.get(at & !SCRATCH).map_or(0, |term| term.shape);
        }
        core::hint::black_box(seen);
    }

    #[inline]
    pub(super) fn refer(&mut self, at: u32) -> Option<(u32, u32)> {
        let at = index(at);
        if at < self.settled {
            let term = self.terms.get(at)?;
            return Some((term.mask, term.shape & !FLAGS));
        }
        let Some(term) = self.terms.recent(at) else {
            return self.refer_older(at);
        };
        term.refer();
        Some((term.mask, term.shape & !FLAGS))
    }

    #[inline(never)]
    fn refer_older(&mut self, at: usize) -> Option<(u32, u32)> {
        let term = self.terms.alter(at)?;
        term.refer();
        Some((term.mask, term.shape & !FLAGS))
    }

    pub(super) fn clear(&mut self) {
        self.terms.clear();
        self.far.clear();
        self.marks.clear();
    }

    pub(super) fn push(&mut self, made: &Measured) -> Option<()> {
        if made.term.uses_far() {
            self.mark(made.range)?;
        }
        self.terms.push(made.term);
        Some(())
    }

    #[inline]
    pub(super) fn apply(&mut self, meta: &mut Meta<'_>, f: u32, x: u32) -> Option<()> {
        let (function, shape) = self.refer(f)?;
        let (arg, other) = self.refer(x)?;
        let mask = function | arg;
        let shape = if (shape ^ other) <= SIZE_MAX || other <= SIZE_MAX {
            grown(shape, other & SIZE_MAX)
        } else {
            let params = meta.union(shape.wrapping_shr(SIZE_BITS), other.wrapping_shr(SIZE_BITS));
            grown(
                params.ok()?.wrapping_shl(SIZE_BITS) | shape & SIZE_MAX,
                other & SIZE_MAX,
            )
        };
        if mask & FAR != 0 {
            let range = |at| Some(self.range(at, self.get(at)?));
            let range = range(f)?.max(range(x)?);
            self.mark(range)?;
        }
        self.terms.push(Term {
            node: Node::App(TermId(f), TermId(x)),
            mask,
            shape,
        });
        Some(())
    }
}

impl Term {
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

    #[inline]
    const fn refer(&mut self) {
        self.shape |= SEEN | (self.shape & SEEN).wrapping_shl(1);
    }
}

pub(super) fn hash_node(node: Node) -> u32 {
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
    pub(super) max_payload: usize,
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

    pub const fn share(&mut self) {
        self.lists.share();
        self.sets.share();
    }

    #[must_use]
    pub fn snapshot(&self) -> Self {
        Self {
            lists: self.lists.clone(),
            below_params: &[],
            list_params: self.list_params.clone(),
            sets: self.sets.clone(),
            unions: Memo::new(1 << 16, true),
            ..*self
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

    pub(super) fn forget(&mut self) {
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

    fn param_set(&mut self, set: Vec<NameId>) -> Result<u32, Code> {
        if let Some(id) = self.sets.find(&set) {
            return Ok(id);
        }
        self.charge(set.len().saturating_mul(4).saturating_add(24))?;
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

    fn level_params(&mut self, arena: &LevelArena, level: LevelId) -> Result<u32, Code> {
        let mut level = level;
        while let Some(Level::Succ(inner)) = arena.get(level) {
            level = inner;
        }
        match arena.get(level) {
            Some(Level::Zero) => return Ok(0),
            Some(Level::Param(name)) => return self.param_set(vec![name]),
            _ => {}
        }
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
        look: impl Fn(TermId) -> Option<Measured>,
    ) -> Result<Measured, Code> {
        let params = match node {
            Node::Sort(level) => self.level_params(arena, level)?,
            Node::Const { levels, .. } => self.params_of(arena, levels)?,
            _ => return self.shape(node, look),
        };
        Ok(Measured {
            term: Term {
                node,
                mask: 0,
                shape: params.wrapping_shl(SIZE_BITS) | 1,
            },
            range: 0,
            level: 0,
        })
    }

    pub fn shape(
        &mut self,
        node: Node,
        look: impl Fn(TermId) -> Option<Measured>,
    ) -> Result<Measured, Code> {
        let leaf = Measured {
            term: Term {
                node,
                mask: 0,
                shape: 1,
            },
            range: 0,
            level: 0,
        };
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
                        shape: info.term.shape & !FLAGS,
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
mod tests {
    use alloc::collections::BTreeSet;
    use alloc::vec::Vec;

    use super::super::source::{Binding, Records, Source};
    use super::super::table::index;
    use super::INVALID;
    use crate::expr::ExportNode;
    use crate::level::LevelArena;

    struct One(Option<(u32, u32)>, Option<Binding>);

    impl Records for One {
        fn application(&mut self, _: usize) -> Option<(u32, u32)> {
            self.0.take()
        }

        fn binding(&mut self, _: usize) -> Option<Binding> {
            self.1.take()
        }
    }

    #[test]
    fn every_term_reports_its_range_mask_and_repeated_use() {
        let levels = LevelArena::new();
        let mut state = 11_u64;
        let mut next = |bound: usize| {
            state = state.wrapping_mul(0x5851_f42d_4c95_7f2d).wrapping_add(1);
            u32::try_from((state >> 33) % u64::try_from(bound).unwrap_or(1)).unwrap_or(0)
        };
        let mut far = 0;
        for _ in 0..40 {
            let mut source = Source::new(u32::MAX);
            let mut model: Vec<(BTreeSet<u32>, u32, bool)> = Vec::new();
            let mut settled = 0;
            for _ in 0..600 {
                if next(200) == 0 {
                    source.settle();
                    settled = model.len();
                }
                let kind = if model.is_empty() { 0 } else { next(6) };
                let (a, b) = (next(model.len().max(1)), next(model.len().max(1)));
                let mut wide = false;
                let used = if kind < 2 {
                    let idx = match next(3) {
                        0 => next(30),
                        1 => next(8) + 28,
                        _ => next(400),
                    };
                    assert!(source.push_export(&levels, ExportNode::BVar(idx)).is_some());
                    BTreeSet::from([idx])
                } else {
                    let bound = kind >= 4;
                    let mut records = One(
                        (!bound).then_some((a, b)),
                        bound.then_some(Binding {
                            is_forall: kind == 5,
                            ty: a,
                            body: b,
                        }),
                    );
                    assert_eq!(source.append_run(1, &mut records), Some(1));
                    let mut used = BTreeSet::new();
                    for (at, under) in [(a, 0), (b, u32::from(bound))] {
                        if let Some((free, uses, deep)) = model.get_mut(index(at)) {
                            wide |= *deep;
                            *uses += u32::from(index(at) >= settled);
                            used.extend(free.iter().filter_map(|idx| idx.checked_sub(under)));
                        }
                    }
                    used
                };
                wide |= used.last().is_some_and(|&last| last > 30);
                model.push((used, 0, wide));
            }
            for (at, (used, uses, wide)) in (0..).zip(&model) {
                let term = source.base().get(at).copied().unwrap_or(INVALID);
                let range = used.last().map_or(0, |last| last + 1);
                far += u32::from(range > 31);
                assert_eq!(source.base().range(at, &term), range);
                assert_eq!((term.closed(), term.uses_far()), (range == 0, range > 31));
                assert_eq!(term.shared(), *uses > 1);
                for idx in 0..31 {
                    let marked = term.mask >> idx & 1 != 0;
                    let known = used.contains(&idx);
                    let rounded = marked && *wide && idx < range;
                    assert!(marked == known || rounded, "{idx} {range}");
                }
            }
        }
        assert!(far > 1_000, "{far}");
    }
}
