use alloc::collections::{BTreeMap, BTreeSet};
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;

use crate::limits::{DEFAULT_MAX_NODES, Limits, MAX_LEVEL_HEIGHT, payload_limit};
use crate::table::{Entry, HashMixer, InternTable, hash_words, pair_key};

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub struct NameId(pub u32);

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub struct LevelId(pub u32);

impl From<NameId> for u32 {
    fn from(id: NameId) -> Self {
        id.0
    }
}

impl From<LevelId> for u32 {
    fn from(id: LevelId) -> Self {
        id.0
    }
}

#[derive(Clone, Debug)]
pub struct NameTable {
    data: String,
    offsets: Vec<usize>,
    by_name: InternTable,
    max_bytes: usize,
}

impl Default for NameTable {
    fn default() -> Self {
        Self::new()
    }
}

impl NameTable {
    #[must_use]
    pub fn new() -> Self {
        Self::with_max_bytes(payload_limit(DEFAULT_MAX_NODES))
    }

    #[must_use]
    pub fn with_max_bytes(max_bytes: usize) -> Self {
        let mut table = Self {
            data: String::new(),
            offsets: vec![0],
            by_name: InternTable::new(),
            max_bytes,
        };
        let _ = table.intern("");
        table
    }

    #[must_use]
    pub const fn len(&self) -> usize {
        self.offsets.len().saturating_sub(1)
    }

    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.len() == 0
    }

    #[must_use]
    pub fn get(&self, id: NameId) -> Option<&str> {
        let idx = usize::try_from(id.0).ok()?;
        let start = *self.offsets.get(idx)?;
        let end = *self.offsets.get(idx.checked_add(1)?)?;
        self.data.get(start..end)
    }

    #[must_use]
    pub fn lookup(&self, name: &str) -> Option<NameId> {
        self.by_name
            .find(hash_name(name), |id| self.get(NameId(id)) == Some(name))
            .map(NameId)
    }

    pub fn intern(&mut self, name: &str) -> Option<NameId> {
        let hash = hash_name(name);
        let len = self.len();
        let data = &self.data;
        let offsets = &self.offsets;
        let entry = self.by_name.entry_by(len, hash, |id| {
            let Some(idx) = usize::try_from(id).ok() else {
                return false;
            };
            let Some(&start) = offsets.get(idx) else {
                return false;
            };
            let Some(&end) = idx.checked_add(1).and_then(|next| offsets.get(next)) else {
                return false;
            };
            data.get(start..end) == Some(name)
        })?;
        match entry {
            Entry::Occupied(id) => Some(NameId(id)),
            Entry::Vacant(slot) => {
                let bytes = self.data.len().checked_add(name.len())?;
                if bytes > self.max_bytes {
                    return None;
                }
                let id = u32::try_from(len).ok()?;
                self.by_name.occupy(slot, id)?;
                self.data.push_str(name);
                self.offsets.push(self.data.len());
                Some(NameId(id))
            }
        }
    }

    pub fn intern_name(&mut self, name: &str) -> Option<NameId> {
        self.intern(name)
    }
}

fn hash_name(name: &str) -> u64 {
    let mut mixer = HashMixer::new(0x4e41_4d45);
    mixer.mix_bytes(name.as_bytes());
    mixer.finish()
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
pub enum Level {
    Zero,
    Succ(LevelId),
    Max(LevelId, LevelId),
    IMax(LevelId, LevelId),
    Param(NameId),
}

#[derive(Clone, Copy, Debug)]
struct LevelMeta {
    height: u32,
    nonzero: bool,
    zero: bool,
    has_param: bool,
}

const UNKNOWN: LevelId = LevelId(u32::MAX);

#[derive(Clone, Debug)]
pub struct LevelArena {
    nodes: Vec<Level>,
    meta: Vec<LevelMeta>,
    normal: Vec<LevelId>,
    normal_log: Vec<LevelId>,
    intern: InternTable,
    max_nodes: u32,
    max_height: u32,
    fuel: u64,
    exhausted: bool,
}

impl Default for LevelArena {
    fn default() -> Self {
        Self::new()
    }
}

impl LevelArena {
    #[must_use]
    pub fn new() -> Self {
        Self::with_limits(Limits::DEFAULT)
    }

    #[must_use]
    pub fn with_limits(limits: Limits) -> Self {
        let mut arena = Self {
            nodes: Vec::new(),
            meta: Vec::new(),
            normal: Vec::new(),
            normal_log: Vec::new(),
            intern: InternTable::new(),
            max_nodes: limits.max_nodes.max(1),
            max_height: limits.max_depth.min(MAX_LEVEL_HEIGHT),
            fuel: limits.max_steps,
            exhausted: false,
        };
        let _ = arena.intern_node(Level::Zero);
        arena
    }

    #[must_use]
    pub const fn zero(&self) -> LevelId {
        LevelId(0)
    }

    #[must_use]
    pub const fn len(&self) -> usize {
        self.nodes.len()
    }

    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.nodes.is_empty()
    }

    #[must_use]
    pub fn get(&self, id: LevelId) -> Option<Level> {
        let idx = usize::try_from(id.0).ok()?;
        self.nodes.get(idx).copied()
    }

    pub fn succ(&mut self, inner: LevelId) -> Option<LevelId> {
        self.get(inner)?;
        self.intern_node(Level::Succ(inner))
    }

    pub fn max(&mut self, lhs: LevelId, rhs: LevelId) -> Option<LevelId> {
        self.get(lhs)?;
        self.get(rhs)?;
        self.intern_node(Level::Max(lhs, rhs))
    }

    pub fn imax(&mut self, lhs: LevelId, rhs: LevelId) -> Option<LevelId> {
        self.get(lhs)?;
        self.get(rhs)?;
        self.intern_node(Level::IMax(lhs, rhs))
    }

    pub fn param(&mut self, name: NameId) -> Option<LevelId> {
        self.intern_node(Level::Param(name))
    }

    pub(crate) const fn refuel(&mut self, fuel: u64) {
        self.fuel = fuel;
        self.exhausted = false;
    }

    #[must_use]
    pub const fn exhausted(&self) -> bool {
        self.exhausted
    }

    const fn burn(&mut self) -> bool {
        if self.fuel == 0 {
            self.exhausted = true;
            return false;
        }
        self.fuel = self.fuel.saturating_sub(1);
        !self.exhausted
    }

    pub fn rollback(&mut self, len: usize) -> Option<()> {
        self.intern
            .rollback(&mut self.nodes, len, |&node| hash_level(node))?;
        self.meta.truncate(len);
        self.normal.truncate(len);
        for id in self.normal_log.drain(..) {
            if let Some(slot) = usize::try_from(id.0)
                .ok()
                .and_then(|idx| self.normal.get_mut(idx))
                && usize::try_from(slot.0).is_ok_and(|idx| idx >= len)
            {
                *slot = UNKNOWN;
            }
        }
        Some(())
    }

    #[must_use]
    pub fn fork(&self) -> Self {
        let mut forked = self.clone();
        forked.normal_log.clear();
        forked
    }

    pub fn rewind(&mut self, len: usize) {
        let _ = self
            .intern
            .rollback(&mut self.nodes, len, |&node| hash_level(node));
        self.meta.truncate(len);
        self.normal.truncate(len);
        for id in self.normal_log.drain(..) {
            let slot = usize::try_from(id.0).ok();
            if let Some(slot) = slot.and_then(|idx| self.normal.get_mut(idx)) {
                *slot = UNKNOWN;
            }
        }
    }

    fn get_meta(&self, id: LevelId) -> Option<LevelMeta> {
        self.meta.get(usize::try_from(id.0).ok()?).copied()
    }

    #[must_use]
    pub fn is_nonzero(&self, id: LevelId) -> bool {
        self.get_meta(id).is_some_and(|meta| meta.nonzero)
    }

    #[must_use]
    pub fn is_always_zero(&self, id: LevelId) -> bool {
        self.get_meta(id).is_some_and(|meta| meta.zero)
    }

    pub fn mk_max(&mut self, lhs: LevelId, rhs: LevelId) -> Option<LevelId> {
        let a = self.normalize(lhs)?;
        let b = self.normalize(rhs)?;
        self.mk_max_normalized(a, b)
    }

    pub fn mk_imax(&mut self, lhs: LevelId, rhs: LevelId) -> Option<LevelId> {
        let a = self.normalize(lhs)?;
        let b = self.normalize(rhs)?;
        self.mk_imax_normalized(a, b)
    }

    pub fn normalize(&mut self, id: LevelId) -> Option<LevelId> {
        let idx = usize::try_from(id.0).ok()?;
        let known = *self.normal.get(idx)?;
        if known != UNKNOWN {
            return Some(known);
        }
        if !self.burn() {
            return None;
        }
        let normal = self.normalize_node(id)?;
        *self.normal.get_mut(idx)? = normal;
        self.normal_log.push(id);
        Some(normal)
    }

    fn normalize_node(&mut self, id: LevelId) -> Option<LevelId> {
        match self.get(id)? {
            Level::Zero | Level::Param(_) => Some(id),
            Level::Succ(inner) => {
                let norm = self.normalize(inner)?;
                self.intern_node(Level::Succ(norm))
            }
            Level::Max(lhs, rhs) => {
                let a = self.normalize(lhs)?;
                let b = self.normalize(rhs)?;
                self.mk_max_normalized(a, b)
            }
            Level::IMax(lhs, rhs) => {
                let a = self.normalize(lhs)?;
                let b = self.normalize(rhs)?;
                self.mk_imax_normalized(a, b)
            }
        }
    }

    #[must_use]
    pub fn struct_eq(&self, lhs: LevelId, rhs: LevelId) -> bool {
        lhs == rhs
    }

    #[must_use]
    pub fn leq(&mut self, lhs: LevelId, rhs: LevelId) -> bool {
        let (Some(a), Some(b)) = (self.normalize(lhs), self.normalize(rhs)) else {
            self.exhausted = true;
            return false;
        };
        self.leq_normalized(a, b)
    }

    #[must_use]
    pub fn is_equiv(&mut self, lhs: LevelId, rhs: LevelId) -> bool {
        if lhs == rhs {
            return true;
        }
        let (Some(a), Some(b)) = (self.normalize(lhs), self.normalize(rhs)) else {
            self.exhausted = true;
            return false;
        };
        if a == b {
            return true;
        }
        self.leq_normalized(b, a) && self.leq_normalized(a, b)
    }

    #[must_use]
    pub fn is_zero_equiv(&mut self, id: LevelId) -> bool {
        let zero = self.zero();
        self.is_equiv(id, zero)
    }

    #[must_use]
    pub fn all_params_declared(&self, id: LevelId, declared: &[NameId]) -> bool {
        let mut stack = vec![id];
        let mut visited = BTreeSet::new();
        while let Some(cur) = stack.pop() {
            if !visited.insert(cur) {
                continue;
            }
            let Some(node) = self.get(cur) else {
                return false;
            };
            match node {
                Level::Zero => {}
                Level::Param(name) => {
                    if !declared.contains(&name) {
                        return false;
                    }
                }
                Level::Succ(inner) => stack.push(inner),
                Level::Max(lhs, rhs) | Level::IMax(lhs, rhs) => {
                    stack.push(lhs);
                    stack.push(rhs);
                }
            }
        }
        true
    }

    pub fn subst_params(
        &mut self,
        id: LevelId,
        params: &[NameId],
        args: &[LevelId],
    ) -> Option<LevelId> {
        if params.len() != args.len() {
            return None;
        }
        if params.is_empty() || !self.get_meta(id)?.has_param {
            return Some(id);
        }
        let mut memo: BTreeMap<LevelId, LevelId> = BTreeMap::new();
        let mut stack = vec![id];
        while let Some(&cur) = stack.last() {
            let value = match self.get(cur)? {
                Level::Zero => cur,
                Level::Param(name) => params
                    .iter()
                    .zip(args)
                    .find_map(|(&param, &arg)| (param == name).then_some(arg))
                    .unwrap_or(cur),
                Level::Succ(inner) => {
                    let Some(&next) = memo.get(&inner) else {
                        stack.push(inner);
                        continue;
                    };
                    self.succ(next)?
                }
                Level::Max(lhs, rhs) | Level::IMax(lhs, rhs) => {
                    let (Some(&a), Some(&b)) = (memo.get(&lhs), memo.get(&rhs)) else {
                        stack.extend([lhs, rhs]);
                        continue;
                    };
                    if (a, b) == (lhs, rhs) {
                        cur
                    } else if matches!(self.get(cur), Some(Level::Max(..))) {
                        self.mk_max(a, b)?
                    } else {
                        self.mk_imax(a, b)?
                    }
                }
            };
            memo.insert(cur, value);
            stack.pop();
        }
        memo.get(&id).copied()
    }

    fn mk_max_normalized(&mut self, lhs: LevelId, rhs: LevelId) -> Option<LevelId> {
        if !self.burn() {
            return None;
        }
        if lhs == rhs {
            return Some(lhs);
        }
        if self.is_always_zero(lhs) {
            return Some(rhs);
        }
        if self.is_always_zero(rhs) {
            return Some(lhs);
        }
        if let (Some(Level::Succ(a)), Some(Level::Succ(b))) = (self.get(lhs), self.get(rhs)) {
            let inner = self.mk_max_normalized(a, b)?;
            return self.intern_node(Level::Succ(inner));
        }
        if self.leq_normalized(rhs, lhs) {
            return Some(lhs);
        }
        if self.leq_normalized(lhs, rhs) {
            return Some(rhs);
        }
        let (first, second) = if lhs.0 <= rhs.0 {
            (lhs, rhs)
        } else {
            (rhs, lhs)
        };
        self.intern_node(Level::Max(first, second))
    }

    fn mk_imax_normalized(&mut self, lhs: LevelId, rhs: LevelId) -> Option<LevelId> {
        if !self.burn() {
            return None;
        }
        if self.is_always_zero(rhs) {
            return Some(self.zero());
        }
        if self.is_nonzero(rhs) {
            return self.mk_max_normalized(lhs, rhs);
        }
        if lhs == rhs || lhs == self.zero() {
            return Some(rhs);
        }
        if let Some(Level::Succ(inner)) = self.get(lhs)
            && self.is_always_zero(inner)
        {
            return Some(rhs);
        }
        match self.get(rhs)? {
            Level::Max(b, c) => {
                let ab = self.mk_imax_normalized(lhs, b)?;
                let ac = self.mk_imax_normalized(lhs, c)?;
                self.mk_max_normalized(ab, ac)
            }
            Level::IMax(b, c) => {
                let ab = self.mk_max_normalized(lhs, b)?;
                self.mk_imax_normalized(ab, c)
            }
            Level::Param(_) => self.intern_node(Level::IMax(lhs, rhs)),
            Level::Zero | Level::Succ(_) => None,
        }
    }

    fn leq_normalized(&mut self, lhs: LevelId, rhs: LevelId) -> bool {
        self.leq_offset(lhs, 0, rhs, &mut Vec::new())
    }

    fn leq_offset(
        &mut self,
        lhs: LevelId,
        offset: u32,
        rhs: LevelId,
        positive: &mut Vec<NameId>,
    ) -> bool {
        if !self.burn() {
            return false;
        }
        if lhs == rhs && offset == 0 {
            return true;
        }
        match self.get(lhs) {
            Some(Level::Zero) => self.covers(rhs, None, offset, positive),
            Some(Level::Param(p)) => {
                self.covers(rhs, None, offset, positive)
                    && self.covers(rhs, Some(p), offset, positive)
            }
            Some(Level::Succ(inner)) => offset
                .checked_add(1)
                .is_some_and(|next| self.leq_offset(inner, next, rhs, positive)),
            Some(Level::Max(a, b)) => {
                self.leq_offset(a, offset, rhs, positive)
                    && self.leq_offset(b, offset, rhs, positive)
            }
            Some(Level::IMax(a, b)) => {
                let Some(Level::Param(p)) = self.get(b) else {
                    return false;
                };
                if !self.leq_offset(b, offset, rhs, positive) {
                    return false;
                }
                positive.push(p);
                let ok = self.leq_offset(a, offset, rhs, positive);
                positive.pop();
                ok
            }
            None => false,
        }
    }

    fn covers(
        &mut self,
        rhs: LevelId,
        unbounded: Option<NameId>,
        offset: u32,
        positive: &[NameId],
    ) -> bool {
        if !self.burn() {
            return false;
        }
        if unbounded.is_none() && offset == 0 {
            return true;
        }
        match self.get(rhs) {
            Some(Level::Param(p)) => unbounded.map_or_else(
                || offset == 1 && positive.contains(&p),
                |target| p == target && offset == 0,
            ),
            Some(Level::Succ(inner)) => {
                self.covers(inner, unbounded, offset.saturating_sub(1), positive)
            }
            Some(Level::Max(a, b)) => {
                self.covers(a, unbounded, offset, positive)
                    || self.covers(b, unbounded, offset, positive)
            }
            Some(Level::IMax(a, b)) => {
                let Some(Level::Param(p)) = self.get(b) else {
                    return false;
                };
                (unbounded == Some(p) || positive.contains(&p))
                    && (self.covers(a, unbounded, offset, positive)
                        || self.covers(b, unbounded, offset, positive))
            }
            Some(Level::Zero) | None => false,
        }
    }

    fn intern_node(&mut self, node: Level) -> Option<LevelId> {
        match self.intern.entry(&self.nodes, &node, |&v| hash_level(v))? {
            Entry::Occupied(id) => Some(LevelId(id)),
            Entry::Vacant(slot) => {
                let meta = self.node_meta(node)?;
                if meta.height > self.max_height
                    || self.nodes.len() >= usize::try_from(self.max_nodes).ok()?
                {
                    return None;
                }
                let id = self.intern.insert(slot, &mut self.nodes, node)?;
                self.meta.push(meta);
                self.normal.push(UNKNOWN);
                Some(LevelId(id))
            }
        }
    }

    fn node_meta(&self, node: Level) -> Option<LevelMeta> {
        Some(match node {
            Level::Zero => LevelMeta {
                height: 0,
                nonzero: false,
                zero: true,
                has_param: false,
            },
            Level::Param(_) => LevelMeta {
                height: 0,
                nonzero: false,
                zero: false,
                has_param: true,
            },
            Level::Succ(inner) => {
                let inner = self.get_meta(inner)?;
                LevelMeta {
                    height: inner.height.checked_add(1)?,
                    nonzero: true,
                    zero: false,
                    has_param: inner.has_param,
                }
            }
            Level::Max(lhs, rhs) | Level::IMax(lhs, rhs) => {
                let imax = matches!(node, Level::IMax(..));
                let lhs = self.get_meta(lhs)?;
                let rhs = self.get_meta(rhs)?;
                LevelMeta {
                    height: lhs.height.max(rhs.height).checked_add(1)?,
                    nonzero: rhs.nonzero || (!imax && lhs.nonzero),
                    zero: rhs.zero && (imax || lhs.zero),
                    has_param: lhs.has_param || rhs.has_param,
                }
            }
        })
    }
}

fn hash_level(node: Level) -> u64 {
    let (tag, a, b) = match node {
        Level::Zero => (0, 0, 0),
        Level::Succ(inner) => (1, inner.0, 0),
        Level::Max(lhs, rhs) => (2, lhs.0, rhs.0),
        Level::IMax(lhs, rhs) => (3, lhs.0, rhs.0),
        Level::Param(name) => (4, name.0, 0),
    };
    hash_words(pair_key(a, b), tag)
}

#[cfg(test)]
mod tests {
    use alloc::boxed::Box;
    use alloc::vec::Vec;

    use super::{Level, LevelArena, LevelId, NameId};
    use crate::limits::Limits;

    #[derive(Clone, Debug, Eq, PartialEq)]
    enum Term {
        Zero,
        Param(u32),
        Succ(Box<Self>),
        Max(Box<Self>, Box<Self>),
        IMax(Box<Self>, Box<Self>),
    }
    use Term::{Param, Zero};

    fn succ(x: &Term) -> Term {
        Term::Succ(Box::new(x.clone()))
    }

    fn max(x: &Term, y: &Term) -> Term {
        Term::Max(Box::new(x.clone()), Box::new(y.clone()))
    }

    fn imax(x: &Term, y: &Term) -> Term {
        Term::IMax(Box::new(x.clone()), Box::new(y.clone()))
    }

    impl Term {
        fn build(&self, arena: &mut LevelArena) -> Option<LevelId> {
            match self {
                Self::Zero => Some(arena.zero()),
                Self::Param(p) => arena.param(NameId(*p)),
                Self::Succ(x) => {
                    let x = x.build(arena)?;
                    arena.succ(x)
                }
                Self::Max(x, y) => {
                    let (x, y) = (x.build(arena)?, y.build(arena)?);
                    arena.max(x, y)
                }
                Self::IMax(x, y) => {
                    let (x, y) = (x.build(arena)?, y.build(arena)?);
                    arena.imax(x, y)
                }
            }
        }

        fn at(&self, params: [u32; 3]) -> u32 {
            match self {
                Self::Zero => 0,
                Self::Param(p) => params
                    .into_iter()
                    .zip(0..)
                    .fold(0, |found, (value, id)| if id == *p { value } else { found }),
                Self::Succ(x) => x.at(params).saturating_add(1),
                Self::Max(x, y) => x.at(params).max(y.at(params)),
                Self::IMax(x, y) => match y.at(params) {
                    0 => 0,
                    y => x.at(params).max(y),
                },
            }
        }

        fn settled(&self) -> bool {
            match self {
                Self::Zero | Self::Param(_) => true,
                Self::Succ(x) => x.settled(),
                Self::Max(..) | Self::IMax(..) => false,
            }
        }

        fn values(&self) -> Vec<u32> {
            let side = 0..7_u32;
            let pairs = side.clone().flat_map(|u| side.clone().map(move |v| (u, v)));
            pairs
                .flat_map(|(u, v)| side.clone().map(move |w| [u, v, w]))
                .map(|params| self.at(params))
                .collect()
        }

        fn height(&self) -> u32 {
            match self {
                Self::Zero | Self::Param(_) => 0,
                Self::Succ(x) => x.height().saturating_add(1),
                Self::Max(x, y) | Self::IMax(x, y) => x.height().max(y.height()).saturating_add(1),
            }
        }
    }

    fn read(arena: &LevelArena, id: LevelId) -> Option<Term> {
        let node = |id| read(arena, id);
        Some(match arena.get(id)? {
            Level::Zero => Zero,
            Level::Param(p) => Param(p.0),
            Level::Succ(x) => succ(&node(x)?),
            Level::Max(x, y) => max(&node(x)?, &node(y)?),
            Level::IMax(x, y) => imax(&node(x)?, &node(y)?),
        })
    }

    fn tallest_while_normalizing(term: &Term) -> Option<(Term, u32)> {
        let mut arena = LevelArena::new();
        let id = term.build(&mut arena)?;
        let normal = arena.normalize(id)?;
        let nodes = (0..u32::try_from(arena.len()).ok()?).map(|n| read(&arena, LevelId(n)));
        let heights = nodes.map(|term| term.map(|term| term.height()));
        let tallest = heights.collect::<Option<Vec<_>>>()?.into_iter().max()?;
        Some((read(&arena, normal)?, tallest))
    }

    struct Draw(u32);

    impl Draw {
        const fn below(&mut self, bound: u32) -> u32 {
            self.0 ^= self.0 << 13;
            self.0 ^= self.0 >> 17;
            self.0 ^= self.0 << 5;
            match self.0.checked_rem(bound) {
                Some(value) => value,
                None => 0,
            }
        }

        fn term(&mut self, depth: u32) -> Term {
            let next = depth.saturating_sub(1);
            match self.below(if depth == 0 { 4 } else { 10 }) {
                0 => Zero,
                p @ 1..=3 => Param(p.saturating_sub(1)),
                4 | 5 => succ(&self.term(next)),
                6 | 7 => max(&self.term(next), &self.term(next)),
                _ => imax(&self.term(next), &self.term(next)),
            }
        }
    }

    fn known() -> Vec<(Term, Term, bool, bool)> {
        let (u, v, w) = (Param(0), Param(1), Param(2));
        let (one, su, sv) = (succ(&Zero), succ(&u), succ(&v));
        let (inner, right) = (imax(&su, &v), imax(&su, &w));
        let nested = imax(&su, &inner);
        let (sort, reduced) = (max(&one, &nested), max(&one, &inner));
        let distributed = imax(&su, &max(&v, &w));
        let split = max(&inner, &right);
        let guarded = imax(&inner, &w);
        let lifted = imax(&sv, &v);
        let joined = max(&one, &lifted);
        [
            (&Zero, &u, true, false),
            (&one, &su, true, false),
            (&u, &u, true, true),
            (&u, &su, true, false),
            (&u, &v, false, false),
            (&u, &max(&u, &v), true, false),
            (&v, &max(&u, &v), true, false),
            (&max(&u, &v), &max(&v, &u), true, true),
            (&imax(&u, &v), &max(&u, &v), true, false),
            (&imax(&u, &sv), &max(&u, &sv), true, true),
            (&max(&u, &one), &imax(&u, &one), true, true),
            (&imax(&one, &u), &u, true, true),
            (&sort, &reduced, true, true),
            (&su, &sort, false, false),
            (&sort, &nested, false, true),
            (&v, &nested, true, false),
            (&distributed, &split, true, true),
            (&distributed, &inner, false, true),
            (&guarded, &split, true, false),
            (&right, &guarded, false, false),
            (&sv, &joined, true, true),
            (&sv, &lifted, false, true),
        ]
        .map(|(x, y, below, above)| (x.clone(), y.clone(), below, above))
        .into()
    }

    #[test]
    fn levels_agree_with_their_values() -> Result<(), &'static str> {
        let mut draw = Draw(0x6c76_6c31);
        let mut arena = LevelArena::new();
        let known = known();
        let mut terms: Vec<Term> = known
            .iter()
            .flat_map(|(x, y, ..)| [x.clone(), y.clone()])
            .collect();
        for (x, y, below, above) in known {
            let (left, right) = (x.build(&mut arena), y.build(&mut arena));
            let (left, right) = (left.ok_or("left")?, right.ok_or("right")?);
            assert_eq!(arena.leq(left, right), below, "{x:?} <= {y:?}");
            assert_eq!(arena.leq(right, left), above, "{y:?} <= {x:?}");
        }
        terms.extend((0..128).map(|_| draw.term(3)));
        let one = arena.succ(arena.zero()).ok_or("one")?;
        let mut pairs = 0_u32;
        for x in &terms {
            let id = x.build(&mut arena).ok_or("build")?;
            let values = x.values();
            let normal = arena.normalize(id).ok_or("normalize")?;
            assert_eq!(arena.normalize(normal), Some(normal), "{x:?}");
            assert!(normal == id || !x.settled(), "{x:?}");
            let zero = arena.zero();
            assert_eq!(arena.is_nonzero(id), !values.contains(&0), "{x:?}");
            assert_eq!(arena.is_always_zero(id), values.iter().all(|&n| n == 0));
            let next = arena.succ(id).ok_or("succ")?;
            let raised = arena.normalize(next);
            assert_eq!(arena.mk_imax(id, zero), Some(zero), "{x:?}");
            for (lhs, rhs) in [(zero, id), (one, id), (id, id)] {
                assert_eq!(arena.mk_imax(lhs, rhs), Some(normal), "{x:?}");
            }
            for (lhs, rhs) in [(id, zero), (zero, id), (id, id)] {
                assert_eq!(arena.mk_max(lhs, rhs), Some(normal), "{x:?}");
            }
            assert_eq!(arena.mk_max(id, next), raised, "{x:?}");
            for y in &terms {
                let other = y.build(&mut arena).ok_or("build")?;
                assert_eq!(id == other, x == y, "{x:?} {y:?}");
                assert_eq!(arena.struct_eq(id, other), x == y, "{x:?} {y:?}");
                let others = y.values();
                let below = values.iter().zip(&others).all(|(a, b)| a <= b);
                assert_eq!(arena.leq(id, other), below, "{x:?} <= {y:?}");
                assert_eq!(arena.is_equiv(id, other), values == others);
                let raw = arena.max(id, other).ok_or("raw max")?;
                assert_eq!(arena.normalize(raw), arena.mk_max(id, other));
                let raw = arena.imax(id, other).ok_or("raw imax")?;
                assert_eq!(arena.normalize(raw), arena.mk_imax(id, other));
                let above = arena.succ(other).ok_or("succ")?;
                for (lhs, rhs) in [
                    (arena.mk_max(id, other), arena.mk_max(other, id)),
                    (arena.mk_max(id, above), arena.mk_imax(id, above)),
                ] {
                    let (lhs, rhs) = (lhs.ok_or("lhs")?, rhs.ok_or("rhs")?);
                    assert!(arena.is_equiv(lhs, rhs), "{x:?} {y:?}");
                    if matches!((x, y), (Param(_), Param(_))) {
                        assert_eq!(lhs, rhs, "{x:?} {y:?}");
                        assert!(arena.struct_eq(lhs, rhs), "{x:?} {y:?}");
                    }
                }
                pairs = pairs.saturating_add(1);
            }
        }
        assert_eq!(pairs, 172 * 172);
        Ok(())
    }

    #[test]
    fn limits_and_rollback_fail_closed() -> Result<(), &'static str> {
        let mut draw = Draw(0x6c69_6d74);
        let (mut unbuilt, mut refused, mut kept) = (0_u32, 0_u32, 0_u32);
        let lifted = imax(&succ(&Param(0)), &max(&Param(1), &Param(2)));
        let lifted = succ(&succ(&succ(&lifted)));
        for round in 0..256 {
            let (max_depth, max_nodes) = match round {
                0 => (8, 64),
                1 => (5, 64),
                _ => (draw.below(9), 1024),
            };
            let mut arena = LevelArena::with_limits(Limits {
                max_steps: if round == 0 { 64 } else { 1 << 20 },
                max_depth,
                max_nodes,
            });
            let u = Param(1).build(&mut arena).ok_or("u")?;
            let early = imax(&Param(1), &succ(&Param(2))).build(&mut arena);
            assert_eq!(early.is_some(), max_depth >= 2);
            let mark = arena.len();
            for _ in 0..2 {
                let tower = (0..max_depth).fold(Zero, |x, _| succ(&x));
                let top = tower.build(&mut arena).ok_or("tower")?;
                assert_eq!(arena.succ(top), None);
                assert_eq!(arena.imax(top, u), None);
                let term = match round {
                    0 => imax(&Param(1), &Param(1)),
                    1 => lifted.clone(),
                    _ => draw.term(5),
                };
                let built = term.build(&mut arena);
                assert_eq!(built.is_some(), term.height() <= max_depth, "{term:?}");
                if let Some(id) = built {
                    let (roomy, tallest) = tallest_while_normalizing(&term).ok_or("roomy")?;
                    let normal = arena.normalize(id);
                    assert_eq!(normal.is_some(), tallest <= max_depth, "{term:?}");
                    if round == 0 {
                        assert_eq!(normal, Some(u));
                    }
                    if let Some(normal) = normal {
                        assert!(arena.is_equiv(id, normal), "{term:?}");
                        let normal = read(&arena, normal).ok_or("normal")?;
                        assert_eq!(normal.values(), term.values(), "{term:?}");
                        assert_eq!(normal.height(), roomy.height(), "{term:?}");
                        assert!(round != 0 || normal == Param(1), "{normal:?}");
                        kept = kept.saturating_add(1);
                    } else {
                        refused = refused.saturating_add(1);
                    }
                    assert!(round != 1 || normal.is_none());
                } else {
                    unbuilt = unbuilt.saturating_add(1);
                }
                if let Some(id) = early {
                    let normal = arena.normalize(id).ok_or("early")?;
                    assert!(usize::try_from(normal.0).is_ok_and(|id| id >= mark));
                }
                arena.rollback(mark).ok_or("rollback")?;
                assert_eq!(arena.len(), mark);
                assert_eq!(arena.normalize(u), Some(u));
                if let Some(id) = early {
                    let normal = arena.normalize(id).ok_or("early")?;
                    assert!(arena.get(normal).is_some(), "stale normal form");
                    arena.rollback(mark).ok_or("rollback")?;
                }
            }
            assert!(!arena.exhausted());
            arena.refuel(0);
            let other = if max_depth == 0 {
                Param(2)
            } else {
                succ(&Zero)
            };
            let other = other.build(&mut arena).ok_or("other")?;
            assert!(!arena.is_equiv(other, u));
            assert!(arena.exhausted());
            let full = usize::try_from(max_nodes).map_err(|_| "nodes")?;
            while arena.len() < full {
                let id = u32::try_from(arena.len()).map_err(|_| "id")?;
                arena.param(NameId(id.saturating_add(9))).ok_or("room")?;
            }
            assert_eq!(arena.param(NameId(0)), None);
            assert_eq!(arena.param(NameId(1)), Some(u));
        }
        assert!(unbuilt > 0 && refused > 0 && kept > 0);
        Ok(())
    }

    #[test]
    fn level_order_matches_concrete_valuations() -> Result<(), &'static str> {
        let mut arena = LevelArena::new();
        let u = arena.param(NameId(1)).ok_or("u")?;
        let v = arena.param(NameId(2)).ok_or("v")?;
        let mut terms = alloc::vec![arena.zero(), u, v];
        for _ in 0..2 {
            let old = terms.clone();
            for &x in &old {
                terms.push(arena.succ(x).ok_or("succ")?);
                for &y in &old {
                    terms.push(arena.max(x, y).ok_or("max")?);
                    terms.push(arena.imax(x, y).ok_or("imax")?);
                }
            }
            terms.sort_unstable();
            terms.dedup();
        }
        let mut values = alloc::vec![alloc::vec![]; terms.len()];
        for x in 0_u32..=4 {
            for y in 0_u32..=4 {
                let mut valuation = alloc::collections::BTreeMap::<_, u32>::new();
                for (&term, row) in terms.iter().zip(&mut values) {
                    let get = |id| valuation.get(&id).copied().ok_or("missing level");
                    let value = match arena.get(term).ok_or("node")? {
                        super::Level::Zero => 0,
                        super::Level::Param(p) => {
                            if p == NameId(1) {
                                x
                            } else {
                                y
                            }
                        }
                        super::Level::Succ(b) => get(b)?.saturating_add(1),
                        super::Level::Max(b, c) => get(b)?.max(get(c)?),
                        super::Level::IMax(b, c) => {
                            if get(c)? == 0 {
                                0
                            } else {
                                get(b)?.max(get(c)?)
                            }
                        }
                    };
                    valuation.insert(term, value);
                    row.push(value);
                }
            }
        }
        let normalized = terms
            .iter()
            .map(|&t| arena.normalize(t).ok_or("normalize"))
            .collect::<Result<alloc::vec::Vec<_>, _>>()?;
        for (&lhs, xs) in normalized.iter().zip(&values) {
            for (&rhs, ys) in normalized.iter().zip(&values) {
                assert_eq!(
                    arena.leq_normalized(lhs, rhs),
                    xs.iter().zip(ys).all(|(x, y)| x <= y),
                    "{lhs:?} <= {rhs:?}"
                );
            }
        }
        Ok(())
    }

    #[test]
    fn name_table_arena_matches_reference_model_and_enforces_byte_limits() {
        let pieces = [
            "",
            "a",
            "Nat.add",
            "0",
            "18446744073709551615",
            "αβγ",
            "π😀中文",
            "x\\.y\\\\z",
            "Foo.Bar.Baz.0",
        ];
        for cap in [0_usize, 1, 7, 32, 128, 4_096] {
            let mut table = super::NameTable::with_max_bytes(cap);
            let mut names = alloc::vec![alloc::string::String::new()];
            let mut index = alloc::collections::BTreeMap::new();
            index.insert(alloc::string::String::new(), NameId(0));
            let mut used = 0_usize;
            let mut state = 0x517c_c1b7_2722_0a95_u64.wrapping_add(u64::try_from(cap).unwrap_or(0));
            for step in 0..300_usize {
                state ^= state << 13;
                state ^= state >> 7;
                state ^= state << 17;
                let a = pieces
                    .get(usize::try_from(state).unwrap_or(0) % pieces.len())
                    .copied()
                    .unwrap_or("");
                let b = pieces
                    .get(usize::try_from(state.wrapping_shr(8)).unwrap_or(0) % pieces.len())
                    .copied()
                    .unwrap_or("");
                let candidate = if step % 3 == 0 {
                    alloc::string::String::from(a)
                } else {
                    alloc::format!("{a}.{b}.{step}")
                };
                let got = table.intern(&candidate);
                if let Some(&existing) = index.get(&candidate) {
                    assert_eq!(got, Some(existing), "cap={cap} step={step}");
                } else if used.checked_add(candidate.len()).is_some_and(|n| n <= cap) {
                    let expected = NameId(u32::try_from(names.len()).unwrap_or(u32::MAX));
                    assert_eq!(got, Some(expected), "cap={cap} step={step}");
                    used = used.saturating_add(candidate.len());
                    index.insert(candidate.clone(), expected);
                    names.push(candidate);
                } else {
                    assert_eq!(got, None, "cap={cap} step={step}");
                }
                assert_eq!(table.len(), names.len());
                assert!(!table.is_empty());
            }
            for (at, expected) in names.iter().enumerate() {
                let id = NameId(u32::try_from(at).unwrap_or(u32::MAX));
                assert_eq!(table.get(id), Some(expected.as_str()));
                assert_eq!(table.lookup(expected), Some(id));
            }
            let end = u32::try_from(names.len()).unwrap_or(u32::MAX);
            assert_eq!(table.get(NameId(end)), None);
            assert_eq!(table.get(NameId(end.saturating_add(1))), None);
            assert_eq!(table.get(NameId(u32::MAX)), None);
        }
    }
}
