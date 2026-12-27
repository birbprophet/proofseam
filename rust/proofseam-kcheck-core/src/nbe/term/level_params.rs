use alloc::collections::{BTreeMap, BTreeSet};
use alloc::vec;
use alloc::vec::Vec;
use core::cmp::Ordering;

use super::super::fail::{Code, Fail};
use super::super::layer::Layer;
use super::super::table::index;
use crate::level::{Level, LevelArena, LevelId, NameId};

const UNSET: u32 = u32::MAX;
const ONE_TAG: u32 = 1 << 30;
const INTER_BELOW_TAG: u32 = 2 << 30;
const INTER_OWN_TAG: u32 = 3 << 30;
const TAG_MASK: u32 = 3 << 30;
const PAYLOAD_MASK: u32 = (1 << 30) - 1;
const INTER_MAX_SETS: usize = 4096;
const INTER_MAX_NAMES: usize = 65_536;
const LEVEL_CACHE_MAX: usize = 1 << 22;
const LEVEL_CACHE_KEEP: usize = 1 << 16;
const INTER_KEEP_SETS: usize = 1024;
const INTER_KEEP_NAMES: usize = 16_384;

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
enum ParamRef {
    Set(u32),
    One(NameId),
    InterBelow(u32),
    InterOwn(u32),
}

impl ParamRef {
    const fn encode(self) -> u32 {
        match self {
            Self::Set(id) => id,
            Self::One(name) => ONE_TAG | name.0,
            Self::InterBelow(id) => INTER_BELOW_TAG | id,
            Self::InterOwn(id) => INTER_OWN_TAG | id,
        }
    }

    const fn decode(raw: u32, from_below: bool) -> Option<Self> {
        if raw == UNSET {
            return None;
        }
        let payload = raw & PAYLOAD_MASK;
        match raw & TAG_MASK {
            0 => Some(Self::Set(payload)),
            ONE_TAG => Some(Self::One(NameId(payload))),
            INTER_BELOW_TAG => Some(Self::InterBelow(payload)),
            INTER_OWN_TAG => Some(if from_below {
                Self::InterBelow(payload)
            } else {
                Self::InterOwn(payload)
            }),
            _ => None,
        }
    }
}

#[derive(Clone, Debug, Default)]
struct Inter {
    names: Vec<NameId>,
    ends: Vec<u32>,
}

impl Inter {
    fn get(&self, id: u32) -> Option<&[NameId]> {
        let idx = index(id);
        let end = index(*self.ends.get(idx)?);
        let start = idx
            .checked_sub(1)
            .and_then(|prev| self.ends.get(prev).copied())
            .map_or(0, index);
        self.names.get(start..end)
    }

    fn push(&mut self, names: &[NameId]) -> Option<u32> {
        if self.ends.len() >= INTER_MAX_SETS {
            return None;
        }
        let next_names = self.names.len().checked_add(names.len())?;
        if next_names > INTER_MAX_NAMES {
            return None;
        }
        let id = u32::try_from(self.ends.len()).ok()?;
        let end = u32::try_from(next_names).ok()?;
        self.names.extend_from_slice(names);
        self.ends.push(end);
        Some(id)
    }

    fn forget(&mut self) {
        if self.names.capacity() > INTER_KEEP_NAMES || self.ends.capacity() > INTER_KEEP_SETS {
            *self = Self::default();
        } else {
            self.names.clear();
            self.ends.clear();
        }
    }
}

#[derive(Clone, Debug)]
pub(super) struct LevelCache<'a> {
    below: &'a [u32],
    below_inter: Option<&'a Inter>,
    own: Vec<u32>,
    inter: Inter,
}

impl LevelCache<'static> {
    #[must_use]
    pub(super) const fn new() -> Self {
        Self {
            below: &[],
            below_inter: None,
            own: Vec::new(),
            inter: Inter {
                names: Vec::new(),
                ends: Vec::new(),
            },
        }
    }
}

impl<'a> LevelCache<'a> {
    #[must_use]
    pub(super) fn over(below: &'a LevelCache<'static>) -> Self {
        Self {
            below: &below.own,
            below_inter: Some(&below.inter),
            own: Vec::new(),
            inter: Inter::default(),
        }
    }

    pub(super) fn forget(&mut self) {
        if self.own.capacity() > LEVEL_CACHE_KEEP {
            self.own = Vec::new();
        } else {
            self.own.clear();
        }
        self.inter.forget();
    }

    #[cfg(test)]
    pub(super) const fn own_len(&self) -> usize {
        self.own.len()
    }

    #[cfg(test)]
    pub(super) const fn inter_stats(&self) -> (usize, usize) {
        (self.inter.ends.len(), self.inter.names.len())
    }

    #[inline]
    fn get(&self, level: LevelId) -> Option<ParamRef> {
        let at = index(level.0);
        if let Some(own) = at.checked_sub(self.below.len()) {
            ParamRef::decode(*self.own.get(own)?, false)
        } else {
            ParamRef::decode(*self.below.get(at)?, true)
        }
    }

    fn set(&mut self, level: LevelId, value: ParamRef, max_nodes: usize, arena_len: usize) -> bool {
        let at = index(level.0);
        if at >= arena_len {
            return false;
        }
        let Some(own) = at.checked_sub(self.below.len()) else {
            return false;
        };
        if own >= max_nodes || own >= LEVEL_CACHE_MAX {
            return false;
        }
        if self.own.len() <= own {
            self.own.resize(own.saturating_add(1), UNSET);
        }
        let Some(slot) = self.own.get_mut(own) else {
            return false;
        };
        *slot = value.encode();
        true
    }

    pub(super) fn cache_set(
        &mut self,
        arena: &LevelArena,
        max_nodes: usize,
        level: LevelId,
        id: u32,
    ) {
        let mut cur = level;
        let value = ParamRef::Set(id);
        let arena_len = arena.len();
        while let Some(node) = arena.get(cur) {
            if matches!(self.get(cur), Some(ParamRef::Set(existing)) if existing == id) {
                break;
            }
            if !self.set(cur, value, max_nodes, arena_len)
                && let Some(own) = index(cur.0).checked_sub(self.below.len())
                && (own >= max_nodes || own >= LEVEL_CACHE_MAX)
            {
                break;
            }
            match node {
                Level::Succ(inner) => cur = inner,
                _ => break,
            }
        }
    }
}

pub(super) enum Resolved {
    Set(u32),
    One(NameId),
    Owned(Vec<NameId>),
}

enum Step {
    Visit(LevelId),
    Succ(LevelId),
    Join(LevelId),
}

enum Merge {
    Reuse(ParamRef),
    New(Vec<NameId>),
}

fn slice_of<'s>(
    value: ParamRef,
    one: &'s mut [NameId; 1],
    sets: &'s Layer<'_, NameId>,
    below_inter: Option<&'s Inter>,
    own_inter: &'s Inter,
) -> Option<&'s [NameId]> {
    match value {
        ParamRef::Set(id) => sets.get(id),
        ParamRef::One(name) => {
            *one = [name];
            Some(one.as_slice())
        }
        ParamRef::InterBelow(id) => below_inter?.get(id),
        ParamRef::InterOwn(id) => own_inter.get(id),
    }
}

fn is_subset(small: &[NameId], big: &[NameId]) -> bool {
    if small.len() > big.len() {
        return false;
    }
    let mut i = 0_usize;
    let mut j = 0_usize;
    while let Some(&need) = small.get(i) {
        let Some(&have) = big.get(j) else {
            return false;
        };
        match need.cmp(&have) {
            Ordering::Less => return false,
            Ordering::Equal => {
                i = i.saturating_add(1);
                j = j.saturating_add(1);
            }
            Ordering::Greater => {
                j = j.saturating_add(1);
            }
        }
    }
    true
}

fn merge_sorted(a: &[NameId], b: &[NameId]) -> Vec<NameId> {
    let mut out = Vec::with_capacity(a.len().saturating_add(b.len()));
    let mut i = 0_usize;
    let mut j = 0_usize;
    while let (Some(&x), Some(&y)) = (a.get(i), b.get(j)) {
        match x.cmp(&y) {
            Ordering::Less => {
                out.push(x);
                i = i.saturating_add(1);
            }
            Ordering::Greater => {
                out.push(y);
                j = j.saturating_add(1);
            }
            Ordering::Equal => {
                out.push(x);
                i = i.saturating_add(1);
                j = j.saturating_add(1);
            }
        }
    }
    if let Some(rest) = a.get(i..) {
        out.extend_from_slice(rest);
    }
    if let Some(rest) = b.get(j..) {
        out.extend_from_slice(rest);
    }
    out
}

fn merge_two(
    a: ParamRef,
    b: ParamRef,
    sets: &Layer<'_, NameId>,
    below_inter: Option<&Inter>,
    own_inter: &Inter,
) -> Result<Merge, Code> {
    if a == b || b == ParamRef::Set(0) {
        return Ok(Merge::Reuse(a));
    }
    if a == ParamRef::Set(0) {
        return Ok(Merge::Reuse(b));
    }
    let mut one_a = [NameId(0)];
    let mut one_b = [NameId(0)];
    let sa = slice_of(a, &mut one_a, sets, below_inter, own_inter).ok_or(Fail::Invalid)?;
    let sb = slice_of(b, &mut one_b, sets, below_inter, own_inter).ok_or(Fail::Invalid)?;
    if sa.is_empty() {
        return Ok(Merge::Reuse(b));
    }
    if sb.is_empty() || is_subset(sa, sb) {
        return Ok(Merge::Reuse(b));
    }
    if is_subset(sb, sa) {
        return Ok(Merge::Reuse(a));
    }
    Ok(Merge::New(merge_sorted(sa, sb)))
}

fn lookup(
    level: LevelId,
    cache: &LevelCache<'_>,
    local: Option<&BTreeMap<LevelId, ParamRef>>,
) -> Option<ParamRef> {
    local
        .and_then(|map| map.get(&level).copied())
        .or_else(|| cache.get(level))
}

fn store_node(
    level: LevelId,
    value: ParamRef,
    cache: &mut LevelCache<'_>,
    local: &mut Option<BTreeMap<LevelId, ParamRef>>,
    max_nodes: usize,
    arena_len: usize,
) {
    if !cache.set(level, value, max_nodes, arena_len) {
        local.get_or_insert_with(BTreeMap::new).insert(level, value);
    }
}

fn finalize(
    value: ParamRef,
    below_inter: Option<&Inter>,
    own_inter: &Inter,
) -> Result<Resolved, Code> {
    match value {
        ParamRef::Set(id) => Ok(Resolved::Set(id)),
        ParamRef::One(name) => Ok(Resolved::One(name)),
        ParamRef::InterBelow(id) => {
            let slice = below_inter
                .and_then(|inter| inter.get(id))
                .ok_or(Fail::Invalid)?;
            Ok(Resolved::Owned(slice.to_vec()))
        }
        ParamRef::InterOwn(id) => {
            let slice = own_inter.get(id).ok_or(Fail::Invalid)?;
            Ok(Resolved::Owned(slice.to_vec()))
        }
    }
}

fn collect_uncached(
    arena: &LevelArena,
    sets: &Layer<'_, NameId>,
    cache: &LevelCache<'_>,
    local: Option<&BTreeMap<LevelId, ParamRef>>,
    root: LevelId,
) -> Result<Resolved, Code> {
    let mut todo = vec![root];
    let mut seen = BTreeSet::new();
    let mut seen_refs = BTreeSet::new();
    let mut collected = BTreeSet::new();
    let mut one = [NameId(0)];
    while let Some(at) = todo.pop() {
        if !seen.insert(at) {
            continue;
        }
        if let Some(hit) = lookup(at, cache, local) {
            if seen_refs.insert(hit) {
                let slice = slice_of(hit, &mut one, sets, cache.below_inter, &cache.inter)
                    .ok_or(Fail::Invalid)?;
                collected.extend(slice.iter().copied());
            }
            continue;
        }
        match arena.get(at).ok_or(Fail::Invalid)? {
            Level::Zero => {}
            Level::Succ(inner) => todo.push(inner),
            Level::Max(a, b) | Level::IMax(a, b) => todo.extend([a, b]),
            Level::Param(name) => {
                collected.insert(name);
            }
        }
    }
    Ok(match collected.len() {
        0 => Resolved::Set(0),
        1 => collected
            .into_iter()
            .next()
            .map_or(Resolved::Set(0), Resolved::One),
        _ => Resolved::Owned(collected.into_iter().collect()),
    })
}

pub(super) fn resolve(
    arena: &LevelArena,
    sets: &Layer<'_, NameId>,
    cache: &mut LevelCache<'_>,
    max_nodes: usize,
    level: LevelId,
) -> Result<Resolved, Code> {
    let arena_len = arena.len();
    let mut root = level;
    let mut succ_trail = Vec::new();
    let hit = loop {
        if let Some(found) = cache.get(root) {
            break Some(found);
        }
        match arena.get(root).ok_or(Fail::Invalid)? {
            Level::Succ(inner) => {
                succ_trail.push(root);
                root = inner;
            }
            Level::Zero => {
                cache.set(root, ParamRef::Set(0), max_nodes, arena_len);
                break Some(ParamRef::Set(0));
            }
            Level::Param(name) => {
                if name.0 < ONE_TAG {
                    let value = ParamRef::One(name);
                    for prev in succ_trail {
                        let _ = cache.set(prev, value, max_nodes, arena_len);
                    }
                    let _ = cache.set(root, value, max_nodes, arena_len);
                }
                return Ok(Resolved::One(name));
            }
            Level::Max(..) | Level::IMax(..) => break None,
        }
    };
    if let Some(found) = hit {
        for prev in succ_trail {
            let _ = cache.set(prev, found, max_nodes, arena_len);
        }
        return finalize(found, cache.below_inter, &cache.inter);
    }
    let resolved = walk_dag(arena, sets, cache, max_nodes, root)?;
    if let Resolved::Set(id) = resolved {
        let value = ParamRef::Set(id);
        let _ = cache.set(root, value, max_nodes, arena_len);
        for prev in succ_trail {
            let _ = cache.set(prev, value, max_nodes, arena_len);
        }
    }
    Ok(resolved)
}

fn walk_dag(
    arena: &LevelArena,
    sets: &Layer<'_, NameId>,
    cache: &mut LevelCache<'_>,
    max_nodes: usize,
    root: LevelId,
) -> Result<Resolved, Code> {
    let arena_len = arena.len();
    let mut work = vec![Step::Visit(root)];
    let mut values: Vec<ParamRef> = Vec::new();
    let mut local: Option<BTreeMap<LevelId, ParamRef>> = None;
    while let Some(step) = work.pop() {
        match step {
            Step::Visit(cur) => {
                if let Some(found) = lookup(cur, cache, local.as_ref()) {
                    values.push(found);
                    continue;
                }
                match arena.get(cur).ok_or(Fail::Invalid)? {
                    Level::Zero => {
                        store_node(
                            cur,
                            ParamRef::Set(0),
                            cache,
                            &mut local,
                            max_nodes,
                            arena_len,
                        );
                        values.push(ParamRef::Set(0));
                    }
                    Level::Param(name) => {
                        let value = if name.0 < ONE_TAG {
                            ParamRef::One(name)
                        } else if let Some(id) = cache.inter.push(&[name]) {
                            ParamRef::InterOwn(id)
                        } else {
                            return collect_uncached(arena, sets, cache, local.as_ref(), root);
                        };
                        store_node(cur, value, cache, &mut local, max_nodes, arena_len);
                        values.push(value);
                    }
                    Level::Succ(inner) => {
                        if let Some(found) = lookup(inner, cache, local.as_ref()) {
                            store_node(cur, found, cache, &mut local, max_nodes, arena_len);
                            values.push(found);
                        } else {
                            work.push(Step::Succ(cur));
                            work.push(Step::Visit(inner));
                        }
                    }
                    Level::Max(a, b) | Level::IMax(a, b) => {
                        work.push(Step::Join(cur));
                        work.push(Step::Visit(a));
                        work.push(Step::Visit(b));
                    }
                }
            }
            Step::Succ(cur) => {
                let value = values.last().copied().ok_or(Fail::Invalid)?;
                store_node(cur, value, cache, &mut local, max_nodes, arena_len);
            }
            Step::Join(cur) => {
                let a = values.pop().ok_or(Fail::Invalid)?;
                let b = values.pop().ok_or(Fail::Invalid)?;
                let merged = merge_two(a, b, sets, cache.below_inter, &cache.inter)?;
                if work.is_empty() {
                    return Ok(match merged {
                        Merge::Reuse(value) => finalize(value, cache.below_inter, &cache.inter)?,
                        Merge::New(names) => Resolved::Owned(names),
                    });
                }
                let value = match merged {
                    Merge::Reuse(existing) => existing,
                    Merge::New(names) => {
                        if let Some(existing) = sets.find(&names) {
                            ParamRef::Set(existing)
                        } else if let Some(id) = cache.inter.push(&names) {
                            ParamRef::InterOwn(id)
                        } else {
                            return collect_uncached(arena, sets, cache, local.as_ref(), root);
                        }
                    }
                };
                store_node(cur, value, cache, &mut local, max_nodes, arena_len);
                values.push(value);
            }
        }
    }
    let last = values.pop().ok_or(Fail::Invalid)?;
    finalize(last, cache.below_inter, &cache.inter)
}
