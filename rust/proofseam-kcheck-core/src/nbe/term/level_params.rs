use alloc::boxed::Box;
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
const SPILL_MAX_SETS: usize = 4096;
const SPILL_MAX_NAMES: usize = 1 << 20;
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

fn reserve_capped<T>(buf: &mut Vec<T>, need: usize, max_len: usize) -> Option<()> {
    let target = buf.len().checked_add(need)?;
    if target > max_len {
        return None;
    }
    if buf.capacity() >= target {
        return Some(());
    }
    let doubled = buf.capacity().max(need).max(16);
    let grow_to = buf.len().saturating_add(doubled).min(max_len).max(target);
    let additional = grow_to.checked_sub(buf.len())?;
    buf.try_reserve_exact(additional).ok()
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
        self.try_push_bounded(names, INTER_MAX_SETS, INTER_MAX_NAMES)
    }

    fn try_push_bounded(
        &mut self,
        names: &[NameId],
        max_sets: usize,
        max_names: usize,
    ) -> Option<u32> {
        if self.ends.len() >= max_sets {
            return None;
        }
        let next_names = self.names.len().checked_add(names.len())?;
        if next_names > max_names {
            return None;
        }
        let id = u32::try_from(self.ends.len()).ok()?;
        let end = u32::try_from(next_names).ok()?;
        reserve_capped(&mut self.names, names.len(), max_names)?;
        reserve_capped(&mut self.ends, 1, max_sets)?;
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

fn inter_get<'s>(inter: &'s Inter, spill: Option<&'s Inter>, id: u32) -> Option<&'s [NameId]> {
    let at = index(id);
    if let Some(spilled) = at.checked_sub(INTER_MAX_SETS) {
        spill?.get(u32::try_from(spilled).ok()?)
    } else {
        inter.get(id)
    }
}

#[derive(Clone, Debug)]
pub(super) struct LevelCache<'a> {
    below: &'a [u32],
    below_inter: Option<&'a Inter>,
    below_spill: Option<&'a Inter>,
    own: Vec<u32>,
    inter: Inter,
    spill: Option<Box<Inter>>,
    persist_spill: bool,
}

impl LevelCache<'static> {
    #[must_use]
    pub(super) const fn new() -> Self {
        Self {
            below: &[],
            below_inter: None,
            below_spill: None,
            own: Vec::new(),
            inter: Inter {
                names: Vec::new(),
                ends: Vec::new(),
            },
            spill: None,
            persist_spill: true,
        }
    }
}

impl<'a> LevelCache<'a> {
    #[must_use]
    pub(super) fn over(below: &'a LevelCache<'static>, persist_spill: bool) -> Self {
        Self {
            below: &below.own,
            below_inter: Some(&below.inter),
            below_spill: below.spill.as_deref(),
            own: Vec::new(),
            inter: Inter::default(),
            spill: None,
            persist_spill,
        }
    }

    pub(super) fn forget(&mut self) {
        if self.own.capacity() > LEVEL_CACHE_KEEP {
            self.own = Vec::new();
        } else {
            self.own.clear();
        }
        self.inter.forget();
        self.spill = None;
    }

    #[cfg(test)]
    pub(super) const fn own_len(&self) -> usize {
        self.own.len()
    }

    #[cfg(test)]
    pub(super) const fn inter_stats(&self) -> (usize, usize) {
        (self.inter.ends.len(), self.inter.names.len())
    }

    #[cfg(test)]
    pub(super) fn spill_stats(&self) -> (usize, usize) {
        self.spill
            .as_deref()
            .map_or((0, 0), |spill| (spill.ends.len(), spill.names.len()))
    }

    #[cfg(test)]
    pub(super) fn spill_heap_bytes(&self) -> usize {
        self.spill.as_deref().map_or(0, |spill| {
            core::mem::size_of::<Inter>()
                .saturating_add(
                    spill
                        .names
                        .capacity()
                        .saturating_mul(core::mem::size_of::<NameId>()),
                )
                .saturating_add(
                    spill
                        .ends
                        .capacity()
                        .saturating_mul(core::mem::size_of::<u32>()),
                )
        })
    }

    #[cfg(test)]
    pub(super) fn fill_spill_for_test(&mut self, names: &[NameId]) -> Option<u32> {
        self.push_spill(names)
    }

    #[cfg(test)]
    pub(super) fn force_spill_full_for_test(&mut self) -> bool {
        let inter = self.spill.get_or_insert_with(Box::default);
        let Ok(end) = u32::try_from(SPILL_MAX_NAMES) else {
            return false;
        };
        inter.names.clear();
        inter.ends.clear();
        if reserve_capped(&mut inter.names, SPILL_MAX_NAMES, SPILL_MAX_NAMES).is_none() {
            return false;
        }
        inter.names.resize(SPILL_MAX_NAMES, NameId(0));
        inter.ends.push(end);
        true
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

    fn can_set(&self, level: LevelId, max_nodes: usize, arena_len: usize) -> bool {
        let at = index(level.0);
        if at >= arena_len {
            return false;
        }
        let Some(own) = at.checked_sub(self.below.len()) else {
            return false;
        };
        own < max_nodes && own < LEVEL_CACHE_MAX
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

    fn push_spill(&mut self, names: &[NameId]) -> Option<u32> {
        if !self.persist_spill || names.len() > SPILL_MAX_NAMES {
            return None;
        }
        if let Some(existing) = self.spill.as_deref()
            && (existing.ends.len() >= SPILL_MAX_SETS
                || existing.names.len().checked_add(names.len())? > SPILL_MAX_NAMES)
        {
            return None;
        }
        let next_raw = INTER_MAX_SETS.checked_add(
            self.spill
                .as_deref()
                .map_or(0, |existing| existing.ends.len()),
        )?;
        let raw = u32::try_from(next_raw).ok()?;
        if raw >= PAYLOAD_MASK {
            return None;
        }
        let was_none = self.spill.is_none();
        let inter = self.spill.get_or_insert_with(Box::default);
        if inter
            .try_push_bounded(names, SPILL_MAX_SETS, SPILL_MAX_NAMES)
            .is_none()
        {
            if was_none {
                self.spill = None;
            }
            return None;
        }
        Some(raw)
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

enum VisitPhase {
    Enter(LevelId),
    Exit(LevelId),
}

enum Merge {
    Reuse(ParamRef),
    New(Vec<NameId>),
}

enum SpillVal {
    Ref(ParamRef),
    Owned(Vec<NameId>),
}

fn slice_of<'s>(
    value: ParamRef,
    one: &'s mut [NameId; 1],
    sets: &'s Layer<'_, NameId>,
    cache: &'s LevelCache<'_>,
) -> Option<&'s [NameId]> {
    match value {
        ParamRef::Set(id) => sets.get(id),
        ParamRef::One(name) => {
            *one = [name];
            Some(one.as_slice())
        }
        ParamRef::InterBelow(id) => inter_get(cache.below_inter?, cache.below_spill, id),
        ParamRef::InterOwn(id) => inter_get(&cache.inter, cache.spill.as_deref(), id),
    }
}

fn spill_slice<'s>(
    value: &'s SpillVal,
    one: &'s mut [NameId; 1],
    sets: &'s Layer<'_, NameId>,
    cache: &'s LevelCache<'_>,
) -> Option<&'s [NameId]> {
    match value {
        SpillVal::Ref(reference) => slice_of(*reference, one, sets, cache),
        SpillVal::Owned(names) => Some(names.as_slice()),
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
    cache: &LevelCache<'_>,
) -> Result<Merge, Code> {
    if a == b || b == ParamRef::Set(0) {
        return Ok(Merge::Reuse(a));
    }
    if a == ParamRef::Set(0) {
        return Ok(Merge::Reuse(b));
    }
    let mut one_a = [NameId(0)];
    let mut one_b = [NameId(0)];
    let sa = slice_of(a, &mut one_a, sets, cache).ok_or(Fail::Invalid)?;
    let sb = slice_of(b, &mut one_b, sets, cache).ok_or(Fail::Invalid)?;
    if sa.is_empty() {
        return Ok(Merge::Reuse(b));
    }
    if sb.is_empty() {
        return Ok(Merge::Reuse(a));
    }
    if sa.last() < sb.first() {
        return Ok(Merge::New([sa, sb].concat()));
    }
    if sb.last() < sa.first() {
        return Ok(Merge::New([sb, sa].concat()));
    }
    if is_subset(sa, sb) {
        return Ok(Merge::Reuse(b));
    }
    if is_subset(sb, sa) {
        return Ok(Merge::Reuse(a));
    }
    Ok(Merge::New(merge_sorted(sa, sb)))
}

fn merge_spill_vals(
    a: SpillVal,
    b: SpillVal,
    sets: &Layer<'_, NameId>,
    cache: &LevelCache<'_>,
) -> Result<SpillVal, Code> {
    if let (SpillVal::Ref(ra), SpillVal::Ref(rb)) = (&a, &b) {
        return Ok(match merge_two(*ra, *rb, sets, cache)? {
            Merge::Reuse(existing) => SpillVal::Ref(existing),
            Merge::New(names) => SpillVal::Owned(names),
        });
    }
    let mut one_a = [NameId(0)];
    let mut one_b = [NameId(0)];
    let sa = spill_slice(&a, &mut one_a, sets, cache).ok_or(Fail::Invalid)?;
    let sb = spill_slice(&b, &mut one_b, sets, cache).ok_or(Fail::Invalid)?;
    if sa.is_empty() {
        return Ok(b);
    }
    if sb.is_empty() {
        return Ok(a);
    }
    if sa.last() < sb.first() {
        return match a {
            SpillVal::Owned(mut vec_a) => {
                vec_a.extend_from_slice(sb);
                Ok(SpillVal::Owned(vec_a))
            }
            SpillVal::Ref(_) => Ok(SpillVal::Owned([sa, sb].concat())),
        };
    }
    if sb.last() < sa.first() {
        return match b {
            SpillVal::Owned(mut vec_b) => {
                vec_b.extend_from_slice(sa);
                Ok(SpillVal::Owned(vec_b))
            }
            SpillVal::Ref(_) => Ok(SpillVal::Owned([sb, sa].concat())),
        };
    }
    if is_subset(sa, sb) {
        return Ok(b);
    }
    if is_subset(sb, sa) {
        return Ok(a);
    }
    Ok(SpillVal::Owned(merge_sorted(sa, sb)))
}

fn finalize(value: ParamRef, cache: &LevelCache<'_>) -> Result<Resolved, Code> {
    match value {
        ParamRef::Set(id) => Ok(Resolved::Set(id)),
        ParamRef::One(name) => Ok(Resolved::One(name)),
        ParamRef::InterBelow(id) => {
            let slice = cache
                .below_inter
                .and_then(|inter| inter_get(inter, cache.below_spill, id))
                .ok_or(Fail::Invalid)?;
            Ok(Resolved::Owned(slice.to_vec()))
        }
        ParamRef::InterOwn(id) => {
            let slice = inter_get(&cache.inter, cache.spill.as_deref(), id).ok_or(Fail::Invalid)?;
            Ok(Resolved::Owned(slice.to_vec()))
        }
    }
}

fn collect_root_children(arena: &LevelArena, root: LevelId) -> Result<BTreeSet<LevelId>, Code> {
    let mut set = BTreeSet::new();
    let mut todo = Vec::new();
    match arena.get(root).ok_or(Fail::Invalid)? {
        Level::Succ(inner) => todo.push(inner),
        Level::Max(a, b) | Level::IMax(a, b) => {
            todo.push(a);
            todo.push(b);
        }
        Level::Zero | Level::Param(_) => {}
    }
    while let Some(mut cur) = todo.pop() {
        while let Some(Level::Succ(inner)) = arena.get(cur) {
            if !set.insert(cur) {
                break;
            }
            cur = inner;
        }
        if !matches!(arena.get(cur), Some(Level::Succ(_))) {
            set.insert(cur);
        }
    }
    Ok(set)
}

fn take_slot(
    vals: &mut BTreeMap<LevelId, (SpillVal, u32)>,
    child: LevelId,
    cache: &LevelCache<'_>,
) -> Result<SpillVal, Code> {
    if let Some(hit) = cache.get(child) {
        return Ok(SpillVal::Ref(hit));
    }
    let Some(entry) = vals.get_mut(&child) else {
        return Err(Fail::Invalid.into());
    };
    if entry.1 <= 1 {
        let Some((val, _)) = vals.remove(&child) else {
            return Err(Fail::Invalid.into());
        };
        return Ok(val);
    }
    if entry.1 != u32::MAX {
        entry.1 = entry.1.saturating_sub(1);
    }
    Ok(match &entry.0 {
        SpillVal::Ref(reference) => SpillVal::Ref(*reference),
        SpillVal::Owned(names) => SpillVal::Owned(names.clone()),
    })
}

fn build_postorder(
    arena: &LevelArena,
    cache: &LevelCache<'_>,
    root: LevelId,
) -> Result<(Vec<LevelId>, BTreeMap<LevelId, u32>), Code> {
    let mut expanded = BTreeSet::new();
    let mut refs: BTreeMap<LevelId, u32> = BTreeMap::new();
    let mut order = Vec::new();
    let mut stack = vec![VisitPhase::Enter(root)];

    while let Some(phase) = stack.pop() {
        match phase {
            VisitPhase::Enter(cur) => {
                if cache.get(cur).is_some() || !expanded.insert(cur) {
                    continue;
                }
                stack.push(VisitPhase::Exit(cur));
                match arena.get(cur).ok_or(Fail::Invalid)? {
                    Level::Zero | Level::Param(_) => {}
                    Level::Succ(inner) => {
                        if cache.get(inner).is_none() {
                            let count = refs.entry(inner).or_insert(0);
                            *count = count.saturating_add(1);
                            stack.push(VisitPhase::Enter(inner));
                        }
                    }
                    Level::Max(a, b) | Level::IMax(a, b) => {
                        if cache.get(a).is_none() {
                            let count = refs.entry(a).or_insert(0);
                            *count = count.saturating_add(1);
                            stack.push(VisitPhase::Enter(a));
                        }
                        if b != a && cache.get(b).is_none() {
                            let count = refs.entry(b).or_insert(0);
                            *count = count.saturating_add(1);
                            stack.push(VisitPhase::Enter(b));
                        }
                    }
                }
            }
            VisitPhase::Exit(cur) => order.push(cur),
        }
    }

    Ok((order, refs))
}

fn persist_spill_node(
    cur: LevelId,
    computed: SpillVal,
    should_persist: bool,
    sets: &Layer<'_, NameId>,
    cache: &mut LevelCache<'_>,
    max_nodes: usize,
    arena_len: usize,
) -> SpillVal {
    match computed {
        SpillVal::Ref(reference) => {
            let _ = cache.set(cur, reference, max_nodes, arena_len);
            SpillVal::Ref(reference)
        }
        SpillVal::Owned(names) => {
            if should_persist && cache.can_set(cur, max_nodes, arena_len) {
                let cached_ref = match names.as_slice() {
                    [] => Some(ParamRef::Set(0)),
                    [name] if name.0 < ONE_TAG => Some(ParamRef::One(*name)),
                    slice => sets
                        .find(slice)
                        .map(ParamRef::Set)
                        .or_else(|| cache.push_spill(slice).map(ParamRef::InterOwn)),
                };
                return cached_ref.map_or(SpillVal::Owned(names), |reference| {
                    let _ = cache.set(cur, reference, max_nodes, arena_len);
                    SpillVal::Ref(reference)
                });
            }
            SpillVal::Owned(names)
        }
    }
}

fn walk_spill(
    arena: &LevelArena,
    sets: &Layer<'_, NameId>,
    cache: &mut LevelCache<'_>,
    max_nodes: usize,
    root: LevelId,
) -> Result<Resolved, Code> {
    let arena_len = arena.len();
    let root_children = collect_root_children(arena, root)?;
    let (order, refs) = build_postorder(arena, cache, root)?;
    let mut vals: BTreeMap<LevelId, (SpillVal, u32)> = BTreeMap::new();
    let mut root_val = None;

    for cur in order {
        let computed = if let Some(hit) = cache.get(cur) {
            SpillVal::Ref(hit)
        } else {
            match arena.get(cur).ok_or(Fail::Invalid)? {
                Level::Zero => SpillVal::Ref(ParamRef::Set(0)),
                Level::Param(name) if name.0 < ONE_TAG => SpillVal::Ref(ParamRef::One(name)),
                Level::Param(name) => SpillVal::Owned(vec![name]),
                Level::Succ(inner) => take_slot(&mut vals, inner, cache)?,
                Level::Max(a, b) | Level::IMax(a, b) => {
                    if a == b {
                        take_slot(&mut vals, a, cache)?
                    } else {
                        let va = take_slot(&mut vals, a, cache)?;
                        let vb = take_slot(&mut vals, b, cache)?;
                        merge_spill_vals(va, vb, sets, cache)?
                    }
                }
            }
        };

        if cur == root {
            root_val = Some(computed);
            break;
        }

        let remaining = refs.get(&cur).copied().unwrap_or(0);
        let should_persist = remaining >= 2 || root_children.contains(&cur);
        let stored = persist_spill_node(
            cur,
            computed,
            should_persist,
            sets,
            cache,
            max_nodes,
            arena_len,
        );

        if remaining > 0 {
            vals.insert(cur, (stored, remaining));
        }
    }

    match root_val.ok_or(Fail::Invalid)? {
        SpillVal::Ref(reference) => finalize(reference, cache),
        SpillVal::Owned(mut names) => match names.as_slice() {
            [] => Ok(Resolved::Set(0)),
            [name] => Ok(Resolved::One(*name)),
            _ => {
                names.shrink_to_fit();
                Ok(Resolved::Owned(names))
            }
        },
    }
}

#[cfg(test)]
fn collect_uncached(
    arena: &LevelArena,
    sets: &Layer<'_, NameId>,
    cache: &LevelCache<'_>,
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
        if let Some(hit) = cache.get(at) {
            if seen_refs.insert(hit) {
                let slice = slice_of(hit, &mut one, sets, cache).ok_or(Fail::Invalid)?;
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
                let _ = cache.set(root, ParamRef::Set(0), max_nodes, arena_len);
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
        return finalize(found, cache);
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

fn lookup_cached(
    local: &BTreeMap<LevelId, ParamRef>,
    cache: &LevelCache<'_>,
    level: LevelId,
) -> Option<ParamRef> {
    local.get(&level).copied().or_else(|| cache.get(level))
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
    let mut values = Vec::new();
    let mut local: BTreeMap<LevelId, ParamRef> = BTreeMap::new();
    while let Some(step) = work.pop() {
        let (cur, value) = match step {
            Step::Visit(cur) => {
                if let Some(found) = lookup_cached(&local, cache, cur) {
                    values.push(found);
                    continue;
                }
                let value = match arena.get(cur).ok_or(Fail::Invalid)? {
                    Level::Zero => ParamRef::Set(0),
                    Level::Param(name) if name.0 < ONE_TAG => ParamRef::One(name),
                    Level::Param(name) => {
                        if let Some(id) = cache.inter.push(&[name]) {
                            ParamRef::InterOwn(id)
                        } else {
                            return walk_spill(arena, sets, cache, max_nodes, root);
                        }
                    }
                    Level::Succ(inner) => {
                        if let Some(found) = lookup_cached(&local, cache, inner) {
                            found
                        } else {
                            work.push(Step::Succ(cur));
                            work.push(Step::Visit(inner));
                            continue;
                        }
                    }
                    Level::Max(a, b) | Level::IMax(a, b) => {
                        work.push(Step::Join(cur));
                        work.push(Step::Visit(a));
                        work.push(Step::Visit(b));
                        continue;
                    }
                };
                (cur, value)
            }
            Step::Succ(cur) => (cur, values.pop().ok_or(Fail::Invalid)?),
            Step::Join(cur) => {
                let a = values.pop().ok_or(Fail::Invalid)?;
                let b = values.pop().ok_or(Fail::Invalid)?;
                let merged = merge_two(a, b, sets, cache)?;
                if work.is_empty() {
                    return match merged {
                        Merge::Reuse(existing) => finalize(existing, cache),
                        Merge::New(mut names) => {
                            names.shrink_to_fit();
                            Ok(Resolved::Owned(names))
                        }
                    };
                }
                let value = match merged {
                    Merge::Reuse(existing) => existing,
                    Merge::New(names) => {
                        if let Some(existing) = sets.find(&names) {
                            ParamRef::Set(existing)
                        } else if let Some(id) = cache.inter.push(&names) {
                            ParamRef::InterOwn(id)
                        } else {
                            return walk_spill(arena, sets, cache, max_nodes, root);
                        }
                    }
                };
                (cur, value)
            }
        };
        if !cache.set(cur, value, max_nodes, arena_len) {
            local.insert(cur, value);
        }
        values.push(value);
    }
    let last = values.pop().ok_or(Fail::Invalid)?;
    finalize(last, cache)
}

#[cfg(test)]
pub(super) fn walk_pair(
    arena: &LevelArena,
    sets: &Layer<'_, NameId>,
    cache: &mut LevelCache<'_>,
    max_nodes: usize,
    root: LevelId,
) -> Result<(Resolved, Resolved), Code> {
    let expected = collect_uncached(arena, sets, &LevelCache::new(), root)?;
    let actual = walk_dag(arena, sets, cache, max_nodes, root)?;
    Ok((actual, expected))
}
