use alloc::collections::{BTreeMap, BTreeSet};
use alloc::vec;
use alloc::vec::Vec;
use core::cmp::Ordering;

use super::super::fail::{Code, Fail};
use super::super::layer::Layer;
use super::super::table::{index, try_shrink_to_fit};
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
const TRANSIENT_MAX_NAMES: usize = 1 << 18;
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
    const fn new() -> Self {
        Self {
            names: Vec::new(),
            ends: Vec::new(),
        }
    }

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

fn inter_get<'s>(inter: &'s Inter, spill: &'s Inter, id: u32) -> Option<&'s [NameId]> {
    let at = index(id);
    if let Some(spilled) = at.checked_sub(INTER_MAX_SETS) {
        spill.get(u32::try_from(spilled).ok()?)
    } else {
        inter.get(id)
    }
}

#[derive(Clone, Debug)]
pub(super) struct LevelCache<'a> {
    below: Option<&'a LevelCache<'static>>,
    own: Vec<u32>,
    inter: Inter,
    spill: Inter,
    persist_spill: bool,
    spill_failed: bool,
    #[cfg(test)]
    spill_attempts: usize,
    #[cfg(test)]
    fail_next_spill_alloc: bool,
}

#[cfg(not(test))]
const _: () = assert!(core::mem::size_of::<LevelCache<'static>>() <= 136);

impl LevelCache<'static> {
    #[must_use]
    pub(super) const fn new() -> Self {
        Self {
            below: None,
            own: Vec::new(),
            inter: Inter::new(),
            spill: Inter::new(),
            persist_spill: true,
            spill_failed: false,
            #[cfg(test)]
            spill_attempts: 0,
            #[cfg(test)]
            fail_next_spill_alloc: false,
        }
    }
}

impl<'a> LevelCache<'a> {
    #[must_use]
    pub(super) const fn over(below: &'a LevelCache<'static>, persist_spill: bool) -> Self {
        Self {
            below: Some(below),
            own: Vec::new(),
            inter: Inter::new(),
            spill: Inter::new(),
            persist_spill,
            spill_failed: false,
            #[cfg(test)]
            spill_attempts: 0,
            #[cfg(test)]
            fail_next_spill_alloc: false,
        }
    }

    pub(super) fn forget(&mut self) {
        if self.own.capacity() > LEVEL_CACHE_KEEP {
            self.own = Vec::new();
        } else {
            self.own.clear();
        }
        self.inter.forget();
        self.spill = Inter::new();
        self.spill_failed = false;
        #[cfg(test)]
        {
            self.spill_attempts = 0;
            self.fail_next_spill_alloc = false;
        }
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
    pub(super) const fn spill_stats(&self) -> (usize, usize) {
        (self.spill.ends.len(), self.spill.names.len())
    }

    #[cfg(test)]
    pub(super) const fn spill_heap_bytes(&self) -> usize {
        self.spill
            .names
            .capacity()
            .saturating_mul(core::mem::size_of::<NameId>())
            .saturating_add(
                self.spill
                    .ends
                    .capacity()
                    .saturating_mul(core::mem::size_of::<u32>()),
            )
    }

    #[cfg(test)]
    pub(super) const fn spill_failed(&self) -> bool {
        self.spill_failed
    }

    #[cfg(test)]
    pub(super) const fn spill_attempts(&self) -> usize {
        self.spill_attempts
    }

    #[cfg(test)]
    pub(super) fn fill_spill_for_test(&mut self, names: &[NameId]) -> Option<u32> {
        self.push_spill(names)
    }

    #[cfg(test)]
    pub(super) fn force_spill_full_for_test(&mut self) -> bool {
        let Ok(end) = u32::try_from(SPILL_MAX_NAMES) else {
            return false;
        };
        self.spill.names.clear();
        self.spill.ends.clear();
        if reserve_capped(&mut self.spill.names, SPILL_MAX_NAMES, SPILL_MAX_NAMES).is_none() {
            return false;
        }
        self.spill.names.resize(SPILL_MAX_NAMES, NameId(0));
        self.spill.ends.push(end);
        self.spill_failed = false;
        self.spill_attempts = 0;
        true
    }

    #[cfg(test)]
    pub(super) const fn force_spill_alloc_fail_for_test(&mut self) {
        self.fail_next_spill_alloc = true;
        self.spill_failed = false;
        self.spill_attempts = 0;
    }

    #[inline]
    fn below_len(&self) -> usize {
        self.below.map_or(0, |below| below.own.len())
    }

    #[inline]
    fn get(&self, level: LevelId) -> Option<ParamRef> {
        let at = index(level.0);
        if let Some(own) = at.checked_sub(self.below_len()) {
            ParamRef::decode(*self.own.get(own)?, false)
        } else {
            ParamRef::decode(*self.below?.own.get(at)?, true)
        }
    }

    fn can_set(&self, level: LevelId, max_nodes: usize, arena_len: usize) -> bool {
        let at = index(level.0);
        if at >= arena_len {
            return false;
        }
        let Some(own) = at.checked_sub(self.below_len()) else {
            return false;
        };
        own < max_nodes && own < LEVEL_CACHE_MAX
    }

    fn set(&mut self, level: LevelId, value: ParamRef, max_nodes: usize, arena_len: usize) -> bool {
        let at = index(level.0);
        if at >= arena_len {
            return false;
        }
        let Some(own) = at.checked_sub(self.below_len()) else {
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
        if !self.persist_spill || self.spill_failed {
            return None;
        }
        #[cfg(test)]
        {
            self.spill_attempts = self.spill_attempts.saturating_add(1);
            if self.fail_next_spill_alloc {
                self.fail_next_spill_alloc = false;
                if self.spill.ends.is_empty() {
                    self.spill = Inter::new();
                }
                self.spill_failed = true;
                return None;
            }
        }
        if names.len() > SPILL_MAX_NAMES
            || self.spill.ends.len() >= SPILL_MAX_SETS
            || self
                .spill
                .names
                .len()
                .checked_add(names.len())
                .is_none_or(|next| next > SPILL_MAX_NAMES)
        {
            self.spill_failed = true;
            return None;
        }
        let Some(raw) = INTER_MAX_SETS
            .checked_add(self.spill.ends.len())
            .and_then(|next| u32::try_from(next).ok())
            .filter(|&raw| raw < PAYLOAD_MASK)
        else {
            self.spill_failed = true;
            return None;
        };
        if self
            .spill
            .try_push_bounded(names, SPILL_MAX_SETS, SPILL_MAX_NAMES)
            .is_none()
        {
            if self.spill.ends.is_empty() {
                self.spill = Inter::new();
            }
            self.spill_failed = true;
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
        let below_len = self.below_len();
        while let Some(node) = arena.get(cur) {
            if matches!(self.get(cur), Some(ParamRef::Set(existing)) if existing == id) {
                break;
            }
            if !self.set(cur, value, max_nodes, arena_len)
                && let Some(own) = index(cur.0).checked_sub(below_len)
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

enum SpillAbort {
    Budget,
    Fail(Code),
}

impl From<Fail> for SpillAbort {
    fn from(err: Fail) -> Self {
        Self::Fail(err.into())
    }
}

struct TransientBudget {
    live: usize,
    limit: usize,
    #[cfg(test)]
    peak: usize,
}

impl TransientBudget {
    const fn new(limit: usize) -> Self {
        Self {
            live: 0,
            limit,
            #[cfg(test)]
            peak: 0,
        }
    }

    fn check_add(&self, need: usize) -> Result<(), SpillAbort> {
        let next = self.live.checked_add(need).ok_or(SpillAbort::Budget)?;
        if next > self.limit {
            return Err(SpillAbort::Budget);
        }
        Ok(())
    }

    fn charge(&mut self, amount: usize) -> Result<(), SpillAbort> {
        let next = self.live.checked_add(amount).ok_or(SpillAbort::Budget)?;
        if next > self.limit {
            return Err(SpillAbort::Budget);
        }
        self.live = next;
        #[cfg(test)]
        {
            self.peak = self.peak.max(next);
        }
        Ok(())
    }

    const fn release(&mut self, amount: usize) {
        self.live = self.live.saturating_sub(amount);
    }
}

struct SpillLimits {
    max_nodes: usize,
    arena_len: usize,
}

const fn owned_cap(val: &SpillVal) -> usize {
    match val {
        SpillVal::Ref(_) => 0,
        SpillVal::Owned(names) => names.capacity(),
    }
}

fn try_single_owned(name: NameId, budget: &mut TransientBudget) -> Result<Vec<NameId>, SpillAbort> {
    budget.check_add(1)?;
    let mut out = Vec::new();
    out.try_reserve_exact(1).map_err(|_| SpillAbort::Budget)?;
    out.push(name);
    budget.charge(out.capacity())?;
    Ok(out)
}

fn try_clone_owned(
    src: &[NameId],
    budget: &mut TransientBudget,
) -> Result<Vec<NameId>, SpillAbort> {
    budget.check_add(src.len())?;
    let mut out = Vec::new();
    out.try_reserve_exact(src.len())
        .map_err(|_| SpillAbort::Budget)?;
    out.extend_from_slice(src);
    budget.charge(out.capacity())?;
    Ok(out)
}

fn try_concat_owned(
    a: &[NameId],
    b: &[NameId],
    budget: &mut TransientBudget,
) -> Result<Vec<NameId>, SpillAbort> {
    let total = a.len().checked_add(b.len()).ok_or(SpillAbort::Budget)?;
    budget.check_add(total)?;
    let mut out = Vec::new();
    out.try_reserve_exact(total)
        .map_err(|_| SpillAbort::Budget)?;
    out.extend_from_slice(a);
    out.extend_from_slice(b);
    budget.charge(out.capacity())?;
    Ok(out)
}

fn try_extend_owned(
    vec: &mut Vec<NameId>,
    extra: &[NameId],
    budget: &mut TransientBudget,
) -> Result<(), SpillAbort> {
    let old_cap = vec.capacity();
    let new_len = vec
        .len()
        .checked_add(extra.len())
        .ok_or(SpillAbort::Budget)?;
    if new_len > old_cap {
        let additional = new_len.checked_sub(vec.len()).ok_or(SpillAbort::Budget)?;
        budget.check_add(new_len)?;
        vec.try_reserve_exact(additional)
            .map_err(|_| SpillAbort::Budget)?;
        let delta = vec.capacity().saturating_sub(old_cap);
        budget.charge(delta)?;
    }
    vec.extend_from_slice(extra);
    Ok(())
}

fn try_merge_sorted(
    a: &[NameId],
    b: &[NameId],
    budget: &mut TransientBudget,
) -> Result<Vec<NameId>, SpillAbort> {
    let cap = a.len().checked_add(b.len()).ok_or(SpillAbort::Budget)?;
    budget.check_add(cap)?;
    let mut out = Vec::new();
    out.try_reserve_exact(cap).map_err(|_| SpillAbort::Budget)?;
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
    try_shrink_to_fit(&mut out);
    budget.charge(out.capacity())?;
    Ok(out)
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
        ParamRef::InterBelow(id) => {
            let below = cache.below?;
            inter_get(&below.inter, &below.spill, id)
        }
        ParamRef::InterOwn(id) => inter_get(&cache.inter, &cache.spill, id),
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
    budget: &mut TransientBudget,
) -> Result<SpillVal, SpillAbort> {
    let a_cap = owned_cap(&a);
    let b_cap = owned_cap(&b);
    if let (SpillVal::Ref(ra), SpillVal::Ref(rb)) = (&a, &b)
        && (ra == rb || *rb == ParamRef::Set(0))
    {
        return Ok(a);
    }
    if matches!(a, SpillVal::Ref(reference) if reference == ParamRef::Set(0)) {
        return Ok(b);
    }
    let mut one_a = [NameId(0)];
    let mut one_b = [NameId(0)];
    let sa = spill_slice(&a, &mut one_a, sets, cache).ok_or(Fail::Invalid)?;
    let sb = spill_slice(&b, &mut one_b, sets, cache).ok_or(Fail::Invalid)?;
    if sa.is_empty() {
        budget.release(a_cap);
        return Ok(b);
    }
    if sb.is_empty() {
        budget.release(b_cap);
        return Ok(a);
    }
    if sa.last() < sb.first() {
        return match a {
            SpillVal::Owned(mut vec_a) => {
                try_extend_owned(&mut vec_a, sb, budget)?;
                budget.release(b_cap);
                Ok(SpillVal::Owned(vec_a))
            }
            SpillVal::Ref(_) => {
                let out = try_concat_owned(sa, sb, budget)?;
                budget.release(b_cap);
                Ok(SpillVal::Owned(out))
            }
        };
    }
    if sb.last() < sa.first() {
        return match b {
            SpillVal::Owned(mut vec_b) => {
                try_extend_owned(&mut vec_b, sa, budget)?;
                budget.release(a_cap);
                Ok(SpillVal::Owned(vec_b))
            }
            SpillVal::Ref(_) => {
                let out = try_concat_owned(sb, sa, budget)?;
                budget.release(a_cap);
                Ok(SpillVal::Owned(out))
            }
        };
    }
    if is_subset(sa, sb) {
        budget.release(a_cap);
        return Ok(b);
    }
    if is_subset(sb, sa) {
        budget.release(b_cap);
        return Ok(a);
    }
    let out = try_merge_sorted(sa, sb, budget)?;
    budget.release(a_cap);
    budget.release(b_cap);
    Ok(SpillVal::Owned(out))
}

fn try_push<T>(vec: &mut Vec<T>, item: T) -> Result<(), SpillAbort> {
    if vec.len() == vec.capacity() {
        let additional = vec.capacity().max(1);
        vec.try_reserve_exact(additional)
            .map_err(|_| SpillAbort::Budget)?;
    }
    vec.push(item);
    Ok(())
}

fn try_clone_exact(src: &[NameId]) -> Result<Vec<NameId>, Code> {
    let mut out = Vec::new();
    out.try_reserve_exact(src.len()).map_err(|_| Fail::Nodes)?;
    out.extend_from_slice(src);
    Ok(out)
}

fn finalize(value: ParamRef, cache: &LevelCache<'_>) -> Result<Resolved, Code> {
    match value {
        ParamRef::Set(id) => Ok(Resolved::Set(id)),
        ParamRef::One(name) => Ok(Resolved::One(name)),
        ParamRef::InterBelow(id) => {
            let slice = cache
                .below
                .and_then(|below| inter_get(&below.inter, &below.spill, id))
                .ok_or(Fail::Invalid)?;
            Ok(Resolved::Owned(try_clone_exact(slice)?))
        }
        ParamRef::InterOwn(id) => {
            let slice = inter_get(&cache.inter, &cache.spill, id).ok_or(Fail::Invalid)?;
            Ok(Resolved::Owned(try_clone_exact(slice)?))
        }
    }
}

#[cold]
#[inline(never)]
fn finalize_spill(
    value: ParamRef,
    cache: &LevelCache<'_>,
    budget: &mut TransientBudget,
) -> Result<Resolved, SpillAbort> {
    match value {
        ParamRef::Set(id) => Ok(Resolved::Set(id)),
        ParamRef::One(name) => Ok(Resolved::One(name)),
        ParamRef::InterBelow(id) => {
            let slice = cache
                .below
                .and_then(|below| inter_get(&below.inter, &below.spill, id))
                .ok_or(Fail::Invalid)?;
            Ok(Resolved::Owned(try_clone_owned(slice, budget)?))
        }
        ParamRef::InterOwn(id) => {
            let slice = inter_get(&cache.inter, &cache.spill, id).ok_or(Fail::Invalid)?;
            Ok(Resolved::Owned(try_clone_owned(slice, budget)?))
        }
    }
}

#[cold]
#[inline(never)]
fn collect_root_children(
    arena: &LevelArena,
    root: LevelId,
) -> Result<BTreeSet<LevelId>, SpillAbort> {
    let mut set = BTreeSet::new();
    let mut todo = Vec::new();
    match arena.get(root).ok_or(Fail::Invalid)? {
        Level::Succ(inner) => try_push(&mut todo, inner)?,
        Level::Max(a, b) | Level::IMax(a, b) => {
            try_push(&mut todo, a)?;
            try_push(&mut todo, b)?;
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
    budget: &mut TransientBudget,
) -> Result<SpillVal, SpillAbort> {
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
        SpillVal::Owned(names) => SpillVal::Owned(try_clone_owned(names, budget)?),
    })
}

#[cold]
#[inline(never)]
fn build_postorder(
    arena: &LevelArena,
    cache: &LevelCache<'_>,
    root: LevelId,
) -> Result<(Vec<LevelId>, BTreeMap<LevelId, u32>), SpillAbort> {
    let mut expanded = BTreeSet::new();
    let mut refs: BTreeMap<LevelId, u32> = BTreeMap::new();
    let mut order = Vec::new();
    let mut stack = Vec::new();
    stack.try_reserve_exact(1).map_err(|_| SpillAbort::Budget)?;
    stack.push(VisitPhase::Enter(root));

    while let Some(phase) = stack.pop() {
        match phase {
            VisitPhase::Enter(cur) => {
                if cache.get(cur).is_some() || !expanded.insert(cur) {
                    continue;
                }
                try_push(&mut stack, VisitPhase::Exit(cur))?;
                match arena.get(cur).ok_or(Fail::Invalid)? {
                    Level::Zero | Level::Param(_) => {}
                    Level::Succ(inner) => {
                        if cache.get(inner).is_none() {
                            let count = refs.entry(inner).or_insert(0);
                            *count = count.saturating_add(1);
                            try_push(&mut stack, VisitPhase::Enter(inner))?;
                        }
                    }
                    Level::Max(a, b) | Level::IMax(a, b) => {
                        if cache.get(a).is_none() {
                            let count = refs.entry(a).or_insert(0);
                            *count = count.saturating_add(1);
                            try_push(&mut stack, VisitPhase::Enter(a))?;
                        }
                        if b != a && cache.get(b).is_none() {
                            let count = refs.entry(b).or_insert(0);
                            *count = count.saturating_add(1);
                            try_push(&mut stack, VisitPhase::Enter(b))?;
                        }
                    }
                }
            }
            VisitPhase::Exit(cur) => try_push(&mut order, cur)?,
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
    limits: &SpillLimits,
    budget: &mut TransientBudget,
) -> SpillVal {
    match computed {
        SpillVal::Ref(reference) => {
            let _ = cache.set(cur, reference, limits.max_nodes, limits.arena_len);
            SpillVal::Ref(reference)
        }
        SpillVal::Owned(names) => {
            if should_persist && cache.can_set(cur, limits.max_nodes, limits.arena_len) {
                let cap = names.capacity();
                let cached_ref = match names.as_slice() {
                    [] => Some(ParamRef::Set(0)),
                    [name] if name.0 < ONE_TAG => Some(ParamRef::One(*name)),
                    slice => sets
                        .find(slice)
                        .map(ParamRef::Set)
                        .or_else(|| cache.push_spill(slice).map(ParamRef::InterOwn)),
                };
                if let Some(reference) = cached_ref {
                    let _ = cache.set(cur, reference, limits.max_nodes, limits.arena_len);
                    budget.release(cap);
                    return SpillVal::Ref(reference);
                }
            }
            SpillVal::Owned(names)
        }
    }
}

#[cold]
#[inline(never)]
fn walk_spill_bounded(
    arena: &LevelArena,
    sets: &Layer<'_, NameId>,
    cache: &mut LevelCache<'_>,
    max_nodes: usize,
    root: LevelId,
    budget: &mut TransientBudget,
) -> Result<Resolved, SpillAbort> {
    let limits = SpillLimits {
        max_nodes,
        arena_len: arena.len(),
    };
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
                Level::Param(name) => SpillVal::Owned(try_single_owned(name, budget)?),
                Level::Succ(inner) => take_slot(&mut vals, inner, cache, budget)?,
                Level::Max(a, b) | Level::IMax(a, b) => {
                    if a == b {
                        take_slot(&mut vals, a, cache, budget)?
                    } else {
                        let va = take_slot(&mut vals, a, cache, budget)?;
                        let vb = take_slot(&mut vals, b, cache, budget)?;
                        merge_spill_vals(va, vb, sets, cache, budget)?
                    }
                }
            }
        };

        if cur == root {
            budget.release(owned_cap(&computed));
            root_val = Some(computed);
            break;
        }

        let remaining = refs.get(&cur).copied().unwrap_or(0);
        let should_persist = remaining >= 2 || root_children.contains(&cur);
        let stored =
            persist_spill_node(cur, computed, should_persist, sets, cache, &limits, budget);

        if remaining > 0 {
            vals.insert(cur, (stored, remaining));
        } else {
            budget.release(owned_cap(&stored));
        }
    }

    match root_val.ok_or(Fail::Invalid)? {
        SpillVal::Ref(reference) => finalize_spill(reference, cache, budget),
        SpillVal::Owned(mut names) => match names.as_slice() {
            [] => Ok(Resolved::Set(0)),
            [name] => Ok(Resolved::One(*name)),
            _ => {
                try_shrink_to_fit(&mut names);
                Ok(Resolved::Owned(names))
            }
        },
    }
}

#[cold]
#[inline(never)]
fn walk_spill(
    arena: &LevelArena,
    sets: &Layer<'_, NameId>,
    cache: &mut LevelCache<'_>,
    max_nodes: usize,
    root: LevelId,
) -> Result<Resolved, Code> {
    let mut budget = TransientBudget::new(TRANSIENT_MAX_NAMES);
    match walk_spill_bounded(arena, sets, cache, max_nodes, root, &mut budget) {
        Ok(resolved) => Ok(resolved),
        Err(SpillAbort::Budget) => collect_uncached(arena, sets, cache, root),
        Err(SpillAbort::Fail(err)) => Err(err),
    }
}

#[cfg(test)]
pub(super) fn walk_spill_measured(
    arena: &LevelArena,
    sets: &Layer<'_, NameId>,
    cache: &mut LevelCache<'_>,
    max_nodes: usize,
    root: LevelId,
) -> Result<(Resolved, usize, bool), Code> {
    let mut budget = TransientBudget::new(TRANSIENT_MAX_NAMES);
    match walk_spill_bounded(arena, sets, cache, max_nodes, root, &mut budget) {
        Ok(resolved) => Ok((resolved, budget.peak, false)),
        Err(SpillAbort::Budget) => {
            let resolved = collect_uncached(arena, sets, cache, root)?;
            Ok((resolved, budget.peak, true))
        }
        Err(SpillAbort::Fail(err)) => Err(err),
    }
}

#[cfg(test)]
pub(super) const fn transient_max_names() -> usize {
    TRANSIENT_MAX_NAMES
}

#[cold]
#[inline(never)]
fn collect_uncached(
    arena: &LevelArena,
    sets: &Layer<'_, NameId>,
    cache: &LevelCache<'_>,
    root: LevelId,
) -> Result<Resolved, Code> {
    let mut todo = Vec::new();
    todo.try_reserve_exact(1).map_err(|_| Fail::Nodes)?;
    todo.push(root);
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
        _ => {
            let mut names: Vec<NameId> = collected.into_iter().collect();
            try_shrink_to_fit(&mut names);
            Resolved::Owned(names)
        }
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

#[inline(never)]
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
                            drop(work);
                            drop(values);
                            drop(local);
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
                            try_shrink_to_fit(&mut names);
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
                            drop(names);
                            drop(work);
                            drop(values);
                            drop(local);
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
