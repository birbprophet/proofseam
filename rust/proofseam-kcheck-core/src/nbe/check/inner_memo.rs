use alloc::boxed::Box;
use alloc::vec::Vec;

use super::super::fail::{Code, Fail, Res};
use super::super::recall::{Key, WIDE};
use super::super::table::{Memo, hash1, index, pair, try_box};
use super::super::tally::{Event, hit};
use super::super::term::{Node, TermId};
use super::super::value::{Cell, Heap, Scope, Val};
use crate::level::{LevelArena, LevelId};

const NEAR: u32 = 31;
const TAG: u32 = 1_u32 << NEAR;
const FIT_BODY_CLOSED: u64 = 1;
const FIT_CLOSED: u64 = 2;
pub(super) const FITS_INNER_LIMIT: usize = 1 << 18;

enum Inner {
    Skip,
    Hit(Val, Val),
    Miss,
}

const SLOTS: usize = 4096;
const MAX_WORDS: usize = 1 << 18;
const MAX_BUFFER: usize = 1 << 16;
pub(super) const MAX_KEY: usize = 1024;
const WINDOW: usize = 8;
const INITIAL_LOCAL_SLOTS: usize = 64;
const MAX_LOCAL_SLOTS: usize = 16_384;

pub(super) type Tables<'s, 'a> = (&'s Heap<'a>, &'s mut Memo, &'s mut Far);

#[derive(Clone, Debug)]
pub(in crate::nbe) struct Far {
    regular: Arena,
    deep: Arena,
    fast: [u32; 2],
    local: Option<Box<[LocalCache; 1]>>,
    #[cfg(target_pointer_width = "32")]
    _pad: u32,
}

#[derive(Clone, Debug)]
struct LocalCache {
    slots: Box<[u32]>,
    len: usize,
}

impl LocalCache {
    fn try_new_with(
        mut reserve: impl FnMut(&mut Vec<u32>, usize) -> Option<()>,
    ) -> Option<Box<[Self; 1]>> {
        let mut slots = Vec::new();
        reserve(&mut slots, INITIAL_LOCAL_SLOTS)?;
        if slots.capacity() != INITIAL_LOCAL_SLOTS {
            return None;
        }
        slots.resize(INITIAL_LOCAL_SLOTS, 0);
        try_box(Self {
            slots: slots.into_boxed_slice(),
            len: 0,
        })
    }

    fn clear(&mut self) {
        if self.len != 0 {
            self.slots.fill(0);
            self.len = 0;
        }
    }

    const fn size(&self) -> usize {
        self.slots
            .len()
            .saturating_mul(size_of::<u32>())
            .saturating_add(size_of::<Self>())
    }

    const fn pack(term: TermId) -> Option<u32> {
        match term.0.checked_add(1) {
            Some(key) if key < TAG => Some(key),
            _ => None,
        }
    }

    fn get_packed(&self, key: u32) -> Option<bool> {
        let mask = self.slots.len().checked_sub(1)?;
        let base = index(hash1(u64::from(key)));
        for offset in 0..WINDOW {
            let at = base.wrapping_add(offset) & mask;
            let entry = *self.slots.get(at)?;
            if entry == 0 {
                return None;
            }
            if entry & !TAG == key {
                return Some(entry & TAG != 0);
            }
        }
        None
    }

    fn probe_slot(&self, key: u32) -> Slot {
        let Some(mask) = self.slots.len().checked_sub(1) else {
            return Slot::Full;
        };
        let base = index(hash1(u64::from(key)));
        for offset in 0..WINDOW {
            let at = base.wrapping_add(offset) & mask;
            let Some(&entry) = self.slots.get(at) else {
                return Slot::Full;
            };
            if entry == 0 {
                return Slot::Vacant(at);
            }
            if entry & !TAG == key {
                return Slot::Hit;
            }
        }
        Slot::Full
    }

    fn grow_with(&mut self, mut reserve: impl FnMut(&mut Vec<u32>, usize) -> Option<()>) -> bool {
        let Some(next) = self.slots.len().checked_mul(2) else {
            return false;
        };
        if next > MAX_LOCAL_SLOTS {
            return false;
        }
        let mut grown = Vec::new();
        if reserve(&mut grown, next).is_none() || grown.capacity() != next {
            return false;
        }
        grown.resize(next, 0);
        let mask = next.wrapping_sub(1);
        for &entry in &*self.slots {
            if entry == 0 {
                continue;
            }
            let key = entry & !TAG;
            let base = index(hash1(u64::from(key)));
            let mut placed = false;
            for offset in 0..WINDOW {
                let at = base.wrapping_add(offset) & mask;
                if let Some(slot) = grown.get_mut(at)
                    && *slot == 0
                {
                    *slot = entry;
                    placed = true;
                    break;
                }
            }
            if !placed {
                return false;
            }
        }
        self.slots = grown.into_boxed_slice();
        true
    }

    fn insert_packed(&mut self, entry: u32) -> bool {
        self.insert_packed_with(entry, |words, n| words.try_reserve_exact(n).ok())
    }

    fn insert_packed_with(
        &mut self,
        entry: u32,
        reserve: impl FnMut(&mut Vec<u32>, usize) -> Option<()>,
    ) -> bool {
        let key = entry & !TAG;
        if key == 0 {
            return false;
        }
        let initial = self.probe_slot(key);
        if matches!(initial, Slot::Hit) {
            return true;
        }
        let need_grow =
            self.len >= self.slots.len().wrapping_shr(1) || matches!(initial, Slot::Full);
        if need_grow && self.slots.len() < MAX_LOCAL_SLOTS {
            if self.grow_with(reserve)
                && let Slot::Vacant(at) = self.probe_slot(key)
                && let Some(slot) = self.slots.get_mut(at)
            {
                *slot = entry;
                self.len = self.len.saturating_add(1);
                return true;
            }
            return false;
        }
        if let Slot::Vacant(at) = initial
            && let Some(slot) = self.slots.get_mut(at)
        {
            *slot = entry;
            self.len = self.len.saturating_add(1);
            return true;
        }
        false
    }
}

#[derive(Clone, Debug)]
struct Arena {
    slots: Option<Box<[Entry; SLOTS]>>,
    charged: usize,
    live: usize,
    words: Vec<u32>,
    buf: Vec<u32>,
}

#[derive(Clone, Copy, Debug, Default)]
struct Entry {
    end: u32,
    span: u16,
    hint: u16,
}

impl Entry {
    fn key(self, words: &[u32]) -> Option<&[u32]> {
        let end = index(self.end & !TAG);
        let start = end.checked_sub(usize::from(self.span).saturating_add(1))?;
        words.get(start..end)
    }
}

enum Slot {
    Hit,
    Vacant(usize),
    Full,
}

impl Far {
    pub(in crate::nbe) const fn new() -> Self {
        Self {
            regular: Arena::new(),
            deep: Arena::new(),
            fast: [0; 2],
            local: None,
            #[cfg(target_pointer_width = "32")]
            _pad: 0,
        }
    }

    pub(in crate::nbe) fn clear(&mut self) {
        self.regular.clear();
        self.deep.clear();
        self.fast = [0; 2];
        if let Some([cache]) = self.local.as_deref_mut() {
            cache.clear();
        }
    }

    pub(in crate::nbe) const fn size(&self) -> usize {
        self.regular
            .size()
            .saturating_add(self.deep.size())
            .saturating_add(match &self.local {
                Some(caches) => {
                    let [cache] = &**caches;
                    cache.size()
                }
                None => 0,
            })
    }

    fn local_get(&self, term: TermId) -> Option<bool> {
        let key = LocalCache::pack(term)?;
        for &entry in &self.fast {
            if entry != 0 && entry & !TAG == key {
                return Some(entry & TAG != 0);
            }
        }
        self.local
            .as_deref()
            .and_then(|[cache]| cache.get_packed(key))
    }

    fn local_insert(&mut self, term: TermId, used: bool) {
        let Some(key) = LocalCache::pack(term) else {
            return;
        };
        let entry = if used { key | TAG } else { key };
        let [first, second] = self.fast;
        if (first != 0 && first & !TAG == key) || (second != 0 && second & !TAG == key) {
            return;
        }
        if first == 0 {
            self.fast = [entry, second];
            return;
        }
        if second == 0 {
            self.fast = [first, entry];
            return;
        }
        if self.local.is_none() {
            let Some(mut created) =
                LocalCache::try_new_with(|words, n| words.try_reserve_exact(n).ok())
            else {
                return;
            };
            let [cache] = &mut *created;
            if !cache.insert_packed(first) || !cache.insert_packed(second) {
                return;
            }
            self.local = Some(created);
        }
        if let Some([cache]) = self.local.as_deref_mut()
            && cache.insert_packed(entry)
        {
            self.fast = [second, entry];
        }
    }

    #[cfg(test)]
    pub(in crate::nbe) fn held(&self) -> usize {
        self.regular.held().saturating_add(self.deep.held())
    }

    const fn arena(&mut self, deep: bool) -> &mut Arena {
        if deep {
            &mut self.deep
        } else {
            &mut self.regular
        }
    }

    fn probe(
        &mut self,
        heap: &Heap<'_>,
        term: TermId,
        scope: &Scope,
        goal: Option<(TermId, &Scope)>,
    ) -> FitProbe {
        if !heap.current(scope) || goal.is_some_and(|(_, frame)| !heap.current(frame)) {
            return FitProbe::Skip;
        }
        let term = Capture::new(heap, term, scope);
        let goal = goal.map(|(id, frame)| Capture::new(heap, id, frame));
        let Some(len) = term.len().and_then(|n| {
            n.checked_add(match &goal {
                Some(goal) => goal.len()?,
                None => 0,
            })
        }) else {
            return FitProbe::Skip;
        };
        if len > MAX_BUFFER {
            return FitProbe::Skip;
        }
        let deep = len > MAX_KEY;
        let term_chain = if deep { term.chain(heap) } else { None };
        let goal_chain = if deep {
            goal.as_ref().and_then(|goal| goal.chain(heap))
        } else {
            None
        };
        let Some(key_len) = term.key_len(term_chain).and_then(|n| {
            n.checked_add(match &goal {
                Some(goal) => goal.key_len(goal_chain)?,
                None => 0,
            })
        }) else {
            return FitProbe::Skip;
        };
        let compact = key_len < len;
        let arena = self.arena(deep);
        let fits = arena
            .buf
            .len()
            .checked_add(key_len)
            .is_some_and(|total| total <= MAX_BUFFER);
        let query = Lookup {
            term: &term,
            term_chain,
            goal: goal.as_ref(),
            goal_chain,
            len,
            key_len,
            compact,
        };
        if !fits {
            return arena.lookup_only(heap, &query);
        }
        let start = arena.buf.len();
        let need = start.saturating_add(key_len);
        if arena.buf.capacity() < need {
            let target = need
                .checked_next_power_of_two()
                .unwrap_or(MAX_BUFFER)
                .min(MAX_BUFFER);
            if arena
                .buf
                .try_reserve_exact(target.saturating_sub(start))
                .is_err()
            {
                return arena.lookup_only(heap, &query);
            }
        }
        term.append(heap, &mut arena.buf, term_chain);
        if let Some(goal) = goal {
            goal.append(heap, &mut arena.buf, goal_chain);
        }
        arena.probe(heap, start, len)
    }
}

struct Capture<'s> {
    term: TermId,
    scope: &'s Scope,
    root: u32,
    mask: u32,
    range: u32,
}

impl<'s> Capture<'s> {
    fn new(heap: &Heap<'_>, term: TermId, scope: &'s Scope) -> Self {
        let info = heap.terms.get(term);
        Self {
            term,
            scope,
            root: if info.params() == 0 { 0 } else { scope.root() },
            mask: info.mask & !TAG,
            range: heap.terms.range(term, info),
        }
    }

    fn len(&self) -> Option<usize> {
        2_usize
            .checked_add(index(self.mask.count_ones()))?
            .checked_add(index(self.range.saturating_sub(NEAR)))
    }

    fn key_len(&self, chain: Option<u32>) -> Option<usize> {
        2_usize
            .checked_add(index(self.mask.count_ones()))?
            .checked_add(if chain.is_some() {
                1
            } else {
                index(self.range.saturating_sub(NEAR))
            })
    }

    fn chain(&self, heap: &Heap<'_>) -> Option<u32> {
        if self.range > NEAR.saturating_add(1) {
            heap.capture_chain(self.scope, self.range)
        } else {
            None
        }
    }

    fn words<'a>(
        &'a self,
        heap: &'a Heap<'_>,
        chain: Option<u32>,
    ) -> impl Iterator<Item = u32> + 'a {
        let header = if chain.is_some() {
            self.term.0 | TAG
        } else {
            self.term.0
        };
        let mut mask = self.mask;
        let mut pending = chain;
        let mut far = if chain.is_some() {
            0..0
        } else {
            NEAR..self.range
        };
        let near = core::iter::from_fn(move || {
            if mask == 0 {
                return None;
            }
            let idx = mask.trailing_zeros();
            mask &= mask.wrapping_sub(1);
            Some(heap.peek(self.scope, idx).0)
        });
        let tail = core::iter::from_fn(move || {
            if let Some(id) = pending.take() {
                return Some(id);
            }
            far.next().map(|idx| heap.peek(self.scope, idx).0)
        });
        core::iter::once(header)
            .chain(core::iter::once(self.root))
            .chain(near)
            .chain(tail)
    }

    fn append(self, heap: &Heap<'_>, buf: &mut Vec<u32>, chain: Option<u32>) {
        buf.push(if chain.is_some() {
            self.term.0 | TAG
        } else {
            self.term.0
        });
        buf.push(self.root);
        let mut mask = self.mask;
        while mask != 0 {
            buf.push(heap.peek(self.scope, mask.trailing_zeros()).0);
            mask &= mask.wrapping_sub(1);
        }
        if let Some(chain) = chain {
            buf.push(chain);
            return;
        }
        for idx in NEAR..self.range {
            buf.push(heap.peek(self.scope, idx).0);
        }
    }
}

struct Lookup<'a, 's> {
    term: &'a Capture<'s>,
    term_chain: Option<u32>,
    goal: Option<&'a Capture<'s>>,
    goal_chain: Option<u32>,
    len: usize,
    key_len: usize,
    compact: bool,
}

impl<'a> Lookup<'a, '_> {
    fn key_words(&'a self, heap: &'a Heap<'_>) -> impl Iterator<Item = u32> + 'a {
        self.term.words(heap, self.term_chain).chain(
            self.goal
                .into_iter()
                .flat_map(|g| g.words(heap, self.goal_chain)),
        )
    }

    fn full_words(&'a self, heap: &'a Heap<'_>) -> impl Iterator<Item = u32> + 'a {
        self.term
            .words(heap, None)
            .chain(self.goal.into_iter().flat_map(|g| g.words(heap, None)))
    }
}

fn ensure_slots(slots: &mut Option<Box<[Entry; SLOTS]>>) -> Option<&mut [Entry; SLOTS]> {
    if slots.is_none() {
        let mut table = Vec::new();
        if table.try_reserve_exact(SLOTS).is_err() || table.capacity() != SLOTS {
            return None;
        }
        table.resize(SLOTS, Entry::default());
        *slots = table.into_boxed_slice().try_into().ok();
    }
    slots.as_deref_mut()
}

fn expanded<'a>(heap: &'a Heap<'_>, key: &'a [u32]) -> impl Iterator<Item = u32> + 'a {
    let mut rest = key;
    core::iter::from_fn(move || {
        let (&header, words) = rest.split_first()?;
        let term = TermId(header & !TAG);
        let info = heap.terms.get(term);
        let near = index((info.mask & !TAG).count_ones()).saturating_add(1);
        let far = index(heap.terms.range(term, info).saturating_sub(NEAR));
        let compact = header & TAG != 0;
        let len = if compact {
            near
        } else {
            near.saturating_add(far)
        };
        let (prefix, tail) = words.split_at_checked(len)?;
        let chain = if compact {
            let (&chain, tail) = tail.split_first()?;
            rest = tail;
            chain
        } else {
            rest = tail;
            0
        };
        Some(
            core::iter::once(term.0)
                .chain(prefix.iter().copied())
                .chain(heap.chain_values(chain).take(far).map(|v| v.0)),
        )
    })
    .flatten()
}

fn digest(words: impl Iterator<Item = u32>) -> u32 {
    words.fold(0, |h, w| hash1(pair(h, w)))
}

impl Arena {
    const fn new() -> Self {
        Self {
            slots: None,
            charged: 0,
            live: 0,
            words: Vec::new(),
            buf: Vec::new(),
        }
    }

    fn clear(&mut self) {
        if (self.charged != 0 || !self.words.is_empty())
            && let Some(slots) = &mut self.slots
        {
            slots.fill(Entry::default());
        }
        self.charged = 0;
        self.live = 0;
        self.words.clear();
        self.buf.clear();
    }

    const fn size(&self) -> usize {
        let slots = if self.slots.is_some() { SLOTS } else { 0 };
        slots
            .saturating_mul(size_of::<Entry>())
            .saturating_add(self.words.capacity().saturating_mul(size_of::<u32>()))
            .saturating_add(self.buf.capacity().saturating_mul(size_of::<u32>()))
    }

    fn slots(&self) -> &[Entry] {
        self.slots.as_deref().map_or(&[], |slots| slots.as_slice())
    }

    #[cfg(test)]
    fn held(&self) -> usize {
        self.slots().iter().filter(|entry| entry.end != 0).count()
    }

    fn hinted(&self, key: &[u32]) -> bool {
        let at = index(digest(key.iter().copied())) & SLOTS.wrapping_sub(1);
        let Some(hint) = self
            .slots()
            .get(at)
            .and_then(|entry| entry.hint.checked_sub(1))
        else {
            return false;
        };
        self.slots()
            .get(usize::from(hint))
            .and_then(|entry| entry.key(&self.words))
            == Some(key)
    }

    fn hinted_words(&self, hash: u32, key: impl Iterator<Item = u32>) -> bool {
        let at = index(hash) & SLOTS.wrapping_sub(1);
        let Some(hint) = self
            .slots()
            .get(at)
            .and_then(|entry| entry.hint.checked_sub(1))
        else {
            return false;
        };
        self.slots()
            .get(usize::from(hint))
            .and_then(|entry| entry.key(&self.words))
            .is_some_and(|found| found.iter().copied().eq(key))
    }

    fn hit_words(
        &self,
        heap: &Heap<'_>,
        query: &Lookup<'_, '_>,
        hash: u32,
        overflow: bool,
    ) -> bool {
        for offset in 0..WINDOW {
            let at = index(hash).wrapping_add(offset) & SLOTS.wrapping_sub(1);
            let Some(found) = self
                .slots()
                .get(at)
                .filter(|entry| overflow || entry.end & TAG == 0)
                .and_then(|entry| entry.key(&self.words))
            else {
                return false;
            };
            if found.len() == query.key_len && found.iter().copied().eq(query.key_words(heap)) {
                return true;
            }
            if found.len() <= query.len
                && (query.compact || found.len() < query.len)
                && expanded(heap, found).eq(query.full_words(heap))
            {
                return true;
            }
        }
        false
    }

    fn lookup_only(&self, heap: &Heap<'_>, query: &Lookup<'_, '_>) -> FitProbe {
        if self.slots.is_none() || query.len > MAX_BUFFER || query.key_len > MAX_BUFFER {
            return FitProbe::Skip;
        }
        let key_hash = digest(query.key_words(heap));
        if query.compact && self.hinted_words(key_hash, query.key_words(heap)) {
            return FitProbe::Hit;
        }
        let hash = if query.compact {
            digest(query.full_words(heap))
        } else {
            key_hash
        };
        let overflow = self
            .live
            .checked_add(query.len)
            .is_none_or(|total| total > MAX_BUFFER)
            || self.charged.saturating_add(query.len) > MAX_WORDS;
        if self.hit_words(heap, query, hash, overflow) {
            FitProbe::Hit
        } else {
            FitProbe::Skip
        }
    }

    fn probe(&mut self, heap: &Heap<'_>, start: usize, len: usize) -> FitProbe {
        let end = self.buf.len();
        let Some(key) = self.buf.get(start..) else {
            return FitProbe::Skip;
        };
        if len > MAX_BUFFER {
            self.buf.truncate(start);
            return FitProbe::Skip;
        }
        let compact = key.len() < len;
        if compact && self.hinted(key) {
            self.buf.truncate(start);
            return FitProbe::Hit;
        }
        let hash = if compact {
            digest(expanded(heap, key))
        } else {
            digest(key.iter().copied())
        };
        let logical_fits = self
            .live
            .checked_add(len)
            .is_some_and(|total| total <= MAX_BUFFER);
        let overflow = !logical_fits || self.charged.saturating_add(len) > MAX_WORDS;
        let result = match self.locate(heap, key, hash, overflow) {
            Slot::Hit => FitProbe::Hit,
            Slot::Vacant(_) if !overflow => {
                let Some(next_live) = self
                    .live
                    .checked_add(len)
                    .filter(|&total| total <= MAX_BUFFER)
                else {
                    self.buf.truncate(start);
                    return FitProbe::Skip;
                };
                let Ok(span) = len
                    .checked_sub(1)
                    .ok_or(())
                    .and_then(|n| u16::try_from(n).map_err(|_| ()))
                else {
                    self.buf.truncate(start);
                    return FitProbe::Skip;
                };
                self.live = next_live;
                return FitProbe::Miss(FitKey::Far {
                    start,
                    end,
                    hash,
                    span,
                });
            }
            Slot::Vacant(_)
                if compact
                    && self
                        .words
                        .len()
                        .checked_add(key.len())
                        .is_some_and(|total| {
                            total <= MAX_WORDS
                                && (total <= self.charged || (!logical_fits && total <= MAX_BUFFER))
                        }) =>
            {
                return FitProbe::Miss(FitKey::Extra {
                    start,
                    end,
                    hash,
                    logical_overflow: !logical_fits,
                });
            }
            Slot::Vacant(_) | Slot::Full => FitProbe::Skip,
        };
        self.buf.truncate(start);
        result
    }

    fn locate(&self, heap: &Heap<'_>, key: &[u32], hash: u32, overflow: bool) -> Slot {
        for offset in 0..WINDOW {
            let at = index(hash).wrapping_add(offset) & SLOTS.wrapping_sub(1);
            let Some(found) = self
                .slots()
                .get(at)
                .filter(|entry| overflow || entry.end & TAG == 0)
                .and_then(|entry| entry.key(&self.words))
            else {
                return Slot::Vacant(at);
            };
            if found == key || expanded(heap, found).eq(expanded(heap, key)) {
                return Slot::Hit;
            }
        }
        Slot::Full
    }

    fn evict_extra(&mut self) {
        let Some(slots) = self.slots.as_deref_mut() else {
            self.words.clear();
            return;
        };
        for slot in &mut *slots {
            if slot.end & TAG != 0 {
                slot.end = 0;
                slot.span = 0;
            }
        }
        for i in 0..slots.len() {
            let Some(hint) = slots.get(i).and_then(|slot| slot.hint.checked_sub(1)) else {
                continue;
            };
            if slots
                .get(usize::from(hint))
                .is_none_or(|slot| slot.end == 0)
                && let Some(slot) = slots.get_mut(i)
            {
                slot.hint = 0;
            }
        }
        let mut cursor = 0_usize;
        let mut dst = 0_usize;
        loop {
            let mut next: Option<(usize, usize, usize)> = None;
            for (idx, slot) in slots.iter().enumerate() {
                if slot.end == 0 {
                    continue;
                }
                let end = index(slot.end);
                if end > self.words.len() {
                    continue;
                }
                let Some(start) = end.checked_sub(usize::from(slot.span).saturating_add(1)) else {
                    continue;
                };
                if start >= cursor && next.is_none_or(|(_, best, _)| start < best) {
                    next = Some((idx, start, end));
                }
            }
            let Some((idx, start, end)) = next else {
                break;
            };
            let next_dst = dst.saturating_add(end.saturating_sub(start));
            let Ok(new_end) = u32::try_from(next_dst) else {
                break;
            };
            if start != dst {
                self.words.copy_within(start..end, dst);
            }
            if let Some(slot) = slots.get_mut(idx) {
                slot.end = new_end;
            }
            cursor = end;
            dst = next_dst;
        }
        self.words.truncate(dst);
    }

    fn insert(&mut self, heap: &Heap<'_>, start: usize, end: usize, hash: u32, len: usize) {
        let Some(key) = self.buf.get(start..end) else {
            return;
        };
        let total = self.charged.saturating_add(len);
        if total > MAX_WORDS {
            return;
        }
        let Slot::Vacant(initial) = self.locate(heap, key, hash, false) else {
            return;
        };
        let at = if self
            .words
            .len()
            .checked_add(key.len())
            .is_none_or(|words| words > MAX_WORDS)
        {
            self.evict_extra();
            let Some(key) = self.buf.get(start..end) else {
                return;
            };
            if self
                .words
                .len()
                .checked_add(key.len())
                .is_none_or(|words| words > MAX_WORDS)
            {
                return;
            }
            let Slot::Vacant(at) = self.locate(heap, key, hash, false) else {
                return;
            };
            at
        } else {
            initial
        };
        let Some(key) = self.buf.get(start..end) else {
            return;
        };
        let Some(slots) = ensure_slots(&mut self.slots) else {
            return;
        };
        let need = self.words.len().saturating_add(key.len());
        let reserved = if self.words.capacity() >= need {
            Ok(())
        } else if len > MAX_KEY || self.words.capacity().saturating_mul(2) > MAX_WORDS {
            self.words.try_reserve_exact(key.len())
        } else {
            self.words.try_reserve(key.len())
        };
        if reserved.is_err() {
            return;
        }
        self.words.extend_from_slice(key);
        self.charged = total;
        Entry::publish(slots, at, self.words.len(), key, key.len() < len, false);
    }

    fn insert_extra(
        &mut self,
        heap: &Heap<'_>,
        start: usize,
        end: usize,
        hash: u32,
        logical_overflow: bool,
    ) {
        let Some(key) = self.buf.get(start..end) else {
            return;
        };
        let Some(total) = self.words.len().checked_add(key.len()) else {
            return;
        };
        if total > MAX_WORDS
            || !(total <= self.charged || (logical_overflow && total <= MAX_BUFFER))
        {
            return;
        }
        let Slot::Vacant(at) = self.locate(heap, key, hash, true) else {
            return;
        };
        let Some(slots) = ensure_slots(&mut self.slots) else {
            return;
        };
        if self.words.capacity() < total && self.words.try_reserve_exact(key.len()).is_err() {
            return;
        }
        self.words.extend_from_slice(key);
        Entry::publish(slots, at, self.words.len(), key, true, true);
    }
}

impl Entry {
    fn publish(slots: &mut [Self], at: usize, end: usize, key: &[u32], compact: bool, extra: bool) {
        let (Ok(end), Ok(span)) = (u32::try_from(end), u16::try_from(key.len().wrapping_sub(1)))
        else {
            return;
        };
        if let Some(slot) = slots.get_mut(at) {
            slot.end = if extra { end | TAG } else { end };
            slot.span = span;
        }
        if compact {
            let pos = index(digest(key.iter().copied())) & SLOTS.wrapping_sub(1);
            if let Some(entry) = slots.get_mut(pos) {
                entry.hint = u16::try_from(at.saturating_add(1)).unwrap_or_default();
            }
        }
    }
}

enum FitKey {
    Near(u64, u64),
    Far {
        start: usize,
        end: usize,
        hash: u32,
        span: u16,
    },
    Extra {
        start: usize,
        end: usize,
        hash: u32,
        logical_overflow: bool,
    },
}

enum FitProbe {
    Skip,
    Hit,
    Miss(FitKey),
}

pub(super) enum Op<'s> {
    Tick,
    Sort(LevelId),
    AsSort(Val),
    AsPi(Val),
    Domain(Val),
    Codomain(Val, Val),
    Conv(Val, Val),
    Eval(TermId, &'s Scope),
    Expect(Val, TermId, &'s Scope),
    Check(TermId, &'s Scope, bool),
    CheckSort(TermId, &'s Scope, bool),
    CheckVal(TermId, &'s Scope, Val, bool),
    Recalled(&'s Key),
    Recall(&'s Key, Val, Val),
}

pub(super) trait Host<'a> {
    fn parts(&mut self) -> (&mut Heap<'a>, &mut LevelArena);
    fn memo(&mut self, bodies: bool) -> Option<Tables<'_, 'a>>;
    fn node(&self, term: TermId) -> Node;
    fn stands(&self, own: (TermId, &Scope), goal: (TermId, &Scope)) -> Option<Val>;
    fn op(&mut self, op: Op<'_>) -> Res<(Val, Val)>;
}

const USES_LOCAL_LIMIT: usize = 1 << 16;
const VISITED_SLOTS: usize = 128;
const REHASH_BIT: u64 = 1 << 31;
const _: () = assert!(USES_LOCAL_LIMIT <= 1 << 31);

struct Visited {
    inline: [u64; VISITED_SLOTS],
    spill: Vec<u64>,
    len: usize,
}

impl Visited {
    const fn new() -> Self {
        Self {
            inline: [0; VISITED_SLOTS],
            spill: Vec::new(),
            len: 0,
        }
    }

    fn slots(&mut self) -> &mut [u64] {
        if self.spill.is_empty() {
            &mut self.inline
        } else {
            &mut self.spill
        }
    }

    fn slot(slots: &mut [u64], key: u64) -> Option<&mut u64> {
        let mut at = index(hash1(key));
        let mask = slots.len().checked_sub(1)?;
        for _ in 0..slots.len() {
            at &= mask;
            let found = *slots.get(at)?;
            if found == 0 || found == key || found & REHASH_BIT != 0 {
                return slots.get_mut(at);
            }
            at = at.wrapping_add(1);
        }
        None
    }

    fn grow(&mut self, reserve: &mut impl FnMut(&mut Vec<u64>, usize) -> Option<()>) -> Option<()> {
        let old = self.slots().len();
        let next = old.checked_mul(2)?;
        if next > USES_LOCAL_LIMIT.saturating_mul(2) {
            return None;
        }
        let additional = next.checked_sub(self.spill.len())?;
        reserve(&mut self.spill, additional)?;
        if self.spill.is_empty() {
            self.spill.extend_from_slice(&self.inline);
        }
        for key in &mut self.spill {
            if *key != 0 {
                *key |= REHASH_BIT;
            }
        }
        self.spill.resize(next, 0);
        for i in 0..old {
            let slot = self.spill.get_mut(i)?;
            if *slot & REHASH_BIT == 0 {
                continue;
            }
            let mut pending = core::mem::take(slot);
            while pending & REHASH_BIT != 0 {
                let key = pending & !REHASH_BIT;
                pending = core::mem::replace(Self::slot(&mut self.spill, key)?, key);
            }
            if pending != 0 {
                return None;
            }
        }
        Some(())
    }

    fn insert(
        &mut self,
        key: u64,
        reserve: &mut impl FnMut(&mut Vec<u64>, usize) -> Option<()>,
    ) -> Option<bool> {
        if key == 0 || key & REHASH_BIT != 0 {
            return None;
        }
        let len = self.len;
        let slots = self.slots();
        let full = len >= slots.len().wrapping_shr(1);
        let slot = Self::slot(slots, key)?;
        if *slot == key {
            return Some(false);
        }
        if full {
            self.grow(reserve)?;
            *Self::slot(&mut self.spill, key)? = key;
        } else {
            *slot = key;
        }
        self.len = len.saturating_add(1);
        Some(true)
    }
}

#[cfg(test)]
pub(super) fn uses_local(heap: &Heap<'_>, term: TermId) -> bool {
    uses_local_with(heap, term, |words, n| words.try_reserve_exact(n).ok())
}

#[cfg(test)]
#[inline(never)]
pub(super) fn uses_local_with(
    heap: &Heap<'_>,
    term: TermId,
    reserve: impl FnMut(&mut Vec<u64>, usize) -> Option<()>,
) -> bool {
    uses_local_cached(heap, term, None, reserve).0
}

#[inline(never)]
fn uses_local_cached(
    heap: &Heap<'_>,
    term: TermId,
    far: Option<&Far>,
    mut reserve: impl FnMut(&mut Vec<u64>, usize) -> Option<()>,
) -> (bool, bool) {
    if !heap.terms.get(term).uses_bound() {
        return (false, true);
    }
    let mut visited = Visited::new();
    let mut inline = [(term, 0_u32); 128];
    let mut len = 1_usize;
    let mut todo = Vec::new();
    for _ in 0..USES_LOCAL_LIMIT {
        let (id, depth) = if let Some(item) = todo.pop() {
            item
        } else {
            let Some(at) = len.checked_sub(1) else {
                return (false, true);
            };
            let Some(&item) = inline.get(at) else {
                return (true, false);
            };
            len = at;
            item
        };
        let info = heap.terms.get(id);
        if depth == 0
            && id != term
            && info.shared()
            && let Some(used) = far.and_then(|cache| cache.local_get(id))
        {
            if used {
                return (true, true);
            }
            continue;
        }
        if info.shared() {
            match visited.insert(pair(id.0.wrapping_add(1), depth), &mut reserve) {
                Some(false) => continue,
                Some(true) => {}
                None => return (true, false),
            }
        }
        let mut failed = false;
        let mut push = |child, depth: u32| {
            let info = heap.terms.get(child);
            if info.mask & 1_u32.wrapping_shl(depth.min(31)) != 0
                && (depth < 31 || depth < heap.terms.range(child, info))
            {
                if let Some(slot) = inline.get_mut(len) {
                    *slot = (child, depth);
                    len = len.saturating_add(1);
                } else if todo.try_reserve(1).is_ok() {
                    todo.push((child, depth));
                } else {
                    failed = true;
                }
            }
        };
        let inner = depth.saturating_add(1);
        match info.node {
            Node::BVar(idx) if idx != depth => {}
            Node::Lam(t, b) | Node::Pi(t, b) => {
                push(b, inner);
                push(t, depth);
            }
            Node::Let(t, v, b) => {
                push(b, inner);
                push(v, depth);
                push(t, depth);
            }
            Node::App(f, x) => {
                push(x, depth);
                push(f, depth);
            }
            Node::Proj { value, .. } => push(value, depth),
            _ => return (true, true),
        }
        if failed {
            return (true, false);
        }
    }
    (true, false)
}

pub(super) fn bound<'a>(host: &mut impl Host<'a>, term: TermId, body: bool, _goal: bool) -> bool {
    let info = host.parts().0.terms.get(term);
    if !info.uses_bound() || info.mask & 2 == 0 || info.size() < 31 || !term.is_base() {
        return info.uses_bound();
    }
    let Some((heap, _, far)) = host.memo(body) else {
        return true;
    };
    if !heap.terms.shared(term, heap.terms.get(term)) {
        return true;
    }
    if let Some(used) = far.local_get(term) {
        return used;
    }
    let (used, complete) = uses_local_cached(heap, term, Some(far), |words, n| {
        words.try_reserve_exact(n).ok()
    });
    if complete {
        far.local_insert(term, used);
        used
    } else {
        true
    }
}

#[inline]
pub(super) fn pair_reach(
    heap: &Heap<'_>,
    (term, scope, own): (TermId, &Scope, Val),
    (goal, frame, other): (TermId, &Scope, Val),
) -> Res<u32> {
    Ok(reach_from(heap, term, scope, own)?.max(reach_from(heap, goal, frame, other)?))
}

#[inline]
pub(super) fn reach_from(heap: &Heap<'_>, term: TermId, scope: &Scope, newest: Val) -> Res<u32> {
    if newest != Val::NONE && near(heap, term) {
        Ok(heap.level(newest))
    } else {
        heap.reach(term, scope)
    }
}

#[inline]
fn near(heap: &Heap<'_>, term: TermId) -> bool {
    term.is_base() && !heap.terms.get(term).uses_far()
}

fn enter_binder<'a>(
    host: &mut impl Host<'a>,
    term: TermId,
    scope: &Scope,
    newest: &mut Val,
    ty: TermId,
    body: TermId,
) -> Res<(LevelId, Scope)> {
    let pi = matches!(host.node(term), Node::Pi(..));
    let used = bound(host, body, true, pi);
    let (level, domain) = host.op(Op::CheckSort(ty, scope, used))?;
    let (heap, _) = host.parts();
    let local = if used {
        let depth = reach_from(heap, term, scope, *newest)?.max(heap.level(domain));
        heap.local(depth, domain)?
    } else {
        Val::NONE
    };
    *newest = local;
    Ok((LevelId(level.0), heap.deepen(scope, local)?))
}

fn probe<'a>(host: &mut impl Host<'a>, term: TermId, scope: &Scope, key: &mut Key) -> Res<Inner> {
    if host.memo(false).is_none() {
        return Ok(Inner::Skip);
    }
    let (heap, _) = host.parts();
    let info = heap.terms.get(term);
    if !heap.terms.shared(term, info) {
        return Ok(Inner::Skip);
    }
    match heap.key(term, scope, key) {
        Ok(()) => {}
        Err(code) if code == Code::from(Fail::Nodes) => return Ok(Inner::Skip),
        Err(err) => return Err(err),
    }
    let (ty, value) = host.op(Op::Recalled(key))?;
    if ty != Val::NONE {
        hit(Event::CheckKnown);
        return Ok(Inner::Hit(ty, value));
    }
    Ok(Inner::Miss)
}

#[cold]
#[inline(never)]
fn try_grow_push<T>(vec: &mut Vec<T>, item: T) -> bool {
    if vec.try_reserve(1).is_err() || vec.len() == vec.capacity() {
        return false;
    }
    vec.push(item);
    true
}

#[inline]
fn try_push<T>(vec: &mut Vec<T>, item: T) -> bool {
    if vec.len() < vec.capacity() {
        vec.push(item);
        true
    } else {
        try_grow_push(vec, item)
    }
}

#[inline]
fn try_push_res<T>(vec: &mut Vec<T>, item: T) -> Res<()> {
    if try_push(vec, item) {
        Ok(())
    } else {
        Err(Fail::Nodes.into())
    }
}

#[cfg(test)]
fn try_push_with<T>(
    vec: &mut Vec<T>,
    item: T,
    reserve: impl FnOnce(&mut Vec<T>, usize) -> bool,
) -> bool {
    if vec.len() < vec.capacity() || (reserve(vec, 1) && vec.len() < vec.capacity()) {
        vec.push(item);
        true
    } else {
        false
    }
}

fn build_pi_ready_with(
    levels: &mut LevelArena,
    domains: &[LevelId],
    mut level: LevelId,
    missed: &mut Vec<(usize, Key)>,
    reserve: impl FnOnce(&mut Vec<(LevelId, Key)>, usize) -> bool,
) -> Res<(LevelId, Vec<(LevelId, Key)>)> {
    let mut ready = Vec::new();
    let can_record = missed.is_empty()
        || (reserve(&mut ready, missed.len()) && ready.capacity() >= missed.len());
    if !can_record {
        missed.clear();
    }
    for (idx, &domain) in domains.iter().enumerate().rev() {
        level = levels.mk_imax(domain, level).ok_or(Fail::Nodes)?;
        if can_record
            && missed.last().is_some_and(|&(at, _)| at == idx)
            && let Some((_, key)) = missed.pop()
            && ready.len() < ready.capacity()
        {
            ready.push((level, key));
        }
    }
    Ok((level, ready))
}

#[inline(never)]
pub(super) fn check_body<'a>(host: &mut impl Host<'a>, term: TermId, scope: &Scope) -> Res<Val> {
    memoized(host, true, |host, missed| {
        check_body_inner(host, term, scope, missed)
    })
}

fn probe_body<'a>(
    host: &mut impl Host<'a>,
    term: TermId,
    scope: &Scope,
    missed: &mut Vec<FitKey>,
) -> Res<bool> {
    let Some((heap, _, _)) = host.memo(true) else {
        return Ok(false);
    };
    let info = heap.terms.get(term);
    if !heap.terms.shared(term, info) {
        return Ok(false);
    }
    let wide = info.uses_far() || index(info.mask.count_ones()) > WIDE.saturating_sub(2);
    if wide {
        let info = *info;
        let (heap, _) = host.parts();
        let first = heap.terms.first_copy(term, &info);
        if let Some(cell) = heap.known_thunk(term, first, scope)
            && host.op(Op::Recalled(&Key { cell, ..Key::EMPTY }))?.0 != Val::NONE
        {
            hit(Event::CheckKnown);
            return Ok(true);
        }
    }
    match probe_memo(host, term, scope, None) {
        FitProbe::Hit => {
            hit(Event::CheckKnown);
            return Ok(true);
        }
        FitProbe::Miss(entry) => {
            let _ = try_push(missed, entry);
        }
        FitProbe::Skip => {}
    }
    let mut key = Key::EMPTY;
    Ok(!wide && matches!(probe(host, term, scope, &mut key)?, Inner::Hit(..)))
}

fn check_body_inner<'a>(
    host: &mut impl Host<'a>,
    term: TermId,
    scope: &Scope,
    missed: &mut Vec<FitKey>,
) -> Res<Val> {
    let (mut term, mut scope) = (term, *scope);
    let mut binders = 0_usize;
    let mut newest = Val::NONE;
    let mut hit_tail = false;
    while let Node::Lam(ty, body) = host.node(term) {
        if binders > 0 && probe_body(host, term, &scope, missed)? {
            hit_tail = true;
            break;
        }
        let _ = host.op(Op::Tick)?;
        (_, scope) = enter_binder(host, term, &scope, &mut newest, ty, body)?;
        term = body;
        binders = binders.saturating_add(1);
    }
    let fixed = if hit_tail {
        Val::NONE
    } else {
        host.op(Op::Check(term, &scope, false))?.0
    };
    Ok(if binders == 1 { fixed } else { Val::NONE })
}

#[inline(never)]
pub(super) fn check_pi<'a>(
    host: &mut impl Host<'a>,
    term: TermId,
    scope: &Scope,
) -> Res<(LevelId, Vec<(LevelId, Key)>)> {
    let (mut term, mut scope) = (term, *scope);
    let mut domains = Vec::new();
    let mut missed = Vec::new();
    let mut newest = Val::NONE;
    let mut tail_level = None;
    while let Node::Pi(ty, body) = host.node(term) {
        if !domains.is_empty() {
            let mut key = Key::EMPTY;
            match probe(host, term, &scope, &mut key)? {
                Inner::Hit(known_ty, _) => {
                    let (found, _) = host.op(Op::AsSort(known_ty))?;
                    tail_level = Some(LevelId(found.0));
                    break;
                }
                Inner::Miss => {
                    let _ = try_push(&mut missed, (domains.len(), key));
                }
                Inner::Skip => {}
            }
        }
        let _ = host.op(Op::Tick)?;
        let level;
        (level, scope) = enter_binder(host, term, &scope, &mut newest, ty, body)?;
        try_push_res(&mut domains, level)?;
        term = body;
    }
    let level = match tail_level {
        Some(level) => level,
        None => LevelId(host.op(Op::CheckSort(term, &scope, false))?.0.0),
    };
    let (_, levels) = host.parts();
    build_pi_ready_with(levels, &domains, level, &mut missed, |ready, need| {
        ready.try_reserve_exact(need).is_ok()
    })
}

pub(super) fn store_pi<'a>(host: &mut impl Host<'a>, ready: Vec<(LevelId, Key)>) -> Res<()> {
    for (level, key) in ready {
        match host.op(Op::Sort(level)) {
            Ok((ty, _)) => {
                let _ = host.op(Op::Recall(&key, Val::NONE, ty))?;
            }
            Err(code) if code == Code::from(Fail::Nodes) => break,
            Err(err) => return Err(err),
        }
    }
    Ok(())
}

#[inline(never)]
pub(super) fn check_let<'a>(
    host: &mut impl Host<'a>,
    term: TermId,
    scope: &Scope,
    want: bool,
) -> Res<(Val, Val)> {
    let (mut term, mut scope) = (term, *scope);
    let mut missed = Vec::new();
    let mut first = true;
    let mut reused = None;
    while let Node::Let(ty, value, body) = host.node(term) {
        if !first {
            let mut key = Key::EMPTY;
            match probe(host, term, &scope, &mut key)? {
                Inner::Hit(found_ty, found_val) => {
                    if !want || found_val != Val::NONE {
                        reused = Some((found_ty, found_val));
                        break;
                    }
                    let _ = try_push(&mut missed, key);
                }
                Inner::Miss => {
                    let _ = try_push(&mut missed, key);
                }
                Inner::Skip => {}
            }
        }
        first = false;
        let _ = host.op(Op::Tick)?;
        let (_, expected) = host.op(Op::CheckSort(ty, &scope, true))?;
        let (value, _) = host.op(Op::CheckVal(value, &scope, expected, true))?;
        let (heap, _) = host.parts();
        scope = heap.deepen(&scope, value)?;
        term = body;
    }
    let (found_ty, found_val) = match reused {
        Some(found) => found,
        None => host.op(Op::Check(term, &scope, want))?,
    };
    for key in missed {
        let _ = host.op(Op::Recall(&key, found_val, found_ty))?;
    }
    Ok((found_ty, found_val))
}

fn probe_memo<'a>(
    host: &mut impl Host<'a>,
    term: TermId,
    scope: &Scope,
    goal: Option<(TermId, &Scope)>,
) -> FitProbe {
    let Some((heap, memo, far)) = host.memo(goal.is_none()) else {
        return FitProbe::Skip;
    };
    let info = heap.terms.get(term);
    let shared = heap.terms.shared(term, info);
    let (key, val) = if let Some((id, frame)) = goal {
        let other = heap.terms.get(id);
        if !term.is_base() || !id.is_base() || !(shared || heap.terms.shared(id, other)) {
            return FitProbe::Skip;
        }
        let count = info
            .mask
            .count_ones()
            .saturating_add(other.mask.count_ones())
            .saturating_add(u32::from(info.params() != 0))
            .saturating_add(u32::from(other.params() != 0));
        if info.uses_far() || other.uses_far() || count > 2 {
            return far.probe(heap, term, scope, goal);
        }
        if info.closed()
            && other.closed()
            && (info.params() == 0 || scope.root() == 0)
            && (other.params() == 0 || frame.root() == 0)
        {
            (pair(term.0 | TAG, id.0), FIT_CLOSED)
        } else {
            let mut words = [0; 2];
            let mut slots = words.iter_mut();
            for (t, s) in [(info, scope), (other, frame)] {
                if t.params() != 0
                    && let Some(slot) = slots.next()
                {
                    *slot = s.root();
                }
            }
            for (t, s) in [(info, scope), (other, frame)] {
                let mut mask = t.mask;
                while mask != 0 {
                    let Some(slot) = slots.next() else {
                        return FitProbe::Skip;
                    };
                    *slot = heap.peek(s, mask.trailing_zeros()).0;
                    mask &= mask.wrapping_sub(1);
                }
            }
            let [a, b] = words;
            (pair(term.0, id.0 | TAG), pair(a, b))
        }
    } else {
        if !shared || !term.is_base() {
            return FitProbe::Skip;
        }
        let root = if info.params() == 0 { 0 } else { scope.root() };
        if info.uses_far() || info.mask.count_ones() > 2 || root >= TAG {
            return far.probe(heap, term, scope, None);
        }
        let key = pair(term.0 | TAG, root | TAG);
        if info.closed() {
            (key, FIT_BODY_CLOSED)
        } else {
            let mut words = [0; 2];
            let mut mask = info.mask;
            for slot in &mut words {
                if mask == 0 {
                    break;
                }
                let Some(value) = heap.peek(scope, mask.trailing_zeros()).some() else {
                    return FitProbe::Skip;
                };
                *slot = value.0;
                mask &= mask.wrapping_sub(1);
            }
            let [a, b] = words;
            (key, pair(a, b))
        }
    };
    if memo.get(key) == Some(val) {
        FitProbe::Hit
    } else if memo.size() < FITS_INNER_LIMIT {
        FitProbe::Miss(FitKey::Near(key, val))
    } else {
        FitProbe::Skip
    }
}

fn memoized<'a, H: Host<'a>, T>(
    host: &mut H,
    bodies: bool,
    run: impl FnOnce(&mut H, &mut Vec<FitKey>) -> Res<T>,
) -> Res<T> {
    let (regular, deep, regular_live, deep_live) =
        host.memo(bodies).map_or((0, 0, 0, 0), |(_, _, far)| {
            (
                far.regular.buf.len(),
                far.deep.buf.len(),
                far.regular.live,
                far.deep.live,
            )
        });
    let mut missed = Vec::new();
    let result = run(host, &mut missed);
    if let Some((heap, memo, far)) = host.memo(bodies) {
        if result.is_ok() {
            for entry in missed {
                match entry {
                    FitKey::Far {
                        start,
                        end,
                        hash,
                        span,
                    } => {
                        let len = usize::from(span).saturating_add(1);
                        far.arena(len > MAX_KEY).insert(heap, start, end, hash, len);
                    }
                    FitKey::Extra {
                        start,
                        end,
                        hash,
                        logical_overflow,
                    } => {
                        far.deep
                            .insert_extra(heap, start, end, hash, logical_overflow);
                    }
                    FitKey::Near(key, val) if memo.size() < FITS_INNER_LIMIT => memo.set(key, val),
                    FitKey::Near(..) => {}
                }
            }
        }
        far.regular.live = far.regular.live.min(regular_live);
        far.deep.live = far.deep.live.min(deep_live);
        far.regular.buf.truncate(regular);
        far.deep.buf.truncate(deep);
    }
    result
}

pub(super) fn check_against<'a>(
    host: &mut impl Host<'a>,
    (term, closed): (TermId, Val),
    scope: &Scope,
    expected: Val,
) -> Res<()> {
    let start = host.parts().0.vars_len();
    let result = memoized(host, false, |host, missed| {
        check_against_inner(host, (term, closed), scope, expected, missed)
    });
    host.parts().0.truncate_vars(start);
    result
}

fn check_against_inner<'a>(
    host: &mut impl Host<'a>,
    (term, mut closed): (TermId, Val),
    scope: &Scope,
    expected: Val,
    missed: &mut Vec<FitKey>,
) -> Res<()> {
    let (mut term, mut scope, mut expected) = (term, *scope, expected);
    let mut binders = 0_usize;
    while let Node::Lam(..) = host.node(term) {
        expected = host.op(Op::AsPi(expected))?.0;
        let cell = host.parts().0.cell(expected);
        let Cell::Pi { term: goal, .. } = cell else {
            let Node::Lam(ty, body) = host.node(term) else {
                return Err(Fail::Invalid.into());
            };
            let _ = host.op(Op::Tick)?;
            closed = Val::NONE;
            let (_, own) = host.op(Op::CheckSort(ty, &scope, true))?;
            let domain = host.op(Op::Domain(expected))?.0;
            if host.op(Op::Conv(own, domain))?.0 == Val::NONE {
                return Err(Fail::Mismatch(own.0).into());
            }
            let (heap, _) = host.parts();
            let level = heap.reach(term, &scope)?.max(heap.level(own));
            let local = heap.local(level.max(heap.level(expected)), own)?;
            expected = host.op(Op::Codomain(expected, local))?.0;
            scope = host.parts().0.deepen(&scope, local)?;
            term = body;
            binders = binders.saturating_add(1);
            continue;
        };
        let mut goal = goal;
        let mut frame = host.parts().0.opened(expected)?;
        let (mut own_top, mut goal_top) = (closed, expected);
        closed = Val::NONE;
        while let Node::Lam(ty, body) = host.node(term)
            && let Node::Pi(domain, codomain) = host.node(goal)
        {
            if binders > 0 {
                match probe_memo(host, term, &scope, Some((goal, &frame))) {
                    FitProbe::Hit => {
                        hit(Event::ExpectFits);
                        return Ok(());
                    }
                    FitProbe::Miss(entry) => {
                        let _ = try_push(missed, entry);
                    }
                    FitProbe::Skip => {}
                }
            }
            let _ = host.op(Op::Tick)?;
            let used = bound(host, body, false, false) || bound(host, codomain, false, true);
            let own = if let Some(own) = host.stands((ty, &scope), (domain, &frame)) {
                own
            } else {
                let (_, own) = host.op(Op::CheckSort(ty, &scope, true))?;
                let _ = host.op(Op::Expect(own, domain, &frame))?;
                own
            };
            let (heap, _) = host.parts();
            let local = if used {
                let level = pair_reach(heap, (term, &scope, own_top), (goal, &frame, goal_top))?;
                heap.local(level.max(heap.level(own)), own)?
            } else {
                Val::NONE
            };
            (own_top, goal_top) = (local, local);
            scope = heap.deepen_pair(&scope, &mut frame, local)?;
            term = body;
            goal = codomain;
            binders = binders.saturating_add(1);
        }
        if !matches!(host.node(term), Node::Lam(..) | Node::Let(..)) {
            let found_ty = host.op(Op::Check(term, &scope, false))?.0;
            let _ = host.op(Op::Expect(found_ty, goal, &frame))?;
            return Ok(());
        }
        expected = host.op(Op::Eval(goal, &frame))?.0;
    }
    let _ = host.op(Op::CheckVal(term, &scope, expected, false))?;
    Ok(())
}

#[cfg(test)]
#[path = "inner_memo_test.rs"]
mod inner_memo_test;

#[cfg(test)]
mod alloc_refusal_tests {
    use alloc::vec::Vec;

    use super::{build_pi_ready_with, try_push_with};
    use crate::level::{LevelArena, LevelId};
    use crate::nbe::fail::{Code, Fail};
    use crate::nbe::recall::Key;
    use crate::nbe::value::Val;

    #[test]
    fn try_push_with_refuses_without_mutating_vec() {
        let mut items: Vec<u32> = Vec::new();
        assert!(!try_push_with(&mut items, 7, |_, _| false));
        assert_eq!(items.len(), 0);
        assert_eq!(items.capacity(), 0);
        assert!(try_push_with(&mut items, 7, |buf, n| buf
            .try_reserve_exact(n)
            .is_ok()));
        assert_eq!(items.as_slice(), &[7]);
        assert!(!try_push_with(&mut items, 8, |_, _| false));
        assert_eq!(items.as_slice(), &[7]);
        assert!(!try_push_with(&mut items, 9, |_, _| true));
        assert_eq!(items.as_slice(), &[7]);
    }

    #[test]
    fn check_pi_ready_refusal_preserves_level_and_clears_optional_memo() -> Result<(), Code> {
        let mut levels = LevelArena::new();
        let zero = levels.zero();
        let one = levels.succ(zero).ok_or(Fail::Nodes)?;
        let two = levels.succ(one).ok_or(Fail::Nodes)?;
        let domains = [one, two, zero];
        let k0 = Key {
            cell: Val(11),
            ..Key::EMPTY
        };
        let k2 = Key {
            cell: Val(22),
            ..Key::EMPTY
        };
        let mut missed_refused = alloc::vec![(0_usize, k0), (2_usize, k2)];
        let (lvl_refused, ready_refused) =
            build_pi_ready_with(&mut levels, &domains, one, &mut missed_refused, |_, _| {
                false
            })?;
        assert!(ready_refused.is_empty());
        assert!(missed_refused.is_empty());

        let mut missed_short = alloc::vec![(0_usize, k0), (2_usize, k2)];
        let (lvl_short, ready_short) =
            build_pi_ready_with(&mut levels, &domains, one, &mut missed_short, |buf, _| {
                buf.try_reserve_exact(1).is_ok()
            })?;
        assert_eq!(lvl_short, lvl_refused);
        assert!(ready_short.is_empty());

        let mut missed_ok = alloc::vec![(0_usize, k0), (2_usize, k2)];
        let (lvl_ok, ready_ok) =
            build_pi_ready_with(&mut levels, &domains, one, &mut missed_ok, |buf, n| {
                buf.try_reserve_exact(n).is_ok()
            })?;
        assert_eq!(lvl_ok, lvl_refused);
        assert_eq!(ready_ok.len(), 2);
        assert_eq!(ready_ok.first().map(|(_, k)| k.cell), Some(Val(22)));
        assert_eq!(ready_ok.get(1).map(|(_, k)| k.cell), Some(Val(11)));
        assert!(missed_ok.is_empty());
        let inner = levels.mk_imax(two, one).ok_or(Fail::Nodes)?;
        let expected = LevelId(levels.mk_imax(one, inner).ok_or(Fail::Nodes)?.0);
        assert_eq!(lvl_ok, expected);
        Ok(())
    }

    #[test]
    fn optional_missed_refusal_keeps_indices_strictly_increasing() {
        let mut missed: Vec<(usize, Key)> = Vec::new();
        for idx in 0..8_usize {
            let allow = idx % 2 == 0;
            let key = Key {
                cell: Val(u32::try_from(idx).unwrap_or(0)),
                ..Key::EMPTY
            };
            let _ = try_push_with(&mut missed, (idx, key), |buf, n| {
                allow && buf.try_reserve_exact(n).is_ok()
            });
        }
        for pair in missed.windows(2) {
            if let [a, b] = pair {
                assert!(a.0 < b.0);
            }
        }
        assert!(missed.iter().all(|&(idx, _)| idx < 8));
    }
}
