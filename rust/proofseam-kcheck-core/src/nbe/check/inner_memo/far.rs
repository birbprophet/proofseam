use alloc::boxed::Box;
use alloc::vec::Vec;

use super::super::super::table::{hash1, index, pair, try_box};
use super::super::super::term::TermId;
use super::super::super::value::{Heap, Scope};
use super::{FitKey, FitProbe, NEAR, TAG};

const SLOTS: usize = 4096;
pub(super) const MAX_WORDS: usize = 1 << 18;
pub(super) const MAX_BUFFER: usize = 1 << 16;
pub(in crate::nbe::check) const MAX_KEY: usize = 1024;
const WINDOW: usize = 8;
pub(super) const INITIAL_LOCAL_SLOTS: usize = 64;
pub(super) const MAX_LOCAL_SLOTS: usize = 16_384;

#[derive(Clone, Debug)]
pub(in crate::nbe) struct Far {
    pub(super) regular: Arena,
    pub(super) deep: Arena,
    pub(super) fast: [u32; 2],
    pub(super) local: Option<Box<[LocalCache; 1]>>,
    #[cfg(target_pointer_width = "32")]
    pub(super) _pad: u32,
}

#[derive(Clone, Debug)]
pub(super) struct LocalCache {
    pub(super) slots: Box<[u32]>,
    pub(super) len: usize,
}

impl LocalCache {
    pub(super) fn try_new_with(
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

    pub(super) fn clear(&mut self) {
        if self.len != 0 {
            self.slots.fill(0);
            self.len = 0;
        }
    }

    pub(super) const fn size(&self) -> usize {
        self.slots
            .len()
            .saturating_mul(size_of::<u32>())
            .saturating_add(size_of::<Self>())
    }

    pub(super) const fn pack(term: TermId) -> Option<u32> {
        match term.0.checked_add(1) {
            Some(key) if key < TAG => Some(key),
            _ => None,
        }
    }

    pub(super) fn get_packed(&self, key: u32) -> Option<bool> {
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

    pub(super) fn probe_slot(&self, key: u32) -> Slot {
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

    pub(super) fn grow_with(
        &mut self,
        mut reserve: impl FnMut(&mut Vec<u32>, usize) -> Option<()>,
    ) -> bool {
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

    pub(super) fn insert_packed(&mut self, entry: u32) -> bool {
        self.insert_packed_with(entry, |words, n| words.try_reserve_exact(n).ok())
    }

    pub(super) fn insert_packed_with(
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
pub(super) struct Arena {
    pub(super) slots: Option<Box<[Entry; SLOTS]>>,
    pub(super) charged: usize,
    pub(super) live: usize,
    pub(super) words: Vec<u32>,
    pub(super) buf: Vec<u32>,
}

#[derive(Clone, Copy, Debug, Default)]
pub(super) struct Entry {
    pub(super) end: u32,
    pub(super) span: u16,
    pub(super) hint: u16,
}

impl Entry {
    pub(super) fn key(self, words: &[u32]) -> Option<&[u32]> {
        let end = index(self.end & !TAG);
        let start = end.checked_sub(usize::from(self.span).saturating_add(1))?;
        words.get(start..end)
    }
}

pub(super) enum Slot {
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

    pub(super) fn local_get(&self, term: TermId) -> Option<bool> {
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

    pub(super) fn local_insert(&mut self, term: TermId, used: bool) {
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

    pub(super) const fn arena(&mut self, deep: bool) -> &mut Arena {
        if deep {
            &mut self.deep
        } else {
            &mut self.regular
        }
    }

    pub(super) fn probe(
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

pub(super) struct Capture<'s> {
    pub(super) term: TermId,
    pub(super) scope: &'s Scope,
    pub(super) root: u32,
    pub(super) mask: u32,
    pub(super) range: u32,
}

impl<'s> Capture<'s> {
    pub(super) fn new(heap: &Heap<'_>, term: TermId, scope: &'s Scope) -> Self {
        let info = heap.terms.get(term);
        Self {
            term,
            scope,
            root: if info.params() == 0 { 0 } else { scope.root() },
            mask: info.mask & !TAG,
            range: heap.terms.range(term, info),
        }
    }

    pub(super) fn len(&self) -> Option<usize> {
        2_usize
            .checked_add(index(self.mask.count_ones()))?
            .checked_add(index(self.range.saturating_sub(NEAR)))
    }

    pub(super) fn key_len(&self, chain: Option<u32>) -> Option<usize> {
        2_usize
            .checked_add(index(self.mask.count_ones()))?
            .checked_add(if chain.is_some() {
                1
            } else {
                index(self.range.saturating_sub(NEAR))
            })
    }

    pub(super) fn chain(&self, heap: &Heap<'_>) -> Option<u32> {
        if self.range > NEAR.saturating_add(1) {
            heap.capture_chain(self.scope, self.range)
        } else {
            None
        }
    }

    pub(super) fn words<'a>(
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

    pub(super) fn append(self, heap: &Heap<'_>, buf: &mut Vec<u32>, chain: Option<u32>) {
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

pub(super) struct Lookup<'a, 's> {
    pub(super) term: &'a Capture<'s>,
    pub(super) term_chain: Option<u32>,
    pub(super) goal: Option<&'a Capture<'s>>,
    pub(super) goal_chain: Option<u32>,
    pub(super) len: usize,
    pub(super) key_len: usize,
    pub(super) compact: bool,
}

impl<'a> Lookup<'a, '_> {
    pub(super) fn key_words(&'a self, heap: &'a Heap<'_>) -> impl Iterator<Item = u32> + 'a {
        self.term.words(heap, self.term_chain).chain(
            self.goal
                .into_iter()
                .flat_map(|g| g.words(heap, self.goal_chain)),
        )
    }

    pub(super) fn full_words(&'a self, heap: &'a Heap<'_>) -> impl Iterator<Item = u32> + 'a {
        self.term
            .words(heap, None)
            .chain(self.goal.into_iter().flat_map(|g| g.words(heap, None)))
    }
}

pub(super) fn ensure_slots(slots: &mut Option<Box<[Entry; SLOTS]>>) -> Option<&mut [Entry; SLOTS]> {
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

pub(super) fn digest(words: impl Iterator<Item = u32>) -> u32 {
    words.fold(0, |h, w| hash1(pair(h, w)))
}

impl Arena {
    pub(super) const fn new() -> Self {
        Self {
            slots: None,
            charged: 0,
            live: 0,
            words: Vec::new(),
            buf: Vec::new(),
        }
    }

    pub(super) fn clear(&mut self) {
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

    pub(super) const fn size(&self) -> usize {
        let slots = if self.slots.is_some() { SLOTS } else { 0 };
        slots
            .saturating_mul(size_of::<Entry>())
            .saturating_add(self.words.capacity().saturating_mul(size_of::<u32>()))
            .saturating_add(self.buf.capacity().saturating_mul(size_of::<u32>()))
    }

    pub(super) fn slots(&self) -> &[Entry] {
        self.slots.as_deref().map_or(&[], |slots| slots.as_slice())
    }

    #[cfg(test)]
    pub(super) fn held(&self) -> usize {
        self.slots().iter().filter(|entry| entry.end != 0).count()
    }

    pub(super) fn hinted(&self, key: &[u32]) -> bool {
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

    pub(super) fn hinted_words(&self, hash: u32, key: impl Iterator<Item = u32>) -> bool {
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

    pub(super) fn hit_words(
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

    pub(super) fn lookup_only(&self, heap: &Heap<'_>, query: &Lookup<'_, '_>) -> FitProbe {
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

    pub(super) fn probe(&mut self, heap: &Heap<'_>, start: usize, len: usize) -> FitProbe {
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

    pub(super) fn locate(&self, heap: &Heap<'_>, key: &[u32], hash: u32, overflow: bool) -> Slot {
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

    pub(super) fn evict_extra(&mut self) {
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

    pub(super) fn insert(
        &mut self,
        heap: &Heap<'_>,
        start: usize,
        end: usize,
        hash: u32,
        len: usize,
    ) {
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

    pub(super) fn insert_extra(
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
    pub(super) fn publish(
        slots: &mut [Self],
        at: usize,
        end: usize,
        key: &[u32],
        compact: bool,
        extra: bool,
    ) {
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
