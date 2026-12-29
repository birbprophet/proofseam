use alloc::vec;
use alloc::vec::Vec;

use super::table::{Memo, Paged, Val, hash1, index, pair, split, try_vec};
use super::term::TermId;

#[derive(Clone, Debug, Default)]
pub(super) struct Fixed {
    base: Paged,
    scratch: Vec<u32>,
}

impl Fixed {
    pub(super) fn fit(&mut self, terms: usize) {
        self.base.fit(terms);
        self.scratch.clear();
    }

    #[inline]
    pub(super) fn get(&self, term: TermId) -> Val {
        if let Some(known) = self.base.get(index(term.0)) {
            return Val(known);
        }
        self.outside(term)
    }

    #[cold]
    #[inline(never)]
    fn outside(&self, term: TermId) -> Val {
        let known = term.scratch_index().and_then(|at| self.scratch.get(at));
        Val(known.copied().unwrap_or(0))
    }

    pub(super) fn set(&mut self, term: TermId, value: Val) {
        let Some(at) = term.scratch_index() else {
            self.base.set(index(term.0), value.0);
            return;
        };
        if self.scratch.len() <= at {
            self.scratch.resize(at.saturating_add(1), 0);
        }
        if let Some(slot) = self.scratch.get_mut(at) {
            *slot = value.0;
        }
    }

    pub(super) fn clear(&mut self) {
        self.base.clear();
        self.scratch.clear();
    }
}

const QUOTE_START: usize = 1 << 6;
const QUOTE_MOST_KEPT: usize = 1 << 18;
const MAX_QUOTE_PROBE: usize = 64;
const MAX_QUOTE_CAP: usize = 1 << 26;

const START: usize = 1 << 8;
const MOST: usize = 1 << 18;
const TINY: usize = 4;
const TINY_START: usize = 1 << 10;
const TINY_PROMOTE: usize = 1 << 12;
const TINY_CAP: usize = 1 << 14;
const NEAR: usize = 8;
pub const WIDE: usize = 16;

#[derive(Clone, Copy, Debug)]
pub struct Key {
    pub words: [u32; WIDE],
    pub hash: u32,
    pub used: usize,
    pub cell: Val,
}

impl Key {
    pub const EMPTY: Self = Self {
        words: [0; WIDE],
        hash: 0,
        used: 0,
        cell: Val::NONE,
    };
}

#[derive(Clone, Copy, Debug)]
pub struct Found {
    pub value: Val,
    pub ty: Val,
}

impl Found {
    const fn displaced_by(self, new: Self) -> bool {
        (self.value.0 != 0 && new.value.0 != 0 && self.value.0 != new.value.0)
            || (self.ty.0 != 0 && new.ty.0 != 0 && self.ty.0 != new.ty.0)
    }
}

pub const NOTHING: Found = Found {
    value: Val::NONE,
    ty: Val::NONE,
};

#[inline]
const fn pack_tag(hash: u32) -> u8 {
    let [tag, ..] = hash.to_be_bytes();
    if tag == 0 { 1 } else { tag }
}

#[inline]
fn words_eq<const N: usize>(a: &[u32; N], b: &[u32; N]) -> bool {
    if N == WIDE {
        let (Some(al), Some(ar)) = (a.first_chunk::<8>(), a.last_chunk::<8>()) else {
            return a == b;
        };
        let (Some(bl), Some(br)) = (b.first_chunk::<8>(), b.last_chunk::<8>()) else {
            return a == b;
        };
        al == bl && ar == br
    } else {
        a == b
    }
}

#[derive(Clone, Copy, Debug)]
#[repr(C)]
struct Entry<const N: usize> {
    hash: u32,
    found: Found,
    key: [u32; N],
}

#[derive(Clone, Copy, Debug)]
#[repr(C, align(32))]
struct TinyEntry {
    epoch: u32,
    hash: u32,
    found: Found,
    key: [u32; TINY],
}

impl TinyEntry {
    const EMPTY: Self = Self {
        epoch: 0,
        hash: 0,
        found: NOTHING,
        key: [0; TINY],
    };
}

const _: () = assert!(core::mem::size_of::<TinyEntry>() == 32);
const _: () = assert!(core::mem::size_of::<Entry<NEAR>>() == 44);
const _: () = assert!(core::mem::size_of::<Entry<WIDE>>() == 76);

#[derive(Clone, Copy, Debug)]
struct QuoteSlot {
    key: u64,
    value: u32,
    stamp: u32,
}

impl QuoteSlot {
    const EMPTY: Self = Self {
        key: 0,
        value: 0,
        stamp: 0,
    };
}

const _: () = assert!(core::mem::size_of::<QuoteSlot>() == 16);

#[derive(Clone, Debug)]
pub(super) struct QuoteMap {
    slots: Vec<QuoteSlot>,
    len: usize,
    limit: usize,
    pub(super) stamp: u32,
}

impl QuoteMap {
    pub(super) const fn new(limit: usize) -> Self {
        let clamped = if limit > MAX_QUOTE_CAP {
            MAX_QUOTE_CAP
        } else {
            limit
        };
        Self {
            slots: Vec::new(),
            len: 0,
            limit: clamped,
            stamp: 1,
        }
    }

    pub(super) const fn size(&self) -> usize {
        self.slots.len()
    }

    pub(super) fn begin(&mut self) {
        if self.len == 0 {
            return;
        }
        self.len = 0;
        if let Some(next) = self.stamp.checked_add(1) {
            self.stamp = next;
        } else {
            self.slots.fill(QuoteSlot::EMPTY);
            self.stamp = 1;
        }
    }

    pub(super) fn clear(&mut self) {
        if self.slots.len() > QUOTE_MOST_KEPT {
            self.slots = Vec::new();
            self.len = 0;
            self.stamp = 1;
            return;
        }
        self.begin();
    }

    #[cfg(test)]
    pub(super) fn held(&self) -> usize {
        self.slots
            .iter()
            .filter(|slot| slot.stamp == self.stamp)
            .count()
    }

    #[inline]
    pub(super) fn find(&self, term: TermId, place: u32) -> Option<TermId> {
        let cap = self.slots.len();
        if self.len == 0 || cap == 0 {
            return None;
        }
        let mask = cap.wrapping_sub(1);
        let key = pair(place, term.0);
        let home = index(hash1(key)) & mask;
        let window = cap.min(MAX_QUOTE_PROBE);
        for offset in 0..window {
            let at = home.wrapping_add(offset) & mask;
            let slot = self.slots.get(at)?;
            if slot.stamp != self.stamp {
                return None;
            }
            if slot.key == key {
                return Some(TermId(slot.value));
            }
        }
        None
    }

    #[inline]
    pub(super) fn note(&mut self, term: TermId, place: u32, result: TermId) {
        if self.limit == 0 {
            return;
        }
        let cap = self.slots.len();
        if cap == 0 || (cap < self.limit && self.len.saturating_mul(4) >= cap.saturating_mul(3)) {
            self.try_grow();
        }
        let key = pair(place, term.0);
        match probe_bounded(&mut self.slots, self.stamp, key, result.0) {
            Some(true) => {
                self.len = self.len.saturating_add(1);
            }
            Some(false) => {}
            None => {
                if self.slots.len() < self.limit && self.try_grow() {
                    if place_or_evict(&mut self.slots, self.stamp, key, result.0) {
                        self.len = self.len.saturating_add(1);
                    }
                    return;
                }
                let mask = self.slots.len().wrapping_sub(1);
                let home = index(hash1(key)) & mask;
                if let Some(slot) = self.slots.get_mut(home) {
                    *slot = QuoteSlot {
                        key,
                        value: result.0,
                        stamp: self.stamp,
                    };
                }
            }
        }
    }

    #[cold]
    fn try_grow(&mut self) -> bool {
        if self.slots.len() >= self.limit || self.slots.len() >= MAX_QUOTE_CAP {
            return false;
        }
        let size = if self.slots.is_empty() {
            QUOTE_START.min(MAX_QUOTE_CAP)
        } else {
            let Some(next) = self.slots.len().checked_mul(2) else {
                return false;
            };
            if next > MAX_QUOTE_CAP {
                return false;
            }
            next
        };
        if size
            .checked_mul(core::mem::size_of::<QuoteSlot>())
            .is_none()
        {
            return false;
        }
        let old = core::mem::replace(&mut self.slots, vec![QuoteSlot::EMPTY; size]);
        let mut live = 0_usize;
        for slot in old {
            if slot.stamp == self.stamp
                && place_or_evict(&mut self.slots, self.stamp, slot.key, slot.value)
            {
                live = live.saturating_add(1);
            }
        }
        self.len = live;
        true
    }
}

fn probe_bounded(slots: &mut [QuoteSlot], stamp: u32, key: u64, value: u32) -> Option<bool> {
    let cap = slots.len();
    if cap == 0 {
        return Some(false);
    }
    let mask = cap.wrapping_sub(1);
    let home = index(hash1(key)) & mask;
    let window = cap.min(MAX_QUOTE_PROBE);
    for offset in 0..window {
        let at = home.wrapping_add(offset) & mask;
        let slot = slots.get_mut(at)?;
        if slot.stamp != stamp || slot.key == key {
            let fresh = slot.stamp != stamp;
            *slot = QuoteSlot { key, value, stamp };
            return Some(fresh);
        }
    }
    None
}

fn place_or_evict(slots: &mut [QuoteSlot], stamp: u32, key: u64, value: u32) -> bool {
    if let Some(fresh) = probe_bounded(slots, stamp, key, value) {
        return fresh;
    }
    let mask = slots.len().wrapping_sub(1);
    let home = index(hash1(key)) & mask;
    if let Some(slot) = slots.get_mut(home) {
        *slot = QuoteSlot { key, value, stamp };
    }
    false
}

#[derive(Clone, Debug)]
struct TinyTable {
    entries: Vec<TinyEntry>,
    size: usize,
    stored: usize,
    noted: Vec<u32>,
    epoch: u32,
}

impl TinyTable {
    const fn new() -> Self {
        Self {
            entries: Vec::new(),
            size: 0,
            stored: 0,
            noted: Vec::new(),
            epoch: 1,
        }
    }

    const fn tables_size(&self) -> usize {
        self.entries
            .capacity()
            .saturating_mul(size_of::<TinyEntry>())
            .saturating_add(self.noted.capacity().saturating_mul(size_of::<u32>()))
    }

    #[inline]
    fn find(&self, key: &Key) -> Found {
        if self.size == 0 {
            return NOTHING;
        }
        let slot = index(key.hash) & self.size.wrapping_sub(1);
        match (self.entries.get(slot), key.words.first_chunk::<TINY>()) {
            (Some(entry), Some(words))
                if entry.epoch == self.epoch && entry.hash == key.hash && entry.key == *words =>
            {
                entry.found
            }
            _ => NOTHING,
        }
    }

    #[inline]
    fn collides(&self, key: &Key) -> bool {
        let slot = index(key.hash) & self.size.wrapping_sub(1);
        match (self.entries.get(slot), key.words.first_chunk::<TINY>()) {
            (Some(entry), Some(words)) => {
                entry.epoch == self.epoch && (entry.hash != key.hash || entry.key != *words)
            }
            _ => false,
        }
    }

    #[inline]
    fn store(&mut self, key: &Key, found: Found, pending: bool) -> bool {
        if self.size < TINY_CAP && (self.stored >= self.size || self.collides(key)) {
            self.grow_for(key);
        }
        let slot = index(key.hash) & self.size.wrapping_sub(1);
        let (Some(entry), Some(words)) =
            (self.entries.get_mut(slot), key.words.first_chunk::<TINY>())
        else {
            return false;
        };
        let live = entry.epoch == self.epoch;
        let same = live && entry.hash == key.hash && entry.key == *words;
        let evicted = live && (!same || entry.found.displaced_by(found));
        if same {
            if found.value != Val::NONE {
                entry.found.value = found.value;
            }
            if found.ty != Val::NONE {
                entry.found.ty = found.ty;
            }
        } else {
            *entry = TinyEntry {
                epoch: self.epoch,
                hash: key.hash,
                found,
                key: *words,
            };
            self.stored = self.stored.saturating_add(1);
        }
        if pending && let Ok(slot) = u32::try_from(slot) {
            self.noted.push(slot);
        }
        evicted
    }

    #[cold]
    fn grow_for(&mut self, key: &Key) {
        while self.size < TINY_CAP && (self.stored >= self.size || self.collides(key)) {
            self.grow();
        }
    }

    #[cold]
    fn grow(&mut self) {
        let old = self.size;
        let next = if old == 0 {
            TINY_START
        } else if old >= TINY_PROMOTE {
            TINY_CAP
        } else {
            old.wrapping_mul(4).min(TINY_CAP)
        };
        self.size = next;
        if self.entries.len() < self.size {
            self.entries.resize(self.size, TinyEntry::EMPTY);
        }
        let mask = self.size.wrapping_sub(1);
        let epoch = self.epoch;
        let entries = self.entries.as_slice();
        self.noted.retain_mut(|slot| {
            let Some(entry) = entries.get(index(*slot)) else {
                return false;
            };
            if entry.epoch != epoch {
                return false;
            }
            let Ok(mapped) = u32::try_from(index(entry.hash) & mask) else {
                return false;
            };
            *slot = mapped;
            true
        });
        for at in 0..old {
            let Some((found_epoch, hash)) = self.entries.get(at).map(|own| (own.epoch, own.hash))
            else {
                continue;
            };
            if found_epoch == epoch {
                let slot = index(hash) & mask;
                if slot != at {
                    self.entries.swap(at, slot);
                }
            }
        }
    }

    #[cfg(test)]
    fn held(&self) -> usize {
        self.entries
            .iter()
            .filter(|own| own.epoch == self.epoch)
            .count()
    }

    fn forget_noted(&mut self) {
        for slot in self.noted.drain(..) {
            if let Some(entry) = self.entries.get_mut(index(slot)) {
                entry.epoch = 0;
            }
        }
    }

    fn clear(&mut self) {
        self.noted.clear();
        if self.stored == 0 {
            return;
        }
        self.stored = 0;
        self.size = 0;
        if let Some(next) = self.epoch.checked_add(1) {
            self.epoch = next;
        } else {
            self.entries.fill(TinyEntry::EMPTY);
            self.epoch = 1;
        }
    }
}

#[derive(Clone, Debug)]
struct Table<const N: usize> {
    meta: Vec<u8>,
    entries: Vec<Entry<N>>,
    size: usize,
    stored: usize,
    noted: Vec<u32>,
    epoch: u32,
}

impl<const N: usize> Table<N> {
    const EMPTY: Entry<N> = Entry {
        hash: 0,
        found: NOTHING,
        key: [0; N],
    };

    const fn new() -> Self {
        Self {
            meta: Vec::new(),
            entries: Vec::new(),
            size: 0,
            stored: 0,
            noted: Vec::new(),
            epoch: 1,
        }
    }

    const fn tables_size(&self) -> usize {
        self.meta
            .capacity()
            .saturating_add(
                self.entries
                    .capacity()
                    .saturating_mul(size_of::<Entry<N>>()),
            )
            .saturating_add(self.noted.capacity().saturating_mul(size_of::<u32>()))
    }

    #[inline]
    fn find(&self, key: &Key) -> Found {
        if self.size == 0 {
            return NOTHING;
        }
        let slot = index(key.hash) & self.size.wrapping_sub(1);
        let want = pack_tag(key.hash);
        if self.meta.get(slot).copied() != Some(want) {
            return NOTHING;
        }
        match (self.entries.get(slot), key.words.first_chunk::<N>()) {
            (Some(entry), Some(words))
                if entry.hash == key.hash && words_eq::<N>(&entry.key, words) =>
            {
                entry.found
            }
            _ => NOTHING,
        }
    }

    #[inline]
    fn store(&mut self, key: &Key, found: Found, pending: bool) -> bool {
        let grow = self.stored >= self.size && self.size < MOST;
        let dropped = grow && !self.noted.is_empty();
        if grow {
            self.grow();
        }
        let slot = index(key.hash) & self.size.wrapping_sub(1);
        let want = pack_tag(key.hash);
        let (Some(meta), Some(entry), Some(words)) = (
            self.meta.get_mut(slot),
            self.entries.get_mut(slot),
            key.words.first_chunk::<N>(),
        ) else {
            return dropped;
        };
        let same = *meta == want && entry.hash == key.hash && words_eq::<N>(&entry.key, words);
        let evicted = dropped || (*meta != 0 && (!same || entry.found.displaced_by(found)));
        if same {
            if found.value != Val::NONE {
                entry.found.value = found.value;
            }
            if found.ty != Val::NONE {
                entry.found.ty = found.ty;
            }
        } else {
            *meta = want;
            *entry = Entry {
                hash: key.hash,
                found,
                key: *words,
            };
            self.stored = self.stored.saturating_add(1);
        }
        if pending && let Ok(slot) = u32::try_from(slot) {
            self.noted.push(slot);
        }
        evicted
    }

    #[cold]
    fn grow(&mut self) {
        self.forget_noted();
        let old = self.size;
        self.size = old.wrapping_mul(2).max(START);
        if self.meta.len() < self.size {
            self.meta.resize(self.size, 0);
        }
        if self.entries.len() < self.size {
            self.entries.resize(self.size, Self::EMPTY);
        }
        let mask = self.size.wrapping_sub(1);
        for at in 0..old {
            let Some(&meta) = self.meta.get(at) else {
                continue;
            };
            if meta != 0 {
                let Some(hash) = self.entries.get(at).map(|own| own.hash) else {
                    continue;
                };
                let slot = index(hash) & mask;
                if slot != at {
                    self.meta.swap(at, slot);
                    self.entries.swap(at, slot);
                }
            }
        }
    }

    #[cfg(test)]
    fn held(&self) -> usize {
        self.meta.iter().filter(|&&m| m != 0).count()
    }

    fn forget_noted(&mut self) {
        for slot in self.noted.drain(..) {
            if let Some(meta) = self.meta.get_mut(index(slot)) {
                *meta = 0;
            }
        }
    }

    fn clear(&mut self) {
        self.noted.clear();
        if self.stored == 0 {
            return;
        }
        if let Some(used) = self.meta.get_mut(..self.size) {
            used.fill(0);
        }
        self.stored = 0;
        self.size = 0;
        self.epoch = self.epoch.checked_add(1).unwrap_or(1);
    }
}

const FAR_START: usize = 1 << 8;
pub(super) const FAR_CAP: usize = 1 << 12;
pub(super) const FAR_WORDS_CAP: usize = 1 << 18;
pub(super) const FAR_BUF_CAP: usize = 1 << 16;
pub(super) const DEEP_WORDS_CAP: usize = 1 << 20;
pub(super) const DEEP_BUF_CAP: usize = 1 << 20;
pub(super) const FAR_PROBE: usize = 8;
const FAR_PENDING: u32 = 1 << 31;

#[inline]
const fn far_len(entry: &[u32; 4]) -> u32 {
    entry[2] & !FAR_PENDING
}

#[inline]
const fn far_pending(entry: &[u32; 4]) -> bool {
    entry[2] & FAR_PENDING != 0
}

#[derive(Clone, Copy, Debug)]
enum FarTier {
    Far,
    Deep,
}

#[derive(Clone, Debug)]
pub(super) struct SoftFar {
    pub(super) slots: Vec<[u32; 4]>,
    pub(super) words: Vec<u32>,
    pub(super) noted: Vec<u32>,
    pub(super) buf: Vec<u32>,
    pub(super) len: usize,
    mark: Option<usize>,
    kept: usize,
    tier: FarTier,
}

impl SoftFar {
    const fn new(tier: FarTier) -> Self {
        Self {
            slots: Vec::new(),
            words: Vec::new(),
            noted: Vec::new(),
            buf: Vec::new(),
            len: 0,
            mark: None,
            kept: 0,
            tier,
        }
    }

    pub(super) const fn tables_size(&self) -> usize {
        self.slots
            .capacity()
            .saturating_mul(size_of::<[u32; 4]>())
            .saturating_add(self.words.capacity().saturating_mul(size_of::<u32>()))
            .saturating_add(self.noted.capacity().saturating_mul(size_of::<u32>()))
            .saturating_add(self.buf.capacity().saturating_mul(size_of::<u32>()))
    }

    #[inline]
    pub(super) const fn buf_cap(&self) -> usize {
        match self.tier {
            FarTier::Far => FAR_BUF_CAP,
            FarTier::Deep => DEEP_BUF_CAP,
        }
    }

    pub(super) const fn words_cap(&self) -> usize {
        match self.tier {
            FarTier::Far => FAR_WORDS_CAP,
            FarTier::Deep => DEEP_WORDS_CAP,
        }
    }

    pub(super) const fn words_kept(&self) -> usize {
        match self.tier {
            FarTier::Far => FAR_WORDS_CAP,
            FarTier::Deep => 0,
        }
    }

    pub(super) const fn buf_kept(&self) -> usize {
        match self.tier {
            FarTier::Far => FAR_BUF_CAP,
            FarTier::Deep => 0,
        }
    }

    #[must_use]
    pub(super) fn find(&self, key: &[u32], hash: u32) -> Val {
        let cap = self.slots.len();
        if self.len == 0 || cap == 0 || key.is_empty() {
            return Val::NONE;
        }
        let mask = cap.wrapping_sub(1);
        let home = index(hash) & mask;
        for offset in 0..cap.min(FAR_PROBE) {
            let Some(entry) = self.slots.get(home.wrapping_add(offset) & mask) else {
                break;
            };
            if let Some(value) = self.matches(entry, key, hash) {
                return value;
            }
        }
        Val::NONE
    }

    #[inline]
    fn matches(&self, entry: &[u32; 4], key: &[u32], hash: u32) -> Option<Val> {
        let len = far_len(entry);
        if len == 0 || entry[0] != hash || index(len) != key.len() {
            return None;
        }
        let start = index(entry[1]);
        let end = start.saturating_add(index(len));
        (self.words.get(start..end) == Some(key)).then_some(Val(entry[3]))
    }

    pub(super) fn store(
        &mut self,
        span: (usize, usize),
        hash: u32,
        value: Val,
        pending: bool,
    ) -> bool {
        if value == Val::NONE {
            return false;
        }
        let Some(key_len) = self
            .buf
            .get(span.0..span.1)
            .and_then(|key| u32::try_from(key.len()).ok())
            .filter(|&len| len != 0 && len & FAR_PENDING == 0 && index(len) <= self.words_cap())
        else {
            return false;
        };
        if !pending {
            self.mark = None;
        }
        let mut evicted = false;
        if self.words.len().saturating_add(index(key_len)) > self.words_cap() {
            if pending {
                return false;
            }
            evicted |= self.len != 0;
            self.wipe();
        }
        if self.slots.is_empty()
            || (self.slots.len() < FAR_CAP
                && self.len.saturating_mul(4) >= self.slots.len().saturating_mul(3))
        {
            evicted |= self.grow();
        }
        let cap = self.slots.len();
        if cap == 0 {
            return evicted;
        }
        let mask = cap.wrapping_sub(1);
        let home = index(hash) & mask;
        let mut free = None;
        let mut spare = None;
        for offset in 0..cap.min(FAR_PROBE) {
            let at = home.wrapping_add(offset) & mask;
            let Some(entry) = self.slots.get(at) else {
                break;
            };
            if far_len(entry) == 0 {
                free = free.or(Some(at));
                continue;
            }
            if far_pending(entry) {
                spare = spare.or(Some(at));
            }
            if self
                .matches(entry, self.buf.get(span.0..span.1).unwrap_or(&[]), hash)
                .is_some()
            {
                let displaced = self.update(at, value, pending);
                return evicted || displaced;
            }
        }
        let target = match (free, spare, pending) {
            (Some(at), _, _) | (None, Some(at), true) => at,
            (None, _, true) => return evicted,
            (None, _, false) => home,
        };
        let displaced = self.insert(target, span, (hash, key_len), value, pending);
        evicted || displaced
    }

    fn update(&mut self, at: usize, value: Val, pending: bool) -> bool {
        let Some(entry) = self.slots.get_mut(at) else {
            return false;
        };
        if pending && !far_pending(entry) {
            return false;
        }
        let displaced = entry[3] != 0 && value.0 != 0 && entry[3] != value.0;
        entry[3] = value.0;
        if !pending {
            entry[2] &= !FAR_PENDING;
            let end = index(entry[1]).saturating_add(index(far_len(entry)));
            self.kept = self.kept.max(end);
        }
        displaced
    }

    fn insert(
        &mut self,
        at: usize,
        span: (usize, usize),
        (hash, key_len): (u32, u32),
        value: Val,
        pending: bool,
    ) -> bool {
        self.insert_with(
            (at, span, (hash, key_len), value, pending),
            |words, n| words.try_reserve(n).is_ok(),
            |noted, n| noted.try_reserve(n).is_ok(),
        )
    }

    fn insert_with(
        &mut self,
        (at, span, (hash, key_len), value, pending): (usize, (usize, usize), (u32, u32), Val, bool),
        reserve_words: impl FnOnce(&mut Vec<u32>, usize) -> bool,
        reserve_noted: impl FnOnce(&mut Vec<u32>, usize) -> bool,
    ) -> bool {
        let Ok(off) = u32::try_from(self.words.len()) else {
            return false;
        };
        let Some(key) = self.buf.get(span.0..span.1) else {
            return false;
        };
        let Some(entry) = self.slots.get_mut(at) else {
            return false;
        };
        let fresh = far_len(entry) == 0;
        if pending && !fresh && !far_pending(entry) {
            return false;
        }
        let Ok(slot) = u32::try_from(at) else {
            return false;
        };
        if pending
            && self.noted.len() == self.noted.capacity()
            && !reserve_noted(&mut self.noted, 1)
        {
            return false;
        }
        let need_words = key.len();
        if self.words.capacity().saturating_sub(self.words.len()) < need_words
            && (!reserve_words(&mut self.words, need_words)
                || self.words.capacity().saturating_sub(self.words.len()) < need_words)
        {
            return false;
        }
        if pending && self.mark.is_none() {
            self.mark = Some(self.words.len());
        }
        self.words.extend_from_slice(key);
        let flag = if pending { FAR_PENDING } else { 0 };
        *entry = [hash, off, key_len | flag, value.0];
        if fresh {
            self.len = self.len.saturating_add(1);
        }
        if pending {
            self.noted.push(slot);
        } else {
            self.kept = self.kept.max(self.words.len());
        }
        !fresh
    }

    fn wipe(&mut self) {
        self.slots.fill([0; 4]);
        self.words.clear();
        self.noted.clear();
        self.len = 0;
        self.mark = None;
        self.kept = 0;
    }

    #[cold]
    fn grow(&mut self) -> bool {
        self.grow_with(|next| try_vec(next, [0; 4]))
    }

    #[cold]
    fn grow_with(&mut self, mut alloc: impl FnMut(usize) -> Option<Vec<[u32; 4]>>) -> bool {
        let mut next = if self.slots.is_empty() {
            FAR_START
        } else {
            let Some(doubled) = self.slots.len().checked_mul(2) else {
                return false;
            };
            doubled
        };
        while next <= FAR_CAP {
            match self.rehash_with(next, &mut alloc) {
                Ok((slots, live)) => {
                    let dropped = live < self.len;
                    self.slots = slots;
                    self.len = live;
                    self.noted.clear();
                    return dropped;
                }
                Err(true) => return false,
                Err(false) => {
                    let Some(doubled) = next.checked_mul(2) else {
                        return false;
                    };
                    next = doubled;
                }
            }
        }
        false
    }

    fn rehash_with(
        &self,
        next: usize,
        alloc: impl FnOnce(usize) -> Option<Vec<[u32; 4]>>,
    ) -> Result<(Vec<[u32; 4]>, usize), bool> {
        if !next.is_power_of_two() || next == 0 {
            return Err(true);
        }
        let mut slots = alloc(next).ok_or(true)?;
        if slots.len() != next {
            return Err(true);
        }
        let mask = next.wrapping_sub(1);
        let window = next.min(FAR_PROBE);
        let mut live = 0_usize;
        for entry in &self.slots {
            if far_len(entry) == 0 || far_pending(entry) {
                continue;
            }
            let home = index(entry[0]) & mask;
            let at = (0..window)
                .map(|offset| home.wrapping_add(offset) & mask)
                .find(|&at| slots.get(at).is_some_and(|dst| far_len(dst) == 0))
                .ok_or(false)?;
            *slots.get_mut(at).ok_or(false)? = *entry;
            live = live.saturating_add(1);
        }
        Ok((slots, live))
    }

    #[cfg(test)]
    pub(super) fn held(&self) -> usize {
        self.slots.iter().filter(|slot| far_len(slot) != 0).count()
    }

    #[cfg(test)]
    pub(super) fn held_pending(&self) -> usize {
        self.slots.iter().filter(|slot| far_pending(slot)).count()
    }

    fn forget_noted(&mut self) {
        for slot in self.noted.drain(..) {
            if let Some(entry) = self.slots.get_mut(index(slot))
                && far_pending(entry)
            {
                *entry = [0; 4];
                self.len = self.len.saturating_sub(1);
            }
        }
        if let Some(mark) = self.mark.take()
            && self.kept <= mark
            && mark <= self.words.len()
        {
            self.words.truncate(mark);
        }
    }

    fn clear(&mut self) {
        self.noted.clear();
        self.buf.clear();
        self.mark = None;
        self.kept = 0;
        if self.words_kept() == 0 {
            self.slots = Vec::new();
            self.words = Vec::new();
            self.noted = Vec::new();
            self.buf = Vec::new();
            self.len = 0;
            return;
        }
        if self.len != 0 || !self.words.is_empty() {
            self.slots.fill([0; 4]);
            self.words.clear();
            self.len = 0;
        }
        if self.words.capacity() > self.words_kept() {
            self.words = Vec::new();
        }
        if self.buf.capacity() > self.buf_kept() {
            self.buf = Vec::new();
        }
    }
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(super) struct WarmBinders {
    pub(super) slots: Vec<[u32; 5]>,
    pub(super) words: Vec<u32>,
    pub(super) evictions: u64,
    pub(super) last_outer: Option<u32>,
}

#[derive(Clone, Debug)]
pub(super) struct ChainEntry {
    pub(super) tagged: u32,
    pub(super) root: u32,
    pub(super) near: [u32; 31],
    pub(super) chain: u32,
    pub(super) value: Val,
}

#[derive(Clone, Debug)]
pub(super) struct ChainTable {
    pub(super) entries: Vec<ChainEntry>,
}

impl ChainTable {
    pub(super) const fn tables_size(&self) -> usize {
        self.entries
            .capacity()
            .saturating_mul(size_of::<ChainEntry>())
    }
}

#[derive(Clone, Debug)]
pub struct Recall {
    pub(super) evictions: u64,
    tiny: TinyTable,
    near: Table<NEAR>,
    wide: Table<WIDE>,
    soft_tiny: TinyTable,
    soft_near: Table<NEAR>,
    soft_wide: Table<WIDE>,
    pub(super) soft_far: SoftFar,
    pub(super) soft_deep: SoftFar,
    pub(super) soft_chain: ChainTable,
    cells: Memo,
    noted: Vec<u64>,
}

#[cfg(target_pointer_width = "64")]
const _: () = assert!(size_of::<Recall>() <= 952);

impl Default for Recall {
    fn default() -> Self {
        Self::new()
    }
}

impl Recall {
    #[must_use]
    pub const fn new() -> Self {
        Self {
            evictions: 0,
            tiny: TinyTable::new(),
            near: Table::new(),
            wide: Table::new(),
            soft_tiny: TinyTable::new(),
            soft_near: Table::new(),
            soft_wide: Table::new(),
            soft_far: SoftFar::new(FarTier::Far),
            soft_deep: SoftFar::new(FarTier::Deep),
            soft_chain: ChainTable {
                entries: Vec::new(),
            },
            cells: Memo::new(MOST, true),
            noted: Vec::new(),
        }
    }

    #[must_use]
    pub const fn tables_size(&self) -> usize {
        let tiny = self
            .tiny
            .tables_size()
            .saturating_add(self.soft_tiny.tables_size());
        let near = self
            .near
            .tables_size()
            .saturating_add(self.soft_near.tables_size());
        let wide = self
            .wide
            .tables_size()
            .saturating_add(self.soft_wide.tables_size());
        let far = self
            .soft_far
            .tables_size()
            .saturating_add(self.soft_deep.tables_size())
            .saturating_add(self.soft_chain.tables_size());
        tiny.saturating_add(near)
            .saturating_add(wide)
            .saturating_add(far)
            .saturating_add(self.cells.byte_size())
            .saturating_add(self.noted.capacity().saturating_mul(size_of::<u64>()))
    }

    #[must_use]
    #[inline]
    pub fn find(&self, key: &Key) -> Found {
        if key.used == 0 {
            self.find_cell(key.cell)
        } else if key.used <= TINY {
            self.tiny.find(key)
        } else if key.used <= NEAR {
            self.near.find(key)
        } else {
            self.wide.find(key)
        }
    }

    fn find_cell(&self, at: Val) -> Found {
        self.cells.get(u64::from(at.0)).map_or(NOTHING, |known| {
            let (value, ty) = split(known);
            Found {
                value: Val(value),
                ty: Val(ty),
            }
        })
    }

    #[must_use]
    #[inline]
    pub fn find_soft(&self, key: &Key) -> Val {
        let soft = if key.used == 0 {
            NOTHING
        } else if key.used <= TINY {
            self.soft_tiny.find(key)
        } else if key.used <= NEAR {
            self.soft_near.find(key)
        } else {
            self.soft_wide.find(key)
        };
        if soft.value == Val::NONE {
            self.find(key).value
        } else {
            soft.value
        }
    }

    #[inline]
    pub fn store_soft(&mut self, key: &Key, value: Val, pending: bool) {
        if key.used == 0 || value == Val::NONE {
            return;
        }
        let found = Found {
            value,
            ty: Val::NONE,
        };
        let evicted = if key.used <= TINY {
            self.soft_tiny.store(key, found, pending)
        } else if key.used <= NEAR {
            self.soft_near.store(key, found, pending)
        } else {
            self.soft_wide.store(key, found, pending)
        };
        self.evictions = self.evictions.wrapping_add(u64::from(evicted));
    }

    #[inline]
    pub fn store(&mut self, key: &Key, found: Found, pending: bool) {
        let evicted = if key.used == 0 {
            self.store_cell(key.cell, found, pending)
        } else if key.used <= TINY {
            self.tiny.store(key, found, pending)
        } else if key.used <= NEAR {
            self.near.store(key, found, pending)
        } else {
            self.wide.store(key, found, pending)
        };
        self.evictions = self.evictions.wrapping_add(u64::from(evicted));
    }

    fn store_cell(&mut self, at: Val, found: Found, pending: bool) -> bool {
        self.store_cell_with(at, found, pending, |noted, n| noted.try_reserve(n).is_ok())
    }

    fn store_cell_with(
        &mut self,
        at: Val,
        found: Found,
        pending: bool,
        reserve_noted: impl FnOnce(&mut Vec<u64>, usize) -> bool,
    ) -> bool {
        let old = self.find_cell(at);
        let value = found.value.some().unwrap_or(old.value);
        let ty = found.ty.some().unwrap_or(old.ty);
        let at = u64::from(at.0);
        let at_cap = self.cells.size() >= MOST.saturating_mul(2);
        if pending
            && self.noted.len() == self.noted.capacity()
            && !reserve_noted(&mut self.noted, 1)
        {
            return at_cap;
        }
        let stored = self.cells.try_set(at, pair(value.0, ty.0));
        if pending && stored {
            self.noted.push(at);
        }
        at_cap || (stored && old.displaced_by(found))
    }

    #[cfg(test)]
    pub fn held(&self) -> usize {
        let tiny = self.tiny.held().saturating_add(self.soft_tiny.held());
        let tables = tiny
            .saturating_add(self.near.held())
            .saturating_add(self.soft_near.held())
            .saturating_add(self.wide.held())
            .saturating_add(self.soft_wide.held())
            .saturating_add(self.soft_far.held())
            .saturating_add(self.soft_deep.held())
            .saturating_add(self.soft_chain.entries.len());
        tables.saturating_add(self.cells.held())
    }

    pub fn forget_noted(&mut self) {
        if !self.tiny.noted.is_empty()
            || !self.near.noted.is_empty()
            || !self.wide.noted.is_empty()
            || !self.soft_tiny.noted.is_empty()
            || !self.soft_near.noted.is_empty()
            || !self.soft_wide.noted.is_empty()
            || !self.soft_far.noted.is_empty()
            || !self.noted.is_empty()
        {
            self.evictions = self.evictions.wrapping_add(1);
        }
        self.tiny.forget_noted();
        self.near.forget_noted();
        self.wide.forget_noted();
        self.soft_tiny.forget_noted();
        self.soft_near.forget_noted();
        self.soft_wide.forget_noted();
        self.soft_far.forget_noted();
        self.soft_deep.forget_noted();
        for at in self.noted.drain(..) {
            self.cells.set(at, 0);
        }
    }

    pub fn clear(&mut self) {
        self.evictions = self.evictions.wrapping_add(1);
        self.tiny.clear();
        self.near.clear();
        self.wide.clear();
        self.soft_tiny.clear();
        self.soft_near.clear();
        self.soft_wide.clear();
        self.soft_far.clear();
        self.soft_deep.clear();
        self.soft_chain.entries = Vec::new();
        self.cells.clear();
        self.noted.clear();
    }
}

#[cfg(test)]
mod tests {
    use alloc::collections::BTreeMap;
    use alloc::vec::Vec;

    use super::{Found, Key, NEAR, NOTHING, Recall, TINY, WIDE};
    use crate::nbe::table::{Val, hash1, pair};
    use crate::nbe::term::TermId;

    fn make_key(used: usize, id: u32, seed: u32) -> Key {
        let mut words = [0_u32; WIDE];
        for (at, word) in words.iter_mut().take(used).enumerate() {
            let offset = u32::try_from(at).unwrap_or(0);
            *word = id.wrapping_mul(31).wrapping_add(offset).wrapping_add(1);
        }
        let hash = hash1(pair(id.wrapping_add(1), seed.wrapping_add(1)));
        Key {
            words,
            hash,
            used,
            cell: Val(id.wrapping_add(1)),
        }
    }

    fn assert_all_absent(recall: &Recall, keys: &[(usize, u32, Key)], round: u32) {
        assert_eq!(recall.held(), 0, "round {round}");
        for (_, _, key) in keys {
            let got = recall.find(key);
            assert_eq!((got.value, got.ty), (NOTHING.value, NOTHING.ty));
        }
    }

    fn verify_model(
        recall: &Recall,
        model: &BTreeMap<(usize, u32), Found>,
        keys: &[(usize, u32, Key)],
        round: u32,
    ) {
        for &(used, id, ref key) in keys {
            let got = recall.find(key);
            match model.get(&(used, id)) {
                Some(expected) => {
                    if got.value != Val::NONE {
                        assert_eq!(
                            got.value, expected.value,
                            "round {round} used {used} id {id}"
                        );
                    }
                    if got.ty != Val::NONE {
                        assert_eq!(got.ty, expected.ty, "round {round} used {used} id {id}");
                    }
                }
                None => {
                    assert_eq!(
                        (got.value, got.ty),
                        (NOTHING.value, NOTHING.ty),
                        "stale leak round {round} used {used} id {id}"
                    );
                }
            }
        }
    }

    fn next_u32(state: &mut u64) -> u32 {
        *state ^= *state << 13;
        *state ^= *state >> 7;
        *state ^= *state << 17;
        u32::try_from(*state >> 32).unwrap_or(0)
    }

    fn run_round(
        recall: &mut Recall,
        model: &mut BTreeMap<(usize, u32), Found>,
        state: &mut u64,
        round: u32,
        count: u32,
    ) {
        let mut next = || next_u32(state);
        for step in 0..count {
            let used = [0, TINY, NEAR, WIDE]
                .get(usize::try_from(next() & 3).unwrap_or(0))
                .copied()
                .unwrap_or(WIDE);
            let id = next() & 0x3ff;
            let key = make_key(used, id, 0);
            let pending = next().trailing_zeros() >= 3;
            let base = round.saturating_mul(10_000).saturating_add(step);
            let val = if next().trailing_zeros() >= 2 {
                Val::NONE
            } else {
                Val(base.saturating_add(1))
            };
            let ty = if (next() & 3) == 1 {
                Val::NONE
            } else {
                Val(base.saturating_add(500_000))
            };
            let entry = Found { value: val, ty };
            recall.store(&key, entry, pending);
            if !pending {
                let prev = model.get(&(used, id)).copied().unwrap_or(NOTHING);
                let merged = Found {
                    value: entry.value.some().unwrap_or(prev.value),
                    ty: entry.ty.some().unwrap_or(prev.ty),
                };
                model.insert((used, id), merged);
            }
            if pending && (next() & 1) == 0 {
                recall.forget_noted();
                model.remove(&(used, id));
            }
        }
        recall.forget_noted();
    }

    #[test]
    fn recall_epoch_wraparound_and_resets_never_leak_stale_entries() {
        let mut recall = Recall::new();
        let mut model: BTreeMap<(usize, u32), Found> = BTreeMap::new();
        let mut all_keys: Vec<(usize, u32, Key)> = Vec::new();
        let mut state = 0x517c_c1b7_2722_0a95_u64;

        for used in [0_usize, 3, TINY, NEAR, NEAR.saturating_add(1), WIDE] {
            for id in 0..64_u32 {
                let key = make_key(used, id, 0);
                let found = Found {
                    value: Val(id.saturating_add(10)),
                    ty: Val(id.saturating_add(1000)),
                };
                recall.store(&key, found, false);
                all_keys.push((used, id, key));
            }
        }
        assert!(recall.held() > 0);
        recall.clear();
        assert_all_absent(&recall, &all_keys, 0);

        recall.tiny.epoch = u32::MAX.wrapping_sub(2);
        recall.near.epoch = u32::MAX.wrapping_sub(2);
        recall.wide.epoch = u32::MAX.wrapping_sub(2);

        for round in 0..10_u32 {
            let empty_round = round == 4 || round == 7;
            if !empty_round {
                let count = if round == 2 || round == 5 {
                    1_200_u32
                } else {
                    120_u32
                };
                run_round(&mut recall, &mut model, &mut state, round, count);
                verify_model(&recall, &model, &all_keys, round);
            }
            recall.clear();
            model.clear();
            assert_all_absent(&recall, &all_keys, round);
        }
        assert!(recall.tiny.epoch >= 1 && recall.tiny.epoch < 16);
        assert!(recall.near.epoch >= 1 && recall.near.epoch < 16);
        assert!(recall.wide.epoch >= 1 && recall.wide.epoch < 16);
    }

    #[test]
    fn a_cleared_recall_answers_like_a_new_one_whatever_it_held() {
        let mut state = 0x2545_f491_4f6c_dd1d_u64;
        let mut next = || next_u32(&mut state);
        let mut used = Recall::new();
        let mut lost = 0;
        let pick_size = |r: u32| {
            [TINY, NEAR, WIDE]
                .get(usize::try_from(r % 3).unwrap_or(0))
                .copied()
                .unwrap_or(WIDE)
        };
        for held in [0, 900, 1_100, 5_000, 40, 20_000, 3_000] {
            for _ in 0..held {
                let key = make_key(pick_size(next()), next(), 0);
                let found = Found {
                    value: Val(next() | 1),
                    ty: Val::NONE,
                };
                used.store(&key, found, next().trailing_zeros() >= 3);
            }
            used.clear();
            let mut fresh = Recall::new();
            for at in 0..6_000 {
                let key = make_key(pick_size(next()), next() & 0xfff, 0);
                let found = [&used, &fresh].map(|recall| {
                    let found = recall.find(&key);
                    (found.value, found.ty)
                });
                assert_eq!(found[0], found[1], "{held} {at}");
                let kept = Found {
                    value: Val(at + 1),
                    ty: Val::NONE,
                };
                let pending = next().trailing_zeros() >= 6;
                for recall in [&mut used, &mut fresh] {
                    recall.store(&key, kept, pending);
                    if pending && at.trailing_zeros() >= 2 {
                        recall.forget_noted();
                    }
                }
            }
            lost += 12_000 - u32::try_from(fresh.held()).unwrap_or(0);
        }
        assert!(lost > 0);
    }

    #[test]
    fn tiny_table_promotes_lazily_and_matches_model_across_growth_and_wrap() {
        use super::{TINY_CAP, TINY_START, TinyTable};

        let mut table = TinyTable::new();
        assert_eq!(table.entries.len(), 0);
        let probe = make_key(TINY, 1, 0);
        let empty = table.find(&probe);
        assert_eq!(
            (empty.value, empty.ty, table.entries.len()),
            (Val::NONE, Val::NONE, 0)
        );
        let seed = Found {
            value: Val(42),
            ty: Val(99),
        };
        table.store(&probe, seed, false);
        let hit = table.find(&probe);
        assert_eq!((table.size, table.entries.len()), (TINY_START, TINY_START));
        assert_eq!((hit.value, hit.ty), (Val(42), Val(99)));
        let mut model: BTreeMap<u32, Found> = BTreeMap::from([(1, seed)]);
        let mut state = 0xd6e8_feb8_6659_fd93_u64;
        let mut saw_full = false;
        for step in 2_u32..8_000 {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            let key = make_key(TINY, step, 0);
            let pending = state.trailing_zeros() >= 3;
            let entry = Found {
                value: Val(step.saturating_add(10)),
                ty: Val(step.saturating_add(10_000)),
            };
            table.store(&key, entry, pending);
            if pending {
                assert_eq!(table.find(&key).value, entry.value);
                if (state & 16) == 0 {
                    table.forget_noted();
                }
            } else {
                model.insert(step, entry);
            }
            if table.size == TINY_CAP && table.entries.len() == TINY_CAP {
                saw_full = true;
            }
        }
        assert!(saw_full);
        table.forget_noted();
        for (&id, &expected) in &model {
            let key = make_key(TINY, id, 0);
            let got = table.find(&key);
            if got.value != Val::NONE {
                assert_eq!(got.value, expected.value);
            }
            if got.ty != Val::NONE {
                assert_eq!(got.ty, expected.ty);
            }
        }
        table.epoch = u32::MAX.wrapping_sub(1);
        for round in 0..5_u32 {
            table.clear();
            assert_eq!(table.size, 0);
            assert_eq!(table.held(), 0);
            let key = make_key(TINY, round.saturating_add(1), 0);
            assert_eq!(table.find(&key).value, Val::NONE);
            table.store(
                &key,
                Found {
                    value: Val(round.saturating_add(500)),
                    ty: Val::NONE,
                },
                false,
            );
            assert_eq!(table.size, TINY_START);
            assert_eq!(table.find(&key).value, Val(round.saturating_add(500)));
        }
        assert!(table.epoch >= 1 && table.epoch < 16);
    }

    fn quote_probe(map: &super::QuoteMap, key: u64) -> Option<TermId> {
        let len = map.slots.len();
        let mask = len.wrapping_sub(1);
        let home = super::index(hash1(key)) & mask;
        for offset in 0..len.min(super::MAX_QUOTE_PROBE) {
            let cur = map.slots.get(home.wrapping_add(offset) & mask)?;
            if cur.stamp != map.stamp {
                return None;
            }
            if cur.key == key {
                return Some(TermId(cur.value));
            }
        }
        None
    }

    fn verify_quote_map_invariants(map: &super::QuoteMap, model: &BTreeMap<(u32, u32), TermId>) {
        use super::{MAX_QUOTE_CAP, QUOTE_START};
        use alloc::collections::BTreeSet;

        let len = map.slots.len();
        if len == 0 {
            assert_eq!((map.len, map.held()), (0, 0));
            return;
        }
        assert!((QUOTE_START..=MAX_QUOTE_CAP).contains(&len) && len.is_power_of_two());
        let live = map.held();
        assert!(map.len == live && live <= len);
        let mut seen = BTreeSet::new();
        for slot in &map.slots {
            if slot.stamp != map.stamp {
                continue;
            }
            assert!(seen.insert(slot.key), "duplicate key in QuoteMap");
            assert_eq!(quote_probe(map, slot.key), Some(TermId(slot.value)));
        }
        for (&(term, place), &expected) in model {
            let got = map.find(TermId(term), place);
            assert_eq!(got, quote_probe(map, pair(place, term)));
            if let Some(found) = got {
                assert_eq!(found, expected);
            }
        }
    }

    #[test]
    fn quote_map_cap_single_slot_eviction_preserves_probe_invariants_and_shrinks() {
        use super::{MAX_QUOTE_CAP, QUOTE_MOST_KEPT, QuoteMap};

        let mut zero = QuoteMap::new(0);
        zero.note(TermId(1), 1, TermId(2));
        assert_eq!(zero.size(), 0);
        assert_eq!(zero.held(), 0);
        assert_eq!(zero.find(TermId(1), 1), None);

        let mut max_clamped = QuoteMap::new(usize::MAX);
        assert_eq!(max_clamped.limit, MAX_QUOTE_CAP);
        max_clamped.note(TermId(7), 1, TermId(11));
        assert_eq!(max_clamped.find(TermId(7), 1), Some(TermId(11)));
        max_clamped.clear();
        assert_eq!(max_clamped.held(), 0);

        let mut state = 0x9e37_79b9_7f4a_7c15_u64;
        let mut next = || next_u32(&mut state);

        for limit in [1_usize, 2, 17, 64, 128, 300] {
            let mut map = QuoteMap::new(limit);
            let mut model: BTreeMap<(u32, u32), TermId> = BTreeMap::new();
            let total = limit.saturating_mul(6).saturating_add(120);
            let mut prev_held = 0_usize;
            for step in 0..total {
                let id = if step.trailing_zeros() >= 2 && !model.is_empty() {
                    let pick = step % model.len();
                    model.keys().nth(pick).map_or(0, |&(t, _)| t)
                } else {
                    next() & 0x7ff
                };
                let place = (next() & 3).saturating_add(1);
                let val = TermId(u32::try_from(step.saturating_add(1)).unwrap_or(1));
                map.note(TermId(id), place, val);
                model.insert((id, place), val);
                let held = map.held();
                assert!(held >= prev_held, "limit={limit} step={step} wiped table");
                prev_held = held;
                if step.trailing_zeros() >= 5 {
                    verify_quote_map_invariants(&map, &model);
                }
            }
            verify_quote_map_invariants(&map, &model);
            if limit == 64 || limit == 128 {
                assert_eq!(map.size(), limit);
                assert_eq!(map.held(), limit);
            }
            assert_eq!(map.find(TermId(u32::MAX), u32::MAX), None);
            map.clear();
            assert_eq!(map.held(), 0);
            assert!(map.size() > 0 && map.size() <= QUOTE_MOST_KEPT);
        }

        verify_collision_ring_at_cap_64();

        let mut shrink_map = QuoteMap::new(QUOTE_MOST_KEPT.saturating_mul(2));
        let over = u32::try_from(QUOTE_MOST_KEPT.saturating_add(16)).unwrap_or(0);
        for id in 0..over {
            shrink_map.note(TermId(id), 1, TermId(id.saturating_add(1)));
        }
        assert!(shrink_map.size() > QUOTE_MOST_KEPT);
        shrink_map.begin();
        assert_eq!(shrink_map.held(), 0);
        assert!(shrink_map.size() > QUOTE_MOST_KEPT);
        shrink_map.clear();
        assert_eq!((shrink_map.held(), shrink_map.size()), (0, 0));
        let mut kept_map = QuoteMap::new(QUOTE_MOST_KEPT);
        for id in 0..1_024_u32 {
            kept_map.note(TermId(id), 1, TermId(id.saturating_add(1)));
        }
        let kept_size = kept_map.size();
        assert!(kept_size > 0 && kept_size <= QUOTE_MOST_KEPT);
        kept_map.clear();
        assert_eq!((kept_map.held(), kept_map.size()), (0, kept_size));
    }

    fn verify_collision_ring_at_cap_64() {
        use super::QuoteMap;

        let mut collide = QuoteMap::new(64);
        let mut cmodel: BTreeMap<(u32, u32), TermId> = BTreeMap::new();
        let target_home = 7_usize;
        let mut same_home: Vec<(u32, u32)> = Vec::new();
        for cand in 1_u32..5_000 {
            let key = pair(1, cand);
            if super::index(hash1(key)) & 63 == target_home {
                same_home.push((cand, 1));
                if same_home.len() == 20 {
                    break;
                }
            }
        }
        assert!(same_home.len() >= 16);
        let mut filler = 10_000_u32;
        while collide.held() < 64 {
            let key = pair(2, filler);
            if super::index(hash1(key)) & 63 != target_home || collide.held() >= 48 {
                let val = TermId(filler);
                collide.note(TermId(filler), 2, val);
                cmodel.insert((filler, 2), val);
            }
            filler = filler.saturating_add(1);
        }
        assert_eq!(collide.size(), 64);
        assert_eq!(collide.held(), 64);
        let first_home = same_home.first().copied().unwrap_or((0, 1));
        collide.note(TermId(first_home.0), first_home.1, TermId(900_001));
        cmodel.insert(first_home, TermId(900_001));
        assert_eq!(
            collide.find(TermId(first_home.0), first_home.1),
            Some(TermId(900_001))
        );
        for (idx, &(term, place)) in same_home.iter().enumerate().skip(1) {
            let val = TermId(900_100_u32.saturating_add(u32::try_from(idx).unwrap_or(0)));
            collide.note(TermId(term), place, val);
            cmodel.insert((term, place), val);
            assert_eq!((collide.size(), collide.held()), (64, 64));
            assert_eq!(collide.find(TermId(term), place), Some(val));
            verify_quote_map_invariants(&collide, &cmodel);
        }
    }

    #[test]
    fn quote_map_accepts_empty_home_inserts_at_75_percent_and_3m_boundary() {
        use super::QuoteMap;

        let mut map = QuoteMap::new(128);
        let mut model: BTreeMap<(u32, u32), TermId> = BTreeMap::new();
        let mut id = 1_u32;
        while map.held() < 96 {
            let val = TermId(id.saturating_add(10_000));
            map.note(TermId(id), 1, val);
            model.insert((id, 1), val);
            id = id.saturating_add(1);
        }
        assert_eq!((map.size(), map.held()), (128, 96));
        let mut empty_home_inserted = 0_usize;
        while map.held() < 128 && id < 20_000 {
            let home = super::index(hash1(pair(1, id))) & 127;
            let was_empty = map.slots.get(home).is_some_and(|s| s.stamp != map.stamp);
            let before = map.held();
            let val = TermId(id.saturating_add(10_000));
            map.note(TermId(id), 1, val);
            model.insert((id, 1), val);
            if was_empty {
                assert_eq!(
                    (map.held(), map.find(TermId(id), 1)),
                    (before.saturating_add(1), Some(val))
                );
                empty_home_inserted = empty_home_inserted.saturating_add(1);
            }
            id = id.saturating_add(1);
        }
        assert!(empty_home_inserted > 0 && map.size() == 128 && map.held() == 128);
        verify_quote_map_invariants(&map, &model);
        let mut big = QuoteMap::new(1 << 22);
        let leaves = 3_145_729_u32;
        for leaf in 0..leaves {
            big.note(TermId(leaf), 1, TermId(leaf.saturating_add(1)));
        }
        assert_eq!(
            (big.size(), big.len),
            (1 << 22, usize::try_from(leaves).unwrap_or(0))
        );
        let shared_start = leaves.saturating_add(100);
        for off in 0..64_u32 {
            big.note(
                TermId(shared_start.saturating_add(off)),
                1,
                TermId(10_000_000_u32.saturating_add(off)),
            );
        }
        for off in 0..64_u32 {
            let (term, val) = (
                TermId(shared_start.saturating_add(off)),
                TermId(10_000_000_u32.saturating_add(off)),
            );
            assert_eq!(
                big.find(term, 1),
                Some(val),
                "shared key {off} dropped past 75% occupancy"
            );
        }
        big.clear();
        assert_eq!((big.size(), big.held()), (0, 0));
    }

    #[test]
    fn soft_far_and_noted_preserve_invariants_on_reservation_failure() {
        use super::{FAR_CAP, FAR_START, FarTier, Found, Recall, SoftFar, Val};

        let mut sf = SoftFar::new(FarTier::Far);
        let mut calls = 0_usize;
        assert!(!sf.grow_with(|_| {
            calls = calls.saturating_add(1);
            None
        }));
        assert_eq!(calls, 1);
        assert_eq!(sf.slots.len(), 0);
        assert_eq!(sf.len, 0);

        assert!(sf.rehash_with(3, |n| super::try_vec(n, [0; 4])).is_err());
        assert!(sf.rehash_with(0, |n| super::try_vec(n, [0; 4])).is_err());
        assert!(!sf.grow());
        assert_eq!(sf.slots.len(), FAR_START);
        assert!(sf.slots.len() <= FAR_CAP);

        sf.buf.extend_from_slice(&[10, 20, 30]);
        assert!(!sf.insert_with(
            (0, (0, 3), (7, 3), Val(5), true),
            |w, n| w.try_reserve_exact(n).is_ok(),
            |_, _| false,
        ));
        assert_eq!(
            (sf.len, sf.words.len(), sf.noted.len(), sf.mark),
            (0, 0, 0, None)
        );
        assert_eq!(sf.slots.first().copied(), Some([0; 4]));

        assert!(!sf.insert_with(
            (0, (0, 3), (7, 3), Val(5), true),
            |_, _| false,
            |noted, n| noted.try_reserve(n).is_ok(),
        ));
        assert_eq!(
            (sf.len, sf.words.len(), sf.noted.len(), sf.mark),
            (0, 0, 0, None)
        );
        assert_eq!(sf.slots.first().copied(), Some([0; 4]));

        assert!(!sf.insert_with(
            (0, (0, 3), (7, 3), Val(5), true),
            |w, n| w.try_reserve_exact(n).is_ok(),
            |noted, n| noted.try_reserve(n).is_ok(),
        ));
        assert_eq!((sf.len, sf.words.len(), sf.noted.len()), (1, 3, 1));
        assert!(sf.mark.is_some());
        sf.forget_noted();
        assert_eq!(
            (sf.len, sf.words.len(), sf.noted.len(), sf.mark),
            (0, 0, 0, None)
        );

        let mut recall = Recall::new();
        recall.store_cell(
            Val(1),
            Found {
                value: Val(10),
                ty: Val(20),
            },
            false,
        );
        assert!(!recall.store_cell_with(
            Val(2),
            Found {
                value: Val(30),
                ty: Val(40),
            },
            true,
            |_, _| false,
        ));
        assert_eq!(recall.noted.len(), 0);
        assert_eq!(recall.find_cell(Val(2)).value, Val::NONE);
        assert_eq!(
            (recall.find_cell(Val(1)).value, recall.find_cell(Val(1)).ty),
            (Val(10), Val(20))
        );
        recall.forget_noted();
        assert_eq!(
            (recall.find_cell(Val(1)).value, recall.find_cell(Val(1)).ty),
            (Val(10), Val(20))
        );
    }
}
