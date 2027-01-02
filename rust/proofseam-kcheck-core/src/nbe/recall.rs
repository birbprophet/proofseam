use alloc::vec;
use alloc::vec::Vec;

use super::table::{Memo, Paged, Val, hash_pair, hash1, index, pair, split, try_vec};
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

const SEEN_SLOTS: usize = 1 << 13;

#[derive(Clone, Copy, Debug)]
#[repr(C, align(16))]
struct Sight {
    term: u32,
    context: u32,
    found: Found,
}

impl Sight {
    const EMPTY: Self = Self {
        term: u32::MAX,
        context: 0,
        found: NOTHING,
    };
}

const _: () = assert!(core::mem::size_of::<Sight>() == 16);

#[derive(Clone, Debug, Default)]
pub(super) struct Sights {
    slots: Vec<Sight>,
    used: bool,
}

impl Sights {
    pub(super) const fn new() -> Self {
        Self {
            slots: Vec::new(),
            used: false,
        }
    }

    #[inline]
    fn place(term: TermId, context: u32) -> usize {
        index(hash_pair(term.0, context)) & SEEN_SLOTS.wrapping_sub(1)
    }

    #[inline]
    pub(super) fn find(&self, term: TermId, context: u32) -> Found {
        match self.slots.get(Self::place(term, context)) {
            Some(own) if own.term == term.0 && own.context == context => own.found,
            _ => NOTHING,
        }
    }

    #[inline]
    pub(super) fn note(&mut self, term: TermId, context: u32, found: Found) {
        if self.slots.is_empty() {
            self.allocate();
        }
        if let Some(slot) = self.slots.get_mut(Self::place(term, context)) {
            *slot = Sight {
                term: term.0,
                context,
                found,
            };
            self.used = true;
        }
    }

    #[cold]
    #[inline(never)]
    fn allocate(&mut self) {
        if let Some(slots) = try_vec(SEEN_SLOTS, Sight::EMPTY) {
            self.slots = slots;
        }
    }

    pub(super) fn clear(&mut self) {
        if self.used {
            self.slots.fill(Sight::EMPTY);
            self.used = false;
        }
    }

    pub(super) const fn size(&self) -> usize {
        self.slots.len()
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
const TINY_CAP_BITS: u8 = 14;
const TINY_VAST_BITS: u8 = 16;
const _: () = assert!(TINY_CAP == 1 << TINY_CAP_BITS);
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
    epoch: u32,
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
const _: () = assert!(core::mem::size_of::<Entry<NEAR>>() == 48);
const _: () = assert!(core::mem::size_of::<Entry<WIDE>>() == 80);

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
    most: u8,
}

impl TinyTable {
    const fn new() -> Self {
        Self {
            entries: Vec::new(),
            size: 0,
            stored: 0,
            noted: Vec::new(),
            epoch: 1,
            most: TINY_CAP_BITS,
        }
    }

    #[inline]
    const fn cap(&self) -> usize {
        1_usize.wrapping_shl(u32::from_le_bytes([self.most, 0, 0, 0]))
    }

    const fn tables_size(&self) -> usize {
        self.entries
            .capacity()
            .saturating_mul(size_of::<TinyEntry>())
            .saturating_add(self.noted.capacity().saturating_mul(size_of::<u32>()))
    }

    #[inline]
    fn find(&self, key: &Key) -> Found {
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
        if self.size < self.cap() && (self.stored >= self.size || self.collides(key)) {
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
        while self.size < self.cap() && (self.stored >= self.size || self.collides(key)) {
            if !self.grow() {
                break;
            }
        }
    }

    #[cold]
    fn grow(&mut self) -> bool {
        let (old, cap) = (self.size, self.cap());
        let next = if old == 0 {
            TINY_START
        } else if old >= TINY_PROMOTE {
            cap
        } else {
            old.wrapping_mul(4).min(cap)
        };
        if let Some(add) = next.checked_sub(self.entries.len())
            && self.entries.try_reserve_exact(add).is_err()
        {
            return false;
        }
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
        true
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
    entries: Vec<Entry<N>>,
    size: usize,
    stored: usize,
    noted: Vec<u32>,
    epoch: u32,
}

impl<const N: usize> Table<N> {
    const EMPTY: Entry<N> = Entry {
        epoch: 0,
        hash: 0,
        found: NOTHING,
        key: [0; N],
    };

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
            .saturating_mul(size_of::<Entry<N>>())
            .saturating_add(self.noted.capacity().saturating_mul(size_of::<u32>()))
    }

    #[inline]
    fn find(&self, key: &Key) -> Found {
        let slot = index(key.hash) & self.size.wrapping_sub(1);
        match (self.entries.get(slot), key.words.first_chunk::<N>()) {
            (Some(entry), Some(words))
                if entry.epoch == self.epoch
                    && entry.hash == key.hash
                    && words_eq::<N>(&entry.key, words) =>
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
        let (Some(entry), Some(words)) = (self.entries.get_mut(slot), key.words.first_chunk::<N>())
        else {
            return dropped;
        };
        let live = entry.epoch == self.epoch;
        let same = live && entry.hash == key.hash && words_eq::<N>(&entry.key, words);
        let evicted = dropped || (live && (!same || entry.found.displaced_by(found)));
        if same {
            if found.value != Val::NONE {
                entry.found.value = found.value;
            }
            if found.ty != Val::NONE {
                entry.found.ty = found.ty;
            }
        } else {
            *entry = Entry {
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
    fn grow(&mut self) {
        self.forget_noted();
        let old = self.size;
        self.size = old.wrapping_mul(2).max(START);
        if self.entries.len() < self.size {
            self.entries.resize(self.size, Self::EMPTY);
        }
        let mask = self.size.wrapping_sub(1);
        for at in 0..old {
            let Some((epoch, hash)) = self.entries.get(at).map(|own| (own.epoch, own.hash)) else {
                continue;
            };
            if epoch == self.epoch {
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
            self.entries.fill(Self::EMPTY);
            self.epoch = 1;
        }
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
const _: () = assert!(size_of::<Recall>() <= 856);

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

    #[cfg(test)]
    pub(super) const fn widened(&self) -> bool {
        self.tiny.most == TINY_VAST_BITS && self.soft_tiny.most == TINY_VAST_BITS
    }

    pub(super) const fn widen(&mut self, vast: bool) {
        let most = if vast { TINY_VAST_BITS } else { TINY_CAP_BITS };
        (self.tiny.most, self.soft_tiny.most) = (most, most);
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
mod sights_test;
#[cfg(test)]
mod single_probe_test;
#[cfg(test)]
mod tests;
