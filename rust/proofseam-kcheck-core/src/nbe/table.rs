use alloc::vec;
use alloc::vec::Vec;

const EMPTY: u64 = 0;
const START: usize = 1 << 6;
const LARGE: usize = 1 << 22;
const SMALL: usize = 1 << 10;
const MULTIPLIER: u64 = 0x9e37_79b9_7f4a_7c15;
const SECOND: u64 = 0xd6e8_feb8_6659_fd93;

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub struct Val(pub(super) u32);

impl Val {
    pub const NONE: Self = Self(0);

    #[must_use]
    pub const fn some(self) -> Option<Self> {
        if self.0 == 0 { None } else { Some(self) }
    }
}

#[must_use]
pub fn index(value: u32) -> usize {
    usize::try_from(value).unwrap_or(usize::MAX)
}

#[must_use]
#[inline]
pub fn stacked<'t, T>(below: &'t [T], own: &'t [T], at: usize) -> Option<&'t T> {
    below
        .get(at)
        .or_else(|| own.get(at.wrapping_sub(below.len())))
}

#[must_use]
#[inline]
pub fn pair(high: u32, low: u32) -> u64 {
    u64::from(high).wrapping_shl(32) | u64::from(low)
}

#[must_use]
#[inline]
pub fn split(key: u64) -> (u32, u32) {
    let low = u32::try_from(key & u64::from(u32::MAX)).unwrap_or(0);
    let high = u32::try_from(key.wrapping_shr(32)).unwrap_or(0);
    (high, low)
}

#[must_use]
#[inline]
pub fn hash1(key: u64) -> u32 {
    let mixed = (key ^ key.wrapping_shr(32)).wrapping_mul(MULTIPLIER);
    split(mixed ^ mixed.wrapping_shr(29)).0
}

#[must_use]
#[inline]
pub fn hash2(first: u64, second: u64) -> u32 {
    let mixed = first.wrapping_mul(MULTIPLIER).rotate_left(23) ^ second;
    split(mixed.wrapping_mul(SECOND)).0
}

const MOST_KEPT: usize = 1 << 20;
const PAGE_BITS: u32 = 8;
const PAGE: usize = 1 << PAGE_BITS;

pub fn widen(list: &mut Vec<u32>, len: usize) {
    while let Some(missing) = len.checked_sub(list.len()).filter(|&missing| missing != 0) {
        list.extend_from_slice([0; PAGE].get(..missing).unwrap_or(&[0; PAGE]));
    }
}

#[derive(Clone, Debug, Default)]
pub struct Paged {
    places: Vec<u32>,
    pages: Vec<u32>,
    opened: Vec<usize>,
}

impl Paged {
    #[must_use]
    pub const fn new() -> Self {
        Self {
            places: Vec::new(),
            pages: Vec::new(),
            opened: Vec::new(),
        }
    }

    pub fn fit(&mut self, len: usize) {
        self.clear();
        widen(&mut self.pages, PAGE);
        let places = len.wrapping_shr(PAGE_BITS).saturating_add(1);
        self.places.truncate(places);
        widen(&mut self.places, places);
    }

    #[must_use]
    #[inline]
    pub fn get(&self, at: usize) -> Option<u32> {
        let &page = self.places.get(at.wrapping_shr(PAGE_BITS))?;
        self.pages.get(index(page) | at & (PAGE - 1)).copied()
    }

    pub fn set(&mut self, at: usize, value: u32) {
        let place = at.wrapping_shr(PAGE_BITS);
        let Some(page) = self.places.get_mut(place) else {
            return;
        };
        if *page == 0 {
            let Ok(next) = u32::try_from(self.pages.len()) else {
                return;
            };
            *page = next;
            self.opened.push(place);
            self.pages.extend_from_slice(&[0; PAGE]);
        }
        if let Some(slot) = self.pages.get_mut(index(*page) | at & (PAGE - 1)) {
            *slot = value;
        }
    }

    pub fn set_growing(&mut self, at: usize, value: u32) {
        if self.pages.is_empty() {
            widen(&mut self.pages, PAGE);
        }
        let place = at.wrapping_shr(PAGE_BITS);
        if self.places.len() <= place {
            let len = place
                .saturating_add(1)
                .saturating_add(place.wrapping_shr(1))
                .max(16);
            widen(&mut self.places, len);
        }
        self.set(at, value);
    }

    #[cfg(test)]
    #[must_use]
    pub fn held(&self) -> usize {
        self.pages
            .get(PAGE..)
            .unwrap_or_default()
            .iter()
            .filter(|&&at| at != 0)
            .count()
    }

    pub fn clear(&mut self) {
        for place in self.opened.drain(..) {
            if let Some(page) = self.places.get_mut(place) {
                *page = 0;
            }
        }
        self.pages.truncate(PAGE);
    }

    pub fn reset_bounded(&mut self) {
        self.clear();
        let max_pages = PAGE.wrapping_shl(10);
        if self.pages.capacity() > max_pages {
            self.pages.shrink_to(max_pages);
        }
        let max_places = 1 << 11;
        if self.places.capacity() > max_places {
            self.places.truncate(max_places);
            self.places.shrink_to(max_places);
        }
    }
}

#[derive(Clone, Debug, Default)]
pub struct Interner {
    slots: Vec<u64>,
    len: usize,
}

impl Interner {
    #[must_use]
    pub const fn new() -> Self {
        Self {
            slots: Vec::new(),
            len: 0,
        }
    }

    #[inline]
    pub fn find(&self, hash: u32, same: impl Fn(u32) -> bool) -> Option<u32> {
        self.seek(hash, same).ok()
    }

    #[inline]
    pub fn seek(&self, hash: u32, same: impl Fn(u32) -> bool) -> Result<u32, usize> {
        let mask = self.slots.len().wrapping_sub(1);
        let mut at = index(hash) & mask;
        loop {
            let Some(&slot) = self.slots.get(at) else {
                return Err(at);
            };
            if slot == EMPTY {
                return Err(at);
            }
            let (tag, next) = split(slot);
            let id = next.wrapping_sub(1);
            if tag == hash && same(id) {
                return Ok(id);
            }
            at = at.wrapping_add(1) & mask;
        }
    }

    #[must_use]
    pub fn free(&self, hash: u32) -> usize {
        self.seek(hash, |_| false).err().unwrap_or(usize::MAX)
    }

    #[inline]
    pub fn put(&mut self, at: usize, hash: u32, id: u32) {
        self.len = self.len.saturating_add(1);
        if self.len <= self.room() {
            if let Some(slot) = self.slots.get_mut(at) {
                *slot = pair(hash, id.wrapping_add(1));
            }
        } else {
            self.grow(hash, id);
        }
    }

    pub fn add(&mut self, hash: u32, id: u32) {
        let at = self.free(hash);
        self.put(at, hash, id);
    }

    #[cold]
    fn grow(&mut self, hash: u32, id: u32) {
        self.rebuild(self.slots.len().wrapping_mul(2).max(START));
        self.place(pair(hash, id.wrapping_add(1)));
        self.len = self.len.saturating_add(1);
    }

    #[must_use]
    pub const fn size(&self) -> usize {
        self.slots.len()
    }

    const fn room(&self) -> usize {
        let size = self.slots.len();
        if size > LARGE {
            size.saturating_sub(size.wrapping_shr(3))
        } else {
            size.wrapping_shr(1)
        }
    }

    fn rebuild(&mut self, size: usize) {
        let old = core::mem::replace(&mut self.slots, vec![EMPTY; size]);
        self.len = 0;
        for slot in old {
            if slot != EMPTY {
                self.place(slot);
                self.len = self.len.saturating_add(1);
            }
        }
    }

    #[inline]
    fn place(&mut self, value: u64) {
        let mask = self.slots.len().wrapping_sub(1);
        let mut at = index(split(value).0) & mask;
        while let Some(slot) = self.slots.get_mut(at) {
            if *slot == EMPTY {
                *slot = value;
                return;
            }
            at = at.wrapping_add(1) & mask;
        }
    }

    pub fn clear(&mut self) {
        if self.slots.len() > MOST_KEPT {
            self.slots = Vec::new();
        } else if self.len != 0 {
            self.slots.fill(EMPTY);
        }
        self.len = 0;
    }
}

#[derive(Clone, Debug)]
pub struct Memo {
    slots: Vec<(u64, u64)>,
    len: usize,
    limit: usize,
    enabled: bool,
}

impl Memo {
    #[must_use]
    pub const fn new(limit: usize, enabled: bool) -> Self {
        Self {
            slots: Vec::new(),
            len: 0,
            limit,
            enabled,
        }
    }

    #[must_use]
    pub const fn size(&self) -> usize {
        self.slots.len()
    }

    #[must_use]
    #[inline]
    pub fn get(&self, key: u64) -> Option<u64> {
        let mask = self.slots.len().wrapping_sub(1);
        let mut at = index(hash1(key)) & mask;
        loop {
            let &(found, value) = self.slots.get(at)?;
            if found == key {
                return Some(value);
            }
            if found == EMPTY {
                return None;
            }
            at = at.wrapping_add(1) & mask;
        }
    }

    #[cfg(test)]
    pub fn held(&self) -> usize {
        self.slots.iter().filter(|slot| slot.0 != EMPTY).count()
    }

    pub fn set(&mut self, key: u64, value: u64) {
        if !self.enabled || key == EMPTY {
            return;
        }
        if self.len.wrapping_mul(2) >= self.slots.len() {
            self.grow();
        }
        if place(&mut self.slots, key, value) {
            self.len = self.len.saturating_add(1);
        }
    }

    fn grow(&mut self) {
        if self.len >= self.limit {
            self.clear();
            return;
        }
        let size = self.slots.len().wrapping_mul(2).max(START);
        let old = core::mem::replace(&mut self.slots, vec![(EMPTY, 0); size]);
        for (key, value) in old {
            if key != EMPTY {
                place(&mut self.slots, key, value);
            }
        }
    }

    pub fn clear(&mut self) {
        if self.len != 0 {
            self.slots.fill((EMPTY, 0));
            self.len = 0;
        }
    }

    pub fn empty(&mut self) {
        if self.slots.len() > SMALL {
            self.slots.clear();
            self.len = 0;
        } else {
            self.clear();
        }
    }
}

fn place(slots: &mut [(u64, u64)], key: u64, value: u64) -> bool {
    let mask = slots.len().wrapping_sub(1);
    let mut at = index(hash1(key)) & mask;
    while let Some(slot) = slots.get_mut(at) {
        if slot.0 == key || slot.0 == EMPTY {
            let fresh = slot.0 == EMPTY;
            *slot = (key, value);
            return fresh;
        }
        at = at.wrapping_add(1) & mask;
    }
    false
}
