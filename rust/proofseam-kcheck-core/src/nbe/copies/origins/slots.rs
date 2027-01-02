use alloc::vec::Vec;

use super::super::super::table::{index, split, try_vec};

const LEAST_SLOTS: usize = 1 << 10;
const EAGER_SLOTS: usize = 1 << 24;
const ID_BITS: u32 = 31;
const ID_MASK: u64 = (1 << ID_BITS) - 1;
pub(super) const KEY_SHIFT: u32 = ID_BITS;

#[derive(Clone, Debug, Default)]
pub(super) struct Slots {
    cells: Vec<u64>,
    held: usize,
    room: usize,
}

#[inline]
pub(super) const fn holds(slot: u64, key: u64) -> bool {
    slot.wrapping_shr(ID_BITS) == key
}

#[inline]
pub(super) fn known_of(slot: u64) -> u32 {
    split(slot & ID_MASK).1.wrapping_sub(1)
}

#[inline]
fn home(key: u64, slots: usize) -> u32 {
    let size = u64::try_from(slots).unwrap_or(0);
    split(u64::from(split(key).1).wrapping_mul(size)).0
}

impl Slots {
    #[inline]
    pub(super) fn home(&self, key: u64) -> u32 {
        home(key, self.cells.len())
    }

    #[inline]
    pub(super) fn touch(&self, at: u32) -> u64 {
        self.cells.get(index(at)).copied().unwrap_or(0)
    }

    #[inline]
    pub(super) fn after(&self, at: u32) -> u32 {
        let next = at.wrapping_add(1);
        if index(next) < self.cells.len() {
            next
        } else {
            0
        }
    }

    #[inline]
    pub(super) fn fill(&mut self, at: u32, key: u64, id: u32) {
        if let Some(slot) = self.cells.get_mut(index(at)) {
            *slot = key.wrapping_shl(ID_BITS) | u64::from(id).wrapping_add(1);
            self.held = self.held.wrapping_add(1);
        }
    }

    #[inline]
    pub(super) fn spare(&mut self, more: usize) -> bool {
        while self.room.saturating_sub(self.held) < more {
            if !self.widen() {
                return false;
            }
        }
        true
    }

    #[cold]
    #[inline(never)]
    fn widen(&mut self) -> bool {
        let old = self.cells.len();
        let size = if old < EAGER_SLOTS {
            old.wrapping_shl(2).max(LEAST_SLOTS)
        } else {
            old.saturating_add(old.wrapping_shr(1))
        };
        if u32::try_from(size).is_err() {
            return false;
        }
        let Some(mut slots) = try_vec(size, 0_u64) else {
            return false;
        };
        for slot in core::mem::take(&mut self.cells) {
            if slot == 0 {
                continue;
            }
            let mut at = index(home(slot.wrapping_shr(ID_BITS), size));
            while slots.get(at).is_some_and(|&held| held != 0) {
                at = at.wrapping_add(1);
                at = if at < size { at } else { 0 };
            }
            if let Some(vacant) = slots.get_mut(at) {
                *vacant = slot;
            }
        }
        self.cells = slots;
        self.room = size
            .wrapping_sub(size.wrapping_shr(2))
            .wrapping_add(size.wrapping_shr(5));
        true
    }
}
