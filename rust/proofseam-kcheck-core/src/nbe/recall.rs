use alloc::vec;
use alloc::vec::Vec;

use super::table::{Memo, index, pair, split};
use super::value::Val;

const START: usize = 1 << 10;
const MOST: usize = 1 << 18;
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

pub const NOTHING: Found = Found {
    value: Val::NONE,
    ty: Val::NONE,
};

#[derive(Clone, Copy, Debug)]
struct Entry<const N: usize> {
    key: [u32; N],
    found: Found,
}

#[derive(Clone, Debug)]
struct Table<const N: usize> {
    entries: Vec<Entry<N>>,
    hashes: Vec<u32>,
    stored: usize,
    noted: Vec<u32>,
}

impl<const N: usize> Table<N> {
    const EMPTY: Entry<N> = Entry {
        key: [0; N],
        found: NOTHING,
    };

    const fn new() -> Self {
        Self {
            entries: Vec::new(),
            hashes: Vec::new(),
            stored: 0,
            noted: Vec::new(),
        }
    }

    #[inline]
    fn find(&self, key: &Key) -> Found {
        let slot = index(key.hash) & self.entries.len().wrapping_sub(1);
        match (self.entries.get(slot), key.words.first_chunk::<N>()) {
            (Some(entry), Some(words)) if entry.key == *words => entry.found,
            _ => NOTHING,
        }
    }

    #[inline]
    fn store(&mut self, key: &Key, found: Found, pending: bool) {
        if self.stored >= self.entries.len() && self.entries.len() < MOST {
            self.grow();
        }
        let slot = index(key.hash) & self.entries.len().wrapping_sub(1);
        let (Some(entry), Some(words)) = (self.entries.get_mut(slot), key.words.first_chunk::<N>())
        else {
            return;
        };
        if entry.key == *words {
            if found.value != Val::NONE {
                entry.found.value = found.value;
            }
            if found.ty != Val::NONE {
                entry.found.ty = found.ty;
            }
        } else {
            *entry = Entry { key: *words, found };
            if let Some(hash) = self.hashes.get_mut(slot) {
                *hash = key.hash;
            }
            self.stored = self.stored.wrapping_add(1);
        }
        if pending && let Ok(slot) = u32::try_from(slot) {
            self.noted.push(slot);
        }
    }

    #[cold]
    fn grow(&mut self) {
        self.forget_noted();
        let size = self.entries.len().wrapping_mul(2).max(START);
        let entries = core::mem::replace(&mut self.entries, vec![Self::EMPTY; size]);
        let hashes = core::mem::replace(&mut self.hashes, vec![0; size]);
        for (entry, hash) in entries.into_iter().zip(hashes) {
            let slot = index(hash) & size.wrapping_sub(1);
            if let (Some(own), Some(known)) =
                (self.entries.get_mut(slot), self.hashes.get_mut(slot))
            {
                (*own, *known) = (entry, hash);
            }
        }
    }

    fn forget_noted(&mut self) {
        for slot in self.noted.drain(..) {
            if let Some(entry) = self.entries.get_mut(index(slot)) {
                *entry = Self::EMPTY;
            }
        }
    }

    fn clear(&mut self) {
        self.entries.fill(Self::EMPTY);
        self.noted.clear();
        self.stored = 0;
    }
}

#[derive(Clone, Debug)]
pub struct Recall {
    near: Table<NEAR>,
    wide: Table<WIDE>,
    cells: Memo,
    noted: Vec<u64>,
}

impl Default for Recall {
    fn default() -> Self {
        Self::new()
    }
}

impl Recall {
    #[must_use]
    pub const fn new() -> Self {
        Self {
            near: Table::new(),
            wide: Table::new(),
            cells: Memo::new(MOST, true),
            noted: Vec::new(),
        }
    }

    #[must_use]
    #[inline]
    pub fn find(&self, key: &Key) -> Found {
        if key.used == 0 {
            self.find_cell(key.cell)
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

    #[inline]
    pub fn store(&mut self, key: &Key, found: Found, pending: bool) {
        if key.used == 0 {
            self.store_cell(key.cell, found, pending);
        } else if key.used <= NEAR {
            self.near.store(key, found, pending);
        } else {
            self.wide.store(key, found, pending);
        }
    }

    fn store_cell(&mut self, at: Val, found: Found, pending: bool) {
        let old = self.find_cell(at);
        let value = found.value.some().unwrap_or(old.value);
        let ty = found.ty.some().unwrap_or(old.ty);
        let at = u64::from(at.0);
        self.cells.set(at, pair(value.0, ty.0));
        if pending {
            self.noted.push(at);
        }
    }

    #[cfg(test)]
    pub fn held(&self) -> usize {
        let near = self.near.entries.iter().filter(|own| own.key != [0; NEAR]);
        let wide = self.wide.entries.iter().filter(|own| own.key != [0; WIDE]);
        let tables = near.count().saturating_add(wide.count());
        tables.saturating_add(self.cells.held())
    }

    pub fn forget_noted(&mut self) {
        self.near.forget_noted();
        self.wide.forget_noted();
        for at in self.noted.drain(..) {
            self.cells.set(at, 0);
        }
    }

    pub fn clear(&mut self) {
        self.near.clear();
        self.wide.clear();
        self.cells.clear();
        self.noted.clear();
    }
}
