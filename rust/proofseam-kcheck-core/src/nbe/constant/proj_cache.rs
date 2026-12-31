use alloc::vec::Vec;

use super::super::table::{Val, hash1, index};
use super::super::term::TermId;

pub(in super::super) const PROJ_CACHE_SLOTS: usize = 512;
pub(in super::super) const PROJ_CACHE_VALS: usize = 1 << 18;
const INITIAL_BUCKETS: usize = 64;
const EMPTY: u32 = u32::MAX;

#[derive(Clone, Copy, Debug)]
pub(in super::super) struct ProjAnchor {
    pub(super) chain: u32,
    pub(super) len: usize,
}

const _: () = assert!(core::mem::size_of::<ProjAnchor>() <= 2 * core::mem::size_of::<usize>());

#[derive(Clone, Debug)]
pub(in super::super) struct ProjEntry {
    pub(super) key: u64,
    pub(super) body: TermId,
    pub(super) root: u32,
    pub(super) next: u32,
    pub(super) strict_ok: u32,
    pub(super) strict_fail_dep: Option<u32>,
    pub(super) domains: Vec<Val>,
    pub(super) vars: Vec<Val>,
    pub(super) anchor: Option<ProjAnchor>,
}

impl ProjEntry {
    pub(super) const fn vals_len(&self) -> usize {
        self.domains.len().saturating_add(self.vars.len())
    }
}

#[derive(Clone, Debug)]
struct CacheNode {
    entry: Option<ProjEntry>,
    key: u64,
    prev: u32,
    next: u32,
}

#[derive(Clone, Debug, Default)]
pub(in super::super) struct ProjCache {
    buckets: Vec<u32>,
    nodes: Vec<CacheNode>,
    free: Vec<u32>,
    head: u32,
    tail: u32,
    len: usize,
    total_vals: usize,
}

impl ProjCache {
    pub(in super::super) const fn new() -> Self {
        Self {
            buckets: Vec::new(),
            nodes: Vec::new(),
            free: Vec::new(),
            head: EMPTY,
            tail: EMPTY,
            len: 0,
            total_vals: 0,
        }
    }

    #[inline]
    fn bucket_of(key: u64, mask: usize) -> usize {
        index(hash1(key)) & mask
    }

    fn find_bucket(&self, key: u64) -> Option<(usize, u32)> {
        if self.len == 0 || self.buckets.is_empty() {
            return None;
        }
        let mask = self.buckets.len().wrapping_sub(1);
        let mut slot = Self::bucket_of(key, mask);
        loop {
            let id = *self.buckets.get(slot)?;
            if id == EMPTY {
                return None;
            }
            if self
                .nodes
                .get(index(id))
                .is_some_and(|node| node.key == key)
            {
                return Some((slot, id));
            }
            slot = slot.wrapping_add(1) & mask;
        }
    }

    fn remove_bucket(&mut self, start: usize) {
        let len = self.buckets.len();
        if len == 0 {
            return;
        }
        let mask = len.wrapping_sub(1);
        let mut hole = start;
        let mut cur = hole.wrapping_add(1) & mask;
        while let Some(&id) = self.buckets.get(cur) {
            if id == EMPTY {
                break;
            }
            let Some(key) = self.nodes.get(index(id)).map(|node| node.key) else {
                break;
            };
            let ideal = Self::bucket_of(key, mask);
            let dist_cur = cur.wrapping_sub(ideal) & mask;
            let dist_hole = hole.wrapping_sub(ideal) & mask;
            if dist_hole < dist_cur {
                if let Some(slot) = self.buckets.get_mut(hole) {
                    *slot = id;
                }
                hole = cur;
            }
            cur = cur.wrapping_add(1) & mask;
        }
        if let Some(slot) = self.buckets.get_mut(hole) {
            *slot = EMPTY;
        }
    }

    fn insert_bucket(&mut self, id: u32, key: u64) {
        let len = self.buckets.len();
        if len == 0 {
            return;
        }
        let mask = len.wrapping_sub(1);
        let mut slot = Self::bucket_of(key, mask);
        while let Some(cell) = self.buckets.get_mut(slot) {
            if *cell == EMPTY {
                *cell = id;
                return;
            }
            slot = slot.wrapping_add(1) & mask;
        }
    }

    fn grow_buckets(&mut self) {
        let next = self
            .buckets
            .len()
            .wrapping_mul(2)
            .max(INITIAL_BUCKETS)
            .min(PROJ_CACHE_SLOTS.wrapping_mul(2));
        if next <= self.buckets.len() {
            return;
        }
        self.buckets.clear();
        self.buckets.resize(next, EMPTY);
        let mask = next.wrapping_sub(1);
        for (idx, node) in self.nodes.iter().enumerate() {
            if node.entry.is_none() {
                continue;
            }
            let Ok(id) = u32::try_from(idx) else {
                break;
            };
            let mut slot = Self::bucket_of(node.key, mask);
            while let Some(cell) = self.buckets.get_mut(slot) {
                if *cell == EMPTY {
                    *cell = id;
                    break;
                }
                slot = slot.wrapping_add(1) & mask;
            }
        }
    }

    fn unlink(&mut self, id: u32) {
        let Some((prev, next)) = self.nodes.get(index(id)).map(|node| (node.prev, node.next))
        else {
            return;
        };
        if prev == EMPTY {
            self.head = next;
        } else if let Some(prev_node) = self.nodes.get_mut(index(prev)) {
            prev_node.next = next;
        }
        if next == EMPTY {
            self.tail = prev;
        } else if let Some(next_node) = self.nodes.get_mut(index(next)) {
            next_node.prev = prev;
        }
        if let Some(node) = self.nodes.get_mut(index(id)) {
            node.prev = EMPTY;
            node.next = EMPTY;
        }
    }

    fn push_tail(&mut self, id: u32) {
        let prev_tail = self.tail;
        if let Some(node) = self.nodes.get_mut(index(id)) {
            node.prev = prev_tail;
            node.next = EMPTY;
        }
        if prev_tail == EMPTY {
            self.head = id;
        } else if let Some(tail_node) = self.nodes.get_mut(index(prev_tail)) {
            tail_node.next = id;
        }
        self.tail = id;
    }

    fn remove_node(&mut self, slot: usize, id: u32) -> Option<ProjEntry> {
        self.remove_bucket(slot);
        self.unlink(id);
        let entry = self.nodes.get_mut(index(id))?.entry.take()?;
        self.total_vals = self.total_vals.saturating_sub(entry.vals_len());
        self.len = self.len.saturating_sub(1);
        self.free.push(id);
        Some(entry)
    }

    fn evict_lru(&mut self) -> bool {
        let id = self.head;
        if id == EMPTY {
            return false;
        }
        let Some(key) = self.nodes.get(index(id)).map(|node| node.key) else {
            return false;
        };
        let Some((slot, found)) = self.find_bucket(key) else {
            self.unlink(id);
            return false;
        };
        let _ = self.remove_node(slot, found);
        true
    }

    pub(in super::super) fn take(&mut self, key: u64) -> Option<ProjEntry> {
        let (slot, id) = self.find_bucket(key)?;
        self.remove_node(slot, id)
    }

    pub(in super::super) fn put(&mut self, entry: ProjEntry) {
        let cost = entry.vals_len();
        if cost > PROJ_CACHE_VALS {
            return;
        }
        if let Some((slot, id)) = self.find_bucket(entry.key) {
            let keep = self
                .nodes
                .get(index(id))
                .and_then(|node| node.entry.as_ref())
                .is_none_or(|old| {
                    (entry.next, entry.strict_ok, entry.strict_fail_dep.is_some())
                        >= (old.next, old.strict_ok, old.strict_fail_dep.is_some())
                });
            if !keep {
                return;
            }
            let _ = self.remove_node(slot, id);
        }
        while self.len >= PROJ_CACHE_SLOTS || self.total_vals.saturating_add(cost) > PROJ_CACHE_VALS
        {
            if !self.evict_lru() {
                return;
            }
        }
        if self.buckets.is_empty()
            || self.len.saturating_add(1).wrapping_mul(2) > self.buckets.len()
        {
            self.grow_buckets();
        }
        let key = entry.key;
        let id = if let Some(recycled) = self.free.pop() {
            if let Some(node) = self.nodes.get_mut(index(recycled)) {
                node.entry = Some(entry);
                node.key = key;
                node.prev = EMPTY;
                node.next = EMPTY;
            }
            recycled
        } else {
            let Ok(next_id) = u32::try_from(self.nodes.len()) else {
                return;
            };
            self.nodes.push(CacheNode {
                entry: Some(entry),
                key,
                prev: EMPTY,
                next: EMPTY,
            });
            next_id
        };
        self.push_tail(id);
        self.insert_bucket(id, key);
        self.total_vals = self.total_vals.saturating_add(cost);
        self.len = self.len.saturating_add(1);
    }

    pub(in super::super) fn clear(&mut self) {
        self.buckets.clear();
        self.nodes.clear();
        self.free.clear();
        self.head = EMPTY;
        self.tail = EMPTY;
        self.len = 0;
        self.total_vals = 0;
    }

    #[cfg(test)]
    pub(in super::super) const fn held(&self) -> usize {
        self.len
    }

    pub(in super::super) const fn size(&self) -> usize {
        self.total_vals
            .saturating_mul(core::mem::size_of::<Val>())
            .saturating_add(
                self.nodes
                    .len()
                    .saturating_mul(core::mem::size_of::<CacheNode>()),
            )
            .saturating_add(
                self.buckets
                    .len()
                    .saturating_mul(core::mem::size_of::<u32>()),
            )
    }
}
