use alloc::vec;
use alloc::vec::Vec;

use super::super::super::value::Val;
use super::helpers_test::{store_into, target_far};

const MODEL_FAR_START: usize = 1 << 8;

const MODEL_FAR_PENDING: u32 = 1 << 31;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct ModelSlot {
    key_idx: usize,
    hash: u32,
    off: usize,
    len: usize,
    value: u32,
    pending: bool,
}

pub(super) struct FarModel {
    keys: Vec<(Vec<u32>, u32)>,
    slots: Vec<Option<ModelSlot>>,
    noted: Vec<usize>,
    pub(super) kept: alloc::collections::BTreeMap<usize, u32>,
    pub(super) pending: alloc::collections::BTreeMap<usize, u32>,
    words_len: usize,
    live_len: usize,
    words_cap: usize,
    mark: Option<usize>,
    kept_words: usize,
    pub(super) grows: usize,
    pub(super) wipes: usize,
    pub(super) pending_overflows: usize,
    pub(super) promotions: usize,
    pub(super) committed_evictions: usize,
    pub(super) pending_evictions: usize,
    pub(super) pending_skips: usize,
}

impl FarModel {
    pub(super) const fn new(keys: Vec<(Vec<u32>, u32)>, words_cap: usize) -> Self {
        Self {
            keys,
            slots: Vec::new(),
            noted: Vec::new(),
            kept: alloc::collections::BTreeMap::new(),
            pending: alloc::collections::BTreeMap::new(),
            words_len: 0,
            live_len: 0,
            words_cap,
            mark: None,
            kept_words: 0,
            grows: 0,
            wipes: 0,
            pending_overflows: 0,
            promotions: 0,
            committed_evictions: 0,
            pending_evictions: 0,
            pending_skips: 0,
        }
    }

    fn check_exact(&self, sf: &super::super::super::recall::SoftFar) {
        assert_eq!(
            self.kept.len().saturating_add(self.pending.len()),
            self.live_len
        );
        for (at, (key, hash)) in self.keys.iter().enumerate() {
            let got = sf.find(key, *hash);
            let want = self
                .kept
                .get(&at)
                .or_else(|| self.pending.get(&at))
                .copied()
                .map_or(Val::NONE, Val);
            assert_eq!(got, want, "exact mismatch key={at}");
        }
        assert_eq!(sf.slots.len(), self.slots.len());
        assert_eq!(sf.words.len(), self.words_len);
        assert_eq!(sf.len, self.live_len);
        assert_eq!(sf.held(), self.live_len);
        assert_eq!(sf.held_pending(), self.pending.len());
        assert_eq!(sf.noted.len(), self.noted.len());
        assert!(sf.slots.len() <= super::super::super::recall::FAR_CAP);
        assert!(sf.words.len() <= self.words_cap);
        assert_eq!(sf.buf.len(), 0);
    }

    fn check_kept_preserved(
        &self,
        sf: &super::super::super::recall::SoftFar,
        snapshot: &alloc::collections::BTreeMap<usize, u32>,
    ) {
        for (&at, &val) in snapshot {
            if let Some((key, hash)) = self.keys.get(at) {
                assert_eq!(
                    sf.find(key, *hash),
                    Val(val),
                    "committed key {at} unexpectedly lost or mutated"
                );
            }
        }
    }

    fn rehash(&self, next: usize) -> Option<(Vec<Option<ModelSlot>>, usize)> {
        use super::super::super::recall::FAR_PROBE;
        use super::super::super::table::index;

        let mut slots = vec![None; next];
        let mask = next.wrapping_sub(1);
        let window = next.min(FAR_PROBE);
        let mut live = 0_usize;
        for entry in &self.slots {
            let Some(slot) = *entry else {
                continue;
            };
            if slot.pending {
                continue;
            }
            let home = index(slot.hash) & mask;
            let at = (0..window)
                .map(|offset| home.wrapping_add(offset) & mask)
                .find(|&at| slots.get(at).is_some_and(Option::is_none))?;
            *slots.get_mut(at)? = Some(slot);
            live = live.saturating_add(1);
        }
        Some((slots, live))
    }

    fn grow(&mut self) -> bool {
        use super::super::super::recall::FAR_CAP;

        let mut next = if self.slots.is_empty() {
            MODEL_FAR_START
        } else {
            self.slots.len().saturating_mul(2)
        };
        while next <= FAR_CAP {
            if let Some((slots, live)) = self.rehash(next) {
                let dropped = live < self.live_len;
                self.slots = slots;
                self.live_len = live;
                self.noted.clear();
                self.pending.clear();
                self.grows = self.grows.saturating_add(1);
                return dropped;
            }
            next = next.saturating_mul(2);
        }
        false
    }

    fn wipe(&mut self) {
        self.slots.fill(None);
        self.words_len = 0;
        self.noted.clear();
        self.live_len = 0;
        self.mark = None;
        self.kept_words = 0;
        self.kept.clear();
        self.pending.clear();
        self.wipes = self.wipes.saturating_add(1);
    }

    fn predict_update(&mut self, slot_idx: usize, value: u32, pending: bool) -> bool {
        let Some(Some(entry)) = self.slots.get_mut(slot_idx) else {
            return false;
        };
        if pending && !entry.pending {
            return false;
        }
        let displaced = entry.value != 0 && value != 0 && entry.value != value;
        entry.value = value;
        let key_idx = entry.key_idx;
        let end = entry.off.saturating_add(entry.len);
        if pending {
            self.pending.insert(key_idx, value);
        } else {
            if entry.pending {
                entry.pending = false;
                self.pending.remove(&key_idx);
                self.promotions = self.promotions.saturating_add(1);
            }
            self.kept.insert(key_idx, value);
            self.kept_words = self.kept_words.max(end);
        }
        displaced
    }

    fn predict_insert(
        &mut self,
        target: usize,
        (at, hash, key_len): (usize, u32, usize),
        value: u32,
        pending: bool,
    ) -> bool {
        if u32::try_from(self.words_len).is_err() || u32::try_from(target).is_err() {
            return false;
        }
        let Some(slot) = self.slots.get_mut(target) else {
            return false;
        };
        let victim = *slot;
        let fresh = victim.is_none();
        if pending && victim.is_some_and(|v| !v.pending) {
            return false;
        }
        if let Some(evicted) = victim {
            if evicted.pending {
                self.pending.remove(&evicted.key_idx);
                self.pending_evictions = self.pending_evictions.saturating_add(1);
            } else {
                self.kept.remove(&evicted.key_idx);
                self.committed_evictions = self.committed_evictions.saturating_add(1);
            }
        }
        if pending && self.mark.is_none() {
            self.mark = Some(self.words_len);
        }
        let off = self.words_len;
        self.words_len = self.words_len.saturating_add(key_len);
        *slot = Some(ModelSlot {
            key_idx: at,
            hash,
            off,
            len: key_len,
            value,
            pending,
        });
        if fresh {
            self.live_len = self.live_len.saturating_add(1);
        }
        if pending {
            self.noted.push(target);
            self.pending.insert(at, value);
        } else {
            self.kept_words = self.kept_words.max(self.words_len);
            self.kept.insert(at, value);
        }
        !fresh
    }

    fn probe_window(
        &self,
        at: usize,
        hash: u32,
    ) -> (usize, Option<usize>, Option<usize>, Option<usize>) {
        use super::super::super::recall::FAR_PROBE;
        use super::super::super::table::index;

        let cap = self.slots.len();
        let mask = cap.wrapping_sub(1);
        let home = index(hash) & mask;
        let window = cap.min(FAR_PROBE);
        let target_key = self.keys.get(at).map(|(key, _)| key.as_slice());
        let mut free = None;
        let mut spare = None;
        for offset in 0..window {
            let slot_idx = home.wrapping_add(offset) & mask;
            match self.slots.get(slot_idx).copied().flatten() {
                None => {
                    free = free.or(Some(slot_idx));
                }
                Some(entry) => {
                    if entry.pending {
                        spare = spare.or(Some(slot_idx));
                    }
                    if entry.hash == hash
                        && self.keys.get(entry.key_idx).map(|(k, _)| k.as_slice()) == target_key
                    {
                        return (home, free, spare, Some(slot_idx));
                    }
                }
            }
        }
        (home, free, spare, None)
    }

    fn predict_store(&mut self, at: usize, value: u32, pending: bool, forbid_evict: bool) -> bool {
        use super::super::super::recall::FAR_CAP;

        if value == 0 {
            return false;
        }
        let Some((key_len, hash)) = self.keys.get(at).map(|(key, hash)| (key.len(), *hash)) else {
            return false;
        };
        let valid_len = u32::try_from(key_len)
            .is_ok_and(|len| len != 0 && len & MODEL_FAR_PENDING == 0 && key_len <= self.words_cap);
        if !valid_len {
            return false;
        }
        if !pending {
            self.mark = None;
        }
        let mut evicted = false;
        if self.words_len.saturating_add(key_len) > self.words_cap {
            if pending {
                self.pending_overflows = self.pending_overflows.saturating_add(1);
                return false;
            }
            evicted |= self.live_len != 0;
            self.wipe();
        }
        if self.slots.is_empty()
            || (self.slots.len() < FAR_CAP
                && self.live_len.saturating_mul(4) >= self.slots.len().saturating_mul(3))
        {
            evicted |= self.grow();
        }
        if self.slots.is_empty() {
            return evicted;
        }
        let (home, free, spare, matched) = self.probe_window(at, hash);
        if let Some(slot_idx) = matched {
            let displaced = self.predict_update(slot_idx, value, pending);
            return evicted || displaced;
        }
        let target = match (free, spare, pending) {
            (Some(slot_idx), _, _) | (None, Some(slot_idx), true) => slot_idx,
            (None, None, true) => {
                self.pending_skips = self.pending_skips.saturating_add(1);
                return evicted;
            }
            (None, _, false) => home,
        };
        if forbid_evict {
            assert!(
                self.slots.get(target).is_some_and(Option::is_none),
                "unexpected slot eviction while forbid_evict=true at target={target}"
            );
        }
        let displaced = self.predict_insert(target, (at, hash, key_len), value, pending);
        evicted || displaced
    }

    pub(super) fn apply_store(
        &mut self,
        sf: &mut super::super::super::recall::SoftFar,
        at: usize,
        value: u32,
        pending: bool,
        forbid_evict: bool,
    ) {
        let Some((key, hash)) = self.keys.get(at).cloned() else {
            return;
        };
        let pre_kept = self.kept.clone();
        let expected_evicted = self.predict_store(at, value, pending, forbid_evict);
        let got_evicted = store_into(sf, &key, hash, Val(value), pending);
        assert_eq!(
            got_evicted, expected_evicted,
            "evicted mismatch at={at} pending={pending}"
        );
        if pending {
            self.check_kept_preserved(sf, &pre_kept);
        }
        self.check_exact(sf);
    }

    pub(super) fn apply_rollback(
        &mut self,
        recall: &mut super::super::super::recall::Recall,
        deep: bool,
    ) {
        let pre_kept = self.kept.clone();
        let pre_evictions = recall.evictions;
        let had_legacy_noted = !deep && !self.noted.is_empty();
        for slot in self.noted.drain(..) {
            if let Some(entry) = self.slots.get_mut(slot)
                && entry.is_some_and(|e| e.pending)
            {
                if let Some(evicted) = entry.take() {
                    self.pending.remove(&evicted.key_idx);
                }
                self.live_len = self.live_len.saturating_sub(1);
            }
        }
        assert_eq!(self.pending.len(), 0);
        if let Some(mark) = self.mark.take()
            && self.kept_words <= mark
            && mark <= self.words_len
        {
            self.words_len = mark;
        }
        recall.forget_noted();
        assert_eq!(
            recall.evictions,
            pre_evictions.wrapping_add(u64::from(had_legacy_noted))
        );
        let sf = target_far(recall, deep);
        assert_eq!(sf.held_pending(), 0);
        assert_eq!(sf.noted.len(), 0);
        self.check_kept_preserved(sf, &pre_kept);
        self.check_exact(sf);
    }

    pub(super) fn apply_clear(
        &mut self,
        recall: &mut super::super::super::recall::Recall,
        deep: bool,
    ) {
        let pre_evictions = recall.evictions;
        if deep {
            self.slots.clear();
        } else {
            self.slots.fill(None);
        }
        self.words_len = 0;
        self.noted.clear();
        self.live_len = 0;
        self.mark = None;
        self.kept_words = 0;
        self.kept.clear();
        self.pending.clear();
        recall.clear();
        assert_eq!(recall.evictions, pre_evictions.wrapping_add(1));
        assert_eq!(recall.held(), 0);
        let sf = target_far(recall, deep);
        assert!(sf.words.capacity() <= sf.words_kept());
        assert!(sf.buf.capacity() <= sf.buf_kept());
        if deep {
            assert_eq!(sf.slots.capacity(), 0);
            assert_eq!(sf.words.capacity(), 0);
            assert_eq!(sf.buf.capacity(), 0);
        }
        self.check_exact(sf);
    }
}
