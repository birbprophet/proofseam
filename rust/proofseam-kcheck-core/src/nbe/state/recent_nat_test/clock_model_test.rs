use alloc::vec::Vec;

use super::super::super::table::Val;
use super::super::{MAX_RECENT_ENTRIES, MAX_RECENT_LIMBS, RecentNatCache};
use super::{big_nat, check_invariants};
use crate::nat::Nat;

struct ClockSlot {
    at: Val,
    value: Nat,
    limbs_cap: usize,
    recent: bool,
}

struct ClockModel {
    slots: Vec<Option<ClockSlot>>,
    free_head: Vec<usize>,
    clock: usize,
    len: usize,
    limbs: usize,
    limbs_cap_total: usize,
    evictions: usize,
    wraps: usize,
}

impl ClockModel {
    fn new() -> Self {
        Self {
            slots: Vec::new(),
            free_head: Vec::new(),
            clock: 0,
            len: 0,
            limbs: 0,
            limbs_cap_total: 0,
            evictions: 0,
            wraps: 0,
        }
    }

    fn find(&self, at: Val) -> Option<usize> {
        self.slots
            .iter()
            .position(|slot| matches!(slot, Some(entry) if entry.at == at))
    }

    fn get(&mut self, at: Val) -> Option<Nat> {
        let slot = self.find(at)?;
        let entry = self.slots.get_mut(slot)?.as_mut()?;
        entry.recent = true;
        Some(entry.value.clone())
    }

    fn evict_one(&mut self) -> bool {
        let total = self.slots.len();
        if self.len == 0 || total == 0 {
            return false;
        }
        let limit = total.saturating_mul(2);
        for _ in 0..limit {
            if self.clock >= total {
                self.clock = 0;
            }
            let slot = self.clock;
            self.clock = self.clock.wrapping_add(1);
            if self.clock >= total {
                self.clock = 0;
                self.wraps = self.wraps.saturating_add(1);
            }
            let Some(Some(entry)) = self.slots.get_mut(slot) else {
                continue;
            };
            if entry.recent {
                entry.recent = false;
                continue;
            }
            let entry_limbs = entry.value.as_limbs().len();
            let entry_cap = entry.limbs_cap;
            if let Some(cell) = self.slots.get_mut(slot) {
                *cell = None;
            }
            self.free_head.push(slot);
            self.len = self.len.saturating_sub(1);
            self.limbs = self.limbs.saturating_sub(entry_limbs);
            self.limbs_cap_total = self.limbs_cap_total.saturating_sub(entry_cap);
            self.evictions = self.evictions.saturating_add(1);
            return true;
        }
        false
    }

    fn insert(&mut self, at: Val, value: &Nat, cap: usize) {
        if let Some(slot) = self.find(at) {
            if let Some(Some(entry)) = self.slots.get_mut(slot) {
                entry.recent = true;
            }
            return;
        }
        let new_limbs = value.as_limbs().len();
        while self.len >= MAX_RECENT_ENTRIES
            || self.limbs.saturating_add(new_limbs) > MAX_RECENT_LIMBS
            || self.limbs_cap_total.saturating_add(cap) > MAX_RECENT_LIMBS
        {
            if !self.evict_one() {
                return;
            }
        }
        let entry = ClockSlot {
            at,
            value: value.clone(),
            limbs_cap: cap,
            recent: false,
        };
        if let Some(reused) = self.free_head.pop() {
            if let Some(cell) = self.slots.get_mut(reused) {
                *cell = Some(entry);
            }
        } else {
            self.slots.push(Some(entry));
        }
        self.len = self.len.saturating_add(1);
        self.limbs = self.limbs.saturating_add(new_limbs);
        self.limbs_cap_total = self.limbs_cap_total.saturating_add(cap);
    }

    fn assert_eq(&self, cache: &RecentNatCache) {
        assert_eq!(cache.len(), self.len);
        assert_eq!(cache.limbs, self.limbs);
        let Some([inner]) = cache.inner.as_deref() else {
            assert_eq!(self.len, 0);
            assert!(self.slots.is_empty());
            return;
        };
        assert_eq!(inner.clock, self.clock);
        assert_eq!(inner.limbs_cap_total, self.limbs_cap_total);
        assert_eq!(inner.entries.len(), self.slots.len());
        for (idx, (actual, expected)) in inner.entries.iter().zip(self.slots.iter()).enumerate() {
            match expected {
                None => {
                    assert_eq!(actual.at, Val::NONE, "slot {idx}");
                    assert_eq!(actual.limbs_cap, 0, "slot {idx}");
                    assert!(!actual.recent, "slot {idx}");
                }
                Some(want) => {
                    assert_eq!(actual.at, want.at, "slot {idx}");
                    assert_eq!(actual.value, want.value, "slot {idx}");
                    assert_eq!(actual.limbs_cap, want.limbs_cap, "slot {idx}");
                    assert_eq!(actual.recent, want.recent, "slot {idx}");
                }
            }
        }
    }
}

fn exact_probe_cap(limbs: usize) -> usize {
    let mut probe = Vec::<u64>::new();
    let ok = probe.try_reserve_exact(limbs).is_ok();
    assert!(ok);
    probe.capacity()
}

fn run_seeded_clock_entry_model() {
    let mut model = ClockModel::new();
    let mut checked = RecentNatCache::new();
    for id in 1_u32..=u32::try_from(MAX_RECENT_ENTRIES).unwrap_or(0) {
        let val = Nat::from_u64(u64::from(id));
        checked.insert(Val(id), &val);
        model.insert(Val(id), &val, 0);
        model.assert_eq(&checked);
    }
    check_invariants(&checked);
    assert_eq!(model.evictions, 0);

    let mut seed = 0x517c_c1b7_2722_0a95_u64;
    let key_span = u64::try_from(MAX_RECENT_ENTRIES.saturating_mul(2)).unwrap_or(8192);
    for step in 0..24_000_u32 {
        seed = seed
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        let op = seed & 7;
        let key = u32::try_from(seed.wrapping_shr(16).checked_rem(key_span).unwrap_or(0))
            .unwrap_or(0)
            .saturating_add(1);
        match op {
            0..=3 => {
                let val = Nat::from_u64(u64::from(key));
                checked.insert(Val(key), &val);
                model.insert(Val(key), &val, 0);
            }
            4 | 5 => {
                let got = checked.get(Val(key)).cloned();
                let want = model.get(Val(key));
                assert_eq!(got, want);
            }
            _ => {
                let got = checked.get_owned(Val(key));
                let want = model.get(Val(key));
                assert_eq!(got, want);
            }
        }
        model.assert_eq(&checked);
        if step.trailing_zeros() >= 10 {
            check_invariants(&checked);
        }
    }
    check_invariants(&checked);
    model.assert_eq(&checked);
    assert!(model.evictions > MAX_RECENT_ENTRIES);
    assert!(model.wraps >= 2);
}

fn run_seeded_clock_limb_model() {
    let small_chunk = 1_usize << 14;
    let mid_chunk = 1_usize << 15;
    let large_chunk = 1_usize << 16;
    let sizes = [small_chunk, mid_chunk, large_chunk];
    let caps = [
        exact_probe_cap(small_chunk),
        exact_probe_cap(mid_chunk),
        exact_probe_cap(large_chunk),
    ];
    let mut limb_model = ClockModel::new();
    let mut limb_cache = RecentNatCache::new();
    for id in 1_u32..=32 {
        let val = big_nat(mid_chunk, u64::from(id));
        limb_cache.insert(Val(id), &val);
        limb_model.insert(Val(id), &val, caps[1]);
        limb_model.assert_eq(&limb_cache);
    }
    check_invariants(&limb_cache);
    assert_eq!(limb_model.limbs, MAX_RECENT_LIMBS);
    assert_eq!(limb_model.evictions, 0);

    let mut limb_seed = 0x243f_6a88_85a3_08d3_u64;
    for step in 0..240_u32 {
        limb_seed = limb_seed
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        let op = limb_seed & 3;
        let key = u32::try_from(limb_seed.wrapping_shr(16) % 96)
            .unwrap_or(0)
            .saturating_add(1);
        let size_idx = usize::try_from(limb_seed.wrapping_shr(32) % 3).unwrap_or(0);
        let chunk = sizes.get(size_idx).copied().unwrap_or(mid_chunk);
        let cap = caps.get(size_idx).copied().unwrap_or(caps[1]);
        match op {
            0 | 1 => {
                let val = big_nat(chunk, u64::from(key));
                limb_cache.insert(Val(key), &val);
                limb_model.insert(Val(key), &val, cap);
            }
            2 => {
                let got = limb_cache.get(Val(key)).cloned();
                let want = limb_model.get(Val(key));
                assert_eq!(got, want);
            }
            _ => {
                let got = limb_cache.get_owned(Val(key));
                let want = limb_model.get(Val(key));
                assert_eq!(got, want);
            }
        }
        limb_model.assert_eq(&limb_cache);
        if step.trailing_zeros() >= 4 {
            check_invariants(&limb_cache);
        }
    }
    check_invariants(&limb_cache);
    limb_model.assert_eq(&limb_cache);
    assert!(limb_model.evictions > 0);
    assert!(limb_model.wraps >= 2);
}

#[test]
fn clock_promotes_on_get_and_duplicate_insert_and_preserves_buckets() {
    let mut cache = RecentNatCache::new();
    for id in 1_u32..=u32::try_from(MAX_RECENT_ENTRIES).unwrap_or(0) {
        let value = Nat::from_u64(u64::from(id));
        cache.insert(Val(id), &value);
    }
    check_invariants(&cache);
    assert_eq!(cache.len(), MAX_RECENT_ENTRIES);

    assert_eq!(cache.get(Val(1)), Some(&Nat::from_u64(1)));
    assert_eq!(cache.get(Val(513)), Some(&Nat::from_u64(513)));
    cache.insert(Val(2), &Nat::from_u64(2));
    cache.insert(Val(1025), &Nat::from_u64(1025));

    let extra_start = u32::try_from(MAX_RECENT_ENTRIES)
        .unwrap_or(0)
        .saturating_add(1);
    let extra_end = extra_start.saturating_add(128);
    for id in extra_start..extra_end {
        let value = Nat::from_u64(u64::from(id));
        cache.insert(Val(id), &value);
    }
    check_invariants(&cache);
    assert_eq!(cache.len(), MAX_RECENT_ENTRIES);
    assert_eq!(cache.get(Val(1)), Some(&Nat::from_u64(1)));
    assert_eq!(cache.get(Val(2)), Some(&Nat::from_u64(2)));
    assert_eq!(cache.get(Val(513)), Some(&Nat::from_u64(513)));
    assert_eq!(cache.get(Val(1025)), Some(&Nat::from_u64(1025)));
    assert_eq!(cache.get(Val(3)), None);
    assert_eq!(cache.get(Val(4)), None);

    run_seeded_clock_entry_model();
    run_seeded_clock_limb_model();
}
