mod clock_model_test;
mod dag_cliffs_test;
mod layout_and_oom_test;

use alloc::vec;
use core::mem::size_of;

use super::super::table::Val;
use super::super::value::Scope;
use super::{
    MAX_RECENT_ENTRIES, MAX_RECENT_LIMBS, NONE_ENTRY, RECENT_BUCKETS, RecentNatCache,
    RecentNatEntry, RecentNatInner,
};
use crate::nat::Nat;

const ARITHMETIC: &str = include_str!("../model/arithmetic.tape");

const FAMILIES: &str = include_str!("../model/families.tape");

const TOP: Scope = Scope::empty();

fn big_nat(limbs: usize, tag: u64) -> Nat {
    let mut data = vec![tag.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1; limbs];
    if let Some(top) = data.last_mut() {
        *top = tag.wrapping_add(1) | 1;
    }
    Nat::from_limbs(data)
}

fn check_invariants(cache: &RecentNatCache) {
    let Some([inner]) = cache.inner.as_deref() else {
        assert_eq!(cache.len, 0);
        assert_eq!(cache.limbs, 0);
        assert_eq!(cache.size(), 0);
        return;
    };
    assert_eq!(inner.buckets.len(), RECENT_BUCKETS);
    let mut seen = vec![false; inner.entries.len()];
    let mut chain_live = 0_usize;
    for (bucket_idx, &head) in inner.buckets.iter().enumerate() {
        let mut cur = head;
        let mut prev = NONE_ENTRY;
        let mut steps = 0_usize;
        while cur != NONE_ENTRY {
            steps = steps.saturating_add(1);
            assert!(steps <= inner.entries.len());
            let slot = usize::try_from(cur).unwrap_or(usize::MAX);
            assert!(inner.entries.get(slot).is_some());
            let Some(entry) = inner.entries.get(slot) else {
                return;
            };
            assert_ne!(entry.at, Val::NONE);
            assert_eq!(entry.prev, prev);
            assert_eq!(RecentNatInner::bucket(entry.at), bucket_idx);
            assert!(seen.get(slot).is_some());
            let Some(flag) = seen.get_mut(slot) else {
                return;
            };
            assert!(!*flag);
            *flag = true;
            chain_live = chain_live.saturating_add(1);
            prev = cur;
            cur = entry.next;
        }
    }
    let mut free_seen = vec![false; inner.entries.len()];
    let mut cur_free = inner.free_head;
    let mut free_count = 0_usize;
    while cur_free != NONE_ENTRY {
        free_count = free_count.saturating_add(1);
        assert!(free_count <= inner.entries.len());
        let slot = usize::try_from(cur_free).unwrap_or(usize::MAX);
        assert!(inner.entries.get(slot).is_some());
        let Some(entry) = inner.entries.get(slot) else {
            return;
        };
        assert_eq!(entry.at, Val::NONE);
        assert_eq!(entry.limbs_cap, 0);
        assert!(free_seen.get(slot).is_some());
        let Some(flag) = free_seen.get_mut(slot) else {
            return;
        };
        assert!(!*flag);
        *flag = true;
        cur_free = entry.next;
    }
    let mut scan_live = 0_usize;
    let mut scan_limbs = 0_usize;
    let mut scan_cap = 0_usize;
    for (idx, entry) in inner.entries.iter().enumerate() {
        if entry.at == Val::NONE {
            assert_eq!(seen.get(idx).copied(), Some(false));
            assert_eq!(free_seen.get(idx).copied(), Some(true));
        } else {
            assert_eq!(seen.get(idx).copied(), Some(true));
            assert_eq!(free_seen.get(idx).copied(), Some(false));
            scan_live = scan_live.saturating_add(1);
            scan_limbs = scan_limbs.saturating_add(entry.value.as_limbs().len());
            scan_cap = scan_cap.saturating_add(entry.limbs_cap);
        }
    }
    assert_eq!(chain_live, scan_live);
    assert_eq!(cache.len, scan_live);
    assert_eq!(cache.limbs, scan_limbs);
    assert_eq!(inner.limbs_cap_total, scan_cap);
    assert!(cache.len <= MAX_RECENT_ENTRIES);
    assert!(cache.limbs <= MAX_RECENT_LIMBS);
    assert!(inner.limbs_cap_total <= MAX_RECENT_LIMBS);
    let expected_bytes = size_of::<RecentNatInner>()
        .saturating_add(inner.buckets.len().saturating_mul(size_of::<u32>()))
        .saturating_add(
            inner
                .entries
                .capacity()
                .saturating_mul(size_of::<RecentNatEntry>()),
        )
        .saturating_add(inner.limbs_cap_total.saturating_mul(size_of::<u64>()));
    assert_eq!(cache.size(), expected_bytes);
}
