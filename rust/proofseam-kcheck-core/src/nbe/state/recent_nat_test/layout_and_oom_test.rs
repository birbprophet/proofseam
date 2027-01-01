use alloc::vec::Vec;
use core::mem::{align_of, size_of};

use super::super::super::library::Library;
use super::super::super::table::Val;
use super::super::super::tables::Tables;
use super::super::{Core, MAX_RECENT_LIMBS, MOST_SPARED, RecentNatCache, RecentNatInner, Switches};
use super::{big_nat, check_invariants};
use crate::limits::Limits;
use crate::nat::Nat;

#[test]
fn layout_preserves_core_and_cache_sizes() {
    assert_eq!(size_of::<RecentNatCache>(), size_of::<Vec<(Val, Nat)>>());
    assert_eq!(align_of::<RecentNatCache>(), align_of::<Vec<(Val, Nat)>>());
    #[cfg(target_pointer_width = "64")]
    assert_eq!(size_of::<RecentNatCache>(), 24);
    #[cfg(target_pointer_width = "64")]
    assert_eq!(align_of::<RecentNatCache>(), 8);
    #[cfg(target_pointer_width = "32")]
    assert_eq!(size_of::<RecentNatCache>(), 12);
    #[cfg(target_pointer_width = "32")]
    assert_eq!(align_of::<RecentNatCache>(), 4);

    let tables = Tables::new(Limits::DEFAULT, Limits::DEFAULT.max_nodes);
    let library = Library::new(Vec::new());
    for switches in [Switches::ALL, Switches::NONE] {
        let core = Core::new(&tables, &library, Limits::DEFAULT, switches, true, None);
        assert_eq!(core.caches.recent.len(), 0);
        assert_eq!(core.caches.recent.size(), 0);
        assert_eq!(core.caches.tables_size(), 0);
    }
}

#[test]
fn switches_none_allocates_zero_and_skips_caching() {
    let tables = Tables::new(Limits::DEFAULT, Limits::DEFAULT.max_nodes);
    let library = Library::new(Vec::new());
    let mut core = Core::new(
        &tables,
        &library,
        Limits::DEFAULT,
        Switches::NONE,
        true,
        None,
    );
    let big = big_nat(65, 1);
    for id in 1_u32..32 {
        core.caches.remember(Val(id), &big);
    }
    assert_eq!(core.caches.recent.len(), 0);
    assert_eq!(core.caches.recent.size(), 0);
    assert_eq!(core.caches.tables_size(), 0);
    assert!(core.caches.recent(Val(1)).is_none());
    assert!(core.caches.recent_owned(Val(1)).is_none());
}

#[test]
fn oversized_and_none_key_skip_without_allocating_or_evicting() {
    let mut cache = RecentNatCache::new();
    let oversized = big_nat(MAX_RECENT_LIMBS.saturating_add(1), 7);
    cache.insert(Val(1), &oversized);
    assert!(cache.inner.is_none());
    assert_eq!(cache.len(), 0);
    assert_eq!(cache.size(), 0);

    let live = big_nat(65, 2);
    cache.insert(Val::NONE, &live);
    assert!(cache.inner.is_none());
    assert_eq!(cache.len(), 0);
    assert_eq!(cache.size(), 0);

    cache.insert(Val(42), &live);
    check_invariants(&cache);
    assert_eq!(cache.len(), 1);
    let size_before = cache.size();

    cache.insert(Val(99), &oversized);
    cache.insert(Val::NONE, &live);
    check_invariants(&cache);
    assert_eq!(cache.len(), 1);
    assert_eq!(cache.size(), size_before);
    assert_eq!(cache.get(Val(42)), Some(&live));
    assert_eq!(cache.get(Val(99)), None);
}

fn entry_recent(cache: &RecentNatCache, at: Val) -> Option<bool> {
    let [inner] = cache.inner.as_deref()?;
    let slot = inner.find_slot(at)?;
    Some(inner.entries.get(slot)?.recent)
}

#[test]
fn limb_cap_retire_accounting_and_forget_numbers() {
    let tables = Tables::new(Limits::DEFAULT, Limits::DEFAULT.max_nodes);
    let library = Library::new(Vec::new());
    let mut core = Core::new(
        &tables,
        &library,
        Limits::DEFAULT,
        Switches::ALL,
        true,
        None,
    );
    let chunk_limbs = 1_usize << 17;
    for id in 1_u32..=12 {
        let value = big_nat(chunk_limbs, u64::from(id));
        core.caches.remember(Val(id), &value);
        check_invariants(&core.caches.recent);
    }
    assert_eq!(core.caches.recent.len(), 8);
    assert_eq!(core.caches.recent.limbs, MAX_RECENT_LIMBS);
    let recent_bytes = core.caches.recent.size();
    assert!(recent_bytes > MOST_SPARED);
    assert_eq!(core.caches.tables_size(), recent_bytes);
    assert!(core.retire().is_none());

    let mut clear_core = Core::new(
        &tables,
        &library,
        Limits::DEFAULT,
        Switches::ALL,
        true,
        None,
    );
    for id in 1_u32..=10 {
        clear_core
            .caches
            .remember(Val(id), &big_nat(chunk_limbs, u64::from(id)));
    }
    let before_clear = clear_core.caches.recent.size();
    assert!(before_clear > MOST_SPARED);
    clear_core.caches.forget_numbers();
    check_invariants(&clear_core.caches.recent);
    assert_eq!(clear_core.caches.recent.len(), 0);
    assert_eq!(clear_core.caches.recent.limbs, 0);
    assert!(clear_core.caches.recent.size() < before_clear);
    assert_eq!(
        clear_core.caches.tables_size(),
        clear_core.caches.recent.size()
    );
    assert!(clear_core.retire().is_some());
}

fn check_over_reservation_and_hit_oom(sample: &Nat) {
    for over_kind in 0_u8..2 {
        let mut cache = RecentNatCache::new();
        let inserted = cache.insert_with(
            Val(1),
            sample,
            |v, n| {
                let want = if over_kind == 0 {
                    n.saturating_add(1)
                } else {
                    n
                };
                v.try_reserve_exact(want).ok()
            },
            |v, n| {
                let want = if over_kind == 1 {
                    n.saturating_add(1)
                } else {
                    n
                };
                v.try_reserve_exact(want).ok()
            },
            |v, n| v.try_reserve_exact(n).ok(),
            |v, n| v.try_reserve_exact(n).ok(),
        );
        assert!(!inserted);
        assert!(cache.inner.is_none());
        assert_eq!(cache.len(), 0);
        assert_eq!(cache.size(), 0);

        let direct = RecentNatInner::try_new_with(
            &mut |v, n| {
                let want = if over_kind == 0 {
                    n.saturating_add(1)
                } else {
                    n
                };
                v.try_reserve_exact(want).ok()
            },
            &mut |v, n| {
                let want = if over_kind == 1 {
                    n.saturating_add(1)
                } else {
                    n
                };
                v.try_reserve_exact(want).ok()
            },
            &mut |v, n| v.try_reserve_exact(n).ok(),
        );
        assert!(direct.is_none());
    }

    let tables = Tables::new(Limits::DEFAULT, Limits::DEFAULT.max_nodes);
    let library = Library::new(Vec::new());
    let mut core = Core::new(
        &tables,
        &library,
        Limits::DEFAULT,
        Switches::ALL,
        true,
        None,
    );
    core.caches.remember(Val(7), sample);
    check_invariants(&core.caches.recent);
    let size_before_hit_oom = core.caches.recent.size();
    assert!(core.caches.recent_owned_with(Val(7), |_, _| None).is_none());
    assert!(
        core.caches
            .recent_owned_with(Val(7), |v, n| v.try_reserve_exact(n.saturating_sub(1)).ok())
            .is_none()
    );
    check_invariants(&core.caches.recent);
    assert_eq!(core.caches.recent.len(), 1);
    assert_eq!(core.caches.recent.size(), size_before_hit_oom);
    assert_eq!(entry_recent(&core.caches.recent, Val(7)), Some(false));
    let hit = core
        .caches
        .recent_owned_with(Val(7), |v, n| v.try_reserve_exact(n).ok());
    assert_eq!(hit, Some(sample.clone()));
    assert_eq!(entry_recent(&core.caches.recent, Val(7)), Some(true));
    assert_eq!(core.caches.recent_owned(Val(7)), Some(sample.clone()));
    assert_eq!(core.caches.recent_owned(Val(8)), None);
}

#[test]
fn oom_fallback_skips_cleanly_without_panicking_or_evicting() {
    let sample = big_nat(65, 3);
    for fail_kind in 0_u8..4 {
        let mut cache = RecentNatCache::new();
        let inserted = cache.insert_with(
            Val(1),
            &sample,
            |v, n| {
                (fail_kind != 0)
                    .then(|| v.try_reserve_exact(n).ok())
                    .flatten()
            },
            |v, n| {
                (fail_kind != 1)
                    .then(|| v.try_reserve_exact(n).ok())
                    .flatten()
            },
            |v, n| {
                (fail_kind != 2)
                    .then(|| v.try_reserve_exact(n).ok())
                    .flatten()
            },
            |v, n| {
                (fail_kind != 3)
                    .then(|| v.try_reserve_exact(n).ok())
                    .flatten()
            },
        );
        assert!(!inserted);
        assert!(cache.inner.is_none());
        assert_eq!(cache.len(), 0);
        assert_eq!(cache.size(), 0);
    }

    check_over_reservation_and_hit_oom(&sample);

    let mut cache = RecentNatCache::new();
    for id in 1_u32..=16 {
        let value = big_nat(65, u64::from(id));
        cache.insert(Val(id), &value);
    }
    check_invariants(&cache);
    assert_eq!(cache.len(), 16);
    let size_before = cache.size();

    let extra = big_nat(65, 99);
    let failed_limbs = cache.insert_with(
        Val(17),
        &extra,
        |v, n| v.try_reserve_exact(n).ok(),
        |v, n| v.try_reserve_exact(n).ok(),
        |v, n| v.try_reserve_exact(n).ok(),
        |_, _| None,
    );
    assert!(!failed_limbs);
    check_invariants(&cache);
    assert_eq!(cache.len(), 16);
    assert_eq!(cache.size(), size_before);

    let failed_entries = cache.insert_with(
        Val(17),
        &extra,
        |v, n| v.try_reserve_exact(n).ok(),
        |v, n| v.try_reserve_exact(n).ok(),
        |_, _| None,
        |v, n| v.try_reserve_exact(n).ok(),
    );
    assert!(!failed_entries);
    check_invariants(&cache);
    assert_eq!(cache.len(), 16);
    assert_eq!(cache.size(), size_before);
    for id in 1_u32..=16 {
        assert_eq!(cache.get(Val(id)), Some(&big_nat(65, u64::from(id))));
    }
    assert_eq!(cache.get(Val(17)), None);
}
