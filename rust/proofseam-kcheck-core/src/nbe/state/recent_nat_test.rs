use alloc::collections::VecDeque;
use alloc::format;
use alloc::vec;
use alloc::vec::Vec;
use core::mem::{align_of, size_of};

use super::super::fail::{Code, Fail};
use super::super::library::Library;
use super::super::model::script::{LIMITS, Made, Script, Session, Setup};
use super::super::table::Val;
use super::super::tables::Tables;
use super::super::term::TermId;
use super::super::value::Scope;
use super::{
    Core, MAX_RECENT_ENTRIES, MAX_RECENT_LIMBS, MOST_SPARED, NONE_ENTRY, RECENT_BUCKETS,
    RecentNatCache, RecentNatEntry, RecentNatInner, Switches,
};
use crate::expr::{ExportId, ExportNode};
use crate::limits::Limits;
use crate::nat::Nat;

const ARITHMETIC: &str = include_str!("../model/arithmetic.tape");
const FAMILIES: &str = include_str!("../model/families.tape");
const TOP: Scope = Scope::empty();
const DISTRACTORS: usize = 16;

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

fn find_node_cliff(script: &Script, depth: usize, switches: Switches, upper: u32) -> u32 {
    let mut lo = 1_u32;
    let mut hi = upper;
    while lo < hi {
        let mid = lo.saturating_add(hi.saturating_sub(lo).wrapping_shr(1));
        let limits = Limits {
            max_nodes: mid,
            ..LIMITS
        };
        let res = match eval_dag_with(script, depth, switches, limits, None) {
            Ok((inner, _, _, _)) => inner,
            Err(_) => Err(Fail::Nodes.into()),
        };
        if res == Ok(true) {
            hi = mid;
        } else {
            lo = mid.saturating_add(1);
        }
    }
    lo
}

fn find_depth_cliff(script: &Script, depth: usize, switches: Switches, upper: u32) -> Made<u32> {
    let mut lo = 1_u32;
    let mut hi = upper;
    while lo < hi {
        let mid = lo.saturating_add(hi.saturating_sub(lo).wrapping_shr(1));
        let limits = Limits {
            max_depth: mid,
            ..LIMITS
        };
        let (res, _, _, _) = eval_dag_with(script, depth, switches, limits, None)?;
        if res == Ok(true) {
            hi = mid;
        } else {
            lo = mid.saturating_add(1);
        }
    }
    Ok(lo)
}

fn build_script() -> Made<Script> {
    Script::parse(&[FAMILIES, ARITHMETIC].concat())
}

fn open_session(script: &Script, switches: Switches, limits: Limits) -> Made<Session> {
    let setup = Setup {
        switches,
        limits,
        ..Setup::PLAIN
    };
    let mut session = Session::open(script, setup).map_err(|e| format!("{e:?}"))?;
    session.run(script).map_err(|e| format!("{e:?}"))?;
    Ok(session)
}

fn push_nat(session: &mut Session, value: Nat) -> Made<ExportId> {
    let lit = session
        .own
        .store
        .intern_nat(value)
        .ok_or("intern_nat failed")?;
    session
        .own
        .store
        .push_export(ExportNode::Lit(lit))
        .ok_or_else(|| "push_export failed".into())
}

fn push_const(session: &mut Session, name: &str) -> Made<ExportId> {
    let id = session
        .own
        .store
        .names
        .lookup(name)
        .ok_or_else(|| format!("missing constant {name}"))?;
    let levels = session
        .own
        .store
        .intern_levels(&[])
        .ok_or("intern_levels failed")?;
    session
        .own
        .store
        .push_export(ExportNode::Const(id, levels))
        .ok_or_else(|| "push_export failed".into())
}

fn push_app(session: &mut Session, f: ExportId, x: ExportId) -> Made<ExportId> {
    session
        .own
        .store
        .push_export(ExportNode::App(f, x))
        .ok_or_else(|| "push_export failed".into())
}

fn push_add(session: &mut Session, add_fn: ExportId, a: ExportId, b: ExportId) -> Made<ExportId> {
    let partial = push_app(session, add_fn, a)?;
    push_app(session, partial, b)
}

fn resolve_term(session: &Session, id: ExportId) -> Made<TermId> {
    let expr = session
        .own
        .store
        .resolve_export(id)
        .ok_or("resolve_export failed")?;
    Ok(TermId(expr.0))
}

fn build_large_nat_dag(session: &mut Session, depth: usize) -> Made<(ExportId, Nat, ExportId)> {
    let add_fn = push_const(session, "Nat.add")?;
    let base_val = Nat::ONE.shl(4096).add(&Nat::ONE);
    let base_term = push_nat(session, base_val.clone())?;
    let mut cur_term = base_term;
    let mut cur_val = base_val.clone();
    for level in 0..depth {
        let mut mask_term: Option<ExportId> = None;
        let mut mask_val = Nat::ZERO;
        for idx in 0..DISTRACTORS {
            let offset_u64 = u64::try_from(
                level
                    .saturating_mul(17)
                    .saturating_add(idx)
                    .saturating_add(1),
            )
            .unwrap_or(1);
            let offset_term = push_nat(session, Nat::from_u64(offset_u64))?;
            let d_term = push_add(session, add_fn, base_term, offset_term)?;
            let d_val = base_val.add(&Nat::from_u64(offset_u64));
            match mask_term {
                None => {
                    mask_term = Some(d_term);
                    mask_val = d_val;
                }
                Some(prev_term) => {
                    mask_term = Some(push_add(session, add_fn, prev_term, d_term)?);
                    mask_val = mask_val.add(&d_val);
                }
            }
        }
        let mask_term = mask_term.ok_or("missing distractor chain")?;
        let left_term = push_add(session, add_fn, cur_term, mask_term)?;
        cur_term = push_add(session, add_fn, left_term, cur_term)?;
        cur_val = cur_val.add(&mask_val).add(&cur_val);
    }
    let expected_term = push_nat(session, cur_val.clone())?;
    Ok((cur_term, cur_val, expected_term))
}

fn eval_dag_with(
    script: &Script,
    depth: usize,
    switches: Switches,
    limits: Limits,
    expected_override: Option<Nat>,
) -> Made<(Result<bool, Code>, u64, usize, usize)> {
    let mut session = open_session(script, switches, limits)?;
    let (dag_export, dag_val, expected_export) = build_large_nat_dag(&mut session, depth)?;
    let target_export = match expected_override {
        Some(other) => push_nat(&mut session, other)?,
        None => expected_export,
    };
    let dag_term = resolve_term(&session, dag_export)?;
    let target_term = resolve_term(&session, target_export)?;
    let mut out: Option<(Result<bool, Code>, u64, usize, usize)> = None;
    let own = &mut session.own.store;
    session
        .checker
        .inside(own, |core| {
            let result = (|| -> Result<bool, Code> {
                let lhs = core.eval(dag_term, &TOP)?;
                let rhs = core.eval(target_term, &TOP)?;
                core.conv(lhs, rhs)
            })();
            out = Some((
                result,
                core.steps,
                core.caches.recent.len(),
                core.caches.recent.size(),
            ));
        })
        .map_err(|e| format!("{e:?}"))?;
    let (result, steps, recent_len, recent_bytes) = out.ok_or("missing inside output")?;
    let _ = dag_val;
    Ok((result, steps, recent_len, recent_bytes))
}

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

    let mut model: VecDeque<(u32, bool)> = VecDeque::new();
    let mut checked = RecentNatCache::new();
    let mut seed = 0x517c_c1b7_2722_0a95_u64;
    for step in 0..4500_u32 {
        seed = seed
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        let op = seed & 3;
        let key = u32::try_from(seed.wrapping_shr(16) & 0x1fff)
            .unwrap_or(0)
            .saturating_add(1);
        if op == 0 {
            let val = Nat::from_u64(u64::from(key));
            checked.insert(Val(key), &val);
            if let Some(item) = model.iter_mut().find(|(k, _)| *k == key) {
                item.1 = true;
            } else {
                while model.len() >= MAX_RECENT_ENTRIES {
                    if let Some((k, recent)) = model.pop_front() {
                        if recent {
                            model.push_back((k, false));
                        } else {
                            break;
                        }
                    }
                }
                model.push_back((key, false));
            }
        } else {
            let hit = checked.get(Val(key)).is_some();
            if let Some(item) = model.iter_mut().find(|(k, _)| *k == key) {
                assert!(hit);
                item.1 = true;
            } else {
                assert!(!hit);
            }
        }
        if step.trailing_zeros() >= 8 {
            check_invariants(&checked);
            assert_eq!(checked.len(), model.len());
        }
    }
    check_invariants(&checked);
    assert_eq!(checked.len(), model.len());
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

fn find_step_cliff(script: &Script, depth: usize, switches: Switches, upper: u64) -> Made<u64> {
    let mut lo = 1_u64;
    let mut hi = upper;
    while lo < hi {
        let mid = lo.saturating_add(hi.saturating_sub(lo).wrapping_shr(1));
        let limits = Limits {
            max_steps: mid,
            ..LIMITS
        };
        let (res, _, _, _) = eval_dag_with(script, depth, switches, limits, None)?;
        if res == Ok(true) {
            hi = mid;
        } else {
            lo = mid.saturating_add(1);
        }
    }
    Ok(lo)
}

#[test]
fn large_nat_shared_dag_d19_d20_and_tamper_fail_closed() -> Made<()> {
    let script = build_script()?;
    let (res19, steps19, len19, bytes19) = eval_dag_with(&script, 19, Switches::ALL, LIMITS, None)?;
    assert_eq!(res19, Ok(true));
    assert!(len19 > 16);
    assert!(bytes19 > 0);
    assert!(steps19 < 1_000_000, "d19 steps={steps19}");

    let (res20, steps20, len20, bytes20) = eval_dag_with(&script, 20, Switches::ALL, LIMITS, None)?;
    assert_eq!(res20, Ok(true));
    assert!(len20 > 16);
    assert!(bytes20 > 0);
    assert!(steps20 < 1_000_000, "d20 steps={steps20}");

    let mut tamper_session = open_session(&script, Switches::ALL, LIMITS)?;
    let (_, expected19, _) = build_large_nat_dag(&mut tamper_session, 19)?;
    let (tamper_res, _, _, _) = eval_dag_with(
        &script,
        19,
        Switches::ALL,
        LIMITS,
        Some(expected19.add(&Nat::ONE)),
    )?;
    assert_eq!(tamper_res, Ok(false));

    let (none_res8, none_steps8, none_len8, none_bytes8) =
        eval_dag_with(&script, 8, Switches::NONE, LIMITS, None)?;
    let (all_res8, all_steps8, all_len8, all_bytes8) =
        eval_dag_with(&script, 8, Switches::ALL, LIMITS, None)?;
    assert_eq!(none_res8, Ok(true));
    assert_eq!(all_res8, Ok(true));
    assert_eq!(none_len8, 0);
    assert_eq!(none_bytes8, 0);
    assert!(all_len8 > 16);
    assert!(all_bytes8 > 0);
    assert!(all_steps8 < none_steps8);

    let none_cliff = find_step_cliff(&script, 8, Switches::NONE, none_steps8.saturating_add(1))?;
    let all_cliff = find_step_cliff(&script, 8, Switches::ALL, all_steps8.saturating_add(1))?;
    assert!(all_cliff <= none_cliff);

    let none_node_cliff = find_node_cliff(&script, 8, Switches::NONE, LIMITS.max_nodes);
    let all_node_cliff = find_node_cliff(&script, 8, Switches::ALL, LIMITS.max_nodes);
    assert!(all_node_cliff <= none_node_cliff);

    let none_depth_cliff = find_depth_cliff(&script, 8, Switches::NONE, LIMITS.max_depth)?;
    let all_depth_cliff = find_depth_cliff(&script, 8, Switches::ALL, LIMITS.max_depth)?;
    assert!(all_depth_cliff <= none_depth_cliff);

    let (none_err19, _, none_len19, none_bytes19) = eval_dag_with(
        &script,
        19,
        Switches::NONE,
        Limits {
            max_steps: steps19.saturating_mul(2),
            ..LIMITS
        },
        None,
    )?;
    assert_eq!(none_err19, Err(Code::STEPS));
    assert_eq!(none_len19, 0);
    assert_eq!(none_bytes19, 0);
    Ok(())
}
