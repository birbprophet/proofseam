use alloc::format;
use alloc::vec::Vec;

use super::{TelCache, try_push_pair_with, try_push_with};
use crate::nbe::fail::{Code, Fail};
use crate::nbe::model::script::{Made, Script, Session, Setup};
use crate::nbe::value::Val;

#[test]
fn try_push_and_pair_refuse_atomically_on_oom() {
    let mut args: Vec<Val> = Vec::new();
    assert_eq!(
        try_push_with(&mut args, Val(1), |_, _| false),
        Err(Code::from(Fail::Nodes))
    );
    assert_eq!(args.len(), 0);
    assert_eq!(
        try_push_with(&mut args, Val(1), |buf, n| buf.try_reserve_exact(n).is_ok()),
        Ok(())
    );
    assert_eq!(args.as_slice(), &[Val(1)]);

    let mut domains: Vec<Val> = Vec::new();
    let mut vars: Vec<Val> = Vec::new();
    let mut calls = 0_usize;
    assert!(!try_push_pair_with(
        &mut domains,
        Val(10),
        &mut vars,
        Val(20),
        |buf, n| {
            calls = calls.saturating_add(1);
            calls == 1 && buf.try_reserve_exact(n).is_ok()
        }
    ));
    assert_eq!(domains.len(), 0);
    assert_eq!(vars.len(), 0);

    let mut domains2: Vec<Val> = Vec::new();
    let mut vars2: Vec<Val> = Vec::new();
    assert!(try_push_pair_with(
        &mut domains2,
        Val(10),
        &mut vars2,
        Val(20),
        |buf, n| buf.try_reserve_exact(n).is_ok()
    ));
    assert_eq!(domains2.as_slice(), &[Val(10)]);
    assert_eq!(vars2.as_slice(), &[Val(20)]);
    assert!(!try_push_pair_with(
        &mut domains2,
        Val(30),
        &mut vars2,
        Val(40),
        |_, _| false
    ));
    assert_eq!(domains2.as_slice(), &[Val(10)]);
    assert_eq!(vars2.as_slice(), &[Val(20)]);
}

fn assert_tel_cache_empty(cache: &TelCache) {
    assert_eq!(cache.slots.len(), 0);
    assert_eq!(cache.pool.len(), 0);
    assert_eq!(cache.held(), 0);
    assert_eq!(cache.size(), 0);
}

#[test]
fn cold_and_warm_tel_cache_oom_preserves_invariants_and_allows_checks() -> Made<()> {
    let script = Script::parse(
        "(axiom A () Type) (axiom a () A) (axiom f () (-> A A)) (axiom g () (-> A A A)) (def result () A (f a))",
    )?;
    let mut session = Session::open(&script, Setup::PLAIN).map_err(|e| format!("{e:?}"))?;
    session.run(&script).map_err(|e| format!("{e:?}"))?;
    let mut outcome: Made<()> = Ok(());
    session
        .checker
        .inside(&mut session.own.store, |core| {
            outcome = (|| -> Made<()> {
                let f_name = core.names.lookup("f").ok_or("missing f")?;
                let g_name = core.names.lookup("g").ok_or("missing g")?;
                let f_ty = core.constant(f_name).ok_or("missing f const")?.ty;
                let g_ty = core.constant(g_name).ok_or("missing g const")?.ty;
                let terms = &core.heap.terms;
                let ok_pool = |pool: &mut Vec<_>, n| pool.try_reserve_exact(n).is_ok();
                let ok_slots = |slots: &mut Vec<_>, n| slots.try_reserve_exact(n).is_ok();

                let mut cache = TelCache::new();
                assert_eq!(
                    cache.ensure_with_arity_with(
                        terms,
                        f_name,
                        f_ty,
                        1,
                        0,
                        (ok_pool, |_, _| false),
                    ),
                    None
                );
                assert_tel_cache_empty(&cache);
                assert_eq!(
                    cache.ensure_with_arity_with(
                        terms,
                        f_name,
                        f_ty,
                        1,
                        0,
                        (|_, _| false, ok_slots),
                    ),
                    None
                );
                assert_tel_cache_empty(&cache);

                let g_one = cache
                    .ensure_with_arity_with(terms, g_name, g_ty, 1, 0, (ok_pool, ok_slots))
                    .ok_or("expected initial g span")?;
                let pool_before = cache.pool.len();
                let held_before = cache.held();
                assert_eq!(g_one.len, 1);

                let g_tail_refused = cache.ensure_with_arity_with(
                    terms,
                    g_name,
                    g_ty,
                    2,
                    0,
                    (|_, _| false, ok_slots),
                );
                assert_eq!(g_tail_refused, Some(g_one));
                assert_eq!(cache.pool.len(), pool_before);
                assert_eq!(cache.held(), held_before);

                let f_ok = cache
                    .ensure_with_arity_with(terms, f_name, f_ty, 1, 0, (ok_pool, ok_slots))
                    .ok_or("expected f span")?;
                assert_eq!(f_ok.len, 1);
                let pool_reloc = cache.pool.len();
                let held_reloc = cache.held();

                let g_reloc_refused = cache.ensure_with_arity_with(
                    terms,
                    g_name,
                    g_ty,
                    2,
                    0,
                    (|_, _| false, ok_slots),
                );
                assert_eq!(g_reloc_refused, Some(g_one));
                assert_eq!(cache.pool.len(), pool_reloc);
                assert_eq!(cache.held(), held_reloc);

                let g_two = cache
                    .ensure_with_arity_with(terms, g_name, g_ty, 2, 0, (ok_pool, ok_slots))
                    .ok_or("expected extended g span")?;
                assert_eq!(g_two.len, 2);
                assert!(cache.param(g_two, 0).is_some());
                assert!(cache.param(g_two, 1).is_some());
                Ok(())
            })();
        })
        .map_err(|e| format!("{e:?}"))?;
    outcome?;

    let mut again = Session::open(&script, Setup::PLAIN).map_err(|e| format!("{e:?}"))?;
    again.run(&script).map_err(|e| format!("{e:?}"))?;
    Ok(())
}
