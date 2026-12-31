use std::collections::BTreeSet;

use proofseam_kcheck_core::check::{KernelError, TypeChecker};
use proofseam_kcheck_core::env::{Declaration, ReducibilityHint, Safety};
use proofseam_kcheck_core::limits::Limits;

use super::state::{
    DeclRecipe, EvictPolicy, State, StreamEvent, mk_header, parse_evict_policy, parse_row,
};
use super::stream_runner::run_stream_differential;
use super::{GOLDEN_VECTORS, ORACLE_SEED, Result, live_oracle};

pub(crate) fn replay_typing_isolation(payload: &str, expected: bool) -> Result<()> {
    let mut parts = payload.split_ascii_whitespace();
    let kind = parts.next().ok_or("missing typing_isolation kind")?;
    let u: u32 = parts.next().ok_or("missing u")?.parse()?;
    let v: u32 = parts.next().ok_or("missing v")?.parse()?;

    let mut st = State::default();
    let dom_lvl = st.level_nat(u)?;
    let dom_lvl_succ = st.levels.succ(dom_lvl).ok_or(KernelError::ArenaExhausted)?;
    let body_lvl = st.level_nat(v)?;
    let sort_dom = st.sort(dom_lvl)?;
    let sort_dom_succ = st.sort(dom_lvl_succ)?;
    let sort_body = st.sort(body_lvl)?;

    let term = match kind {
        "erased_ill_typed" => {
            let bad_arg = st.app(sort_dom, sort_dom)?;
            let fun = st.lam(sort_dom, sort_body)?;
            st.app(fun, bad_arg)?
        }
        "erased_type_mismatch" => {
            let fun = st.lam(sort_dom, sort_body)?;
            st.app(fun, sort_dom_succ)?
        }
        "well_typed_erased" => {
            let fun = st.lam(sort_dom_succ, sort_body)?;
            st.app(fun, sort_dom)?
        }
        other => return Err(format!("unknown typing_isolation kind: {other}").into()),
    };

    let mut tc = TypeChecker::new(&st.env, &mut st.names, &mut st.levels, &mut st.exprs);
    let reduced = tc.whnf(term)?;
    assert_eq!(reduced, sort_body);
    assert!(tc.infer_type(reduced).is_ok());
    let cached_typing = tc.infer_type(term);
    assert_eq!(
        cached_typing.is_ok(),
        expected,
        "typing_isolation {payload}"
    );

    let mut fresh_tc = TypeChecker::new(&st.env, &mut st.names, &mut st.levels, &mut st.exprs);
    let fresh_typing = fresh_tc.infer_type(term);
    assert_eq!(
        fresh_typing.is_ok(),
        expected,
        "fresh typing_isolation {payload}"
    );
    Ok(())
}

pub(crate) fn replay_scope_guard(payload: &str, expected: bool) -> Result<()> {
    let mut parts = payload.split_ascii_whitespace();
    let kind = parts.next().ok_or("missing scope_guard kind")?;
    let decl_u: u32 = parts.next().ok_or("missing decl_u")?.parse()?;
    let used_u: u32 = parts.next().ok_or("missing used_u")?.parse()?;
    let env_const: u32 = parts.next().ok_or("missing env_const")?.parse()?;
    let used_const: u32 = parts.next().ok_or("missing used_const")?.parse()?;

    let mut st = State::default();
    let zero = st.levels.zero();
    let prop = st.sort(zero)?;
    let one = st.level_nat(1)?;
    let type0 = st.sort(one)?;
    if env_const != 0 {
        let base_name = format!("C{env_const}");
        st.check_insert(Declaration::Definition {
            header: mk_header(&base_name, &[], type0),
            value: prop,
            hints: ReducibilityHint::Regular(1),
            safety: Safety::Safe,
            all: vec![base_name],
        })?;
    }

    let used_u_name = format!("u{used_u}");
    let decl_u_name = format!("u{decl_u}");
    let warm_lvl = st.level_param(&used_u_name)?;
    let warm_sort = st.sort(warm_lvl)?;
    let warm_lvl_succ = st
        .levels
        .succ(warm_lvl)
        .ok_or(KernelError::ArenaExhausted)?;
    let warm_sort_succ = st.sort(warm_lvl_succ)?;

    if env_const != 0 {
        let warm_name = format!("Warm_{kind}_{used_u}");
        st.check_insert(Declaration::Definition {
            header: mk_header(
                &warm_name,
                std::slice::from_ref(&used_u_name),
                warm_sort_succ,
            ),
            value: warm_sort,
            hints: ReducibilityHint::Regular(1),
            safety: Safety::Safe,
            all: vec![warm_name],
        })?;
    }

    let used_const_name = format!("C{used_const}");
    let used_const_expr = st.constant(&used_const_name, &[])?;
    let target_val = st.lam(type0, warm_sort)?;
    let target_app = st.app(target_val, used_const_expr)?;
    let candidate_name = format!("Target_{kind}");
    let res = st.check_insert(Declaration::Definition {
        header: mk_header(
            &candidate_name,
            std::slice::from_ref(&decl_u_name),
            warm_sort_succ,
        ),
        value: target_app,
        hints: ReducibilityHint::Regular(2),
        safety: Safety::Safe,
        all: vec![candidate_name.clone()],
    });
    assert_eq!(res.is_ok(), expected, "scope_guard {payload}: {res:?}");
    if !expected {
        assert!(!st.env.contains(&candidate_name));
    }
    Ok(())
}

pub(crate) fn replay_spec_isolation(payload: &str, expected: bool) -> Result<()> {
    let mut parts = payload.split_ascii_whitespace();
    let kind = parts.next().ok_or("missing spec_isolation kind")?;
    let height: u32 = parts.next().ok_or("missing height")?.parse()?;

    let mut st = State::default();
    let zero = st.levels.zero();
    let one = st.level_nat(1)?;
    let two = st.level_nat(2)?;
    let prop = st.sort(zero)?;
    let type0 = st.sort(one)?;
    let type1 = st.sort(two)?;
    let b0 = st.bvar(0)?;

    let ignore_ty = st.pi(type1, type0)?;
    let ignore_val = st.lam(type1, prop)?;
    st.check_insert(Declaration::Definition {
        header: mk_header("Ignore", &[], ignore_ty),
        value: ignore_val,
        hints: ReducibilityHint::Regular(height),
        safety: Safety::Safe,
        all: vec![String::from("Ignore")],
    })?;

    let id_ty = st.pi(type1, type1)?;
    let id_val = st.lam(type1, b0)?;
    st.check_insert(Declaration::Definition {
        header: mk_header("Id", &[], id_ty),
        value: id_val,
        hints: ReducibilityHint::Regular(height),
        safety: Safety::Safe,
        all: vec![String::from("Id")],
    })?;

    let ignore_c = st.constant("Ignore", &[])?;
    let id_c = st.constant("Id", &[])?;
    let (lhs, rhs) = match kind {
        "ignore_arg_diff" => (st.app(ignore_c, prop)?, st.app(ignore_c, type0)?),
        "id_arg_diff" => (st.app(id_c, prop)?, st.app(id_c, type0)?),
        "id_arg_same" => (st.app(id_c, prop)?, st.app(id_c, prop)?),
        other => return Err(format!("unknown spec_isolation kind: {other}").into()),
    };

    let mut tc = TypeChecker::new(&st.env, &mut st.names, &mut st.levels, &mut st.exprs);
    let r1 = tc.is_def_eq(lhs, rhs)?;
    let r2 = tc.is_def_eq(lhs, rhs)?;
    let r3 = tc.is_def_eq(rhs, lhs)?;
    assert_eq!(r1, expected, "spec_isolation first call {payload}");
    assert_eq!(r2, expected, "spec_isolation cached call {payload}");
    assert_eq!(r3, expected, "spec_isolation symmetric call {payload}");

    let mut fresh_tc = TypeChecker::new(&st.env, &mut st.names, &mut st.levels, &mut st.exprs);
    let rf = fresh_tc.is_def_eq(lhs, rhs)?;
    assert_eq!(rf, expected, "spec_isolation fresh call {payload}");
    Ok(())
}

pub(crate) fn replay_rollback_stream(
    payload: &str,
    expected_equiv: bool,
) -> Result<Vec<EvictPolicy>> {
    assert!(expected_equiv, "Lean oracle reported non-equivalence");
    let mut parts = payload.split_ascii_whitespace();
    let idx: u32 = parts.next().ok_or("missing idx")?.parse()?;
    let u: u32 = parts.next().ok_or("missing u")?.parse()?;
    let v: u32 = parts.next().ok_or("missing v")?.parse()?;
    let evict_tag = parts.next().ok_or("missing evict_tag")?;
    let expected_bits = parts.next().ok_or("missing expected_bits")?;
    let evict_policy = parse_evict_policy(evict_tag)?;

    let u_name = format!("u{u}");
    let v_name = format!("u{v}");
    let d0 = format!("S{idx}_0");
    let d1 = format!("S{idx}_1");
    let d2 = format!("S{idx}_2");
    let d3 = format!("S{idx}_3");
    let d4 = format!("S{idx}_4");
    let d5 = format!("S{idx}_5");
    let missing = format!("Missing_{idx}");

    let events = vec![
        StreamEvent::CheckDecl(DeclRecipe::ValidSortDef {
            name: d0.clone(),
            param: u_name.clone(),
            height: 1,
        }),
        StreamEvent::CheckDecl(DeclRecipe::BadSortSelfType {
            name: d1.clone(),
            param: u_name.clone(),
        }),
        StreamEvent::CheckDecl(DeclRecipe::UnknownConstRef { name: d2, missing }),
        StreamEvent::Evict(evict_policy),
        StreamEvent::CheckDecl(DeclRecipe::UnivParamMismatch {
            name: d3,
            declared: v_name,
            used: u_name.clone(),
        }),
        StreamEvent::CheckDecl(DeclRecipe::ValidConstRef {
            name: d1.clone(),
            param: u_name.clone(),
            target: d0.clone(),
            height: 2,
        }),
        StreamEvent::CheckDecl(DeclRecipe::ValidSortDef {
            name: d0,
            param: u_name.clone(),
            height: 1,
        }),
        StreamEvent::Evict(EvictPolicy::All),
        StreamEvent::CheckDecl(DeclRecipe::BadNonPropTheorem { name: d4 }),
        StreamEvent::CheckDecl(DeclRecipe::ValidConstRef {
            name: d5,
            param: u_name,
            target: d1,
            height: 3,
        }),
    ];

    let outcome = run_stream_differential(&events, Limits::DEFAULT)?;
    assert_eq!(
        outcome.evictions_applied,
        vec![evict_policy, EvictPolicy::All],
        "rollback_stream {payload}: eviction events did not execute"
    );
    let actual_bits: String = outcome
        .verdicts
        .iter()
        .map(|&ok| if ok { '1' } else { '0' })
        .collect();
    assert_eq!(actual_bits, expected_bits, "rollback_stream {payload}");
    Ok(outcome.evictions_applied)
}

pub(crate) fn lean_session_oracle_conformance() -> Result<()> {
    if let Some(live) = live_oracle(ORACLE_SEED)? {
        assert_eq!(
            live, GOLDEN_VECTORS,
            "session-boundary.ndjson drifted from live Lean session oracle"
        );
    }

    let mut counts = (0_usize, 0_usize, 0_usize, 0_usize);
    let mut seen_policies = BTreeSet::new();
    let mut total_evictions = 0_usize;
    for line in GOLDEN_VECTORS.lines() {
        if line.is_empty() {
            continue;
        }
        let row = parse_row(line)?;
        match row.domain {
            "typing_isolation" => {
                replay_typing_isolation(row.payload, row.verdict)?;
                counts.0 = counts.0.saturating_add(1);
            }
            "scope_guard" => {
                replay_scope_guard(row.payload, row.verdict)?;
                counts.1 = counts.1.saturating_add(1);
            }
            "spec_isolation" => {
                replay_spec_isolation(row.payload, row.verdict)?;
                counts.2 = counts.2.saturating_add(1);
            }
            "rollback_stream" => {
                let applied = replay_rollback_stream(row.payload, row.verdict)?;
                total_evictions = total_evictions.saturating_add(applied.len());
                for policy in applied {
                    seen_policies.insert(policy);
                }
                counts.3 = counts.3.saturating_add(1);
            }
            other => return Err(format!("unexpected domain: {other}").into()),
        }
    }
    assert_eq!(counts, (24, 32, 24, 8));
    assert_eq!(total_evictions, 16);
    assert_eq!(seen_policies.len(), 5);
    Ok(())
}
