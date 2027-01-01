use alloc::format;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;

use super::super::super::fail::{Code, Fail};
use super::super::super::model::script::{Made, Random, Script, Setup};
use super::super::super::state::Core;
use super::super::super::term::{Node, TermId};
use super::super::super::value::{Cell, Reach, Shape, Val};
use super::harness_test::{lookup_const, open_and_run};

fn sample_indices(kept: usize, len: usize, rewind: usize) -> Vec<usize> {
    let mut idxs: Vec<usize> = Vec::new();
    if kept <= 512 {
        idxs.extend(0..=kept.saturating_add(2));
    } else {
        idxs.extend(0..35);
        let mid = kept.wrapping_shr(1);
        idxs.extend(mid.saturating_sub(2)..=mid.saturating_add(2));
        idxs.extend(kept.saturating_sub(35)..=kept.saturating_add(2));
        let seed =
            0x9e37_79b9 ^ u64::try_from(len).unwrap_or(0) ^ u64::try_from(rewind).unwrap_or(0);
        let mut rng = Random::new(seed);
        for _ in 0..64 {
            idxs.push(rng.below(kept.saturating_add(3)));
        }
    }
    idxs
}

fn check_scope_ranges_and_close(
    core: &mut Core<'_>,
    chain_scope: &super::super::super::value::Scope,
    ref_scope: &super::super::super::value::Scope,
    vars: &[Val],
    len: usize,
    rewind: usize,
    probe_term: TermId,
) -> Result<(), String> {
    let kept = len.checked_sub(rewind).ok_or("rewind underflow")?;
    let extra = [
        vars.first().copied().unwrap_or(Val::NONE),
        Val::NONE,
        vars.last().copied().unwrap_or(Val::NONE),
    ];
    let mut chain_ext = *chain_scope;
    let mut ref_ext = *ref_scope;
    for &v in &extra {
        core.heap
            .extend(&mut chain_ext, v)
            .map_err(|err| format!("extend chain failed: {err:?}"))?;
        core.heap
            .extend(&mut ref_ext, v)
            .map_err(|err| format!("extend ref failed: {err:?}"))?;
    }
    for probe in [0_u32, 1, 2, 3, 4, 32] {
        assert_eq!(
            core.heap.peek(&chain_ext, probe),
            core.heap.peek(&ref_ext, probe),
            "extended peek mismatch len={len} rewind={rewind} probe={probe}"
        );
    }
    let ext_end = u32::try_from(kept.saturating_add(6)).unwrap_or(u32::MAX);
    let starts: &[u32] = if kept <= 512 {
        &[0, 1, 2, 3, 31]
    } else {
        &[31]
    };
    for &raw_start in starts {
        let start = raw_start.min(ext_end);
        let got_ext: Vec<Val> = core.heap.peek_range(&chain_ext, start, ext_end).collect();
        let want_ext: Vec<Val> = (start..ext_end)
            .map(|i| core.heap.peek(&ref_ext, i))
            .collect();
        assert_eq!(
            got_ext, want_ext,
            "peek_range mismatch len={len} rewind={rewind} start={start}"
        );
        if kept <= 512 {
            let got_base: Vec<Val> = core.heap.peek_range(chain_scope, start, ext_end).collect();
            let want_base: Vec<Val> = (start..ext_end)
                .map(|i| core.heap.peek(ref_scope, i))
                .collect();
            assert_eq!(
                got_base, want_base,
                "chain peek_range mismatch len={len} rewind={rewind} start={start}"
            );
        }
    }
    if kept >= 129 {
        let reach_chain = core
            .heap
            .reach(probe_term, chain_scope)
            .map_err(|err| format!("reach chain failed: {err:?}"))?;
        let reach_ref = core
            .heap
            .reach(probe_term, ref_scope)
            .map_err(|err| format!("reach ref failed: {err:?}"))?;
        let max_all = vars
            .get(..kept)
            .unwrap_or_default()
            .iter()
            .copied()
            .filter(|&v| v != Val::NONE)
            .map(|v| core.heap.level(v))
            .fold(Reach::EMPTY, Reach::max);
        assert_eq!(
            reach_chain, max_all,
            "chain_scope reach should equal chain max level len={len} rewind={rewind}"
        );
        assert!(
            reach_ref.within(reach_chain),
            "reach_chain < reach_ref len={len} rewind={rewind}: {reach_chain:?} < {reach_ref:?}"
        );
        assert!(
            core.heap.capture_chain(chain_scope, 129).is_some(),
            "capture_chain should succeed for kept={kept}"
        );
        let lam_chain = core
            .heap
            .close(Shape::Lam, probe_term, chain_scope)
            .map_err(|err| format!("close chain failed: {err:?}"))?;
        let lam_ref = core
            .heap
            .close(Shape::Lam, probe_term, ref_scope)
            .map_err(|err| format!("close ref failed: {err:?}"))?;
        assert_eq!(
            core.heap.level(lam_chain),
            core.heap.level(lam_ref),
            "close level mismatch len={len} rewind={rewind}"
        );
    }
    Ok(())
}

fn check_scope_pair(
    core: &mut Core<'_>,
    root: u32,
    chain: u32,
    vars: &[Val],
    len: usize,
    rewind: usize,
    probe_term: TermId,
) -> Result<(), String> {
    let kept = len.checked_sub(rewind).ok_or("rewind underflow")?;
    let rewind_u32 = u32::try_from(rewind).map_err(|_| "rewind u32 overflow")?;
    let saved = core.heap.vars_len();
    let chain_scope = core
        .heap
        .chain_scope(root, chain, rewind_u32)
        .map_err(|err| format!("chain_scope failed len={len} rewind={rewind}: {err:?}"))?;
    let mut ref_frame = core
        .heap
        .root_frame(root)
        .map_err(|err| format!("root_frame failed root={root}: {err:?}"))?;
    for &v in vars.get(..kept).unwrap_or_default() {
        core.heap
            .grow(&mut ref_frame, v)
            .map_err(|err| format!("grow failed: {err:?}"))?;
    }
    let ref_scope = *ref_frame.scope();
    assert_eq!(
        chain_scope.root(),
        ref_scope.root(),
        "root mismatch len={len} rewind={rewind}"
    );
    for idx in sample_indices(kept, len, rewind) {
        let Ok(i) = u32::try_from(idx) else {
            continue;
        };
        let expected = if idx < kept {
            vars.get(kept.wrapping_sub(idx).wrapping_sub(1))
                .copied()
                .unwrap_or(Val::NONE)
        } else {
            Val::NONE
        };
        assert_eq!(
            core.heap.peek(&chain_scope, i),
            expected,
            "chain_scope peek mismatch len={len} rewind={rewind} idx={i}"
        );
        assert_eq!(
            core.heap.peek(&ref_scope, i),
            expected,
            "root_frame peek mismatch len={len} rewind={rewind} idx={i}"
        );
        assert_eq!(
            core.heap.lookup(&chain_scope, i),
            core.heap.lookup(&ref_scope, i),
            "lookup mismatch len={len} rewind={rewind} idx={i}"
        );
    }
    check_scope_ranges_and_close(
        core,
        &chain_scope,
        &ref_scope,
        vars,
        len,
        rewind,
        probe_term,
    )?;
    core.heap.truncate_vars(saved);
    if kept > 0 {
        let want = vars.get(kept.wrapping_sub(1)).copied().unwrap_or(Val::NONE);
        assert_eq!(
            core.heap.peek(&chain_scope, 0),
            want,
            "chain_scope damaged by truncate_vars len={len} rewind={rewind}"
        );
    }
    Ok(())
}

fn check_invalid_chain_calls(core: &mut Core<'_>, chain: u32) {
    assert_eq!(
        core.heap.chain_scope(0, chain, 34).err(),
        Some(Code::from(Fail::Invalid))
    );
    assert_eq!(
        core.heap.chain_scope(u32::MAX, chain, 0).err(),
        Some(Code::from(Fail::Invalid))
    );
    assert_eq!(
        core.heap.chain_scope(0, u32::MAX, 0).err(),
        Some(Code::from(Fail::Invalid))
    );
    assert_eq!(
        core.heap.extend_chain(u32::MAX, &[]).err(),
        Some(Code::from(Fail::Invalid))
    );
    assert_eq!(
        core.heap
            .extend_chain(0, &[Val(u32::MAX.wrapping_sub(1))])
            .err(),
        Some(Code::from(Fail::Invalid))
    );
}

fn populate_test_vars(core: &mut Core<'_>, a_val: Val) -> Result<Vec<Val>, String> {
    let mut locals: Vec<Val> = Vec::new();
    for i in 0..64_u32 {
        locals.push(
            core.heap
                .local(i, a_val)
                .map_err(|_| String::from("local failed"))?,
        );
    }
    let mut vars: Vec<Val> = Vec::with_capacity(16_385);
    for i in 0..16_385_usize {
        let v = if i % 17 == 0 {
            Val::NONE
        } else if i % 5 == 0 {
            locals.get(i % 64).copied().unwrap_or(Val::NONE)
        } else {
            core.heap
                .make(Cell::Nat(u32::try_from(i % 256).unwrap_or(0)))
                .unwrap_or(Val::NONE)
        };
        vars.push(v);
    }
    Ok(vars)
}

#[test]
fn chain_scope_matches_root_frame_grow_across_lengths_rewinds_and_roots() -> Made<()> {
    let script = Script::parse(
        "(axiom A () Type)\n\
         (axiom Pu (u) (S u))\n\
         (def c0 (u) (S u) (@ Pu u))",
    )?;
    let big_limits = crate::limits::Limits {
        max_steps: 20_000_000,
        max_depth: 1 << 14,
        max_nodes: 1 << 18,
    };
    let mut session = open_and_run(
        &script,
        Setup {
            limits: big_limits,
            ..Setup::PLAIN
        },
    )?;
    let mut check_err: Option<String> = None;
    session
        .checker
        .inside(&mut session.own.store, |core| {
            core.reset();
            core.steps = 0;
            core.ceiling = big_limits.max_steps;
            core.limits = big_limits;
            let Ok((_, a_val)) = lookup_const(core, "A") else {
                check_err = Some(String::from("lookup A failed"));
                return;
            };
            let Ok(poly_root) = core.heap.root(1, 0) else {
                check_err = Some(String::from("poly root failed"));
                return;
            };
            assert_ne!(poly_root, 0);
            let Ok(bvar_128) = core.make(Node::BVar(128)) else {
                check_err = Some(String::from("bvar_128 failed"));
                return;
            };
            let vars = match populate_test_vars(core, a_val) {
                Ok(v) => v,
                Err(err) => {
                    check_err = Some(err);
                    return;
                }
            };
            for len in [0_usize, 1, 31, 32, 33, 128, 129, 512, 3_000, 16_385] {
                let Ok(Some(chain)) = core
                    .heap
                    .extend_chain(0, vars.get(..len).unwrap_or_default())
                else {
                    check_err = Some(format!("extend_chain failed for len={len}"));
                    return;
                };
                let mut rewinds = vec![0_usize, 1, len.wrapping_shr(1), len.saturating_sub(1), len];
                rewinds.retain(|&r| r <= len);
                rewinds.sort_unstable();
                rewinds.dedup();
                for root in [0_u32, poly_root] {
                    for &rewind in &rewinds {
                        if let Err(err) =
                            check_scope_pair(core, root, chain, &vars, len, rewind, bvar_128)
                        {
                            check_err = Some(err);
                            return;
                        }
                    }
                }
                if len == 33 {
                    check_invalid_chain_calls(core, chain);
                }
            }
            let stale = core.heap.chain_scope(0, 1, 0).ok();
            core.heap.clear();
            if let Some(s) = stale {
                assert_eq!(core.heap.peek(&s, 0), Val::NONE);
                assert_eq!(
                    core.heap.peek_range(&s, 0, 4).collect::<Vec<_>>(),
                    vec![Val::NONE; 4]
                );
                assert_eq!(
                    core.heap.lookup(&s, 0).err(),
                    Some(Code::from(Fail::Invalid))
                );
            }
        })
        .map_err(|err| format!("{err:?}"))?;
    check_err.map_or(Ok(()), Err)
}
