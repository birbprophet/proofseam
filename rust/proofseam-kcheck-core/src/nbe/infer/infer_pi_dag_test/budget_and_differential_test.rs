use alloc::format;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;

use super::super::super::fail::{Code, Fail, Res};
use super::super::super::model::script::{LIMITS, Made, Random, Script, Session};
use super::super::super::state::{Core, Switches};
use super::super::super::term::Node;
use super::super::super::value::{Shape, Val};
use super::{
    BIG_LIMITS, base_script, build_closed_telescope, build_open_telescope, close_pi_chain,
    format_sort, infer_pi_ref, lookup_name, make_const_term, open_and_run, setup_with, without,
};
use crate::level::NameId;
use crate::limits::Limits;

fn build_poly_telescope(core: &mut Core<'_>, tail_len: usize, params: usize) -> Res<Vec<Val>> {
    let z = core.levels.zero();
    let s1 = core.levels.succ(z).ok_or(Fail::Nodes)?;
    let s2 = core.levels.succ(s1).ok_or(Fail::Nodes)?;
    let s3 = core.levels.succ(s2).ok_or(Fail::Nodes)?;
    let p_levels = [s1, s2, s3];
    let mut lvl_lists = Vec::with_capacity(params);
    for &lvl in p_levels.iter().take(params) {
        lvl_lists.push(core.heap.terms.level_list(&[lvl])?);
    }
    let mut doms = Vec::with_capacity(params);
    for &list in &lvl_lists {
        doms.push(make_const_term(core, "PolyA", list)?);
    }
    let last_lvl = p_levels.get(params.saturating_sub(1)).copied().unwrap_or(z);
    let mut tail = core.make(Node::Sort(last_lvl))?;
    for i in 0..tail_len {
        let dom = doms
            .get(i.checked_rem(params.max(1)).unwrap_or(0))
            .copied()
            .unwrap_or(tail);
        tail = core.make(Node::pi(dom, tail))?;
    }
    let scope = core.heap.scope(0)?;
    close_pi_chain(core, tail, &scope, tail_len.min(48))
}

fn build_true_poly_script() -> Made<Script> {
    Script::parse(
        "(axiom PolyU (u) (S u))\n\
         (axiom T0 (u v w) (S w))\n",
    )
}

type ShapeBuild = dyn Fn(&mut Core<'_>) -> Res<Vec<Val>>;

fn find_min_budget(sc: &Script, switches: Switches, kind: u8, build: &ShapeBuild) -> Made<u64> {
    let mut lo = 1_u64;
    let mut hi = 500_000_u64;
    let ok_at = |cap: u64| -> Made<bool> {
        let limits = Limits {
            max_steps: if kind == 0 { cap } else { BIG_LIMITS.max_steps },
            max_nodes: if kind == 1 {
                u32::try_from(cap).unwrap_or(BIG_LIMITS.max_nodes)
            } else {
                BIG_LIMITS.max_nodes
            },
            max_depth: if kind == 2 {
                u32::try_from(cap).unwrap_or(BIG_LIMITS.max_depth)
            } else {
                BIG_LIMITS.max_depth
            },
        };
        let Ok(mut s) = Session::open(sc, setup_with(switches, limits)) else {
            return Ok(false);
        };
        if s.run(sc).is_err() {
            return Ok(false);
        }
        let mut ok = false;
        s.checker
            .inside(&mut s.own.store, |core| {
                core.reset();
                let Ok(vals) = build(core) else {
                    ok = false;
                    return;
                };
                let mut all_ok = true;
                for val in vals {
                    if core.infer_pi(val).is_err() {
                        all_ok = false;
                        break;
                    }
                }
                ok = all_ok;
            })
            .map_err(|e| format!("{e:?}"))?;
        Ok(ok)
    };
    assert!(ok_at(hi)?, "upper bound did not pass for kind={kind}");
    while lo < hi {
        let mid = lo.saturating_add(hi.saturating_sub(lo).wrapping_shr(1));
        if ok_at(mid)? {
            hi = mid;
        } else {
            lo = mid.saturating_add(1);
        }
    }
    assert!(ok_at(lo)?, "min {lo} must pass");
    if lo > 1 {
        assert!(!ok_at(lo.saturating_sub(1))?, "min-1 must fail");
    }
    Ok(lo)
}

#[test]
fn tight_budget_cliffs_are_monotone_across_shapes() -> Made<()> {
    let script = base_script()?;
    let poly_script = build_true_poly_script()?;
    let shapes: Vec<(&str, &Script, &ShapeBuild)> = vec![
        ("small_closed", &script, &|core| {
            let (t, sc) = build_closed_telescope(core, 8, false)?;
            close_pi_chain(core, t, &sc, 8)
        }),
        ("medium_closed", &script, &|core| {
            let (t, sc) = build_closed_telescope(core, 64, false)?;
            close_pi_chain(core, t, &sc, 32)
        }),
        ("wrapped_sort", &script, &|core| {
            let (t, sc) = build_closed_telescope(core, 24, true)?;
            close_pi_chain(core, t, &sc, 24)
        }),
        ("open_narrow_6", &script, &|core| {
            Ok(build_open_telescope(core, 6, 20)?.0)
        }),
        ("open_edge_14", &script, &|core| {
            Ok(build_open_telescope(core, 14, 20)?.0)
        }),
        ("open_wide_16", &script, &|core| {
            Ok(build_open_telescope(core, 16, 24)?.0)
        }),
        ("open_far_36", &script, &|core| {
            Ok(build_open_telescope(core, 36, 44)?.0)
        }),
        ("poly_3", &script, &|core| build_poly_telescope(core, 20, 3)),
        ("poly_uv_param", &poly_script, &|core| {
            let u = lookup_name(core, "u").unwrap_or(NameId(0));
            let v = lookup_name(core, "v").unwrap_or(NameId(0));
            let w = lookup_name(core, "w").unwrap_or(NameId(0));
            let lu = core.levels.param(u).ok_or(Fail::Nodes)?;
            let lv = core.levels.param(v).ok_or(Fail::Nodes)?;
            let lw = core.levels.param(w).ok_or(Fail::Nodes)?;
            let su = core.levels.succ(lu).ok_or(Fail::Nodes)?;
            let sv = core.levels.succ(lv).ok_or(Fail::Nodes)?;
            let sw = core.levels.succ(lw).ok_or(Fail::Nodes)?;
            let du = core.make(Node::Sort(su))?;
            let dv = core.make(Node::Sort(sv))?;
            let dw = core.make(Node::Sort(sw))?;
            let mut cur = dw;
            for dom in [dv, dv, dv, du] {
                cur = core.make(Node::pi(dom, cur))?;
            }
            let sc = core.heap.scope(0)?;
            close_pi_chain(core, cur, &sc, 4)
        }),
    ];

    for (label, sc, build) in shapes {
        for kind in 0..3_u8 {
            let min_none = find_min_budget(sc, Switches::NONE, kind, build)?;
            let min_all = find_min_budget(sc, Switches::ALL, kind, build)?;
            assert!(
                min_all <= min_none,
                "budget regression shape={label} kind={kind}: all={min_all} none={min_none}"
            );
        }
    }
    Ok(())
}

#[test]
fn randomized_differential_and_fresh_negative_controls() -> Made<()> {
    let script = base_script()?;
    let mut rng = Random::new(0x5019_d0bc_2e77_0359);
    let mut s_all = open_and_run(&script, Switches::ALL, LIMITS)?;
    let mut s_none = open_and_run(&script, Switches::NONE, LIMITS)?;
    let mut s_no0 = open_and_run(&script, without(0), LIMITS)?;
    let mut s_no7 = open_and_run(&script, without(7), LIMITS)?;

    let mut valid_rounds = 0_usize;
    let mut tampered_rounds = 0_usize;
    for round in 0..64_usize {
        let len = 4_usize.saturating_add(rng.below(32));
        let seed = u64::try_from(rng.below(1_000_000)).unwrap_or(0);
        let bad = if round.checked_rem(8) == Some(7) {
            Some(rng.below(len))
        } else {
            None
        };
        let run_case = |s: &mut Session, use_ref: bool| -> Made<Result<String, Code>> {
            let mut out: Made<Result<String, Code>> = Err("uninitialized".into());
            s.checker
                .inside(&mut s.own.store, |core| {
                    core.reset();
                    let build_res = (|| -> Res<Val> {
                        let mut local_rng = Random::new(seed);
                        let a = make_const_term(core, "A", 0)?;
                        let b = make_const_term(core, "B", 0)?;
                        let x0 = make_const_term(core, "x0", 0)?;
                        let z = core.levels.zero();
                        let s1 = core.levels.succ(z).ok_or(Fail::Nodes)?;
                        let t0 = core.make(Node::Sort(z))?;
                        let t1 = core.make(Node::Sort(s1))?;
                        let mut pool = vec![t0, t1, a, b];
                        for idx in 0..len {
                            let dom = if bad == Some(idx) {
                                x0
                            } else {
                                let pick = local_rng.below(pool.len());
                                pool.get(pick).copied().unwrap_or(a)
                            };
                            let body = pool.last().copied().unwrap_or(t0);
                            pool.push(core.make(Node::pi(dom, body))?);
                        }
                        let scope = core.heap.scope(0)?;
                        let top = pool.last().copied().ok_or(Fail::Invalid)?;
                        core.heap.close(Shape::Pi, top, &scope)
                    })();
                    let val = match build_res {
                        Ok(val) => val,
                        Err(err) => {
                            out = Err(format!("build failed round={round}: {err:?}"));
                            return;
                        }
                    };
                    let before_vars = core.heap.vars_len();
                    let res = if use_ref {
                        infer_pi_ref(core, val)
                    } else {
                        core.infer_pi(val)
                    };
                    assert_eq!(core.heap.vars_len(), before_vars);
                    out = Ok(res.map(|v| format_sort(core, v)));
                })
                .map_err(|e| format!("{e:?}"))?;
            out
        };
        let expected = run_case(&mut s_none, true)?;
        let got_all = run_case(&mut s_all, false)?;
        let got_no0 = run_case(&mut s_no0, false)?;
        let got_no7 = run_case(&mut s_no7, false)?;
        assert_eq!(got_all.is_ok(), expected.is_ok(), "round={round}");
        assert_eq!(got_no0.is_ok(), expected.is_ok(), "round={round}");
        assert_eq!(got_no7.is_ok(), expected.is_ok(), "round={round}");
        if let Ok(ref exp) = expected {
            valid_rounds = valid_rounds.saturating_add(1);
            assert_eq!(got_all.as_ref().ok(), Some(exp), "round={round}");
            assert_eq!(got_no0.as_ref().ok(), Some(exp), "round={round}");
            assert_eq!(got_no7.as_ref().ok(), Some(exp), "round={round}");
        } else {
            tampered_rounds = tampered_rounds.saturating_add(1);
        }
        if bad.is_some() {
            assert!(expected.is_err(), "tampered round={round} must fail");
            let mut fresh = open_and_run(&script, Switches::ALL, LIMITS)?;
            let got_fresh = run_case(&mut fresh, false)?;
            assert!(
                got_fresh.is_err(),
                "fresh checker must reject tampered round={round}"
            );
        }
    }
    assert_eq!(valid_rounds, 56);
    assert_eq!(tampered_rounds, 8);
    Ok(())
}
