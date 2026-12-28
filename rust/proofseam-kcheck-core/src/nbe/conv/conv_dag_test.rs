extern crate std;

use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;
use core::fmt::Write as _;

use super::super::Checker;
use super::super::fail::{Code, Fail, Res};
use super::super::library::Library;
use super::super::model::script::{LIMITS, Made, Random, Script, Session, Setup};
use super::super::recall::{Key, WarmBinders};
use super::super::state::{Core, Switches};
use super::super::tables::Tables;
use super::super::term::{Node, TermId};
use super::super::value::{Cell, Scope, Val, pair_key};
use crate::env::{Declaration, DeclarationHeader, ReducibilityHint, Safety};
use crate::expr::{ExportNode, ExprId};
use crate::level::{Level, LevelId};
use crate::limits::Limits;
use crate::policy::AxiomPolicy;

const BIG_LIMITS: Limits = Limits {
    max_depth: 1 << 15,
    ..LIMITS
};

const BASE_SCRIPT: &str = "\
(axiom A () Prop)\n\
(axiom B () Prop)\n\
(def D () Prop A)\n\
(axiom T () Type)\n\
(axiom P () (-> T Prop))\n\
(axiom Q () (-> T Prop))\n\
(def P2 () (-> T Prop) P)\n\
(axiom x0 () T)\n\
(axiom x1 () T)\n\
(axiom a0 () A)\n\
(def d0 () A a0)\n\
(axiom b0 () B)\n\
(axiom U (u) (S u))\n\
";

fn without(bit: u32) -> Switches {
    Switches(Switches::ALL.0 & !(1_u32.wrapping_shl(bit)))
}

fn setup_with(switches: Switches, limits: Limits) -> Setup {
    Setup {
        switches,
        limits,
        v320: true,
        resets: false,
    }
}

fn base_script() -> Made<Script> {
    Script::parse(BASE_SCRIPT)
}

fn open_session(script: &Script, setup: Setup) -> Made<Session> {
    let mut session = Session::open(script, setup).map_err(|err| format!("{err:?}"))?;
    session.run(script).map_err(|err| format!("{err:?}"))?;
    Ok(session)
}

fn inside_ok<T>(session: &mut Session, f: impl FnOnce(&mut Core<'_>) -> Made<T>) -> Made<T> {
    let mut out: Option<Made<T>> = None;
    let own = &mut session.own.store;
    session
        .checker
        .inside(own, |core| {
            out = Some(f(core));
        })
        .map_err(|err| format!("{err:?}"))?;
    out.ok_or_else(|| String::from("missing inside output"))?
}

fn const_term(core: &mut Core<'_>, name: &str) -> Made<TermId> {
    let id = core
        .names
        .lookup(name)
        .ok_or_else(|| format!("missing name {name}"))?;
    core.make(Node::Const {
        name: id,
        levels: 0,
    })
    .map_err(|err| format!("{err:?}"))
}

fn const_term_level(core: &mut Core<'_>, name: &str, lvl: LevelId) -> Made<TermId> {
    let id = core
        .names
        .lookup(name)
        .ok_or_else(|| format!("missing name {name}"))?;
    let levels = core
        .heap
        .terms
        .level_list(&[lvl])
        .map_err(|err| format!("{err:?}"))?;
    core.make(Node::Const { name: id, levels })
        .map_err(|err| format!("{err:?}"))
}

fn eval_top(core: &mut Core<'_>, term: TermId) -> Made<Val> {
    let scope = core.heap.scope(0).map_err(|err| format!("{err:?}"))?;
    core.eval(term, &scope).map_err(|err| format!("{err:?}"))
}

fn build_pi_tower(core: &mut Core<'_>, leaf: TermId, depth: usize) -> Made<TermId> {
    let mut cur = leaf;
    for _ in 0..depth {
        cur = core
            .make(Node::Pi(cur, cur))
            .map_err(|err| format!("{err:?}"))?;
    }
    Ok(cur)
}

fn build_pi_spine(
    core: &mut Core<'_>,
    dom: TermId,
    leaf: TermId,
    depth: usize,
) -> Made<Vec<TermId>> {
    let mut out = Vec::with_capacity(depth.saturating_add(1));
    let mut cur = leaf;
    out.push(cur);
    for _ in 0..depth {
        cur = core
            .make(Node::Pi(dom, cur))
            .map_err(|err| format!("{err:?}"))?;
        out.push(cur);
    }
    Ok(out)
}

fn build_lam_spine(
    core: &mut Core<'_>,
    dom: TermId,
    leaf: TermId,
    depth: usize,
) -> Made<Vec<TermId>> {
    let mut out = Vec::with_capacity(depth.saturating_add(1));
    let mut cur = leaf;
    out.push(cur);
    for _ in 0..depth {
        cur = core
            .make(Node::Lam(dom, cur))
            .map_err(|err| format!("{err:?}"))?;
        out.push(cur);
    }
    Ok(out)
}

fn run_tower_conv(
    script: &Script,
    switches: Switches,
    depth: usize,
    valid: bool,
) -> Made<(bool, u64)> {
    let mut session = open_session(script, setup_with(switches, BIG_LIMITS))?;
    inside_ok(&mut session, |core| {
        core.reset();
        let a = const_term(core, "A")?;
        let rhs_leaf = const_term(core, if valid { "D" } else { "B" })?;
        let left_t = build_pi_tower(core, a, depth)?;
        let right_t = build_pi_tower(core, rhs_leaf, depth)?;
        let lv = eval_top(core, left_t)?;
        let rv = eval_top(core, right_t)?;
        core.steps = 0;
        let before = core.heap.vars_len();
        let res = core.conv(lv, rv).map_err(|err| format!("{err:?}"))?;
        assert_eq!(
            core.heap.vars_len(),
            before,
            "vars leak tower depth={depth}"
        );
        Ok((res, core.steps))
    })
}

#[test]
fn shared_pi_tower_matches_none_and_scales_linearly() -> Made<()> {
    let script = base_script()?;
    for depth in [4_usize, 8, 12] {
        let (ok_all, steps_all) = run_tower_conv(&script, Switches::ALL, depth, true)?;
        let (ok_none, steps_none) = run_tower_conv(&script, Switches::NONE, depth, true)?;
        let (ok_no4, _) = run_tower_conv(&script, without(4), depth, true)?;
        let (ok_no7, _) = run_tower_conv(&script, without(7), depth, true)?;
        assert!(ok_all);
        assert_eq!(ok_all, ok_none, "depth={depth} none");
        assert_eq!(ok_all, ok_no4, "depth={depth} no4");
        assert_eq!(ok_all, ok_no7, "depth={depth} no7");
        assert!(
            steps_all < steps_none,
            "expected cache speedup at depth={depth}: all={steps_all} none={steps_none}"
        );
    }
    let (ok_no7_100, steps_no7_100) = run_tower_conv(&script, without(7), 100, true)?;
    let (ok_100, steps_100) = run_tower_conv(&script, Switches::ALL, 100, true)?;
    assert!(ok_no7_100 && ok_100);
    assert!(
        steps_100 < steps_no7_100,
        "expected fixed speedup at 100: all={steps_100} no7={steps_no7_100}"
    );
    let (ok_400, steps_400) = run_tower_conv(&script, Switches::ALL, 400, true)?;
    let (ok_800, steps_800) = run_tower_conv(&script, Switches::ALL, 800, true)?;
    let (ok_wide, steps_wide) = run_tower_conv(&script, Switches::ALL, 1600, true)?;
    assert!(ok_400 && ok_800 && ok_wide);
    assert!(
        steps_800 <= steps_400.saturating_mul(3),
        "superlinear 400->800: {steps_400} -> {steps_800}"
    );
    assert!(
        steps_wide <= steps_400.saturating_mul(6),
        "superlinear 400->1600: {steps_400} -> {steps_wide}"
    );
    Ok(())
}

#[test]
fn shared_pi_tower_fits_within_reduced_stack_headroom() -> Made<()> {
    const LIMIT: usize = 1280 * 1024;
    let handle = std::thread::Builder::new()
        .stack_size(LIMIT)
        .spawn(shared_pi_tower_matches_none_and_scales_linearly)
        .map_err(|err| format!("{err}"))?;
    handle
        .join()
        .map_err(|_| String::from("shared_pi_tower overflowed reduced stack"))?
}

fn run_spine_order(
    script: &Script,
    switches: Switches,
    depth: usize,
    is_lam: bool,
    top_down: bool,
) -> Made<(bool, u64)> {
    let mut session = open_session(script, setup_with(switches, BIG_LIMITS))?;
    inside_ok(&mut session, |core| {
        core.reset();
        let a = const_term(core, "A")?;
        let d = const_term(core, "D")?;
        let (left_terms, right_terms) = if is_lam {
            let l0 = const_term(core, "a0")?;
            let r0 = const_term(core, "d0")?;
            (
                build_lam_spine(core, a, l0, depth)?,
                build_lam_spine(core, d, r0, depth)?,
            )
        } else {
            (
                build_pi_spine(core, a, a, depth)?,
                build_pi_spine(core, d, d, depth)?,
            )
        };
        let mut left_vals = Vec::with_capacity(left_terms.len());
        let mut right_vals = Vec::with_capacity(right_terms.len());
        for &lt in &left_terms {
            left_vals.push(eval_top(core, lt)?);
        }
        for &rt in &right_terms {
            right_vals.push(eval_top(core, rt)?);
        }
        core.steps = 0;
        let before = core.heap.vars_len();
        let mut all_ok = true;
        if top_down {
            for k in (1..=depth).rev() {
                let (Some(&lv), Some(&rv)) = (left_vals.get(k), right_vals.get(k)) else {
                    return Err(String::from("missing val"));
                };
                all_ok &= core.conv(lv, rv).map_err(|err| format!("{err:?}"))?;
                assert_eq!(core.heap.vars_len(), before);
            }
        } else {
            for k in 1..=depth {
                let (Some(&lv), Some(&rv)) = (left_vals.get(k), right_vals.get(k)) else {
                    return Err(String::from("missing val"));
                };
                all_ok &= core.conv(lv, rv).map_err(|err| format!("{err:?}"))?;
                assert_eq!(core.heap.vars_len(), before);
            }
        }
        Ok((all_ok, core.steps))
    })
}

#[test]
fn shared_pi_and_lam_spine_match_none_and_scale_linearly() -> Made<()> {
    let script = base_script()?;
    for is_lam in [false, true] {
        for top_down in [false, true] {
            let (ok_all, steps_all) =
                run_spine_order(&script, Switches::ALL, 200, is_lam, top_down)?;
            let (ok_none, steps_none) =
                run_spine_order(&script, Switches::NONE, 200, is_lam, top_down)?;
            assert!(ok_all);
            assert_eq!(ok_all, ok_none, "lam={is_lam} td={top_down}");
            if !top_down {
                assert!(
                    steps_all < steps_none,
                    "lam={is_lam} bu: all={steps_all} none={steps_none}"
                );
                let (ok_500, steps_500) =
                    run_spine_order(&script, Switches::ALL, 500, is_lam, false)?;
                let (ok_2000, steps_2000) =
                    run_spine_order(&script, Switches::ALL, 2000, is_lam, false)?;
                assert!(ok_500 && ok_2000);
                assert!(
                    steps_2000 <= steps_500.saturating_mul(8),
                    "superlinear lam={is_lam} bu: 500={steps_500} 2000={steps_2000}"
                );
            }
        }
    }

    let mut session = open_session(&script, setup_with(Switches::ALL, BIG_LIMITS))?;
    let steps_small = inside_ok(&mut session, |core| {
        core.reset();
        let a = const_term(core, "A")?;
        let d = const_term(core, "D")?;
        let tail = build_pi_spine(core, a, a, 100)?;
        let &last = tail.last().ok_or("empty")?;
        let lt = core
            .make(Node::Pi(a, last))
            .map_err(|err| format!("{err:?}"))?;
        let rt = core
            .make(Node::Pi(d, last))
            .map_err(|err| format!("{err:?}"))?;
        let (lv, rv) = (eval_top(core, lt)?, eval_top(core, rt)?);
        core.steps = 0;
        assert!(core.conv(lv, rv).map_err(|err| format!("{err:?}"))?);
        Ok(core.steps)
    })?;
    let mut big_sess = open_session(&script, setup_with(Switches::ALL, BIG_LIMITS))?;
    let steps_big = inside_ok(&mut big_sess, |core| {
        core.reset();
        let a = const_term(core, "A")?;
        let d = const_term(core, "D")?;
        let tail = build_pi_spine(core, a, a, 8000)?;
        let &last = tail.last().ok_or("empty")?;
        let lt = core
            .make(Node::Pi(a, last))
            .map_err(|err| format!("{err:?}"))?;
        let rt = core
            .make(Node::Pi(d, last))
            .map_err(|err| format!("{err:?}"))?;
        let (lv, rv) = (eval_top(core, lt)?, eval_top(core, rt)?);
        core.steps = 0;
        assert!(core.conv(lv, rv).map_err(|err| format!("{err:?}"))?);
        Ok(core.steps)
    })?;
    assert_eq!(steps_small, steps_big, "shared tail should be O(1)");
    Ok(())
}

fn build_nested_dep_pair(
    core: &mut Core<'_>,
    depth: usize,
    mismatch_at: Option<usize>,
    is_lam: bool,
) -> Made<(Val, Val)> {
    let t = const_term(core, "T")?;
    let a = const_term(core, "A")?;
    let b = const_term(core, "B")?;
    let p = const_term(core, "P")?;
    let p2 = const_term(core, "P2")?;
    let a0 = const_term(core, "a0")?;
    let d0 = const_term(core, "d0")?;
    let mut left = if is_lam { a0 } else { a };
    let mut right = if is_lam { d0 } else { a };
    for idx in (0..depth).rev() {
        let (ld, rd) = if idx == 0 {
            (t, if mismatch_at == Some(0) { a } else { t })
        } else {
            let shift = u32::try_from(idx.saturating_sub(1)).map_err(|_| "shift")?;
            let bv = core
                .make(Node::BVar(shift))
                .map_err(|err| format!("{err:?}"))?;
            let ld = core
                .make(Node::App(p, bv))
                .map_err(|err| format!("{err:?}"))?;
            let rd = if mismatch_at == Some(idx) {
                b
            } else {
                core.make(Node::App(p2, bv))
                    .map_err(|err| format!("{err:?}"))?
            };
            (ld, rd)
        };
        left = core
            .make(if is_lam {
                Node::Lam(ld, left)
            } else {
                Node::Pi(ld, left)
            })
            .map_err(|err| format!("{err:?}"))?;
        right = core
            .make(if is_lam {
                Node::Lam(rd, right)
            } else {
                Node::Pi(rd, right)
            })
            .map_err(|err| format!("{err:?}"))?;
    }
    Ok((eval_top(core, left)?, eval_top(core, right)?))
}

#[test]
fn domain_mismatch_and_errors_restore_vars_len() -> Made<()> {
    let script = base_script()?;
    for is_lam in [false, true] {
        for depth in [1_usize, 5, 32, 64] {
            for mismatch in [
                None,
                Some(0),
                Some(1.min(depth.saturating_sub(1))),
                Some(depth >> 1),
                Some(depth.saturating_sub(1)),
            ] {
                let mut session = open_session(&script, setup_with(Switches::ALL, BIG_LIMITS))?;
                inside_ok(&mut session, |core| {
                    core.reset();
                    let (lv, rv) = build_nested_dep_pair(core, depth, mismatch, is_lam)?;
                    let before = core.heap.vars_len();
                    let res = core
                        .resolve(super::Step::Binders(lv, rv))
                        .map_err(|err| format!("{err:?}"))?;
                    let after = core.heap.vars_len();
                    assert_eq!(
                        after, before,
                        "vars leaked lam={is_lam} depth={depth} mismatch={mismatch:?}"
                    );
                    assert_eq!(
                        res,
                        mismatch.is_none(),
                        "lam={is_lam} depth={depth} mismatch={mismatch:?}"
                    );
                    Ok(())
                })?;
            }
        }
    }

    for max_steps in [1_u64, 2, 3, 5, 10, 20, 40, 80, 160, 320] {
        let mut session = open_session(&script, setup_with(Switches::ALL, BIG_LIMITS))?;
        inside_ok(&mut session, |core| {
            core.reset();
            let (lv, rv) = build_nested_dep_pair(core, 40, Some(30), false)?;
            core.limits.max_steps = max_steps;
            core.ceiling = max_steps;
            core.steps = 0;
            let before = core.heap.vars_len();
            let res = core.resolve(super::Step::Binders(lv, rv));
            assert_eq!(core.heap.vars_len(), before, "max_steps={max_steps}");
            assert!(
                matches!(res, Ok(false) | Err(Code::STEPS)),
                "max_steps={max_steps}: {res:?}"
            );
            Ok(())
        })?;
    }

    let base_nodes = {
        let mut session = open_session(&script, setup_with(Switches::ALL, BIG_LIMITS))?;
        inside_ok(&mut session, |core| {
            core.reset();
            let _ = build_nested_dep_pair(core, 40, Some(35), false)?;
            Ok(core.heap.size())
        })?
    };
    for delta in [1_usize, 4, 16, 40, 80, 160] {
        let max_nodes =
            u32::try_from(base_nodes.saturating_add(delta)).unwrap_or(BIG_LIMITS.max_nodes);
        let limits = Limits {
            max_nodes,
            ..BIG_LIMITS
        };
        let mut session = open_session(&script, setup_with(Switches::ALL, limits))?;
        inside_ok(&mut session, |core| {
            core.reset();
            let Ok((lv, rv)) = build_nested_dep_pair(core, 40, Some(35), false) else {
                return Ok(());
            };
            let before = core.heap.vars_len();
            let res = core.resolve(super::Step::Binders(lv, rv));
            assert_eq!(core.heap.vars_len(), before, "nodes delta={delta}");
            assert!(
                res == Ok(false) || res == Err(Code::from(Fail::Nodes)),
                "nodes delta={delta}: {res:?}"
            );
            Ok(())
        })?;
    }
    Ok(())
}

fn check_pair_fresh(script: &Script, switches: Switches, depth: usize, neg: bool) -> Made<bool> {
    let mut session = open_session(script, setup_with(switches, BIG_LIMITS))?;
    inside_ok(&mut session, |core| {
        core.reset();
        let a = const_term(core, "A")?;
        let d = const_term(core, if neg { "B" } else { "D" })?;
        let l = build_pi_tower(core, a, depth)?;
        let r = build_pi_tower(core, d, depth)?;
        let (lv, rv) = (eval_top(core, l)?, eval_top(core, r)?);
        let before = core.heap.vars_len();
        let res = core.conv(lv, rv).map_err(|err| format!("{err:?}"))?;
        assert_eq!(core.heap.vars_len(), before);
        Ok(res)
    })
}

fn open_shadowing_script(far: bool, mismatch: bool) -> Made<Script> {
    let depth = if far { 34_usize } else { 2_usize };
    let mut text = String::from(BASE_SCRIPT);
    let mut ty_l = String::new();
    let mut ty_r = String::new();
    let mut closes = String::new();
    for idx in 0..depth {
        let _ = write!(ty_l, "(! (v{idx} T) ");
        let _ = write!(ty_r, "(! (v{idx} T) ");
        closes.push(')');
    }
    let lhs_app = "(P v0)";
    let rhs_app = if mismatch { "(Q v0)" } else { "(P2 v0)" };
    let _ = write!(ty_l, "(! (w {lhs_app}) {lhs_app}){closes}");
    let _ = write!(ty_r, "(! (w {rhs_app}) {rhs_app}){closes}");
    let _ = writeln!(text, "(axiom shL () {ty_l})");
    let _ = writeln!(text, "(axiom shR () {ty_r})");
    Script::parse(&text)
}

fn check_nonzero_root_controls() -> Made<()> {
    let poly = Script::parse(
        "(axiom U (u) (S u))\n\
         (axiom A () Prop)\n\
         (def P (u) (S u) (-> A (-> A (@ U u))))\n\
         (axiom f1 () (@ P 1))\n\
         (axiom f2 () (@ P 2))\n",
    )?;
    for (mismatch, open) in [(true, true), (false, true), (true, false), (false, false)] {
        let mut session = open_session(&poly, setup_with(Switches::ALL, BIG_LIMITS))?;
        let got = inside_ok(&mut session, |core| {
            core.reset();
            let p_id = core.names.lookup("P").ok_or("P")?;
            let zero = core.levels.zero();
            let one = core.levels.succ(zero).ok_or("one")?;
            let two = core.levels.succ(one).ok_or("two")?;
            let l_list = core
                .heap
                .terms
                .level_list(&[one])
                .map_err(|err| format!("{err:?}"))?;
            let r_list = core
                .heap
                .terms
                .level_list(&[if mismatch { two } else { one }])
                .map_err(|err| format!("{err:?}"))?;
            let r1 = core
                .const_root(p_id, l_list)
                .map_err(|err| format!("{err:?}"))?;
            let r2 = core
                .const_root(p_id, r_list)
                .map_err(|err| format!("{err:?}"))?;
            assert_ne!(r1, 0);
            assert_ne!(r2, 0);
            assert_eq!(r1 != r2, mismatch);
            let p_params = core.constant(p_id).map_or(0, |c| c.params);
            let u_name = *core
                .library
                .params(p_params)
                .map_err(|err| format!("{err:?}"))?
                .first()
                .ok_or("missing param")?;
            let u_lvl = core.levels.param(u_name).ok_or("missing level param")?;
            let u_term = const_term_level(core, "U", u_lvl)?;
            let a = const_term(core, "A")?;
            let tail = build_pi_spine(core, a, u_term, 16)?;
            let mut body = *tail.last().ok_or("tail")?;
            if open {
                let bound = core.make(Node::BVar(0)).map_err(|err| format!("{err:?}"))?;
                let shared = core
                    .make(Node::Pi(bound, body))
                    .map_err(|err| format!("{err:?}"))?;
                let ty = core
                    .make(Node::Sort(zero))
                    .map_err(|err| format!("{err:?}"))?;
                body = core
                    .make(Node::Pi(ty, shared))
                    .map_err(|err| format!("{err:?}"))?;
            }
            let s1 = core.heap.scope(r1).map_err(|err| format!("{err:?}"))?;
            let s2 = core.heap.scope(r2).map_err(|err| format!("{err:?}"))?;
            let lv = core.eval(body, &s1).map_err(|err| format!("{err:?}"))?;
            let rv = core.eval(body, &s2).map_err(|err| format!("{err:?}"))?;
            if open && let Node::Pi(ty, shared) = core.node(body) {
                let warm = (|| -> Res<bool> {
                    let var = core.make(Node::BVar(0))?;
                    let other = core.make(Node::Pi(var, shared))?;
                    let dom = core.eval(ty, &s1)?;
                    let scope = core.heap.bind(&s1, dom)?;
                    let value = core.eval(other, &scope)?;
                    core.conv(lv, value)
                })();
                assert_eq!(warm, Ok(true));
            }
            let before = core.heap.vars_len();
            let res = core.conv(lv, rv).map_err(|err| format!("{err:?}"))?;
            assert_eq!(core.heap.vars_len(), before);
            Ok(res)
        })?;
        assert_eq!(
            got, !mismatch,
            "nonzero root mismatch={mismatch} open={open}"
        );
    }
    Ok(())
}

fn check_universe_and_kind_controls(script: &Script) -> Made<()> {
    for (mismatch, expect) in [(true, false), (false, true)] {
        let mut session = open_session(script, setup_with(Switches::ALL, BIG_LIMITS))?;
        let got = inside_ok(&mut session, |core| {
            core.reset();
            let zero = core.levels.zero();
            let one = core.levels.succ(zero).ok_or("succ")?;
            let u0 = const_term_level(core, "U", zero)?;
            let u1 = const_term_level(core, "U", one)?;
            let a = const_term(core, "A")?;
            let l = build_pi_spine(core, a, u0, 40)?;
            let r = build_pi_spine(core, a, if mismatch { u1 } else { u0 }, 40)?;
            let (&lt, &rt) = l.last().zip(r.last()).ok_or("empty")?;
            let (lv, rv) = (eval_top(core, lt)?, eval_top(core, rt)?);
            let before = core.heap.vars_len();
            let res = core.conv(lv, rv).map_err(|err| format!("{err:?}"))?;
            assert_eq!(core.heap.vars_len(), before);
            Ok(res)
        })?;
        assert_eq!(got, expect, "universe root mismatch={mismatch}");
    }
    check_nonzero_root_controls()?;
    for (mismatch, expect) in [(true, false), (false, true)] {
        let mut session = open_session(script, setup_with(Switches::ALL, BIG_LIMITS))?;
        let got = inside_ok(&mut session, |core| {
            core.reset();
            let a = const_term(core, "A")?;
            let d = const_term(core, "D")?;
            let a0 = const_term(core, "a0")?;
            let pi_leaf = core
                .make(Node::Pi(a, a))
                .map_err(|err| format!("{err:?}"))?;
            let lam_leaf = core
                .make(Node::Lam(a, a0))
                .map_err(|err| format!("{err:?}"))?;
            let lt = core
                .make(Node::Pi(a, pi_leaf))
                .map_err(|err| format!("{err:?}"))?;
            let rt = core
                .make(Node::Pi(d, if mismatch { lam_leaf } else { pi_leaf }))
                .map_err(|err| format!("{err:?}"))?;
            let (lv, rv) = (eval_top(core, lt)?, eval_top(core, rt)?);
            core.conv(lv, rv).map_err(|err| format!("{err:?}"))
        })?;
        assert_eq!(got, expect, "pi vs lam mismatch={mismatch}");
    }
    Ok(())
}

#[test]
fn adversarial_negative_controls_in_fresh_checkers() -> Made<()> {
    let script = base_script()?;
    for (switches, depth) in [
        (Switches::ALL, 120_usize),
        (Switches::NONE, 12),
        (without(4), 12),
        (without(7), 120),
    ] {
        assert!(!check_pair_fresh(&script, switches, depth, true)?);
        assert!(check_pair_fresh(&script, switches, depth, false)?);
    }
    check_universe_and_kind_controls(&script)?;

    for far in [false, true] {
        for (mismatch, expect) in [(true, false), (false, true)] {
            let sh = open_shadowing_script(far, mismatch)?;
            let mut session = open_session(&sh, setup_with(Switches::ALL, BIG_LIMITS))?;
            let got = inside_ok(&mut session, |core| {
                core.reset();
                let l_id = core.names.lookup("shL").ok_or("shL")?;
                let r_id = core.names.lookup("shR").ok_or("shR")?;
                let lv = core
                    .heap
                    .make(Cell::Const {
                        name: l_id,
                        levels: 0,
                    })
                    .map_err(|err| format!("{err:?}"))?;
                let rv = core
                    .heap
                    .make(Cell::Const {
                        name: r_id,
                        levels: 0,
                    })
                    .map_err(|err| format!("{err:?}"))?;
                let lt = core.infer(lv).map_err(|err| format!("{err:?}"))?;
                let rt = core.infer(rv).map_err(|err| format!("{err:?}"))?;
                let before = core.heap.vars_len();
                let res = core.conv(lt, rt).map_err(|err| format!("{err:?}"))?;
                assert_eq!(core.heap.vars_len(), before);
                Ok(res)
            })?;
            assert_eq!(got, expect, "shadowing far={far} mismatch={mismatch}");
        }
    }

    let mut session = open_session(&script, setup_with(Switches::ALL, BIG_LIMITS))?;
    inside_ok(&mut session, |core| {
        core.reset();
        let a = const_term(core, "A")?;
        let d = const_term(core, "D")?;
        let b = const_term(core, "B")?;
        let l_t = build_pi_spine(core, a, a, 80)?;
        let r_bad = build_pi_spine(core, d, b, 80)?;
        let r_ok = build_pi_spine(core, d, d, 80)?;
        let mut l_vals = Vec::new();
        let mut bad_vals = Vec::new();
        let mut ok_vals = Vec::new();
        for &t in &l_t {
            l_vals.push(eval_top(core, t)?);
        }
        for &t in &r_bad {
            bad_vals.push(eval_top(core, t)?);
        }
        for &t in &r_ok {
            ok_vals.push(eval_top(core, t)?);
        }
        let (&lv, &bv, &ov) = (
            l_vals.last().ok_or("l")?,
            bad_vals.last().ok_or("b")?,
            ok_vals.last().ok_or("o")?,
        );
        assert!(!core.conv(lv, bv).map_err(|err| format!("{err:?}"))?);
        assert!(core.conv(lv, ov).map_err(|err| format!("{err:?}"))?);
        for k in 1..l_vals.len() {
            let (Some(&li), Some(&bi), Some(&oi)) =
                (l_vals.get(k), bad_vals.get(k), ok_vals.get(k))
            else {
                return Err(String::from("missing val"));
            };
            assert!(
                !core.conv(li, bi).map_err(|err| format!("{err:?}"))?,
                "expected reject at k={k}"
            );
            assert!(
                core.conv(li, oi).map_err(|err| format!("{err:?}"))?,
                "expected accept at k={k}"
            );
        }
        Ok(())
    })?;
    Ok(())
}

fn check_tight_tower_budgets(script: &Script) -> Made<()> {
    let (min_steps, base_nodes) = {
        let mut s = open_session(script, setup_with(Switches::ALL, BIG_LIMITS))?;
        inside_ok(&mut s, |core| {
            core.reset();
            let a = const_term(core, "A")?;
            let d = const_term(core, "D")?;
            let lt = build_pi_tower(core, a, 80)?;
            let rt = build_pi_tower(core, d, 80)?;
            let (lv, rv) = (eval_top(core, lt)?, eval_top(core, rt)?);
            let nodes = core.heap.size();
            core.steps = 0;
            assert!(core.conv(lv, rv).map_err(|err| format!("{err:?}"))?);
            Ok((core.steps, nodes))
        })?
    };
    let mut s_exact = open_session(script, setup_with(Switches::ALL, BIG_LIMITS))?;
    inside_ok(&mut s_exact, |core| {
        core.reset();
        let a = const_term(core, "A")?;
        let d = const_term(core, "D")?;
        let lt = build_pi_tower(core, a, 80)?;
        let rt = build_pi_tower(core, d, 80)?;
        let (lv, rv) = (eval_top(core, lt)?, eval_top(core, rt)?);
        core.limits.max_steps = min_steps;
        core.ceiling = min_steps;
        core.steps = 0;
        let before = core.heap.vars_len();
        assert!(core.conv(lv, rv).map_err(|err| format!("{err:?}"))?);
        assert_eq!(core.heap.vars_len(), before);
        Ok(())
    })?;
    let mut s_under = open_session(script, setup_with(Switches::ALL, BIG_LIMITS))?;
    inside_ok(&mut s_under, |core| {
        core.reset();
        let a = const_term(core, "A")?;
        let d = const_term(core, "D")?;
        let lt = build_pi_tower(core, a, 80)?;
        let rt = build_pi_tower(core, d, 80)?;
        let (lv, rv) = (eval_top(core, lt)?, eval_top(core, rt)?);
        core.limits.max_steps = min_steps.saturating_sub(1);
        core.ceiling = core.limits.max_steps;
        core.steps = 0;
        let before = core.heap.vars_len();
        assert_eq!(core.conv(lv, rv), Err(Code::STEPS));
        assert_eq!(core.heap.vars_len(), before);
        Ok(())
    })?;
    let tight_limits = Limits {
        max_nodes: u32::try_from(base_nodes.saturating_add(16)).unwrap_or(BIG_LIMITS.max_nodes),
        ..BIG_LIMITS
    };
    let mut s_nodes = open_session(script, setup_with(Switches::ALL, tight_limits))?;
    inside_ok(&mut s_nodes, |core| {
        core.reset();
        let a = const_term(core, "A")?;
        let d = const_term(core, "D")?;
        let lt = build_pi_tower(core, a, 80)?;
        let rt = build_pi_tower(core, d, 80)?;
        let (lv, rv) = (eval_top(core, lt)?, eval_top(core, rt)?);
        let before = core.heap.vars_len();
        let res = core.conv(lv, rv);
        assert_eq!(core.heap.vars_len(), before);
        assert_eq!(res, Ok(true));
        Ok(())
    })
}

fn admit_seven_decl_batch(max_steps: u64, switches: Switches) -> Result<(), String> {
    let limits = Limits {
        max_steps,
        ..BIG_LIMITS
    };
    let mut tables = Tables::new(limits, limits.max_nodes);
    let zero = tables.push_level(Level::Zero).ok_or("zero")?;
    let empty_lv = tables.intern_levels(&[]).ok_or("lv")?;
    let n_a = tables.intern_name("A").ok_or("A")?;
    let n_d = tables.intern_name("D").ok_or("D")?;
    let n_e = tables.intern_name("E").ok_or("E")?;
    let n_f = tables.intern_name("F").ok_or("F")?;
    let n_x = tables.intern_name("x").ok_or("x")?;
    let mut push = |node| tables.push_export(node).ok_or("push");
    let prop = push(ExportNode::Sort(zero))?;
    let e_a = push(ExportNode::Const(n_a, empty_lv))?;
    let e_d = push(ExportNode::Const(n_d, empty_lv))?;
    let e_e = push(ExportNode::Const(n_e, empty_lv))?;
    let e_f = push(ExportNode::Const(n_f, empty_lv))?;
    let e_x = push(ExportNode::Const(n_x, empty_lv))?;
    let e_aa = push(ExportNode::Forall(e_a, e_a))?;
    let inner_a = push(ExportNode::Forall(e_aa, e_a))?;
    let ty_x = push(ExportNode::Forall(e_a, inner_a))?;
    let ty_y = push(ExportNode::Forall(e_d, inner_a))?;
    let inner_f = push(ExportNode::Forall(e_aa, e_f))?;
    let ty_z = push(ExportNode::Forall(e_a, inner_f))?;
    let expr = |tables: &Tables, id| tables.resolve_export(id).unwrap_or(ExprId(0));
    let header = |name: &str, ty| DeclarationHeader {
        name: String::from(name),
        level_params: Vec::new(),
        ty,
    };
    let abbrev = |name: &str, ty, value| Declaration::Definition {
        header: header(name, ty),
        value,
        hints: ReducibilityHint::Abbrev,
        safety: Safety::Safe,
        all: alloc::vec![String::from(name)],
    };
    let decls = [
        Declaration::Axiom {
            header: header("A", expr(&tables, prop)),
            is_unsafe: false,
        },
        abbrev("D", expr(&tables, prop), expr(&tables, e_a)),
        abbrev("E", expr(&tables, prop), expr(&tables, e_d)),
        abbrev("F", expr(&tables, prop), expr(&tables, e_e)),
        Declaration::Axiom {
            header: header("x", expr(&tables, ty_x)),
            is_unsafe: false,
        },
        abbrev("y", expr(&tables, ty_y), expr(&tables, e_x)),
        abbrev("z", expr(&tables, ty_z), expr(&tables, e_x)),
    ];
    let policy = AxiomPolicy::custom(["A", "x"]);
    let mut checker =
        Checker::new(&mut tables, policy, limits, switches, true).map_err(|e| format!("{e:?}"))?;
    checker
        .admit(&mut tables, &decls)
        .map_err(|e| format!("{e:?}"))
}

#[test]
fn astra_seven_decl_batch_accepts_at_max_steps_18() -> Made<()> {
    admit_seven_decl_batch(18, Switches::ALL)?;
    assert!(admit_seven_decl_batch(17, Switches::ALL).is_err());
    Ok(())
}

#[test]
fn switches_none_never_shortcuts_identical_inner_pi() -> Made<()> {
    let script = base_script()?;
    let run = |switches: Switches, depth: usize| -> Made<(bool, u64)> {
        let mut session = open_session(&script, setup_with(switches, BIG_LIMITS))?;
        inside_ok(&mut session, |core| {
            core.reset();
            let a = const_term(core, "A")?;
            let d = const_term(core, "D")?;
            let tail = build_pi_spine(core, a, a, depth)?;
            let &inner = tail.last().ok_or("tail")?;
            let lt = core
                .make(Node::Pi(a, inner))
                .map_err(|err| format!("{err:?}"))?;
            let rt = core
                .make(Node::Pi(d, inner))
                .map_err(|err| format!("{err:?}"))?;
            let (lv, rv) = (eval_top(core, lt)?, eval_top(core, rt)?);
            core.steps = 0;
            let before = core.heap.vars_len();
            let ok = core.conv(lv, rv).map_err(|err| format!("{err:?}"))?;
            assert_eq!(core.heap.vars_len(), before);
            Ok((ok, core.steps))
        })
    };
    let (tiny_all, _tiny_all_steps) = run(Switches::ALL, 1)?;
    let (tiny_none, tiny_none_steps) = run(Switches::NONE, 1)?;
    assert!(tiny_all && tiny_none);
    let (deep_all, deep_all_steps) = run(Switches::ALL, 40)?;
    let (deep_none, deep_none_steps) = run(Switches::NONE, 40)?;
    let (deep_no4, deep_no4_steps) = run(without(4), 40)?;
    assert!(deep_all && deep_none && deep_no4);
    assert!(
        deep_all_steps < deep_none_steps,
        "all={deep_all_steps} none={deep_none_steps}"
    );
    assert!(
        deep_none_steps > tiny_none_steps.saturating_add(40),
        "none unexpectedly shortcut: deep={deep_none_steps} tiny={tiny_none_steps}"
    );
    assert!(
        deep_no4_steps > deep_all_steps.saturating_add(35),
        "no4 unexpectedly shortcut: no4={deep_no4_steps} all={deep_all_steps}"
    );
    let _ = (tiny_all, tiny_none);
    Ok(())
}

#[test]
fn caches_conv_eviction_guard_preserves_sentinels_and_random_parity() -> Made<()> {
    let script = base_script()?;
    let mut session = open_session(&script, setup_with(Switches::ALL, BIG_LIMITS))?;
    inside_ok(&mut session, |core| {
        core.reset();
        let sentinel_count = 131_069_usize;
        for idx in 0..sentinel_count {
            let lo = u32::try_from(idx.saturating_add(1_000_000)).map_err(|_| "lo")?;
            let hi = lo.saturating_add(1);
            core.caches.conv.set(pair_key(Val(lo), Val(hi)), 1);
        }
        assert_eq!(core.caches.conv.held(), sentinel_count);
        let a = const_term(core, "A")?;
        let d = const_term(core, "D")?;
        let l_terms = build_pi_spine(core, a, a, 2000)?;
        let r_terms = build_pi_spine(core, d, d, 2000)?;
        for (&lt, &rt) in l_terms.iter().zip(r_terms.iter()) {
            let _ = eval_top(core, lt)?;
            let _ = eval_top(core, rt)?;
        }
        let (&lt, &rt) = l_terms.last().zip(r_terms.last()).ok_or("empty")?;
        let (lv, rv) = (eval_top(core, lt)?, eval_top(core, rt)?);
        let before = core.heap.vars_len();
        assert!(core.conv(lv, rv).map_err(|err| format!("{err:?}"))?);
        assert_eq!(core.heap.vars_len(), before);
        assert_eq!(
            core.caches.conv.held(),
            sentinel_count.saturating_add(2),
            "intermediate binder entries polluted caches.conv"
        );
        for idx in 0..sentinel_count {
            let lo = u32::try_from(idx.saturating_add(1_000_000)).map_err(|_| "lo")?;
            let hi = lo.saturating_add(1);
            assert_eq!(
                core.caches.conv.get(pair_key(Val(lo), Val(hi))),
                Some(1),
                "sentinel evicted at {idx}"
            );
        }
        Ok(())
    })?;

    let mut rng = Random::new(0xC0B1_0314);
    for case in 0..24_usize {
        let depth = 4_usize.saturating_add(rng.below(90));
        let is_lam = rng.below(2) == 0;
        let mismatch = if rng.below(2) == 0 {
            None
        } else {
            Some(rng.below(depth))
        };
        let mut results = Vec::new();
        let mut steps_all = 0_u64;
        let mut steps_none = 0_u64;
        for switches in [Switches::ALL, Switches::NONE, without(4), without(7)] {
            let mut s = open_session(&script, setup_with(switches, BIG_LIMITS))?;
            let (res, steps) = inside_ok(&mut s, |core| {
                core.reset();
                let (lv, rv) = build_nested_dep_pair(core, depth, mismatch, is_lam)?;
                core.steps = 0;
                let before = core.heap.vars_len();
                let ok = core.conv(lv, rv).map_err(|err| format!("{err:?}"))?;
                assert_eq!(core.heap.vars_len(), before);
                Ok((ok, core.steps))
            })?;
            if switches == Switches::ALL {
                steps_all = steps;
            }
            if switches == Switches::NONE {
                steps_none = steps;
            }
            results.push(res);
        }
        let expected = mismatch.is_none();
        assert!(
            results.iter().all(|&r| r == expected),
            "case={case} depth={depth} lam={is_lam} mismatch={mismatch:?} got={results:?}"
        );
        assert!(
            steps_all <= steps_none,
            "case={case}: all={steps_all} > none={steps_none}"
        );
    }
    check_tight_tower_budgets(&script)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Capture {
    Equal,
    Different,
    Missing,
    Swapped,
}

#[derive(Clone, Copy, Debug)]
struct OpenDag {
    depth: u32,
    index: u32,
    lam: bool,
    count: u32,
}

impl OpenDag {
    fn run(self, switches: Switches, limits: Limits, capture: Capture) -> Res<(bool, u64)> {
        let tables = Tables::new(BIG_LIMITS, BIG_LIMITS.max_nodes);
        let library = Library::new(Vec::new());
        let mut core = Core::new(&tables, &library, limits, switches, true, None);
        let binder = if self.lam { Node::Lam } else { Node::Pi };
        let zero = core.levels.zero();
        let prop = core.make(Node::Sort(zero))?;
        let dom = core.eval(prop, &Scope::empty())?;
        let mut tail = core.make(Node::BVar(self.depth.saturating_add(self.index)))?;
        for _ in 0..self.depth {
            tail = core.make(binder(prop, tail))?;
        }
        let left = core.make(binder(prop, tail))?;
        let level = core.levels.succ(zero).ok_or(Fail::Nodes)?;
        for occurrence in 0..self.count {
            let var = core.make(Node::BVar(self.index.saturating_add(occurrence)))?;
            let right = core.make(binder(var, tail))?;
            let capture = if occurrence.saturating_add(1) == self.count {
                capture
            } else {
                Capture::Equal
            };
            let value = if capture == Capture::Missing {
                Val::NONE
            } else {
                core.sort(level)?
            };
            let mut close = |term, val| {
                let mut scope = Scope::empty();
                for _ in 0..=occurrence {
                    core.heap.extend(&mut scope, dom)?;
                }
                core.heap.extend(&mut scope, val)?;
                for _ in 1..self.index {
                    core.heap.extend(&mut scope, dom)?;
                }
                core.eval(term, &scope)
            };
            let a = close(left, value)?;
            let b = if capture == Capture::Different {
                close(left, dom)?
            } else {
                close(right, value)?
            };
            assert_ne!(a, b);
            if switches == Switches::ALL && core.heap.terms.get(tail).uses_bound() {
                core.heap.local(0, dom)?;
            }
            let before = (core.heap.vars_len(), core.heap.size(), core.steps);
            let result = core.conv(a, b);
            assert_eq!(core.heap.vars_len(), before.0);
            if !result? {
                return Ok((false, core.steps));
            }
            if switches == Switches::ALL && occurrence != 0 && self.depth >= 4 && self.index < 256 {
                assert_eq!(core.steps.saturating_sub(before.2), 3, "{self:?}");
                assert_eq!(core.heap.size(), before.1);
            }
        }
        Ok((true, core.steps))
    }
}

#[test]
fn shared_open_binders_scale_with_occurrences_and_respect_limits() -> Res<()> {
    for lam in [false, true] {
        for index in [2, 30, 31, 63, 64, 129] {
            for depth in [32_u32, 96] {
                let dag = OpenDag {
                    depth,
                    index,
                    lam,
                    count: depth,
                };
                let (ok, fast) = dag.run(Switches::ALL, BIG_LIMITS, Capture::Equal)?;
                let (slow_ok, slow) = dag.run(Switches::NONE, BIG_LIMITS, Capture::Equal)?;
                let n = u64::from(depth);
                assert!(ok && slow_ok);
                assert_eq!(fast, 1_u64.saturating_add(n.saturating_mul(6)));
                assert_eq!(
                    slow,
                    1_u64.saturating_add(n.saturating_mul(n.saturating_mul(3).saturating_add(6)))
                );
                assert!(
                    dag.run(without(4), BIG_LIMITS, Capture::Equal)?.1 > fast.saturating_mul(5)
                );
            }
        }
    }
    for depth in 1..=3 {
        let tiny = OpenDag {
            depth,
            index: 2,
            lam: false,
            count: 3,
        };
        assert_eq!(
            tiny.run(Switches::ALL, BIG_LIMITS, Capture::Equal),
            tiny.run(without(4), BIG_LIMITS, Capture::Equal)
        );
    }
    let dag = OpenDag {
        depth: 40,
        index: 64,
        lam: false,
        count: 3,
    };
    for switches in [Switches::NONE, Switches::ALL] {
        let (ok, max_steps) = dag.run(switches, BIG_LIMITS, Capture::Equal)?;
        assert!(ok);
        let tight = Limits {
            max_steps,
            max_nodes: 267,
            max_depth: 1,
        };
        assert_eq!(
            dag.run(switches, tight, Capture::Equal),
            Ok((true, max_steps))
        );
        for (limits, error) in [
            (
                Limits {
                    max_steps: max_steps.saturating_sub(1),
                    ..tight
                },
                Code::STEPS,
            ),
            (
                Limits {
                    max_nodes: tight.max_nodes.saturating_sub(1),
                    ..tight
                },
                Fail::Nodes.into(),
            ),
            (
                Limits {
                    max_depth: 0,
                    ..tight
                },
                Code::DEPTH,
            ),
        ] {
            assert_eq!(dag.run(switches, limits, Capture::Equal), Err(error));
        }
        assert!(dag.run(Switches::ALL, tight, Capture::Equal)?.0);
    }
    Ok(())
}

#[test]
fn open_binder_dags_differentiate_live_missing_and_tampered_captures() -> Res<()> {
    let mut rng = Random::new(0x0359_F26B);
    for index in [2, 30, 31, 63, 64, 130, 256].into_iter().chain(
        (0..32).map(|_| 2_u32.saturating_add(u32::try_from(rng.below(160)).unwrap_or_default())),
    ) {
        for lam in [false, true] {
            let dag = OpenDag {
                depth: index.wrapping_rem(47).saturating_add(4),
                index,
                lam,
                count: 3,
            };
            for switches in [Switches::ALL, Switches::NONE] {
                for dag in [OpenDag { count: 1, ..dag }, dag] {
                    assert!(dag.run(switches, BIG_LIMITS, Capture::Equal)?.0);
                    assert!(!dag.run(switches, BIG_LIMITS, Capture::Different)?.0);
                    assert_eq!(
                        dag.run(switches, BIG_LIMITS, Capture::Missing),
                        Err(Fail::Loose.into())
                    );
                }
            }
        }
    }
    Ok(())
}

fn chained_open_budget(switches: Switches, max_depth: u32, skip_first: bool) -> Res<bool> {
    let limits = Limits {
        max_depth,
        ..LIMITS
    };
    let tables = Tables::new(limits, limits.max_nodes);
    let library = Library::new(Vec::new());
    let mut core = Core::new(&tables, &library, limits, switches, true, None);
    let zero = core.levels.zero();
    let one = core.levels.succ(zero).ok_or(Fail::Nodes)?;
    let prop = core.make(Node::Sort(zero))?;
    let ty = core.make(Node::Sort(one))?;
    let var = core.make(Node::BVar(0))?;
    let d = core.make(Node::Let(ty, prop, var))?;
    let top = Scope::empty();
    if !skip_first {
        let leaf = core.make(Node::BVar(3))?;
        let inner = core.make(Node::Pi(prop, leaf))?;
        let body = core.make(Node::Pi(prop, inner))?;
        let tail = core.make(Node::Pi(d, body))?;
        let left = core.make(Node::Pi(ty, tail))?;
        let right = core.make(Node::Pi(var, tail))?;
        let value = core.eval(ty, &top)?;
        let scope = core.heap.bind(&top, value)?;
        let a = core.eval(left, &scope)?;
        let b = core.eval(right, &scope)?;
        assert!(core.conv(a, b)?);
        assert_eq!(core.fixed.get(d) != Val::NONE, switches == Switches::ALL);
        assert_eq!(
            !core.heap.warm_binders.slots.is_empty(),
            switches == Switches::ALL
        );
    }
    let mut outer = |term| {
        let dom = core.make(Node::Pi(term, prop))?;
        let pi = core.make(Node::Pi(dom, prop))?;
        core.eval(pi, &top)
    };
    let (a, b) = (outer(d)?, outer(prop)?);
    let result = core.conv(a, b);
    core.reset();
    assert_eq!(core.heap.warm_binders, WarmBinders::default());
    result
}

#[test]
fn first_open_walk_preserves_later_closed_evaluation_depth() {
    for switches in [Switches::ALL, Switches::NONE] {
        for skip_first in [false, true] {
            let warm = !skip_first && switches == Switches::ALL;
            assert_eq!(
                chained_open_budget(switches, 2, skip_first),
                if warm { Ok(true) } else { Err(Code::DEPTH) }
            );
            assert_eq!(chained_open_budget(switches, 3, skip_first), Ok(true));
        }
    }
}

fn changed_function_budget(switches: Switches, max_depth: u32, change: bool) -> Res<bool> {
    let limits = Limits {
        max_depth,
        ..LIMITS
    };
    let tables = Tables::new(limits, limits.max_nodes);
    let library = Library::new(Vec::new());
    let mut core = Core::new(&tables, &library, limits, switches, true, None);
    let zero = core.levels.zero();
    let one = core.levels.succ(zero).ok_or(Fail::Nodes)?;
    let prop = core.make(Node::Sort(zero))?;
    let ty = core.make(Node::Sort(one))?;
    let var = core.make(Node::BVar(0))?;
    let d = core.make(Node::Let(ty, prop, var))?;
    let function = core.make(Node::BVar(2))?;
    let app = core.make(Node::App(function, prop))?;
    let leaf = core.make(Node::BVar(3))?;
    let inner = core.make(Node::Pi(prop, leaf))?;
    let body = core.make(Node::Pi(prop, inner))?;
    let tail = core.make(Node::Pi(app, body))?;
    let left = core.make(Node::Pi(ty, tail))?;
    let right = core.make(Node::Pi(var, tail))?;
    let top = Scope::empty();
    let value = core.eval(ty, &top)?;
    for result in [prop, if change { d } else { prop }] {
        let lam = core.make(Node::Lam(ty, result))?;
        let captured = core.eval(lam, &top)?;
        let scope = core.heap.bind(&top, captured)?;
        let scope = core.heap.bind(&scope, value)?;
        let a = core.eval(left, &scope)?;
        let b = core.eval(right, &scope)?;
        assert!(core.conv(a, b)?);
        assert_eq!(
            core.fixed.get(d) != Val::NONE,
            result == d && switches == Switches::ALL
        );
    }
    let mut outer = |mut term| {
        for _ in 0..3 {
            term = core.make(Node::Pi(term, prop))?;
        }
        core.eval(term, &top)
    };
    let (a, b) = (outer(d)?, outer(prop)?);
    core.conv(a, b)
}

#[test]
fn changed_open_function_capture_preserves_later_beta_warmup() {
    for switches in [Switches::ALL, Switches::NONE] {
        for change in [false, true] {
            let warm = change && switches == Switches::ALL;
            assert_eq!(
                changed_function_budget(switches, 3, change),
                if warm { Ok(true) } else { Err(Code::DEPTH) }
            );
            assert_eq!(changed_function_budget(switches, 4, change), Ok(true));
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Warmth {
    Warm,
    OneSlot,
    Cold,
}

#[derive(Clone, Copy, Debug)]
struct TailMix {
    tails: u32,
    depth: u32,
    index: u32,
    lam: bool,
    count: u32,
}

type Spent = Vec<(u64, usize)>;

impl TailMix {
    fn run(
        self,
        switches: Switches,
        limits: Limits,
        warmth: Warmth,
        last: Capture,
    ) -> Res<(bool, Spent)> {
        let tables = Tables::new(BIG_LIMITS, BIG_LIMITS.max_nodes);
        let library = Library::new(Vec::new());
        let mut core = Core::new(&tables, &library, limits, switches, true, None);
        let binder = if self.lam { Node::Lam } else { Node::Pi };
        let zero = core.levels.zero();
        let one = core.levels.succ(zero).ok_or(Fail::Nodes)?;
        let two = core.levels.succ(one).ok_or(Fail::Nodes)?;
        let prop = core.make(Node::Sort(zero))?;
        let dom = core.eval(prop, &Scope::empty())?;
        let values = (core.sort(one)?, core.sort(two)?);
        let leaf = core.make(Node::BVar(self.depth.saturating_add(self.index)))?;
        let mut tails = Vec::new();
        for pattern in 0..self.tails {
            let mut tail = leaf;
            for nest in (0..self.depth).rev() {
                let bit = self.depth.saturating_sub(nest.saturating_add(1));
                let ty = if bit < 6 && pattern.wrapping_shr(bit) & 1 == 1 {
                    core.make(Node::BVar(nest.saturating_add(self.index)))?
                } else {
                    prop
                };
                tail = core.make(binder(ty, tail))?;
            }
            tails.push(tail);
        }
        let mut spent = Vec::new();
        for occurrence in 0..self.count {
            let pick = occurrence.checked_rem(self.tails).unwrap_or_default();
            let tail = tails
                .get(usize::try_from(pick).unwrap_or(usize::MAX))
                .copied()
                .ok_or(Fail::Nodes)?;
            let capture = if occurrence.saturating_add(1) == self.count {
                last
            } else {
                Capture::Equal
            };
            let even = pick & 1 == 0;
            let value = match capture {
                Capture::Missing => Val::NONE,
                Capture::Swapped if even => values.1,
                Capture::Swapped => values.0,
                _ if even => values.0,
                _ => values.1,
            };
            let left = core.make(binder(prop, tail))?;
            let var = core.make(Node::BVar(self.index.saturating_add(occurrence)))?;
            let right = core.make(binder(var, tail))?;
            let mut close = |term, val| {
                let mut scope = Scope::empty();
                for _ in 0..=occurrence {
                    core.heap.extend(&mut scope, dom)?;
                }
                core.heap.extend(&mut scope, val)?;
                for _ in 1..self.index {
                    core.heap.extend(&mut scope, dom)?;
                }
                core.eval(term, &scope)
            };
            let a = close(left, value)?;
            let b = if capture == Capture::Different {
                close(left, dom)?
            } else {
                close(right, value)?
            };
            assert_ne!(a, b);
            if switches == Switches::ALL && core.heap.terms.get(tail).uses_bound() {
                core.heap.local(0, dom)?;
            }
            if warmth == Warmth::Cold {
                core.heap.warm_binders = WarmBinders::default();
            }
            let before = (core.heap.vars_len(), core.heap.size(), core.steps);
            let result = core.conv(a, b);
            assert_eq!(core.heap.vars_len(), before.0);
            if !result? {
                return Ok((false, spent));
            }
            if warmth == Warmth::OneSlot {
                for slot in &mut core.heap.warm_binders.slots {
                    if slot.first() != Some(&tail.0) {
                        *slot = Default::default();
                    }
                }
            }
            spent.push((
                core.steps.saturating_sub(before.2),
                core.heap.size().saturating_sub(before.1),
            ));
        }
        Ok((true, spent))
    }
}

fn total(spent: &[(u64, usize)]) -> u64 {
    spent
        .iter()
        .map(|&(steps, _)| steps)
        .fold(0, u64::saturating_add)
}

#[test]
fn alternating_open_tails_stay_warm_in_one_bounded_table() -> Res<()> {
    for lam in [false, true] {
        for index in [2, 30, 31, 64, 130] {
            let mix = TailMix {
                tails: 64,
                depth: 24,
                index,
                lam,
                count: 256,
            };
            let (ok, warm) = mix.run(Switches::ALL, BIG_LIMITS, Warmth::Warm, Capture::Equal)?;
            let (cold_ok, cold) =
                mix.run(Switches::ALL, BIG_LIMITS, Warmth::Cold, Capture::Equal)?;
            let (none_ok, none) =
                mix.run(Switches::NONE, BIG_LIMITS, Warmth::Cold, Capture::Equal)?;
            assert!(ok && cold_ok && none_ok);
            let (first, rest) = warm.split_at(64);
            assert!(
                first.iter().zip(&cold).all(|(hot, cold)| hot.0 <= cold.0),
                "{mix:?}"
            );
            assert!(
                rest.iter().all(|&spent| spent == (3, 0)),
                "{mix:?} {rest:?}"
            );
            assert!(
                cold.iter().chain(&none).all(|&(steps, _)| steps > 24),
                "{mix:?} {cold:?}"
            );
            assert!(total(&warm).saturating_mul(3) < total(&cold), "{mix:?}");
            assert!(total(&cold) <= total(&none), "{mix:?}");
        }
    }
    Ok(())
}

fn chain_spent(core: &mut Core<'_>, length: u32, order: &[u32], warmth: Warmth) -> Res<Spent> {
    let zero = core.levels.zero();
    let prop = core.make(Node::Sort(zero))?;
    let near = core.make(Node::BVar(0))?;
    let far = core.make(Node::BVar(1))?;
    let mut chain = alloc::vec![near];
    for _ in 0..length {
        let inner = chain.last().copied().ok_or(Fail::Nodes)?;
        chain.push(core.make(Node::Pi(near, inner))?);
    }
    chain.reverse();
    let top = Scope::empty();
    let mut local = core.eval(prop, &top)?;
    let mut pairs = Vec::new();
    for &body in chain.iter().skip(1) {
        let (left, right) = (
            core.make(Node::Pi(near, body))?,
            core.make(Node::Pi(far, body))?,
        );
        let scope = core.heap.bind(&top, local)?;
        let a = core.eval(left, &scope)?;
        let scope = core.heap.bind(&scope, local)?;
        let b = core.eval(right, &scope)?;
        let level = core
            .heap
            .level(a)
            .max(core.heap.level(b))
            .max(core.heap.level(local));
        pairs.push((a, b));
        local = core.heap.local(level, local)?;
    }
    let mut spent = Vec::new();
    for &at in order {
        let (a, b) = pairs
            .get(usize::try_from(at).unwrap_or(usize::MAX))
            .copied()
            .ok_or(Fail::Nodes)?;
        assert_ne!(a, b);
        if warmth == Warmth::Cold {
            core.heap.warm_binders = WarmBinders::default();
        }
        let before = (core.heap.vars_len(), core.heap.size(), core.steps);
        assert!(core.conv(a, b)?);
        assert_eq!(core.heap.vars_len(), before.0);
        spent.push((
            core.steps.saturating_sub(before.2),
            core.heap.size().saturating_sub(before.1),
        ));
    }
    Ok(spent)
}

#[test]
fn nested_open_chains_hit_outer_to_inner_and_inner_to_outer() -> Res<()> {
    let length = 1024_u32;
    let inward: Vec<u32> = (0..length.saturating_sub(1)).collect();
    let outward: Vec<u32> = inward.iter().rev().copied().collect();
    let tables = Tables::new(BIG_LIMITS, BIG_LIMITS.max_nodes);
    let library = Library::new(Vec::new());
    for order in [&inward, &outward] {
        let mut runs = Vec::new();
        for (switches, warmth) in [
            (Switches::ALL, Warmth::Warm),
            (Switches::ALL, Warmth::Cold),
            (Switches::NONE, Warmth::Cold),
        ] {
            let mut core = Core::new(&tables, &library, BIG_LIMITS, switches, true, None);
            runs.push(chain_spent(&mut core, length, order, warmth)?);
        }
        let [warm, cold, none] = runs.as_slice() else {
            return Err(Fail::Nodes.into());
        };
        let n = u64::from(length);
        assert!(
            warm.iter()
                .skip(1)
                .all(|&spent| spent.1 == 0 && spent.0 <= 8),
            "{:?}",
            warm.get(..24)
        );
        assert!(total(warm) < n.saturating_mul(8), "{}", total(warm));
        assert!(
            total(cold) > n.saturating_mul(n).checked_div(4).unwrap_or_default(),
            "{}",
            total(cold)
        );
        assert!(total(cold) <= total(none));
    }
    let mut core = Core::new(&tables, &library, BIG_LIMITS, Switches::ALL, true, None);
    let warmed = chain_spent(&mut core, 64, &[0, 1], Warmth::Warm)?;
    assert_ne!(core.heap.warm_binders.slots.len(), 0);
    assert_ne!(core.heap.warm_binders.words.capacity(), 0);
    core.reset();
    assert_eq!(core.heap.warm_binders, WarmBinders::default());
    assert_eq!(core.heap.warm_binders.slots.capacity(), 0);
    assert_eq!(core.heap.warm_binders.words.capacity(), 0);
    let cleared = chain_spent(&mut core, 64, &[1], Warmth::Warm)?;
    let mut fresh = Core::new(&tables, &library, BIG_LIMITS, Switches::ALL, true, None);
    assert_eq!(cleared, chain_spent(&mut fresh, 64, &[1], Warmth::Warm)?);
    assert!(
        warmed
            .get(1)
            .zip(cleared.first())
            .is_some_and(|(hot, cold)| hot.0 < cold.0)
    );
    Ok(())
}

#[test]
fn multi_tail_controls_reject_tampered_missing_and_swapped_captures() -> Res<()> {
    for lam in [false, true] {
        for index in [2, 30, 31, 64, 130, 255] {
            let mix = TailMix {
                tails: 64,
                depth: 12,
                index,
                lam,
                count: 130,
            };
            for (switches, warmth) in [
                (Switches::ALL, Warmth::Warm),
                (Switches::ALL, Warmth::Cold),
                (Switches::NONE, Warmth::Cold),
            ] {
                assert!(!mix.run(switches, BIG_LIMITS, warmth, Capture::Different)?.0);
                assert_eq!(
                    mix.run(switches, BIG_LIMITS, warmth, Capture::Missing),
                    Err(Fail::Loose.into())
                );
                let (ok, spent) = mix.run(switches, BIG_LIMITS, warmth, Capture::Swapped)?;
                assert!(ok);
                assert!(
                    spent.last().is_some_and(|&(steps, _)| steps > 12),
                    "{mix:?}"
                );
            }
        }
    }
    Ok(())
}

fn least(high: u64, mut passes: impl FnMut(u64) -> bool) -> u64 {
    let (mut low, mut high) = (0_u64, high);
    assert!(passes(high));
    while low < high {
        let mid = low.midpoint(high);
        if passes(mid) {
            high = mid;
        } else {
            low = mid.saturating_add(1);
        }
    }
    for limit in high.saturating_sub(4)..=high.saturating_add(4) {
        assert_eq!(passes(limit), limit >= high, "{limit} around {high}");
    }
    assert!(passes(high.saturating_mul(2)));
    high
}

#[test]
fn multi_tail_budget_cliffs_are_monotone_in_fresh_checkers() -> Res<()> {
    for lam in [false, true] {
        for index in [2, 31, 130] {
            let mix = TailMix {
                tails: 8,
                depth: 12,
                index,
                lam,
                count: 40,
            };
            let mut cliffs = Vec::new();
            for (switches, warmth) in [
                (Switches::ALL, Warmth::Warm),
                (Switches::ALL, Warmth::OneSlot),
                (Switches::ALL, Warmth::Cold),
                (Switches::NONE, Warmth::Cold),
            ] {
                let passes = |limits: Limits| {
                    mix.run(switches, limits, warmth, Capture::Equal)
                        .is_ok_and(|(ok, _)| ok)
                };
                let steps = least(1 << 20, |max_steps| {
                    passes(Limits {
                        max_steps,
                        ..BIG_LIMITS
                    })
                });
                let nodes = least(1 << 20, |max_nodes| {
                    passes(Limits {
                        max_nodes: u32::try_from(max_nodes).unwrap_or(u32::MAX),
                        ..BIG_LIMITS
                    })
                });
                let depth = least(1 << 10, |max_depth| {
                    passes(Limits {
                        max_depth: u32::try_from(max_depth).unwrap_or(u32::MAX),
                        ..BIG_LIMITS
                    })
                });
                cliffs.push((steps, nodes, depth));
            }
            let [warm, single, cold, none] = cliffs.as_slice() else {
                return Err(Fail::Nodes.into());
            };
            assert!(
                warm.0 < single.0 && single.0 <= cold.0,
                "{mix:?} {cliffs:?}"
            );
            assert!(
                warm.1 <= single.1 && warm.2 <= single.2,
                "{mix:?} {cliffs:?}"
            );
            assert!(warm.0 < cold.0 && cold.0 <= none.0, "{mix:?} {cliffs:?}");
            assert!(warm.1 <= cold.1 && warm.1 <= none.1, "{mix:?} {cliffs:?}");
            assert!(warm.2 <= cold.2 && warm.2 <= none.2, "{mix:?} {cliffs:?}");
        }
    }
    Ok(())
}

fn compare_tail(core: &mut Core<'_>, tail: TermId, dom: Val, capture: Val, right: u32) -> Res<u64> {
    let mut scope = Scope::empty();
    for _ in 0..right {
        core.heap.extend(&mut scope, dom)?;
    }
    core.heap.extend(&mut scope, capture)?;
    let mut close = |index| {
        let var = core.make(Node::BVar(index))?;
        let pi = core.make(Node::Pi(var, tail))?;
        core.eval(pi, &scope)
    };
    let (a, b) = (close(1)?, close(right)?);
    assert_ne!(a, b);
    let start = core.steps;
    assert!(core.conv(a, b)?);
    Ok(core.steps.saturating_sub(start))
}

fn recalled_local(core: &mut Core<'_>, term: TermId, local: Val) -> Res<Val> {
    let scope = core.heap.bind(&Scope::empty(), local)?;
    let mut key = Key::EMPTY;
    core.heap.key(term, &scope, &mut key)?;
    Ok(core.caches.recall.find_soft(&key))
}

#[derive(Clone, Copy)]
enum LetTrace {
    ChangeLevel,
    Rollback,
    Evict { pending: bool, repeat: bool },
}

fn displace_local(
    core: &mut Core<'_>,
    term: TermId,
    ty: Val,
    local: Val,
    pending: bool,
) -> Res<()> {
    let mut key = Key::EMPTY;
    let scope = core.heap.bind(&Scope::empty(), local)?;
    core.heap.key(term, &scope, &mut key)?;
    let mask = (1_u32 << 14).wrapping_sub(1);
    let home = key.hash & mask;
    for level in 1..=1 << 16 {
        let other = core.heap.local(level, ty)?;
        let scope = core.heap.bind(&Scope::empty(), other)?;
        core.heap.key(term, &scope, &mut key)?;
        if key.hash & mask != home {
            continue;
        }
        if pending {
            core.caches.begin_pending();
        }
        let generation = core.caches.recall.evictions;
        assert_eq!(core.eval(term, &scope)?, other);
        assert_ne!(core.caches.recall.evictions, generation);
        assert_eq!(recalled_local(core, term, local)?, Val::NONE);
        if pending {
            core.caches.end_pending();
            assert_eq!(recalled_local(core, term, other)?, Val::NONE);
        }
        assert_eq!(recalled_local(core, term, local)?, Val::NONE);
        return Ok(());
    }
    Err(Fail::Invalid.into())
}

fn shared_let_trace(limits: Limits, trace: LetTrace) -> Res<(u64, u64)> {
    let tables = Tables::new(BIG_LIMITS, BIG_LIMITS.max_nodes);
    let library = Library::new(Vec::new());
    let mut core = Core::new(&tables, &library, limits, Switches::ALL, true, None);
    let zero = core.levels.zero();
    let one = core.levels.succ(zero).ok_or(Fail::Nodes)?;
    let two = core.levels.succ(one).ok_or(Fail::Nodes)?;
    let prop = core.make(Node::Sort(zero))?;
    let ty = core.make(Node::Sort(one))?;
    let sort = core.make(Node::Sort(two))?;
    let var = core.make(Node::BVar(0))?;
    let outer = core.make(Node::BVar(4))?;
    let annotation = core.make(Node::Let(sort, ty, var))?;
    let d = core.make(Node::Let(annotation, var, var))?;
    let inner = core.make(Node::Pi(d, outer))?;
    let shared = core.make(Node::Pi(ty, inner))?;
    let u = core.make(Node::Pi(prop, shared))?;
    let v = core.make(Node::Pi(ty, shared))?;
    let prop_val = core.sort(zero)?;
    let type_val = core.sort(one)?;
    if matches!(trace, LetTrace::Rollback) {
        core.caches.begin_pending();
    }
    let first = compare_tail(&mut core, u, prop_val, prop_val, 2)?;
    let local = core.heap.local(0, type_val)?;
    assert_eq!(recalled_local(&mut core, d, local)?, local);
    if matches!(trace, LetTrace::Rollback) {
        core.caches.end_pending();
        assert_eq!(core.heap.warm_binders, WarmBinders::default());
        assert_eq!(recalled_local(&mut core, d, local)?, Val::NONE);
    }
    if let LetTrace::Evict { pending, repeat } = trace {
        displace_local(&mut core, d, type_val, local, pending)?;
        if repeat {
            assert_eq!(compare_tail(&mut core, u, prop_val, prop_val, 3)?, 3);
        }
    }
    let dom = if matches!(trace, LetTrace::ChangeLevel) {
        local
    } else {
        prop_val
    };
    let second = compare_tail(&mut core, v, dom, prop_val, 2)?;
    let target = core.heap.local(core.heap.level(dom), type_val)?;
    assert_eq!(recalled_local(&mut core, d, target)?, target);
    let scope = core.heap.bind(&Scope::empty(), target)?;
    let mut nested = |term| {
        let domain = core.make(Node::Pi(term, prop))?;
        let pi = core.make(Node::Pi(domain, prop))?;
        core.eval(pi, &scope)
    };
    let (left, right) = (nested(d)?, nested(var)?);
    assert!(core.conv(left, right)?);
    Ok((first, second))
}

fn check_one_slot_trace(
    run: impl Fn(Limits) -> Res<(u64, u64)>,
    (steps, nodes, depth): (u64, u32, u32),
    cost: (u64, u64),
) {
    for max_steps in steps.saturating_sub(3)..=steps.saturating_add(3) {
        let result = run(Limits {
            max_steps,
            ..BIG_LIMITS
        });
        assert_eq!(
            result,
            if max_steps < steps {
                Err(Code::STEPS)
            } else {
                Ok(cost)
            }
        );
    }
    for max_nodes in nodes.saturating_sub(3)..=nodes.saturating_add(3) {
        let result = run(Limits {
            max_nodes,
            ..BIG_LIMITS
        });
        assert_eq!(
            result,
            if max_nodes < nodes {
                Err(Fail::Nodes.into())
            } else {
                Ok(cost)
            }
        );
    }
    for max_depth in 0..=depth.saturating_add(3) {
        let result = run(Limits {
            max_depth,
            ..BIG_LIMITS
        });
        assert_eq!(
            result,
            if max_depth < depth {
                Err(Code::DEPTH)
            } else {
                Ok(cost)
            }
        );
    }
}

#[test]
fn shared_let_warmup_matches_one_slot_across_levels_and_rollback() {
    for trace in [LetTrace::ChangeLevel, LetTrace::Rollback] {
        check_one_slot_trace(
            |limits| shared_let_trace(limits, trace),
            (33, 21, 2),
            (10, 8),
        );
    }
}

#[test]
fn shared_let_evictions_match_one_slot_across_pending_and_committed_collisions() {
    for pending in [false, true] {
        for repeat in [false, true] {
            for max_depth in 2..=3 {
                let limits = Limits {
                    max_depth,
                    ..BIG_LIMITS
                };
                let trace = LetTrace::Evict { pending, repeat };
                assert_eq!(shared_let_trace(limits, trace), Ok((10, 8)));
            }
        }
    }
}

fn open_pair(core: &mut Core<'_>) -> Res<(TermId, Val)> {
    let zero = core.levels.zero();
    let prop = core.make(Node::Sort(zero))?;
    let mut tail = core.make(Node::BVar(6))?;
    for _ in 0..5 {
        tail = core.make(Node::Pi(prop, tail))?;
    }
    Ok((tail, core.eval(prop, &Scope::empty())?))
}

fn rollover_trace(limits: Limits, used: usize) -> Res<(u64, u64)> {
    let tables = Tables::new(BIG_LIMITS, BIG_LIMITS.max_nodes);
    let library = Library::new(Vec::new());
    let mut core = Core::new(&tables, &library, limits, Switches::ALL, true, None);
    let (tail, dom) = open_pair(&mut core)?;
    core.heap.warm_binders.evictions = core.caches.recall.evictions;
    core.heap.warm_binders.words.resize(used, 0);
    let first = compare_tail(&mut core, tail, dom, dom, 2)?;
    let second = compare_tail(&mut core, tail, dom, dom, 3)?;
    let limit = super::binder_cache::WARM_WORDS;
    let start = if used == limit { 0 } else { used };
    assert_eq!(
        core.heap.warm_binders.words.len(),
        start.saturating_add(2).min(limit)
    );
    Ok((first, second))
}

#[test]
fn outer_tail_matches_one_slot_across_pool_rollover() {
    let limit = super::binder_cache::WARM_WORDS;
    let threshold = limit.saturating_sub(1 << 9);
    for used in [
        threshold.saturating_sub(1),
        threshold,
        threshold.saturating_add(1),
        limit.saturating_sub(2),
        limit.saturating_sub(1),
        limit,
    ] {
        check_one_slot_trace(|limits| rollover_trace(limits, used), (16, 13, 1), (8, 3));
    }
}

#[test]
fn committed_outer_hits_survive_growth_and_pending_misses() -> Res<()> {
    let tables = Tables::new(BIG_LIMITS, BIG_LIMITS.max_nodes);
    let library = Library::new(Vec::new());
    let mut core = Core::new(&tables, &library, BIG_LIMITS, Switches::ALL, true, None);
    let (tail, dom) = open_pair(&mut core)?;
    let mut level = core.levels.zero();
    let mut captures = Vec::new();
    for _ in 0..10 {
        let capture = core.sort(level)?;
        captures.push(capture);
        assert_eq!(compare_tail(&mut core, tail, dom, capture, 2)?, 8);
        assert_eq!(compare_tail(&mut core, tail, dom, capture, 3)?, 3);
        level = core.levels.succ(level).ok_or(Fail::Nodes)?;
    }
    assert_eq!(core.heap.warm_binders.slots.len(), 1 << 15);
    let before = core.heap.warm_binders.clone();
    let fresh = core.sort(level)?;
    core.caches.begin_pending();
    for &capture in captures.iter().skip(1).take(7) {
        assert_eq!(compare_tail(&mut core, tail, dom, capture, 4)?, 3);
    }
    assert_eq!(compare_tail(&mut core, tail, dom, fresh, 4)?, 8);
    core.caches.end_pending();
    assert_eq!(core.heap.warm_binders, before);
    assert_eq!(compare_tail(&mut core, tail, dom, fresh, 4)?, 8);
    assert_eq!(compare_tail(&mut core, tail, dom, fresh, 5)?, 3);
    let previous = captures.get(1).copied().ok_or(Fail::Invalid)?;
    assert_eq!(compare_tail(&mut core, tail, dom, previous, 5)?, 3);
    core.caches.recall.clear();
    assert_eq!(compare_tail(&mut core, tail, dom, previous, 6)?, 3);
    assert_eq!(compare_tail(&mut core, tail, dom, fresh, 6)?, 8);
    Ok(())
}

#[test]
fn mismatched_erased_captures_never_roll_over_a_full_pool() -> Res<()> {
    let tables = Tables::new(BIG_LIMITS, BIG_LIMITS.max_nodes);
    let library = Library::new(Vec::new());
    let mut core = Core::new(&tables, &library, BIG_LIMITS, Switches::ALL, true, None);
    let (tail, dom) = open_pair(&mut core)?;
    assert_eq!(compare_tail(&mut core, tail, dom, dom, 2)?, 8);
    let limit = super::binder_cache::WARM_WORDS;
    core.heap.warm_binders.words.resize(limit, 0);
    let zero = core.levels.zero();
    let one = core.levels.succ(zero).ok_or(Fail::Nodes)?;
    let other = core.sort(one)?;
    let prop = core.make(Node::Sort(zero))?;
    let var = core.make(Node::BVar(2))?;
    let erased = core.make(Node::Let(var, prop, prop))?;
    let inner = core.make(Node::Pi(prop, erased))?;
    let term = core.make(Node::Pi(prop, inner))?;
    let mut close = |value| {
        let scope = core.heap.bind(&Scope::empty(), value)?;
        core.eval(term, &scope)
    };
    let (a, b) = (close(dom)?, close(other)?);
    assert_ne!(a, b);
    assert!(core.conv(a, b)?);
    assert_eq!(core.heap.warm_binders.words.len(), limit);
    assert_eq!(compare_tail(&mut core, tail, dom, dom, 3)?, 3);
    Ok(())
}
