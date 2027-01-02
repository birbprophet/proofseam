use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;
use core::fmt::Write as _;

use super::super::super::fail::Res;
use super::super::super::model::script::{Made, Script};
use super::super::super::state::Switches;
use super::super::super::term::Node;
use super::super::super::value::Cell;
use super::{
    BASE_SCRIPT, BIG_LIMITS, base_script, build_pi_spine, build_pi_tower, const_term,
    const_term_level, eval_top, inside_ok, open_session, setup_with, without,
};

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
                    .make(Node::pi(bound, body))
                    .map_err(|err| format!("{err:?}"))?;
                let ty = core
                    .make(Node::Sort(zero))
                    .map_err(|err| format!("{err:?}"))?;
                body = core
                    .make(Node::pi(ty, shared))
                    .map_err(|err| format!("{err:?}"))?;
            }
            let s1 = core.heap.scope(r1).map_err(|err| format!("{err:?}"))?;
            let s2 = core.heap.scope(r2).map_err(|err| format!("{err:?}"))?;
            let lv = core.eval(body, &s1).map_err(|err| format!("{err:?}"))?;
            let rv = core.eval(body, &s2).map_err(|err| format!("{err:?}"))?;
            if open && let Node::Pi(ty, shared, _) = core.node(body) {
                let warm = (|| -> Res<bool> {
                    let var = core.make(Node::BVar(0))?;
                    let other = core.make(Node::pi(var, shared))?;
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
                .make(Node::pi(a, a))
                .map_err(|err| format!("{err:?}"))?;
            let lam_leaf = core
                .make(Node::lam(a, a0))
                .map_err(|err| format!("{err:?}"))?;
            let lt = core
                .make(Node::pi(a, pi_leaf))
                .map_err(|err| format!("{err:?}"))?;
            let rt = core
                .make(Node::pi(d, if mismatch { lam_leaf } else { pi_leaf }))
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
