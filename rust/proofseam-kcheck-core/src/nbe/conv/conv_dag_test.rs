mod budget_eviction_test;
mod negative_controls_test;
mod open_binders_test;
mod shared_let_rollover_test;
mod tail_mix_test;
mod tower_spine_test;

use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;

use super::super::model::script::{LIMITS, Made, Script, Session, Setup};
use super::super::state::{Core, Switches};
use super::super::term::{Node, TermId};
use super::super::value::Val;
use crate::level::LevelId;
use crate::limits::Limits;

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

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Capture {
    Equal,
    Different,
    Missing,
    Swapped,
}
