mod budget_and_differential_test;
mod captured_tails_test;
mod far_domains_test;
mod one_binder_far_test;
mod recall_isolation_test;
mod telescope_parity_test;

use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;
use core::fmt::Write as _;

use super::super::fail::{Fail, Res};
use super::super::library::Library;
use super::super::model::script::{Made, Script, Session, Setup};
use super::super::state::{Core, Switches};
use super::super::tables::Tables;
use super::super::term::{Node, TermId};
use super::super::value::{Cell, Scope, Shape, Val};
use crate::level::{Level as Known, LevelId, NameId};
use crate::limits::Limits;

const BIG_LIMITS: Limits = Limits {
    max_steps: 20_000_000,
    max_depth: 100_000,
    max_nodes: 2_000_000,
};

fn without(bit: u32) -> Switches {
    Switches(Switches::ALL.0 & !(1_u32.wrapping_shl(bit)))
}

fn setup_with(switches: Switches, limits: Limits) -> Setup {
    Setup {
        limits,
        switches,
        v320: false,
        resets: false,
    }
}

fn infer_pi_ref(core: &mut Core<'_>, at: Val) -> Res<Val> {
    let mut at = at;
    let mut domains = Vec::new();
    while matches!(core.heap.cell(at), Cell::Pi { .. } | Cell::PiOf(_)) {
        let domain = core.domain(at)?;
        domains.push(core.sort_of(domain)?);
        let local = core.open_with(&[at], domain)?;
        at = core.codomain(at, local)?;
    }
    let mut level = core.sort_of(at)?;
    for &domain in domains.iter().rev() {
        level = core.levels.mk_imax(domain, level).ok_or(Fail::Nodes)?;
    }
    core.sort(level)
}

fn format_level(core: &Core<'_>, id: LevelId, out: &mut String) {
    match core.levels.get(id) {
        Some(Known::Zero) => out.push('0'),
        Some(Known::Succ(inner)) => {
            out.push_str("(s ");
            format_level(core, inner, out);
            out.push(')');
        }
        Some(Known::Max(lhs, rhs)) => {
            out.push_str("(max ");
            format_level(core, lhs, out);
            out.push(' ');
            format_level(core, rhs, out);
            out.push(')');
        }
        Some(Known::IMax(lhs, rhs)) => {
            out.push_str("(imax ");
            format_level(core, lhs, out);
            out.push(' ');
            format_level(core, rhs, out);
            out.push(')');
        }
        Some(Known::Param(name)) => {
            let _ = write!(out, "(p {})", core.names.get(name).unwrap_or("?"));
        }
        None => out.push('?'),
    }
}

fn format_sort(core: &Core<'_>, val: Val) -> String {
    let mut out = String::new();
    match core.heap.cell(val) {
        Cell::Sort(level) => {
            out.push_str("(Sort ");
            format_level(core, level, &mut out);
            out.push(')');
        }
        other => {
            let _ = write!(out, "{other:?}");
        }
    }
    out
}

fn base_script() -> Made<Script> {
    Script::parse(
        "(axiom A () Type)\n\
         (axiom B () Prop)\n\
         (axiom P () (-> A Type))\n\
         (axiom Q () (-> A Prop))\n\
         (axiom x0 () A)\n\
         (def TWrap () (S (s (s 0))) Type)\n\
         (def PWrap () Type Prop)\n\
         (axiom PolyA (u) (S u))\n",
    )
}

fn lookup_name(core: &Core<'_>, name: &str) -> Res<NameId> {
    core.names.lookup(name).ok_or_else(|| Fail::Invalid.into())
}

fn make_const_term(core: &mut Core<'_>, name: &str, levels: u32) -> Res<TermId> {
    let id = lookup_name(core, name)?;
    core.make(Node::Const { name: id, levels })
}

fn close_pi_chain(core: &mut Core<'_>, term: TermId, scope: &Scope, count: usize) -> Res<Vec<Val>> {
    let mut cur = term;
    let mut vals = Vec::with_capacity(count);
    for _ in 0..count {
        let v = core.heap.close(Shape::Pi, cur, scope)?;
        vals.push(v);
        match core.node(cur) {
            Node::Pi(_, body, _) => cur = body,
            _ => break,
        }
    }
    Ok(vals)
}

fn build_closed_telescope(core: &mut Core<'_>, len: usize, use_wrap: bool) -> Res<(TermId, Scope)> {
    let dom = make_const_term(core, "A", 0)?;
    let mut cur = if use_wrap {
        make_const_term(core, "TWrap", 0)?
    } else {
        let z = core.levels.zero();
        core.make(Node::Sort(z))?
    };
    for _ in 0..len {
        cur = core.make(Node::pi(dom, cur))?;
    }
    let scope = core.heap.scope(0)?;
    Ok((cur, scope))
}

fn build_open_telescope(
    core: &mut Core<'_>,
    free_vars: usize,
    tail_len: usize,
) -> Res<(Vec<Val>, Scope)> {
    let a_term = make_const_term(core, "A", 0)?;
    let p_term = make_const_term(core, "P", 0)?;
    let a_val = core.heap.make(Cell::Const {
        name: lookup_name(core, "A")?,
        levels: 0,
    })?;
    let mut scope = core.heap.scope(0)?;
    for i in 0..free_vars.saturating_add(tail_len) {
        let lvl = u32::try_from(i).unwrap_or(0);
        let local = core.heap.local(lvl, a_val)?;
        scope = core.heap.deepen(&scope, local)?;
    }
    let z = core.levels.zero();
    let s1 = core.levels.succ(z).ok_or(Fail::Nodes)?;
    let mut tail = core.make(Node::Sort(s1))?;
    for h in 0..tail_len {
        let dom = if free_vars == 0 {
            a_term
        } else {
            let depth_above = tail_len.saturating_sub(1).saturating_sub(h);
            let free_idx = h.checked_rem(free_vars).unwrap_or(0);
            let shift = u32::try_from(depth_above.saturating_add(free_idx)).unwrap_or(0);
            let bv = core.make(Node::BVar(shift))?;
            core.make(Node::app(p_term, bv))?
        };
        tail = core.make(Node::pi(dom, tail))?;
    }
    let mut vals = Vec::with_capacity(tail_len.min(64));
    let mut cur = tail;
    for _ in 0..tail_len.min(64) {
        vals.push(core.heap.close(Shape::Pi, cur, &scope)?);
        match core.node(cur) {
            Node::Pi(_, body, _) => cur = body,
            _ => break,
        }
    }
    Ok((vals, scope))
}

fn open_and_run(script: &Script, switches: Switches, limits: Limits) -> Made<Session> {
    let mut session =
        Session::open(script, setup_with(switches, limits)).map_err(|e| format!("{e:?}"))?;
    session.run(script).map_err(|e| format!("{e:?}"))?;
    Ok(session)
}

fn captured_scope(core: &mut Core<'_>, depth: u32, root: u32, bad: Option<u32>) -> Res<Scope> {
    let prop = core.sort(core.levels.zero())?;
    let proof = core.heap.local(0, prop)?;
    let mut scope = core.heap.scope(root)?;
    for i in (0..depth).rev() {
        let value = if bad == Some(i) {
            core.heap.local(1, proof)?
        } else {
            prop
        };
        scope = core.heap.deepen(&scope, value)?;
    }
    Ok(scope)
}

fn fresh_cliffs(switches: Switches, run: impl Fn(&mut Core<'_>) -> Res<()>) -> [u64; 3] {
    let tables = Tables::new(BIG_LIMITS, BIG_LIMITS.max_nodes);
    let library = Library::new(Vec::new());
    [0, 1, 2].map(|kind| {
        let accepts = |cap: u32| {
            let mut limits = BIG_LIMITS;
            match kind {
                0 => limits.max_steps = u64::from(cap),
                1 => limits.max_nodes = cap,
                _ => limits.max_depth = cap,
            }
            let mut core = Core::new(&tables, &library, limits, switches, true, None);
            run(&mut core).is_ok()
        };
        let (mut lo, mut hi) = (0_u32, 65_536_u32);
        while lo < hi {
            let mid = u32::midpoint(lo, hi);
            if accepts(mid) {
                hi = mid;
            } else {
                lo = mid.saturating_add(1);
            }
        }
        assert!(accepts(lo));
        assert!(lo > 0 && !accepts(lo.saturating_sub(1)));
        u64::from(lo)
    })
}

fn sparse_scope(core: &mut Core<'_>, depth: u32, indices: &[u32]) -> Res<Scope> {
    let prop = core.sort(core.levels.zero())?;
    let mut scope = core.heap.scope(0)?;
    for i in (0..depth).rev() {
        let value = if indices.contains(&i) {
            prop
        } else {
            Val::NONE
        };
        scope = core.heap.deepen(&scope, value)?;
    }
    Ok(scope)
}
