extern crate std;

mod controls_and_property_test;
mod harness_test;
mod rescan_and_cliffs_test;

use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;
use core::fmt::Write as _;

use super::super::model::script::{Made, Script, Session, Setup};
use super::super::state::{Core, Switches};
use super::super::term::{Node, TermId};
use super::super::value::Val;
use crate::limits::Limits;

const TEST_LIMITS: Limits = Limits {
    max_steps: 50_000_000,
    max_nodes: 2_000_000,
    max_depth: 1 << 14,
};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct RunStats {
    ok: bool,
    steps: u64,
    nodes: usize,
    depth: u32,
}

fn setup_with(switches: Switches, limits: Limits) -> Setup {
    Setup {
        switches,
        limits,
        v320: true,
        resets: false,
    }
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

fn app_chain(core: &mut Core<'_>, head: TermId, args: &[TermId]) -> Made<TermId> {
    let mut cur = head;
    for &arg in args {
        cur = core
            .make(Node::app(cur, arg))
            .map_err(|err| format!("{err:?}"))?;
    }
    Ok(cur)
}

fn eval_top(core: &mut Core<'_>, term: TermId) -> Made<Val> {
    let scope = core.heap.scope(0).map_err(|err| format!("{err:?}"))?;
    core.eval(term, &scope).map_err(|err| format!("{err:?}"))
}

fn lam_const(arity: usize, leaf: &str) -> String {
    if arity == 0 {
        return String::from(leaf);
    }
    let mut body = String::from("(\\ ");
    for _ in 0..arity {
        body.push_str("(_ T) ");
    }
    body.push_str(leaf);
    body.push(')');
    body
}

fn spine_type(arity: usize) -> String {
    let mut out = String::from("(-> ");
    for _ in 0..arity {
        out.push_str("T ");
    }
    out.push_str("T)");
    out
}

fn spine_app(
    head: &str,
    arity: usize,
    override_at: &[(usize, &str)],
    fill_distinct: bool,
) -> String {
    if arity == 0 {
        return String::from(head);
    }
    let mut out = format!("({head}");
    for idx in 0..arity {
        let mut arg = None;
        for &(at, name) in override_at {
            if at == idx {
                arg = Some(name);
            }
        }
        let chosen = match arg {
            Some(name) => String::from(name),
            None if fill_distinct => format!("x{idx}"),
            None => String::from("x0"),
        };
        let _ = write!(out, " {chosen}");
    }
    out.push(')');
    out
}

fn build_rescan_script(
    arity: usize,
    chain_len: usize,
    num_distinct: usize,
    unfold_steps: usize,
    target_is_goal: bool,
    hit_indices: &[usize],
    hit_name: &str,
) -> Made<Script> {
    let mut src = String::from("(axiom T () Type)\n(axiom g () T)\n(axiom alt () T)\n");
    let count = num_distinct.max(1);
    for idx in 0..count {
        let _ = writeln!(src, "(axiom x{idx} () T)");
    }
    let _ = writeln!(
        src,
        "(def f0 () {} {})",
        spine_type(arity),
        lam_const(arity, if target_is_goal { "g" } else { "alt" })
    );
    let mut prev = String::from("f0");
    let f_steps = unfold_steps.max(1);
    for step in 1..f_steps {
        let name = format!("f{step}");
        let _ = writeln!(src, "(def {name} () {} {prev})", spine_type(arity));
        prev = name;
    }
    let mut chain_prev = String::from("g");
    for step in 0..chain_len {
        let name = format!("c{step}");
        let _ = writeln!(src, "(def {name} () T {chain_prev})");
        chain_prev = name;
    }
    let mut overrides: Vec<(usize, &str)> = Vec::new();
    for &idx in hit_indices {
        if idx < arity {
            overrides.push((idx, hit_name));
        }
    }
    let _ = writeln!(
        src,
        "(def spine () T {})",
        spine_app(&prev, arity, &overrides, num_distinct >= arity)
    );
    Script::parse(&src)
}

fn spine_spec(
    head: &str,
    arity: usize,
    distinct: bool,
    hit_indices: &[usize],
    hit_name: &str,
) -> String {
    let mut spec = format!(
        "{head}:{arity},{}",
        if distinct { "distinct" } else { "same" }
    );
    for &idx in hit_indices {
        if idx < arity {
            let _ = write!(spec, ",{idx}={hit_name}");
        }
    }
    spec
}

fn on_big_stack(work: impl FnOnce() -> Made<()> + Send + 'static) -> Made<()> {
    let handle = std::thread::Builder::new()
        .stack_size(32 << 20)
        .spawn(work)
        .map_err(|err| format!("{err}"))?;
    handle
        .join()
        .map_err(|_| String::from("worker thread panicked"))?
}
