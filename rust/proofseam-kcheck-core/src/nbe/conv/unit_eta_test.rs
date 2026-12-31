mod controls_and_cliffs_test;
mod deep_pi_eta_test;
mod polymorphic_let_test;
mod rollback_and_errors_test;
mod warmed_suffix_test;

use alloc::format;
use alloc::string::String;
use core::fmt::Write as _;

use super::super::constant::{Kind, Traits};
use super::super::fail::{Code, Fail, Res};
use super::super::model::script::{Made, Script, Session, Setup};
use super::super::state::{Core, Mode, Side, Switches};
use super::super::term::{Node, TermId};
use super::super::value::{Cell, Val};
use crate::env::{Declaration, InductiveFlags};
use crate::level::LevelId;
use crate::limits::Limits;

const ETA_FLAGS: InductiveFlags = InductiveFlags::V320 {
    is_impredicative: false,
    is_k: false,
    has_projections: true,
    has_eta: true,
    has_large_elim: true,
};

const NO_ETA_FLAGS: InductiveFlags = InductiveFlags::V320 {
    is_impredicative: false,
    is_k: false,
    has_projections: false,
    has_eta: false,
    has_large_elim: true,
};

const BIG_LIMITS: Limits = Limits {
    max_steps: 50_000_000,
    max_depth: 512,
    max_nodes: 1 << 22,
};

#[derive(Clone, Copy, Debug)]
struct Cliff {
    steps: u64,
    nodes: u32,
    depth: u32,
}

fn setup_v320(switches: Switches, limits: Limits) -> Setup {
    Setup {
        switches,
        limits,
        v320: true,
        resets: false,
    }
}

fn with_inductive_flags(mut script: Script, name: &str, wanted: InductiveFlags) -> Script {
    for item in &mut script.items {
        for decl in item {
            if let Declaration::Inductive {
                header, all, flags, ..
            } = decl
                && (header.name == name || all.iter().any(|t| t == name))
            {
                *flags = wanted;
            }
        }
    }
    script
}

fn lookup_val(core: &mut Core<'_>, name: &str) -> Res<Val> {
    let id = core.names.lookup(name).ok_or(Fail::Invalid)?;
    core.heap.make(Cell::Const {
        name: id,
        levels: 0,
    })
}

fn lookup_term(core: &mut Core<'_>, name: &str) -> Res<TermId> {
    if name == "Type" {
        let one = core.levels.succ(LevelId(0)).ok_or(Fail::Nodes)?;
        return core.make(Node::Sort(one));
    }
    let id = core.names.lookup(name).ok_or(Fail::Invalid)?;
    core.make(Node::Const {
        name: id,
        levels: 0,
    })
}

fn unit_like_ref(core: &mut Core<'_>, ty: Val) -> Res<bool> {
    let known = core.caches.get(Side::Unit, ty);
    if known != Val::NONE {
        return Ok(known == Val(2));
    }
    let value = core.nested(|core, _| unit_step_ref(core, ty))?;
    core.caches
        .set(Side::Unit, ty, Val(if value { 2 } else { 1 }));
    Ok(value)
}

fn unit_step_ref(core: &mut Core<'_>, ty: Val) -> Res<bool> {
    core.tick()?;
    let at = core.whnf(ty, Mode::Full)?;
    if core.v320 && matches!(core.heap.cell(at), Cell::Pi { .. } | Cell::PiOf(_)) {
        let domain = core.domain(at)?;
        let local = core.open_with(&[at], domain)?;
        let inner = core.codomain(at, local)?;
        return unit_like_ref(core, inner);
    }
    let Some((name, levels)) = core.head_const(at) else {
        return Ok(false);
    };
    let Some(info) = core.inductive(name) else {
        return Ok(false);
    };
    let params = info.params;
    let &[ctor] = info.ctors.as_slice() else {
        return Ok(false);
    };
    if !info.traits.has(Traits::ETA) || core.arity(at) != params {
        return Ok(false);
    }
    let Some(Kind::Constructor(shape)) = core.constant(ctor).map(|c| c.kind) else {
        return Err(Fail::Invalid.into());
    };
    if shape.fields != 0 && !core.v320 {
        return Ok(false);
    }
    let mut tail = core.ctor_type(ctor, levels, at)?;
    for _ in 0..shape.fields {
        tail = core.as_pi(tail)?.ok_or(Fail::Invalid)?;
        let domain = core.domain(tail)?;
        if !core.is_prop(domain)? && !unit_like_ref(core, domain)? {
            return Ok(false);
        }
        let local = core.open_with(&[tail], domain)?;
        tail = core.codomain(tail, local)?;
    }
    Ok(true)
}

fn run_unit(core: &mut Core<'_>, ty: Val, use_ref: bool) -> Res<bool> {
    if use_ref {
        unit_like_ref(core, ty)
    } else {
        core.unit_like(ty)
    }
}

fn check_unit(core: &mut Core<'_>, ty: Val) -> Res<bool> {
    core.unit_like(ty)
}

fn base_unit_defs() -> String {
    String::from(
        "(axiom A () Type)\n\
         (axiom B () Type)\n\
         (axiom C () Type)\n\
         (axiom P () (-> A Type))\n\
         (axiom Q () (-> A Type))\n\
         (axiom R () (! (x A) (-> (P x) Type)))\n\
         (data U () 0 0 0 - Type ((U.mk 0 U))\n\
          ((U.rec (u) n 1 1 ((m (-> U (S u))) (i (m U.mk)))\n\
           (! (t U) (m t)) ((U.mk 0 i)))))\n\
         (data BoxU () 1 0 0 - (-> Type Type) ((BoxU.mk 0 (! (X Type) (BoxU X))))\n\
          ((BoxU.rec (u) n 1 1 ((X Type) (m (-> (BoxU X) (S u))) (i (m (BoxU.mk X))))\n\
           (! (t (BoxU X)) (m t)) ((BoxU.mk 0 i)))))\n\
         (data NoEta () 0 0 0 - Type ((NoEta.mk 0 NoEta))\n\
          ((NoEta.rec (u) n 1 1 ((m (-> NoEta (S u))) (i (m NoEta.mk)))\n\
           (! (t NoEta) (m t)) ((NoEta.mk 0 i)))))\n\
         (data Bool () 0 0 0 - Type ((Bool.false 0 Bool) (Bool.true 0 Bool))\n\
          ((Bool.rec (u) n 1 2 ((m (-> Bool (S u))) (i0 (m Bool.false)) (i1 (m Bool.true)))\n\
           (! (t Bool) (m t)) ((Bool.false 0 i0) (Bool.true 0 i1)))))\n\
         (data Nat () 0 0 0 r Type ((Nat.zero 0 Nat) (Nat.succ 1 (-> Nat Nat)))\n\
          ((Nat.rec (u) n 1 2 ((m (-> Nat (S u))) (i0 (m Nat.zero)) (i1 (! (k Nat) (-> (m k) (m (Nat.succ k))))))\n\
           (! (t Nat) (m t)) ((Nat.zero 0 i0) (Nat.succ 1 (\\ (k Nat) (i1 k ((@ Nat.rec u) m i0 i1 k))))))))\n\
         (data Wrap () 0 0 0 - Type ((Wrap.mk 1 (-> A Wrap)))\n\
          ((Wrap.rec (u) n 1 1 ((m (-> Wrap (S u))) (i (! (a A) (m (Wrap.mk a)))))\n\
           (! (t Wrap) (m t)) ((Wrap.mk 1 (\\ (a A) (i a)))))))\n",
    )
}

fn parse_unit_script(extra: &str) -> Made<Script> {
    let mut text = base_unit_defs();
    text.push_str(extra);
    let script = Script::parse(&text)?;
    let script = with_inductive_flags(script, "U", ETA_FLAGS);
    let script = with_inductive_flags(script, "BoxU", ETA_FLAGS);
    let script = with_inductive_flags(script, "Wrap", ETA_FLAGS);
    let script = with_inductive_flags(script, "NoEta", NO_ETA_FLAGS);
    let script = with_inductive_flags(script, "Bool", NO_ETA_FLAGS);
    let script = with_inductive_flags(script, "Nat", NO_ETA_FLAGS);
    Ok(script)
}

fn build_pi_term(
    core: &mut Core<'_>,
    count: usize,
    dep: bool,
    let_wrap: bool,
    cod_name: &str,
) -> Res<TermId> {
    let a = lookup_term(core, "A")?;
    let p = lookup_term(core, "P")?;
    let r = lookup_term(core, "R")?;
    let sort1 = lookup_term(core, "Type")?;
    let mut body = lookup_term(core, cod_name)?;
    for idx in (0..count).rev() {
        let dom = if dep && idx >= 2 && idx % 2 == 0 {
            let s0 = u32::try_from(idx.saturating_sub(1)).map_err(|_| Fail::Nodes)?;
            let bv0 = core.make(Node::BVar(s0))?;
            let bv1 = core.make(Node::BVar(0))?;
            let ra = core.make(Node::App(r, bv0))?;
            core.make(Node::App(ra, bv1))?
        } else if dep && idx >= 1 {
            let s0 = u32::try_from(idx.saturating_sub(1)).map_err(|_| Fail::Nodes)?;
            let bv0 = core.make(Node::BVar(s0))?;
            core.make(Node::App(p, bv0))?
        } else {
            a
        };
        if let_wrap && !dep && idx > 0 {
            body = core.make(Node::Let(sort1, a, body))?;
        }
        body = core.make(Node::Pi(dom, body))?;
    }
    Ok(body)
}

fn build_pi_chain(
    core: &mut Core<'_>,
    count: usize,
    dep: bool,
    let_wrap: bool,
    cod_name: &str,
) -> Res<Val> {
    let body = build_pi_term(core, count, dep, let_wrap, cod_name)?;
    let scope = core.heap.scope(0)?;
    core.eval(body, &scope)
}

fn build_consecutive_let_pi(core: &mut Core<'_>, let_count: usize, cod_name: &str) -> Res<Val> {
    let a = lookup_term(core, "A")?;
    let sort1 = lookup_term(core, "Type")?;
    let cod = lookup_term(core, cod_name)?;
    let bvar0 = core.make(Node::BVar(0))?;
    let mut body = core.make(Node::Pi(bvar0, cod))?;
    for idx in (0..let_count).rev() {
        let val = if idx == 0 { a } else { bvar0 };
        body = core.make(Node::Let(sort1, val, body))?;
    }
    let root = core.make(Node::Pi(a, body))?;
    let scope = core.heap.scope(0)?;
    core.eval(root, &scope)
}

fn alias_script(count: usize, cod_name: &str) -> Made<Script> {
    let mut extra = String::new();
    let _ = writeln!(extra, "(def F{count} () Type {cod_name})");
    for idx in (0..count).rev() {
        let next = idx.saturating_add(1);
        let _ = writeln!(extra, "(def F{idx} () Type (-> A F{next}))");
    }
    let _ = writeln!(extra, "(axiom f () F0)");
    let _ = writeln!(extra, "(axiom g () F0)");
    parse_unit_script(&extra)
}

fn make_syn_script(count: usize, cod_name: &str) -> Made<Script> {
    let mut ty = String::from("(!");
    for idx in 0..count {
        let _ = write!(ty, " (x{idx} A)");
    }
    let _ = write!(ty, " {cod_name})");
    let extra = format!("(axiom f () {ty})\n(axiom g () {ty})\n");
    parse_unit_script(&extra)
}

fn run_in_fresh<T>(
    script: &Script,
    setup: Setup,
    f: impl FnOnce(&mut Core<'_>) -> Res<T>,
) -> Made<(Result<T, Code>, usize, usize)> {
    let mut session = Session::open(script, setup).map_err(|err| format!("{err:?}"))?;
    session.run(script).map_err(|err| format!("{err:?}"))?;
    let mut out = (Err(Code::from(Fail::Invalid)), 0, 0);
    session
        .checker
        .inside(&mut session.own.store, |core| {
            core.reset();
            let before = core.heap.vars_len();
            let res = f(core);
            let after = core.heap.vars_len();
            out = (res, before, after);
        })
        .map_err(|err| format!("{err:?}"))?;
    Ok(out)
}

fn run_core_tight<P, R: core::fmt::Debug>(
    outer: &Core<'_>,
    switches: Switches,
    active: Limits,
    prep: impl FnOnce(&mut Core<'_>) -> Res<P>,
    op: impl FnOnce(&mut Core<'_>, P) -> Res<R>,
) -> Result<R, Code> {
    let setup_limits = Limits {
        max_steps: BIG_LIMITS.max_steps,
        max_nodes: active.max_nodes,
        max_depth: BIG_LIMITS.max_depth,
    };
    let mut core = Core::new(
        outer.tables,
        outer.library,
        setup_limits,
        switches,
        true,
        None,
    );
    core.look_back(outer.visible);
    let prepared = prep(&mut core)?;
    core.limits = active;
    core.ceiling = active.max_steps;
    core.steps = 0;
    core.wasted = 0;
    core.depth = 0;
    let before = core.heap.vars_len();
    let res = op(&mut core, prepared);
    let after = core.heap.vars_len();
    assert_eq!(
        after, before,
        "heap.vars leaked under limits={active:?} res={res:?}"
    );
    res
}

fn with_base(work: impl FnOnce(&Core<'_>)) -> Made<()> {
    with_script(&parse_unit_script("")?, work)
}

fn with_script(script: &Script, work: impl FnOnce(&Core<'_>)) -> Made<()> {
    let mut session = Session::open(script, setup_v320(Switches::ALL, BIG_LIMITS))
        .map_err(|e| format!("{e:?}"))?;
    session.run(script).map_err(|e| format!("{e:?}"))?;
    session
        .checker
        .inside(&mut session.own.store, |core| work(core))
        .map_err(|e| format!("{e:?}"))
}

fn find_min_u64(hi_init: u64, mut ok: impl FnMut(u64) -> bool) -> u64 {
    let mut lo = 0_u64;
    let mut hi = hi_init;
    assert!(ok(hi), "upper bound {hi} failed");
    while lo < hi {
        let mid = lo.saturating_add(hi.saturating_sub(lo) >> 1);
        if ok(mid) {
            hi = mid;
        } else {
            lo = mid.saturating_add(1);
        }
    }
    lo
}

fn find_min_u32(hi_init: u32, mut ok: impl FnMut(u32) -> bool) -> u32 {
    let mut lo = 0_u32;
    let mut hi = hi_init;
    assert!(ok(hi), "upper bound {hi} failed");
    while lo < hi {
        let mid = lo.saturating_add(hi.saturating_sub(lo) >> 1);
        if ok(mid) {
            hi = mid;
        } else {
            lo = mid.saturating_add(1);
        }
    }
    lo
}

fn check_axis<P>(
    outer: &Core<'_>,
    switches: Switches,
    axis: (bool, Code, u64),
    prep: impl Fn(&mut Core<'_>) -> Res<P> + Copy,
    op: impl Fn(&mut Core<'_>, P) -> Res<bool> + Copy,
    make: impl Fn(u64) -> Limits,
) {
    let (expected, err_code, limit) = axis;
    assert_eq!(
        run_core_tight(outer, switches, make(limit), prep, op),
        Ok(expected)
    );
    if limit > 0 {
        assert_eq!(
            run_core_tight(outer, switches, make(limit.saturating_sub(1)), prep, op),
            Err(err_code)
        );
    }
}

fn measure_core_cliff<P>(
    outer: &Core<'_>,
    switches: Switches,
    expected: bool,
    prep: impl Fn(&mut Core<'_>) -> Res<P> + Copy,
    op: impl Fn(&mut Core<'_>, P) -> Res<bool> + Copy,
) -> Cliff {
    let mk_steps = |s| Limits {
        max_steps: s,
        ..BIG_LIMITS
    };
    let steps = find_min_u64(BIG_LIMITS.max_steps, |s| {
        run_core_tight(outer, switches, mk_steps(s), prep, op) == Ok(expected)
    });
    check_axis(
        outer,
        switches,
        (expected, Code::STEPS, steps),
        prep,
        op,
        mk_steps,
    );

    let mk_nodes = |n| Limits {
        max_nodes: n,
        ..BIG_LIMITS
    };
    let nodes = find_min_u32(BIG_LIMITS.max_nodes, |n| {
        run_core_tight(outer, switches, mk_nodes(n), prep, op) == Ok(expected)
    });
    check_axis(
        outer,
        switches,
        (expected, Code::from(Fail::Nodes), u64::from(nodes)),
        prep,
        op,
        |n| mk_nodes(u32::try_from(n).unwrap_or(u32::MAX)),
    );

    let mk_depth = |d| Limits {
        max_depth: d,
        ..BIG_LIMITS
    };
    let depth = find_min_u32(BIG_LIMITS.max_depth, |d| {
        run_core_tight(outer, switches, mk_depth(d), prep, op) == Ok(expected)
    });
    check_axis(
        outer,
        switches,
        (expected, Code::DEPTH, u64::from(depth)),
        prep,
        op,
        |d| mk_depth(u32::try_from(d).unwrap_or(u32::MAX)),
    );

    Cliff {
        steps,
        nodes,
        depth,
    }
}

fn measure_cliff(
    script: &Script,
    switches: Switches,
    build: impl Fn(&mut Core<'_>) -> Res<bool> + Copy,
) -> Made<Cliff> {
    let mut session =
        Session::open(script, setup_v320(switches, BIG_LIMITS)).map_err(|e| format!("{e:?}"))?;
    session.run(script).map_err(|e| format!("{e:?}"))?;
    let mut cliff = Cliff {
        steps: 0,
        nodes: 0,
        depth: 0,
    };
    session
        .checker
        .inside(&mut session.own.store, |outer| {
            cliff = measure_core_cliff(outer, switches, true, |_| Ok(()), |core, ()| build(core));
        })
        .map_err(|e| format!("{e:?}"))?;
    Ok(cliff)
}

fn assert_cliff_le(label: &str, lhs: Cliff, rhs: Cliff) {
    assert!(
        lhs.steps <= rhs.steps,
        "{label}: steps {} > {}",
        lhs.steps,
        rhs.steps
    );
    assert!(
        lhs.nodes <= rhs.nodes,
        "{label}: nodes {} > {}",
        lhs.nodes,
        rhs.nodes
    );
    assert!(
        lhs.depth <= rhs.depth,
        "{label}: depth {} > {}",
        lhs.depth,
        rhs.depth
    );
}

fn check_conv_fg(core: &mut Core<'_>) -> Res<bool> {
    let f = lookup_val(core, "f")?;
    let g = lookup_val(core, "g")?;
    core.conv(f, g)
}
