use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;
use core::fmt::Write as _;

use super::super::constant::{Constant, Kind, Proof, Traits};
use super::super::fail::{Code, Fail, Res};
use super::super::model::script::{Made, Script, Session, Setup};
use super::super::state::{Core, Mode, Side, Switches};
use super::super::term::{Node, TermId};
use super::super::value::{Cell, Val};
use crate::env::{Declaration, InductiveFlags};
use crate::level::{LevelId, NameId};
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

fn without(bit: u32) -> Switches {
    Switches(Switches::ALL.0 & !(1_u32.wrapping_shl(bit)))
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

fn build_shared_dep_suffix_pair(core: &mut Core<'_>, suffix_len: usize) -> Res<(Val, Val)> {
    let a = lookup_term(core, "A")?;
    let b = lookup_term(core, "B")?;
    let c = lookup_term(core, "C")?;
    let p = lookup_term(core, "P")?;
    let mut suffix = lookup_term(core, "U")?;
    for idx in (0..suffix_len).rev() {
        let shift = u32::try_from(idx.saturating_add(1)).map_err(|_| Fail::Nodes)?;
        let bv = core.make(Node::BVar(shift))?;
        let dom = core.make(Node::App(p, bv))?;
        suffix = core.make(Node::Pi(dom, suffix))?;
    }
    let t1_inner = core.make(Node::Pi(b, suffix))?;
    let t1 = core.make(Node::Pi(a, t1_inner))?;
    let t2_inner = core.make(Node::Pi(c, suffix))?;
    let t2 = core.make(Node::Pi(a, t2_inner))?;
    let scope = core.heap.scope(0)?;
    Ok((core.eval(t1, &scope)?, core.eval(t2, &scope)?))
}

fn let_dep_script(count: usize, cod_name: &str) -> Made<Script> {
    let mut ty = String::new();
    let mut closes = String::new();
    for idx in 0..count {
        if idx == 0 {
            ty.push_str("(! (x0 A) ");
            closes.push(')');
        } else if idx % 2 == 1 {
            let _ = write!(ty, "(let y{idx} Type (P x0) (! (x{idx} y{idx}) ");
            closes.push_str("))");
        } else {
            let prev = idx.saturating_sub(1);
            let _ = write!(ty, "(let y{idx} Type (R x0 x{prev}) (! (x{idx} y{idx}) ");
            closes.push_str("))");
        }
    }
    ty.push_str(cod_name);
    ty.push_str(&closes);
    let extra = format!("(axiom f () {ty})\n(axiom g () {ty})\n");
    parse_unit_script(&extra)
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

fn compare_with_model(
    outer: &Core<'_>,
    label: &str,
    expected: bool,
    prep: impl Fn(&mut Core<'_>) -> Res<Val> + Copy,
) {
    let [all, none] = [Switches::ALL, Switches::NONE].map(|switches| {
        let actual = measure_core_cliff(outer, switches, expected, prep, check_unit);
        let model = measure_core_cliff(outer, switches, expected, prep, unit_like_ref);
        assert_eq!(
            (actual.steps, actual.nodes),
            (model.steps, model.nodes),
            "{label} {switches:?}"
        );
        assert!(actual.depth <= model.depth, "{label} {switches:?}");
        actual
    });
    assert_cliff_le(label, all, none);
}

#[test]
fn differential_unit_like_matches_ref_and_monotone_cliffs() -> Made<()> {
    with_base(|outer| {
        for (label, count, dep, let_wrap, cod, expected) in [
            ("syn1", 1_usize, false, false, "U", true),
            ("syn8", 8, false, false, "U", true),
            ("syn32", 32, false, false, "U", true),
            ("dep1", 1, true, false, "U", true),
            ("dep8", 8, true, false, "U", true),
            ("dep32", 32, true, false, "U", true),
            ("letwrap8", 8, false, true, "U", true),
            ("letwrap32", 32, false, true, "U", true),
            ("neg_bool8", 8, false, false, "Bool", false),
            ("neg_wrap8", 8, true, false, "Wrap", false),
            ("neg_type4", 4, false, false, "Type", false),
        ] {
            compare_with_model(outer, label, expected, |c| {
                build_pi_chain(c, count, dep, let_wrap, cod)
            });
        }
        for count in [1_usize, 8, 32] {
            compare_with_model(outer, &format!("consecutive lets {count}"), true, |c| {
                build_consecutive_let_pi(c, count, "U")
            });
        }
    })?;
    for n in [1_usize, 8, 32] {
        let script = alias_script(n, "U")?;
        with_script(&script, |outer| {
            compare_with_model(outer, &format!("alias {n}"), true, |c| lookup_val(c, "F0"));
        })?;
    }
    Ok(())
}

#[test]
fn warmed_codomain_succeeds_at_single_remaining_step() -> Made<()> {
    let script = parse_unit_script(
        "(axiom u0 () U)\n\
         (def idU () (-> A U) (\\ (x A) u0))\n",
    )?;
    with_script(&script, |outer| {
        let prep_pi = |c: &mut Core<'_>| {
            let a = lookup_term(c, "A")?;
            let u = lookup_term(c, "U")?;
            let scope = c.heap.scope(0)?;
            let _ = c.eval(a, &scope)?;
            let u_val = c.eval(u, &scope)?;
            assert!(c.unit_like(u_val)?);
            let t_term = c.make(Node::Pi(a, u))?;
            c.eval(t_term, &scope)
        };
        for use_ref in [false, true] {
            let ok = run_core_tight(
                outer,
                Switches::ALL,
                Limits {
                    max_steps: 1,
                    ..BIG_LIMITS
                },
                prep_pi,
                |c, ty| run_unit(c, ty, use_ref),
            );
            assert_eq!(
                ok,
                Ok(true),
                "warmed codomain failed at 1 step (ref={use_ref})"
            );
            let oos = run_core_tight(
                outer,
                Switches::ALL,
                Limits {
                    max_steps: 0,
                    ..BIG_LIMITS
                },
                prep_pi,
                |c, ty| run_unit(c, ty, use_ref),
            );
            assert_eq!(oos, Err(Code::STEPS));
        }

        let prep_piof = |c: &mut Core<'_>| {
            let u = lookup_term(c, "U")?;
            let scope = c.heap.scope(0)?;
            let u_val = c.eval(u, &scope)?;
            assert!(c.unit_like(u_val)?);
            let id_u = lookup_val(c, "idU")?;
            let id_u = c.whnf(id_u, Mode::Full)?;
            let pi_of = c.heap.make(Cell::PiOf(id_u))?;
            let _ = c.domain(pi_of)?;
            let a = lookup_val(c, "A")?;
            let local = c.open_with(&[pi_of], a)?;
            let body = c.codomain(id_u, local)?;
            let _ = c.infer(body)?;
            Ok(pi_of)
        };
        let iter_c = measure_core_cliff(outer, Switches::ALL, true, prep_piof, |c, ty| {
            run_unit(c, ty, false)
        });
        let ref_c = measure_core_cliff(outer, Switches::ALL, true, prep_piof, |c, ty| {
            run_unit(c, ty, true)
        });
        assert_cliff_le("piof warmed codomain iter<=ref", iter_c, ref_c);
    })
}

#[test]
fn warmed_closed_suffix_succeeds_in_one_step() -> Made<()> {
    let script = parse_unit_script("")?;
    with_script(&script, |outer| {
        let prep_warmed_s = |c: &mut Core<'_>| {
            let s_term = build_pi_term(c, 64, false, false, "U")?;
            let b_term = lookup_term(c, "B")?;
            let scope = c.heap.scope(0)?;
            let s_val = c.eval(s_term, &scope)?;
            let _ = c.eval(b_term, &scope)?;
            assert!(c.unit_like(s_val)?);
            let t_term = c.make(Node::Pi(b_term, s_term))?;
            c.eval(t_term, &scope)
        };
        for use_ref in [false, true] {
            let ok1 = run_core_tight(
                outer,
                Switches::ALL,
                Limits {
                    max_steps: 1,
                    ..BIG_LIMITS
                },
                prep_warmed_s,
                |c, ty| run_unit(c, ty, use_ref),
            );
            assert_eq!(ok1, Ok(true));
            let oos = run_core_tight(
                outer,
                Switches::ALL,
                Limits {
                    max_steps: 0,
                    ..BIG_LIMITS
                },
                prep_warmed_s,
                |c, ty| run_unit(c, ty, use_ref),
            );
            assert_eq!(oos, Err(Code::STEPS));
        }
        let c_iter = measure_core_cliff(outer, Switches::ALL, true, prep_warmed_s, |c, ty| {
            run_unit(c, ty, false)
        });
        let c_ref = measure_core_cliff(outer, Switches::ALL, true, prep_warmed_s, |c, ty| {
            run_unit(c, ty, true)
        });
        assert_cliff_le("warmed suffix iter<=ref", c_iter, c_ref);
    })
}

fn closed_prefixes(c: &mut Core<'_>, len: usize) -> Res<(Val, Val, TermId)> {
    let suffix = build_pi_term(c, len, false, false, "U")?;
    let b = lookup_term(c, "B")?;
    let cc = lookup_term(c, "C")?;
    let first = c.make(Node::Pi(cc, suffix))?;
    let second = c.make(Node::Pi(b, suffix))?;
    let scope = c.heap.scope(0)?;
    c.eval(b, &scope)?;
    Ok((c.eval(first, &scope)?, c.eval(second, &scope)?, suffix))
}

#[test]
fn shared_closed_suffix_preserves_one_step_hits() -> Made<()> {
    with_base(|outer| {
        for len in [32, 33, 34, 64] {
            let prep = |c: &mut Core<'_>| closed_prefixes(c, len);
            let pair = |c: &mut Core<'_>, (first, second, _)| {
                Ok(c.unit_like(first)? && c.unit_like(second)?)
            };
            let all = measure_core_cliff(outer, Switches::ALL, true, prep, pair);
            let none = measure_core_cliff(outer, Switches::NONE, true, prep, pair);
            assert_cliff_le("two prefixes", all, none);
            for reference in [true, false] {
                let warm = |c: &mut Core<'_>| {
                    let (first, second, suffix) = prep(c)?;
                    assert!(run_unit(c, first, reference)?);
                    Ok((second, suffix))
                };
                check_axis(
                    outer,
                    Switches::ALL,
                    (true, Code::STEPS, 1),
                    warm,
                    |c, (second, _)| run_unit(c, second, reference),
                    |max_steps| Limits {
                        max_steps,
                        ..BIG_LIMITS
                    },
                );
                let hit = run_core_tight(
                    outer,
                    Switches::ALL,
                    Limits {
                        max_steps: 0,
                        ..BIG_LIMITS
                    },
                    |c| {
                        let (_, suffix) = warm(c)?;
                        let scope = c.heap.scope(0)?;
                        c.eval(suffix, &scope)
                    },
                    |c, v| run_unit(c, v, reference),
                );
                assert_eq!(hit, Ok(true));
            }
            let model =
                measure_core_cliff(outer, Switches::ALL, true, prep, |c, (first, second, _)| {
                    Ok(unit_like_ref(c, first)? && unit_like_ref(c, second)?)
                });
            assert_cliff_le("two prefixes vs reference", all, model);
        }
    })
}

#[test]
fn shared_dependent_suffix_reuses_cache() -> Made<()> {
    let script = parse_unit_script("")?;
    with_script(&script, |outer| {
        let prep_dep_pair = |c: &mut Core<'_>| build_shared_dep_suffix_pair(c, 24);
        let dep_all_iter =
            measure_core_cliff(outer, Switches::ALL, true, prep_dep_pair, |c, (t1, t2)| {
                Ok(c.unit_like(t1)? && c.unit_like(t2)?)
            });
        let dep_all_ref =
            measure_core_cliff(outer, Switches::ALL, true, prep_dep_pair, |c, (t1, t2)| {
                Ok(unit_like_ref(c, t1)? && unit_like_ref(c, t2)?)
            });
        let dep_none_iter =
            measure_core_cliff(outer, Switches::NONE, true, prep_dep_pair, |c, (t1, t2)| {
                Ok(c.unit_like(t1)? && c.unit_like(t2)?)
            });
        assert_cliff_le("dep shared ALL iter<=ref", dep_all_iter, dep_all_ref);
        assert_cliff_le("dep shared ALL<=NONE", dep_all_iter, dep_none_iter);

        for reference in [true, false] {
            let prep = |c: &mut Core<'_>| {
                let (t1, t2) = prep_dep_pair(c)?;
                let scope = c.heap.scope(0)?;
                let a_term = lookup_term(c, "A")?;
                let c_term = lookup_term(c, "C")?;
                c.eval(a_term, &scope)?;
                c.eval(c_term, &scope)?;
                assert!(run_unit(c, t1, reference)?);
                Ok(t2)
            };
            check_axis(
                outer,
                Switches::ALL,
                (true, Code::STEPS, 4),
                prep,
                |c, v| run_unit(c, v, reference),
                |max_steps| Limits {
                    max_steps,
                    ..BIG_LIMITS
                },
            );
        }

        let dep_far_t2_steps = run_core_tight(
            outer,
            Switches::ALL,
            Limits {
                max_steps: 2,
                ..BIG_LIMITS
            },
            |c| {
                let a = lookup_term(c, "A")?;
                let b = lookup_term(c, "B")?;
                let cc = lookup_term(c, "C")?;
                let p = lookup_term(c, "P")?;
                let mut suffix = lookup_term(c, "U")?;
                for idx in (0..40_usize).rev() {
                    let shift = u32::try_from(idx).map_err(|_| Fail::Nodes)?;
                    let bv = c.make(Node::BVar(shift))?;
                    let dom = c.make(Node::App(p, bv))?;
                    suffix = c.make(Node::Pi(dom, suffix))?;
                }
                let ax = c.make(Node::Pi(a, suffix))?;
                let t1 = c.make(Node::Pi(b, ax))?;
                let t2 = c.make(Node::Pi(cc, ax))?;
                let scope = c.heap.scope(0)?;
                let _ = c.eval(a, &scope)?;
                let _ = c.eval(cc, &scope)?;
                let v1 = c.eval(t1, &scope)?;
                let v2 = c.eval(t2, &scope)?;
                assert!(c.unit_like(v1)?);
                Ok(v2)
            },
            check_unit,
        );
        assert_eq!(dep_far_t2_steps, Ok(true));
    })
}

#[test]
fn polymorphic_suffix_misses_then_hits_under_distinct_roots() -> Made<()> {
    let script = parse_unit_script(
        "(data PolyU (u) 0 0 0 - (S u) ((PolyU.mk 0 (@ PolyU u)))\n\
          ((PolyU.rec (v u) n 1 1 ((m (-> (@ PolyU u) (S v))) (i (m (@ PolyU.mk u))))\n\
           (! (t (@ PolyU u)) (m t)) ((PolyU.mk 0 i)))))\n\
         (axiom PA (u) (S u))\n",
    )?;
    let script = with_inductive_flags(script, "PolyU", ETA_FLAGS);
    with_script(&script, |outer| {
        let poly_res = run_core_tight(
            outer,
            Switches::ALL,
            BIG_LIMITS,
            |c| {
                let poly_u = c.names.lookup("PolyU").ok_or(Fail::Invalid)?;
                let poly_a = c.names.lookup("PA").ok_or(Fail::Invalid)?;
                let params = c.constant(poly_u).ok_or(Fail::Invalid)?.params;
                let param_name = *c.params(params)?.first().ok_or(Fail::Invalid)?;
                let p_lvl = c.levels.param(param_name).ok_or(Fail::Nodes)?;
                let p_list = c.heap.terms.level_list(&[p_lvl])?;
                let zero_list = c.heap.terms.level_list(&[LevelId(0)])?;
                let one = c.levels.succ(LevelId(0)).ok_or(Fail::Nodes)?;
                let one_list = c.heap.terms.level_list(&[one])?;
                let root0 = c.root(params, zero_list)?;
                let root1 = c.root(params, one_list)?;
                let pu = c.make(Node::Const {
                    name: poly_u,
                    levels: p_list,
                })?;
                let pa = c.make(Node::Const {
                    name: poly_a,
                    levels: p_list,
                })?;
                let mut suffix = pu;
                for _ in 0..32 {
                    suffix = c.make(Node::Pi(pa, suffix))?;
                }
                let b_term = lookup_term(c, "B")?;
                let c_term = lookup_term(c, "C")?;
                let t1 = c.make(Node::Pi(c_term, suffix))?;
                let t2 = c.make(Node::Pi(b_term, suffix))?;
                let s0 = c.heap.scope(root0)?;
                let s1 = c.heap.scope(root1)?;
                let _ = c.eval(b_term, &s0)?;
                let _ = c.eval(b_term, &s1)?;
                let v1_r0 = c.eval(t1, &s0)?;
                let v2_r0 = c.eval(t2, &s0)?;
                let v2_r1 = c.eval(t2, &s1)?;
                let v1_r1 = c.eval(t1, &s1)?;
                assert_ne!(v2_r0, v2_r1);
                assert!(c.unit_like(v1_r0)?);
                let suffix0 = c.eval(suffix, &s0)?;
                let suffix1 = c.eval(suffix, &s1)?;
                assert_ne!(suffix0, suffix1);
                assert_eq!(c.caches.get(Side::Unit, suffix0), Val(2));
                assert_eq!(c.caches.get(Side::Unit, suffix1), Val::NONE);
                Ok((v2_r0, v2_r1, v1_r1, suffix1))
            },
            |c, (v2_r0, v2_r1, v1_r1, suffix1)| {
                c.limits.max_steps = 1;
                c.ceiling = 1;
                c.steps = 0;
                assert!(c.unit_like(v2_r0)?);
                c.steps = 0;
                assert_eq!(c.unit_like(v2_r1), Err(Code::STEPS));
                assert_eq!(c.caches.get(Side::Unit, v2_r1), Val::NONE);
                c.limits.max_steps = BIG_LIMITS.max_steps;
                c.ceiling = BIG_LIMITS.max_steps;
                c.steps = 0;
                assert!(c.unit_like(v2_r1)?);
                assert_eq!(c.caches.get(Side::Unit, suffix1), Val(2));
                c.limits.max_steps = 1;
                c.ceiling = 1;
                c.steps = 0;
                assert!(c.unit_like(v1_r1)?);
                assert_eq!(c.steps, 1);
                c.unit_like(v2_r1)
            },
        );
        assert_eq!(poly_res, Ok(true));
    })
}

#[test]
fn consecutive_lets_preserve_evaluator_depth_and_restore_scope() -> Made<()> {
    with_base(|outer| {
        for switches in [Switches::ALL, Switches::NONE] {
            for reference in [true, false] {
                let prep = |c: &mut Core<'_>| build_consecutive_let_pi(c, 600, "U");
                let op = |c: &mut Core<'_>, v| run_unit(c, v, reference);
                assert_eq!(
                    run_core_tight(outer, switches, Limits::DEFAULT, prep, op),
                    Err(Code::DEPTH)
                );
                check_axis(outer, switches, (true, Code::DEPTH, 601), prep, op, |d| {
                    Limits {
                        max_depth: u32::try_from(d).unwrap_or_default(),
                        ..BIG_LIMITS
                    }
                });
            }
            for len in [16, 600] {
                let result = run_core_tight(
                    outer,
                    switches,
                    Limits {
                        max_depth: 602,
                        ..BIG_LIMITS
                    },
                    |c| build_consecutive_let_pi(c, len, "U"),
                    |c, ty| {
                        let f = c.heap.local(0, ty)?;
                        let g = c.heap.local(1, ty)?;
                        Ok(c.unit_like(ty)? && c.unit_eta(f, g)? && c.conv(f, g)?)
                    },
                );
                assert_eq!(result, Ok(true));
            }
        }
    })
}

#[test]
fn warmed_closed_and_open_let_respect_eval_cache() -> Made<()> {
    let script = parse_unit_script("(axiom F4 () (-> A (-> A (-> A (-> A Type)))))\n")?;
    with_script(&script, |outer| {
        let prep_warmed_closed_let = |c: &mut Core<'_>| {
            let a = lookup_term(c, "A")?;
            let u = lookup_term(c, "U")?;
            let sort1 = lookup_term(c, "Type")?;
            let mut let_chain = u;
            for _ in 0..32 {
                let_chain = c.make(Node::Let(sort1, a, let_chain))?;
            }
            let scope = c.heap.scope(0)?;
            let _ = c.eval(a, &scope)?;
            let u_val = c.eval(let_chain, &scope)?;
            assert!(c.unit_like(u_val)?);
            let pi = c.make(Node::Pi(a, let_chain))?;
            c.eval(pi, &scope)
        };
        let iter_c = measure_core_cliff(
            outer,
            Switches::ALL,
            true,
            prep_warmed_closed_let,
            |c, ty| run_unit(c, ty, false),
        );
        let ref_c = measure_core_cliff(
            outer,
            Switches::ALL,
            true,
            prep_warmed_closed_let,
            |c, ty| run_unit(c, ty, true),
        );
        assert_cliff_le("warmed closed let iter<=ref", iter_c, ref_c);
        assert_eq!(iter_c.steps, 1);

        let prep_warmed_open_let = |c: &mut Core<'_>| {
            let a = lookup_term(c, "A")?;
            let f4 = lookup_term(c, "F4")?;
            let u = lookup_term(c, "U")?;
            let sort1 = lookup_term(c, "Type")?;
            let bv0 = c.make(Node::BVar(0))?;
            let app1 = c.make(Node::App(f4, bv0))?;
            let app2 = c.make(Node::App(app1, bv0))?;
            let app3 = c.make(Node::App(app2, bv0))?;
            let big_val = c.make(Node::App(app3, bv0))?;
            let open_let = c.make(Node::Let(sort1, big_val, u))?;
            let pi = c.make(Node::Pi(a, open_let))?;
            let scope = c.heap.scope(0)?;
            let a_val = c.eval(a, &scope)?;
            let pi_val = c.eval(pi, &scope)?;
            let local = c.open_with(&[pi_val], a_val)?;
            let opened = c.heap.opened(pi_val)?;
            let bound = c.heap.bind(&opened, local)?;
            let u_val = c.eval(open_let, &bound)?;
            assert!(c.unit_like(u_val)?);
            Ok(pi_val)
        };
        let open_iter =
            measure_core_cliff(outer, Switches::ALL, true, prep_warmed_open_let, |c, ty| {
                run_unit(c, ty, false)
            });
        let open_ref =
            measure_core_cliff(outer, Switches::ALL, true, prep_warmed_open_let, |c, ty| {
                run_unit(c, ty, true)
            });
        assert_cliff_le("warmed open let iter<=ref", open_iter, open_ref);
    })
}

#[test]
fn wrong_inductive_arity_rejected() -> Made<()> {
    let script = parse_unit_script("")?;
    with_script(&script, |outer| {
        for switches in [Switches::ALL, Switches::NONE] {
            for use_ref in [false, true] {
                let res = run_core_tight(
                    outer,
                    switches,
                    BIG_LIMITS,
                    |c| {
                        let box_u = lookup_val(c, "BoxU")?;
                        let a = lookup_val(c, "A")?;
                        let exact = c.heap.apply(box_u, &[a])?;
                        let over = c.heap.apply(box_u, &[a, a])?;
                        let a_term = lookup_term(c, "A")?;
                        let box_u_term = lookup_term(c, "BoxU")?;
                        let pi_under = c.make(Node::Pi(a_term, box_u_term))?;
                        let scope = c.heap.scope(0)?;
                        let pi_under_val = c.eval(pi_under, &scope)?;
                        Ok((box_u, exact, over, pi_under_val))
                    },
                    |c, (under, exact, over, pi_under)| {
                        Ok((
                            run_unit(c, under, use_ref)?,
                            run_unit(c, exact, use_ref)?,
                            run_unit(c, over, use_ref)?,
                            run_unit(c, pi_under, use_ref)?,
                        ))
                    },
                );
                assert_eq!(
                    res,
                    Ok((false, true, false, false)),
                    "wrong arity mismatch sw={switches:?} ref={use_ref}"
                );
            }
        }
    })
}

#[test]
fn nested_dependent_pi_of_accepts_and_matches_ref() -> Made<()> {
    let script = parse_unit_script(
        "(axiom u0 () U)\n\
         (axiom b0 () Bool)\n\
         (def depLamU () (! (x A) (! (y (P x)) (! (z (R x y)) U))) (\\ (x A) (\\ (y (P x)) (\\ (z (R x y)) u0))))\n\
         (def depLamB () (! (x A) (! (y (P x)) (! (z (R x y)) Bool))) (\\ (x A) (\\ (y (P x)) (\\ (z (R x y)) b0))))\n",
    )?;
    with_script(&script, |outer| {
        for (name, expected) in [("depLamU", true), ("depLamB", false)] {
            let prep = |c: &mut Core<'_>| {
                let lam = lookup_val(c, name)?;
                let lam = c.whnf(lam, Mode::Full)?;
                c.heap.make(Cell::PiOf(lam))
            };
            let all_iter = measure_core_cliff(outer, Switches::ALL, expected, prep, |c, ty| {
                run_unit(c, ty, false)
            });
            let all_ref = measure_core_cliff(outer, Switches::ALL, expected, prep, |c, ty| {
                run_unit(c, ty, true)
            });
            let none_iter = measure_core_cliff(outer, Switches::NONE, expected, prep, |c, ty| {
                run_unit(c, ty, false)
            });
            assert_cliff_le(&format!("piof {name} ALL iter<=ref"), all_iter, all_ref);
            assert_cliff_le(&format!("piof {name} ALL<=NONE"), all_iter, none_iter);
        }
    })
}

#[test]
fn cyclic_alias_exhausts_steps_without_poisoning_or_leaking() -> Made<()> {
    let script = parse_unit_script("")?;
    for switches in [Switches::ALL, Switches::NONE] {
        let (res, before, after) =
            run_in_fresh(&script, setup_v320(switches, Limits::DEFAULT), |core| {
                let a = lookup_term(core, "A")?;
                let ty_sort = lookup_term(core, "Type")?;
                let self_cyc = NameId(u32::MAX.saturating_sub(1));
                let left_cyc = NameId(u32::MAX.saturating_sub(2));
                let right_cyc = NameId(u32::MAX.saturating_sub(3));
                let self_const = core.make(Node::Const {
                    name: self_cyc,
                    levels: 0,
                })?;
                let left_const = core.make(Node::Const {
                    name: left_cyc,
                    levels: 0,
                })?;
                let right_const = core.make(Node::Const {
                    name: right_cyc,
                    levels: 0,
                })?;
                let self_body = core.make(Node::Pi(a, self_const))?;
                let left_body = core.make(Node::Pi(a, right_const))?;
                let right_body = core.make(Node::Pi(a, left_const))?;
                for (name, body) in [
                    (self_cyc, self_body),
                    (left_cyc, left_body),
                    (right_cyc, right_body),
                ] {
                    let idx = core.own.constants.len();
                    core.own.by_name.insert(name, idx);
                    core.own.constants.push(Constant {
                        params: 0,
                        arity: 0,
                        ty: ty_sort,
                        kind: Kind::Definition {
                            value: body,
                            rank: 1,
                            native: None,
                            method: 0,
                        },
                        proof: Proof::Never,
                        skip: 0,
                    });
                }
                let v1 = core.heap.make(Cell::Const {
                    name: self_cyc,
                    levels: 0,
                })?;
                let v2 = core.heap.make(Cell::Const {
                    name: left_cyc,
                    levels: 0,
                })?;
                for v in [v1, v2] {
                    let vars_before = core.heap.vars_len();
                    core.limits.max_steps = 64;
                    core.ceiling = 64;
                    core.steps = 0;
                    let err = core.unit_like(v);
                    assert_eq!(err, Err(Code::STEPS));
                    assert_eq!(core.heap.vars_len(), vars_before);
                    assert_eq!(core.caches.get(Side::Unit, v), Val::NONE);
                }
                core.limits = Limits::DEFAULT;
                core.ceiling = Limits::DEFAULT.max_steps;
                core.steps = 0;
                let ok_ty = build_pi_chain(core, 8, false, false, "U")?;
                core.unit_like(ok_ty)
            })?;
        assert_eq!(after, before);
        assert_eq!(res, Ok(true));
    }
    Ok(())
}

#[test]
fn vars_len_restored_on_steps_nodes_and_depth_errors() -> Made<()> {
    let syn_script = make_syn_script(128, "U")?;
    let al_script = alias_script(64, "U")?;
    let base_script = parse_unit_script("")?;
    for (label, script) in [("syn", &syn_script), ("alias", &al_script)] {
        let mut s = Session::open(script, setup_v320(Switches::ALL, BIG_LIMITS))
            .map_err(|e| format!("{e:?}"))?;
        s.run(script).map_err(|e| format!("{e:?}"))?;
        s.checker
            .inside(&mut s.own.store, |outer| {
                let cliff = measure_core_cliff(
                    outer,
                    Switches::ALL,
                    true,
                    |_| Ok(()),
                    |c, ()| check_conv_fg(c),
                );
                assert!(cliff.steps > 1, "{label} steps={}", cliff.steps);
                assert!(cliff.nodes > 1, "{label} nodes={}", cliff.nodes);
                assert!(cliff.depth > 0, "{label} depth={}", cliff.depth);
            })
            .map_err(|e| format!("{e:?}"))?;
    }
    let mut s = Session::open(&base_script, setup_v320(Switches::ALL, BIG_LIMITS))
        .map_err(|e| format!("{e:?}"))?;
    s.run(&base_script).map_err(|e| format!("{e:?}"))?;
    s.checker
        .inside(&mut s.own.store, |outer| {
            let prep_dep = |c: &mut Core<'_>| build_pi_chain(c, 64, true, false, "U");
            let dep_cliff = measure_core_cliff(outer, Switches::ALL, true, prep_dep, check_unit);
            assert!(dep_cliff.steps > 1);
            assert!(dep_cliff.nodes > 1);
            assert!(dep_cliff.depth > 0);
            for tight_nodes in [
                dep_cliff.nodes.saturating_sub(1),
                dep_cliff.nodes.saturating_sub(4),
                dep_cliff.nodes >> 1,
            ] {
                let res = run_core_tight(
                    outer,
                    Switches::ALL,
                    Limits {
                        max_nodes: tight_nodes,
                        ..BIG_LIMITS
                    },
                    prep_dep,
                    check_unit,
                );
                assert_eq!(res, Err(Code::from(Fail::Nodes)));
            }
            for tight_depth in [0_u32, dep_cliff.depth.saturating_sub(1)] {
                let res = run_core_tight(
                    outer,
                    Switches::ALL,
                    Limits {
                        max_depth: tight_depth,
                        ..BIG_LIMITS
                    },
                    prep_dep,
                    check_unit,
                );
                assert_eq!(res, Err(Code::DEPTH));
            }
            let prep_let = |c: &mut Core<'_>| build_consecutive_let_pi(c, 64, "U");
            let let_cliff = measure_core_cliff(outer, Switches::ALL, true, prep_let, check_unit);
            assert!(let_cliff.steps > 1);
            assert!(let_cliff.depth > 0);
        })
        .map_err(|e| format!("{e:?}"))?;
    Ok(())
}

#[test]
fn unit_cache_unwinds_in_order_only_on_success_and_resets() -> Made<()> {
    with_base(|outer| {
        for switches in [Switches::ALL, without(6), Switches::NONE] {
            for (len, cod, expected) in [
                (32_usize, "Bool", false),
                (4096, "U", true),
                (4500, "U", true),
            ] {
                let result = run_core_tight(
                    outer,
                    switches,
                    BIG_LIMITS,
                    |_| Ok(()),
                    |c, ()| {
                        let a = lookup_term(c, "A")?;
                        let mut term = lookup_term(c, cod)?;
                        let scope = c.heap.scope(0)?;
                        let mut suffixes = Vec::new();
                        for _ in 0..len {
                            suffixes.push(c.eval(term, &scope)?);
                            term = c.make(Node::Pi(a, term))?;
                        }
                        let ty = c.eval(term, &scope)?;
                        c.caches.begin_pending();
                        c.limits.max_steps = 16;
                        c.ceiling = 16;
                        c.steps = 0;
                        assert_eq!(c.unit_like(ty), Err(Code::STEPS));
                        assert!(
                            c.caches
                                .pending
                                .iter()
                                .flatten()
                                .all(|&(side, _)| side != Side::Unit)
                        );
                        c.limits = BIG_LIMITS;
                        c.ceiling = BIG_LIMITS.max_steps;
                        c.steps = 0;
                        assert_eq!(c.unit_like(ty)?, expected);
                        let writes = c
                            .caches
                            .pending
                            .iter()
                            .flatten()
                            .filter_map(|&(side, v)| (side == Side::Unit).then_some(v));
                        if switches.has(6) {
                            assert!(
                                writes.eq(suffixes
                                    .iter()
                                    .skip(len.saturating_sub(4096))
                                    .copied()
                                    .chain([ty]))
                            );
                            assert_eq!(
                                c.caches.get(Side::Unit, ty),
                                Val(if expected { 2 } else { 1 })
                            );
                        } else {
                            assert_eq!(writes.count(), 0);
                            assert_eq!(c.caches.get(Side::Unit, ty), Val::NONE);
                        }
                        c.caches.end_pending();
                        assert_eq!(c.caches.get(Side::Unit, ty), Val::NONE);
                        assert!(
                            suffixes
                                .into_iter()
                                .all(|v| c.caches.get(Side::Unit, v) == Val::NONE)
                        );
                        assert_eq!(c.unit_like(ty)?, expected);
                        c.reset();
                        assert_eq!(c.caches.held().iter().sum::<usize>(), 0);
                        Ok(())
                    },
                );
                assert_eq!(result, Ok(()));
            }
        }
    })
}

#[test]
fn deep_syntactic_pi_unit_eta_accepts_under_default_depth() -> Made<()> {
    let sizes = [1_usize, 16, 512, 2048, 4096];
    let script = parse_unit_script("")?;
    for n in sizes {
        for switches in [Switches::ALL, Switches::NONE] {
            let (res, before, after) =
                run_in_fresh(&script, setup_v320(switches, Limits::DEFAULT), |core| {
                    let ty = build_pi_chain(core, n, false, false, "U")?;
                    let f = core.heap.local(0, ty)?;
                    let g = core.heap.local(1, ty)?;
                    let ok_unit = core.unit_like(ty)?;
                    let ok_eta = core.unit_eta(f, g)?;
                    let ok_conv = core.conv(f, g)?;
                    Ok((ok_unit, ok_eta, ok_conv))
                })?;
            assert_eq!(after, before, "vars leaked for syntactic n={n}");
            assert_eq!(
                res,
                Ok((true, true, true)),
                "failed for n={n} sw={switches:?}"
            );
        }
    }
    Ok(())
}

#[test]
fn deep_whnf_alias_pi_unit_eta_accepts_under_default_depth() -> Made<()> {
    for n in [1_usize, 16, 512, 2048, 4096] {
        let script = alias_script(n, "U")?;
        for switches in [Switches::ALL, Switches::NONE] {
            let (res, before, after) = run_in_fresh(
                &script,
                setup_v320(switches, Limits::DEFAULT),
                check_conv_fg,
            )?;
            assert_eq!(after, before, "vars leaked for alias n={n}");
            assert_eq!(res, Ok(true), "alias failed for n={n} sw={switches:?}");
        }
    }
    Ok(())
}

#[test]
fn deep_let_wrapped_and_dependent_pi_unit_eta_accepts_under_default_depth() -> Made<()> {
    let script = parse_unit_script("")?;
    for n in [1_usize, 16, 512, 2048, 4096] {
        for (dep, let_wrap) in [(false, true), (true, false)] {
            let (res, before, after) = run_in_fresh(
                &script,
                setup_v320(Switches::ALL, Limits::DEFAULT),
                |core| {
                    let ty = build_pi_chain(core, n, dep, let_wrap, "U")?;
                    let f = core.heap.local(0, ty)?;
                    let g = core.heap.local(1, ty)?;
                    Ok(core.unit_like(ty)? && core.unit_eta(f, g)? && core.conv(f, g)?)
                },
            )?;
            assert_eq!(
                after, before,
                "vars leaked for n={n} dep={dep} let={let_wrap}"
            );
            assert_eq!(res, Ok(true), "failed for n={n} dep={dep} let={let_wrap}");
        }
    }
    let admit_big = Limits {
        max_depth: 2048,
        ..Limits::DEFAULT
    };
    for n in [1_usize, 16, 512] {
        let ld = let_dep_script(n, "U")?;
        let mut session = Session::open(&ld, setup_v320(Switches::ALL, admit_big))
            .map_err(|err| format!("{err:?}"))?;
        session.run(&ld).map_err(|err| format!("{err:?}"))?;
        let mut res = Err(Code::from(Fail::Invalid));
        session
            .checker
            .inside(&mut session.own.store, |core| {
                core.reset();
                core.limits = Limits::DEFAULT;
                core.ceiling = Limits::DEFAULT.max_steps;
                core.steps = 0;
                let before = core.heap.vars_len();
                res = (|| {
                    let f = lookup_val(core, "f")?;
                    let g = lookup_val(core, "g")?;
                    let ty = core.infer(f)?;
                    let ok_unit = core.unit_like(ty)?;
                    let ok_eta = if n <= 16 {
                        core.unit_eta(f, g)?
                    } else {
                        let fl = core.heap.local(0, ty)?;
                        let gl = core.heap.local(1, ty)?;
                        core.unit_eta(fl, gl)?
                    };
                    if n <= 16 {
                        Ok(ok_unit && ok_eta && core.conv(f, g)?)
                    } else {
                        Ok(ok_unit && ok_eta)
                    }
                })();
                assert_eq!(
                    core.heap.vars_len(),
                    before,
                    "vars leaked for let_dep n={n}"
                );
            })
            .map_err(|err| format!("{err:?}"))?;
        assert_eq!(res, Ok(true), "let_dep failed for n={n}");
    }
    Ok(())
}

#[test]
fn deep_pi_field_struct_unit_like_accepts_under_default_depth() -> Made<()> {
    let mut ty = String::from("(!");
    for idx in 0..600_usize {
        let _ = write!(ty, " (x{idx} A)");
    }
    ty.push_str(" U)");
    let extra = format!(
        "(data DeepU () 0 0 0 - Type ((DeepU.mk 1 (-> {ty} DeepU)))\n\
         ((DeepU.rec (u) n 1 1 ((m (-> DeepU (S u))) (i (! (f {ty}) (m (DeepU.mk f)))))\n\
          (! (t DeepU) (m t)) ((DeepU.mk 1 (\\ (f {ty}) (i f)))))))\n\
         (axiom d0 () DeepU)\n\
         (axiom d1 () DeepU)\n"
    );
    let script = with_inductive_flags(parse_unit_script(&extra)?, "DeepU", ETA_FLAGS);
    let admit_big = Limits {
        max_depth: 2048,
        ..Limits::DEFAULT
    };
    let mut session = Session::open(&script, setup_v320(Switches::ALL, admit_big))
        .map_err(|err| format!("{err:?}"))?;
    session.run(&script).map_err(|err| format!("{err:?}"))?;
    let mut res = Err(Code::from(Fail::Invalid));
    session
        .checker
        .inside(&mut session.own.store, |core| {
            core.reset();
            core.limits = Limits::DEFAULT;
            core.ceiling = Limits::DEFAULT.max_steps;
            core.steps = 0;
            let before = core.heap.vars_len();
            res = (|| {
                let d0 = lookup_val(core, "d0")?;
                let d1 = lookup_val(core, "d1")?;
                core.conv(d0, d1)
            })();
            assert_eq!(core.heap.vars_len(), before);
        })
        .map_err(|err| format!("{err:?}"))?;
    assert_eq!(res, Ok(true));
    Ok(())
}

#[test]
fn pi_of_lambda_unit_eta_accepts() -> Made<()> {
    let script = parse_unit_script(
        "(axiom u0 () U)\n\
         (def idU () (-> A U) (\\ (x A) u0))\n",
    )?;
    let (res, before, after) = run_in_fresh(
        &script,
        setup_v320(Switches::ALL, Limits::DEFAULT),
        |core| {
            let id_u = lookup_val(core, "idU")?;
            let id_u = core.whnf(id_u, Mode::Full)?;
            let pi_of = core.heap.make(Cell::PiOf(id_u))?;
            core.unit_like(pi_of)
        },
    )?;
    assert_eq!(after, before);
    assert_eq!(res, Ok(true));
    Ok(())
}

#[test]
fn unit_eta_cliffs_satisfy_all_le_none() -> Made<()> {
    let cases: Vec<(&str, Script)> = alloc::vec![
        ("syn64", make_syn_script(64, "U")?),
        ("syn512", make_syn_script(512, "U")?),
        ("alias64", alias_script(64, "U")?),
    ];
    for (label, script) in cases {
        let all = measure_cliff(&script, Switches::ALL, check_conv_fg)?;
        let none = measure_cliff(&script, Switches::NONE, check_conv_fg)?;
        assert_cliff_le(label, all, none);
        assert!(
            all.depth < 32,
            "{label}: ALL depth {} should be O(1)",
            all.depth
        );
    }
    let dep_script = parse_unit_script("")?;
    let dep_all = measure_cliff(&dep_script, Switches::ALL, |core| {
        let ty = build_pi_chain(core, 64, true, false, "U")?;
        let f = core.heap.local(0, ty)?;
        let g = core.heap.local(1, ty)?;
        core.conv(f, g)
    })?;
    let dep_none = measure_cliff(&dep_script, Switches::NONE, |core| {
        let ty = build_pi_chain(core, 64, true, false, "U")?;
        let f = core.heap.local(0, ty)?;
        let g = core.heap.local(1, ty)?;
        core.conv(f, g)
    })?;
    assert_cliff_le("dep64", dep_all, dep_none);
    assert!(dep_all.depth < 32);
    Ok(())
}

#[test]
fn shared_alias_cache_reuses_unit_result_under_all() -> Made<()> {
    let mut extra = String::from("(def Tail () Type (!");
    for idx in 0..64_usize {
        let _ = write!(extra, " (x{idx} A)");
    }
    extra.push_str(
        " U))\n\
         (axiom f0 () (-> A Tail))\n\
         (axiom f1 () (-> A Tail))\n\
         (axiom g0 () (-> B Tail))\n\
         (axiom g1 () (-> B Tail))\n",
    );
    let script = parse_unit_script(&extra)?;
    let run_pair = |core: &mut Core<'_>| {
        let f0 = lookup_val(core, "f0")?;
        let f1 = lookup_val(core, "f1")?;
        let g0 = lookup_val(core, "g0")?;
        let g1 = lookup_val(core, "g1")?;
        Ok(core.conv(f0, f1)? && core.conv(g0, g1)?)
    };
    let all = measure_cliff(&script, Switches::ALL, run_pair)?;
    let none = measure_cliff(&script, Switches::NONE, run_pair)?;
    assert_cliff_le("shared_alias", all, none);
    Ok(())
}

#[test]
fn negative_controls_reject_non_unit_and_mismatched_types() -> Made<()> {
    let script = parse_unit_script(
        "(axiom fb () (! (x A) Bool))\n\
         (axiom gb () (! (x A) Bool))\n\
         (axiom fn_ () (! (x A) Nat))\n\
         (axiom gn_ () (! (x A) Nat))\n\
         (axiom fno () (! (x A) NoEta))\n\
         (axiom gno () (! (x A) NoEta))\n\
         (axiom fw () (! (x A) Wrap))\n\
         (axiom gw () (! (x A) Wrap))\n\
         (axiom d1 () (! (x A) (y (P x)) U))\n\
         (axiom d2 () (! (x A) (y (Q x)) U))\n",
    )?;
    for cod in ["Bool", "Nat", "NoEta", "Wrap", "Type"] {
        let (res, before, after) = run_in_fresh(
            &script,
            setup_v320(Switches::ALL, Limits::DEFAULT),
            |core| {
                let ty = build_pi_chain(core, 512, false, false, cod)?;
                let f = core.heap.local(0, ty)?;
                let g = core.heap.local(1, ty)?;
                Ok((core.unit_like(ty)?, core.conv(f, g)?))
            },
        )?;
        assert_eq!(after, before);
        assert_eq!(res, Ok((false, false)), "cod={cod} must be rejected");
    }
    let (res, before, after) = run_in_fresh(
        &script,
        setup_v320(Switches::ALL, Limits::DEFAULT),
        |core| {
            let d1 = lookup_val(core, "d1")?;
            let d2 = lookup_val(core, "d2")?;
            core.conv(d1, d2)
        },
    )?;
    assert_eq!(after, before);
    assert_eq!(res, Ok(false), "mismatched dependent domain must reject");

    let (res_old, before_old, after_old) = run_in_fresh(
        &script,
        setup_v320(Switches::ALL, Limits::DEFAULT),
        |core| {
            core.v320 = false;
            let ty = build_pi_chain(core, 4, false, false, "U")?;
            core.unit_like(ty)
        },
    )?;
    assert_eq!(after_old, before_old);
    assert_eq!(res_old, Ok(false), "pre-v320 must not unit-eta Pi types");

    for (lhs, rhs) in [("fb", "gb"), ("fn_", "gn_"), ("fno", "gno"), ("fw", "gw")] {
        let (res, b, a) = run_in_fresh(
            &script,
            setup_v320(Switches::ALL, Limits::DEFAULT),
            |core| {
                let l = lookup_val(core, lhs)?;
                let r = lookup_val(core, rhs)?;
                core.conv(l, r)
            },
        )?;
        assert_eq!(a, b);
        assert_eq!(res, Ok(false), "tampered {lhs}!={rhs} must reject");
    }
    Ok(())
}

#[test]
fn non_unit_and_unit_sharing_prefix_never_cross_contaminate() -> Made<()> {
    let script = parse_unit_script("")?;
    let (res, before, after) = run_in_fresh(
        &script,
        setup_v320(Switches::ALL, Limits::DEFAULT),
        |core| {
            let bad_ty = build_pi_chain(core, 16, true, false, "Bool")?;
            let good_ty = build_pi_chain(core, 16, true, false, "U")?;
            let bad = core.unit_like(bad_ty)?;
            let good = core.unit_like(good_ty)?;
            let bad2 = core.unit_like(bad_ty)?;
            let good2 = core.unit_like(good_ty)?;
            Ok((bad, good, bad2, good2))
        },
    )?;
    assert_eq!(after, before);
    assert_eq!(res, Ok((false, true, false, true)));
    Ok(())
}

#[test]
fn pending_suffixes_preserve_all_committed_one_step_hits() -> Made<()> {
    with_base(|outer| {
        for reference in [true, false] {
            for (len, pending) in [(2, 0), (2, 26), (16, 0), (16, 256)] {
                let prep = |c: &mut Core<'_>| {
                    let (first, second, mut suffix) = closed_prefixes(c, len)?;
                    assert!(run_unit(c, first, reference)?);
                    if pending != 0 {
                        c.caches.begin_pending();
                        let other = build_pi_chain(c, pending, false, false, "Bool")?;
                        assert!(!run_unit(c, other, reference)?);
                        c.caches.end_pending();
                        assert_eq!(c.caches.get(Side::Unit, other), Val::NONE);
                    }
                    let scope = c.heap.scope(0)?;
                    let b = lookup_term(c, "B")?;
                    let mut probes = alloc::vec![second];
                    for _ in 1..len {
                        let Node::Pi(_, next) = c.node(suffix) else {
                            return Err(Fail::Invalid.into());
                        };
                        suffix = next;
                        let probe = c.make(Node::Pi(b, suffix))?;
                        probes.push(c.eval(probe, &scope)?);
                    }
                    Ok(probes)
                };
                let result = run_core_tight(
                    outer,
                    Switches::ALL,
                    Limits {
                        max_steps: 1,
                        ..BIG_LIMITS
                    },
                    prep,
                    |c, probes| {
                        for probe in probes {
                            c.steps = 0;
                            assert!(run_unit(c, probe, reference)?);
                            assert_eq!(c.steps, 1);
                        }
                        Ok(())
                    },
                );
                assert_eq!(result, Ok(()), "reference={reference}, pending={pending}");
            }
        }
    })
}

#[test]
fn closed_let_codomain_warms_next_domain_at_eight_steps() -> Made<()> {
    with_base(|outer| {
        let prep = |c: &mut Core<'_>| {
            let a = lookup_term(c, "A")?;
            let u = lookup_term(c, "U")?;
            let ty = lookup_term(c, "Type")?;
            let l = c.make(Node::Let(ty, a, u))?;
            let t1 = c.make(Node::Pi(a, l))?;
            let t2 = c.make(Node::Pi(l, u))?;
            let scope = c.heap.scope(0)?;
            Ok((c.eval(t1, &scope)?, c.eval(t2, &scope)?, l))
        };
        for reference in [true, false] {
            let op = |c: &mut Core<'_>, (first, second, l)| {
                assert!(run_unit(c, first, reference)?);
                let warmed = c.fixed.get(l);
                let answer = run_unit(c, second, reference)?;
                assert_ne!(warmed, Val::NONE);
                Ok(answer)
            };
            let cliff = measure_core_cliff(outer, Switches::ALL, true, prep, op);
            assert_eq!(cliff.steps, 8);
        }
    })
}

#[test]
fn repeated_dependent_pairs_reuse_locals_at_twelve_nodes() -> Made<()> {
    with_base(|outer| {
        let prep = |c: &mut Core<'_>| {
            let a = lookup_term(c, "A")?;
            let p = lookup_term(c, "P")?;
            let x = c.make(Node::BVar(0))?;
            let px = c.make(Node::App(p, x))?;
            let mut ty = lookup_term(c, "U")?;
            for _ in 0..2 {
                ty = c.make(Node::Pi(px, ty))?;
                ty = c.make(Node::Pi(a, ty))?;
            }
            let scope = c.heap.scope(0)?;
            let root = c.eval(ty, &scope)?;
            let mut at = root;
            for _ in 0..4 {
                let domain = c.domain(at)?;
                let local = c.open_with(&[at], domain)?;
                at = c.codomain(at, local)?;
            }
            assert!(unit_like_ref(c, at)?);
            Ok(root)
        };
        for reference in [true, false] {
            let cliff = measure_core_cliff(outer, Switches::ALL, true, prep, |c, v| {
                run_unit(c, v, reference)
            });
            assert_eq!((cliff.nodes, cliff.steps), (12, 8));
        }
    })
}

fn unrelated_far_let(c: &mut Core<'_>) -> Res<Val> {
    let ty = lookup_term(c, "Type")?;
    let a = lookup_term(c, "A")?;
    let u = lookup_term(c, "U")?;
    let far = c.make(Node::BVar(31))?;
    let mut body = u;
    for _ in 0..12 {
        body = c.make(Node::Let(ty, a, body))?;
    }
    let target = c.make(Node::Let(ty, far, body))?;
    let mut other = a;
    for _ in 0..4 {
        other = c.make(Node::Let(ty, a, other))?;
    }
    let warm = c.make(Node::Let(ty, far, other))?;
    let start = c.heap.vars_len();
    let mut scope = c.heap.scope(0)?;
    let value = c.eval(a, &scope)?;
    for _ in 0..32 {
        scope = c.heap.bind(&scope, value)?;
    }
    c.eval(warm, &scope)?;
    assert_eq!(c.caches.recall.soft_far.len > 0, c.caches.enabled(7));
    c.heap.truncate_vars(start);
    let mut root = target;
    for _ in 0..32 {
        root = c.make(Node::Pi(ty, root))?;
    }
    let scope = c.heap.scope(0)?;
    c.eval(root, &scope)
}

#[test]
fn unrelated_far_memo_preserves_let_depth() -> Made<()> {
    with_base(|outer| {
        let [all, none] = [Switches::ALL, Switches::NONE].map(|switches| {
            let cliff = measure_core_cliff(outer, switches, true, unrelated_far_let, check_unit);
            let model = measure_core_cliff(outer, switches, true, unrelated_far_let, unit_like_ref);
            assert_cliff_le("far let vs reference", cliff, model);
            cliff
        });
        assert_cliff_le("unrelated far memo", all, none);
        assert_eq!((all.depth, none.depth), (14, 14));
    })
}

#[test]
fn deep_unit_eta_keeps_constant_kernel_depth() -> Made<()> {
    with_base(|outer| {
        for switches in [Switches::ALL, Switches::NONE] {
            for len in [512, 2048, 4096, 32_765] {
                let prep = |c: &mut Core<'_>| {
                    let ty = build_pi_chain(c, len, false, false, "U")?;
                    Ok((c.heap.local(0, ty)?, c.heap.local(1, ty)?))
                };
                check_axis(
                    outer,
                    switches,
                    (true, Code::DEPTH, 2),
                    prep,
                    |c, (f, g)| c.unit_eta(f, g),
                    |d| Limits {
                        max_depth: u32::try_from(d).unwrap_or_default(),
                        ..BIG_LIMITS
                    },
                );
                check_axis(
                    outer,
                    switches,
                    (true, Code::DEPTH, 3),
                    prep,
                    |c, (f, g)| c.conv(f, g),
                    |d| Limits {
                        max_depth: u32::try_from(d).unwrap_or_default(),
                        ..BIG_LIMITS
                    },
                );
            }
        }
    })
}

#[test]
fn identical_open_pi_distinguishes_opposite_captures() -> Made<()> {
    with_base(|outer| {
        for reference in [true, false] {
            for positive_first in [true, false] {
                let prep = |c: &mut Core<'_>| {
                    let a = lookup_term(c, "A")?;
                    let captured = c.make(Node::BVar(1))?;
                    let term = c.make(Node::Pi(a, captured))?;
                    let mut close = |name| {
                        let value = lookup_val(c, name)?;
                        let scope = c.heap.scope(0)?;
                        let bound = c.heap.bind(&scope, value)?;
                        c.eval(term, &bound)
                    };
                    let good = close("U")?;
                    let bad = close("Bool")?;
                    assert_ne!(good, bad);
                    Ok(if positive_first {
                        (good, bad)
                    } else {
                        (bad, good)
                    })
                };
                let result = run_core_tight(
                    outer,
                    Switches::ALL,
                    BIG_LIMITS,
                    prep,
                    |c, (first, second)| {
                        assert_eq!(run_unit(c, first, reference)?, positive_first);
                        assert_eq!(c.caches.get(Side::Unit, second), Val::NONE);
                        assert_eq!(run_unit(c, second, reference)?, !positive_first);
                        c.limits.max_steps = 0;
                        c.steps = 0;
                        c.ceiling = 0;
                        Ok((
                            run_unit(c, first, reference)?,
                            run_unit(c, second, reference)?,
                        ))
                    },
                );
                assert_eq!(result, Ok((positive_first, !positive_first)));
            }
        }
    })
}
