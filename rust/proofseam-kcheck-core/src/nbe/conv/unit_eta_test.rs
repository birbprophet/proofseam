use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;
use core::fmt::Write as _;

use super::super::fail::{Code, Fail, Res};
use super::super::model::script::{Made, Script, Session, Setup};
use super::super::state::{Core, Mode, Switches};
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

fn base_unit_defs() -> String {
    String::from(
        "(axiom A () Type)\n\
         (axiom B () Type)\n\
         (axiom P () (-> A Type))\n\
         (axiom Q () (-> A Type))\n\
         (axiom R () (! (x A) (-> (P x) Type)))\n\
         (data U () 0 0 0 - Type ((U.mk 0 U))\n\
          ((U.rec (u) n 1 1 ((m (-> U (S u))) (i (m U.mk)))\n\
           (! (t U) (m t)) ((U.mk 0 i)))))\n\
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
    let script = with_inductive_flags(script, "Wrap", ETA_FLAGS);
    let script = with_inductive_flags(script, "NoEta", NO_ETA_FLAGS);
    let script = with_inductive_flags(script, "Bool", NO_ETA_FLAGS);
    let script = with_inductive_flags(script, "Nat", NO_ETA_FLAGS);
    Ok(script)
}

fn build_pi_chain(
    core: &mut Core<'_>,
    count: usize,
    dep: bool,
    let_wrap: bool,
    cod_name: &str,
) -> Res<Val> {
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
    let scope = core.heap.scope(0)?;
    core.eval(body, &scope)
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

fn run_with_limits<T>(
    script: &Script,
    switches: Switches,
    limits: Limits,
    f: impl FnOnce(&mut Core<'_>) -> Res<T>,
) -> Made<Result<T, Code>> {
    let mut session = Session::open(script, setup_v320(switches, Limits::DEFAULT))
        .map_err(|err| format!("{err:?}"))?;
    session.run(script).map_err(|err| format!("{err:?}"))?;
    let mut out = Err(Code::from(Fail::Invalid));
    session
        .checker
        .inside(&mut session.own.store, |core| {
            core.reset();
            core.limits = limits;
            core.ceiling = limits.max_steps;
            core.steps = 0;
            let before = core.heap.vars_len();
            out = f(core);
            let after = core.heap.vars_len();
            assert_eq!(after, before, "heap.vars leaked across limits={limits:?}");
        })
        .map_err(|err| format!("{err:?}"))?;
    Ok(out)
}

fn find_min_u64(hi_init: u64, mut ok: impl FnMut(u64) -> Made<bool>) -> Made<u64> {
    let mut lo = 0_u64;
    let mut hi = hi_init;
    assert!(ok(hi)?, "upper bound {hi} failed");
    while lo < hi {
        let mid = lo.saturating_add(hi.saturating_sub(lo) >> 1);
        if ok(mid)? {
            hi = mid;
        } else {
            lo = mid.saturating_add(1);
        }
    }
    Ok(lo)
}

fn find_min_u32(hi_init: u32, mut ok: impl FnMut(u32) -> Made<bool>) -> Made<u32> {
    let mut lo = 0_u32;
    let mut hi = hi_init;
    assert!(ok(hi)?, "upper bound {hi} failed");
    while lo < hi {
        let mid = lo.saturating_add(hi.saturating_sub(lo) >> 1);
        if ok(mid)? {
            hi = mid;
        } else {
            lo = mid.saturating_add(1);
        }
    }
    Ok(lo)
}

fn measure_cliff(
    script: &Script,
    switches: Switches,
    build: impl Fn(&mut Core<'_>) -> Res<bool> + Copy,
) -> Made<Cliff> {
    let big = Limits {
        max_steps: 50_000_000,
        max_depth: 512,
        max_nodes: 1 << 22,
    };
    let steps = find_min_u64(big.max_steps, |s| {
        let mut session =
            Session::open(script, setup_v320(switches, big)).map_err(|e| format!("{e:?}"))?;
        session.run(script).map_err(|e| format!("{e:?}"))?;
        let mut ok = false;
        session
            .checker
            .inside(&mut session.own.store, |core| {
                core.reset();
                core.limits.max_steps = s;
                core.ceiling = s;
                core.steps = 0;
                ok = matches!(build(core), Ok(true));
            })
            .map_err(|e| format!("{e:?}"))?;
        Ok(ok)
    })?;
    let nodes = find_min_u32(big.max_nodes, |n| {
        let limits = Limits {
            max_nodes: n,
            ..big
        };
        let Ok(mut session) = Session::open(script, setup_v320(switches, limits)) else {
            return Ok(false);
        };
        if session.run(script).is_err() {
            return Ok(false);
        }
        let mut ok = false;
        let _ = session.checker.inside(&mut session.own.store, |core| {
            core.reset();
            ok = matches!(build(core), Ok(true));
        });
        Ok(ok)
    })?;
    let depth = find_min_u32(big.max_depth, |d| {
        let mut session =
            Session::open(script, setup_v320(switches, big)).map_err(|e| format!("{e:?}"))?;
        session.run(script).map_err(|e| format!("{e:?}"))?;
        let mut ok = false;
        session
            .checker
            .inside(&mut session.own.store, |core| {
                core.reset();
                core.limits.max_depth = d;
                ok = matches!(build(core), Ok(true));
            })
            .map_err(|e| format!("{e:?}"))?;
        Ok(ok)
    })?;
    Ok(Cliff {
        steps,
        nodes,
        depth,
    })
}

fn check_conv_fg(core: &mut Core<'_>) -> Res<bool> {
    let f = lookup_val(core, "f")?;
    let g = lookup_val(core, "g")?;
    core.conv(f, g)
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
fn vars_len_restored_on_steps_errors_for_syntactic_dep_and_alias_pis() -> Made<()> {
    let syn_script = make_syn_script(512, "U")?;
    let al_script = alias_script(256, "U")?;
    for (label, script) in [("syn", &syn_script), ("alias", &al_script)] {
        let cliff = measure_cliff(script, Switches::ALL, check_conv_fg)?;
        assert!(cliff.steps > 1, "{label} min_steps tiny: {cliff:?}");
        for budget in [1_u64, cliff.steps >> 1, cliff.steps.saturating_sub(1)] {
            let limits = Limits {
                max_steps: budget,
                max_depth: Limits::DEFAULT.max_depth,
                max_nodes: Limits::DEFAULT.max_nodes,
            };
            let res = run_with_limits(script, Switches::ALL, limits, check_conv_fg)?;
            assert_eq!(
                res,
                Err(Code::STEPS),
                "{label} budget={budget} expected STEPS (min={})",
                cliff.steps
            );
        }
        let exact = Limits {
            max_steps: cliff.steps,
            max_depth: Limits::DEFAULT.max_depth,
            max_nodes: Limits::DEFAULT.max_nodes,
        };
        assert_eq!(
            run_with_limits(script, Switches::ALL, exact, check_conv_fg)?,
            Ok(true)
        );
    }
    let dep_script = parse_unit_script("")?;
    let (res, before, after) = run_in_fresh(
        &dep_script,
        setup_v320(Switches::ALL, Limits::DEFAULT),
        |core| {
            let ty = build_pi_chain(core, 512, true, false, "U")?;
            core.limits.max_steps = 128;
            core.ceiling = 128;
            core.steps = 0;
            core.unit_like(ty)
        },
    )?;
    assert_eq!(after, before, "vars leaked on dep STEPS error");
    assert_eq!(res, Err(Code::STEPS));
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
        assert!(
            all.steps <= none.steps,
            "{label}: ALL steps {} > NONE steps {}",
            all.steps,
            none.steps
        );
        assert!(
            all.nodes <= none.nodes,
            "{label}: ALL nodes {} > NONE nodes {}",
            all.nodes,
            none.nodes
        );
        assert!(
            all.depth <= none.depth,
            "{label}: ALL depth {} > NONE depth {}",
            all.depth,
            none.depth
        );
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
    assert!(dep_all.steps <= dep_none.steps);
    assert!(dep_all.nodes <= dep_none.nodes);
    assert!(dep_all.depth <= dep_none.depth);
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
    assert!(all.steps <= none.steps);
    assert!(all.nodes <= none.nodes);
    assert!(all.depth <= none.depth);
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
