use alloc::format;
use alloc::string::String;
use core::fmt::Write as _;

use super::super::super::constant::{Kind, Traits};
use super::super::super::fail::{Code, Fail, Res};
use super::super::super::model::script::{LIMITS, Made, Random, Script, Session, Setup};
use super::super::super::state::Core;
use super::super::super::value::{Cell, Val};
use super::{
    EtaShape, Fault, build_eta_pair, build_eta_script, lookup_const, run_eta, run_eta_with_steps,
    v320_setup,
};
use crate::env::{Declaration, InductiveFlags};
use crate::limits::Limits;

const ETA_STRUCT_FLAGS: InductiveFlags = InductiveFlags::V320 {
    is_impredicative: false,
    is_k: false,
    has_projections: true,
    has_eta: true,
    has_large_elim: true,
};

const K_REC_FLAGS: InductiveFlags = InductiveFlags::V320 {
    is_impredicative: false,
    is_k: true,
    has_projections: false,
    has_eta: false,
    has_large_elim: true,
};

fn partial_eta_ref(core: &mut Core<'_>, a: Val, b: Val) -> Res<bool> {
    if !core.v320 {
        return Ok(false);
    }
    let Some((name, _)) = core.head_const(a) else {
        return Ok(false);
    };
    let wanted = match core.constant(name).map(|c| c.kind) {
        Some(Kind::Constructor(ctor))
            if core
                .inductive(ctor.induct)
                .is_some_and(|i| i.traits.has(Traits::ETA)) =>
        {
            ctor.params.saturating_add(ctor.fields)
        }
        Some(Kind::Recursor(at)) => {
            let rec = core.recursor(at).ok_or(Fail::Invalid)?;
            if !(rec.eta || rec.k) || rec.rules.is_empty() {
                return Ok(false);
            }
            rec.major.saturating_add(1)
        }
        _ => return Ok(false),
    };
    let mut a = a;
    let mut b = b;
    let mut peeled = false;
    while core.arity(a) < wanted {
        let ty = core.infer(a)?;
        let other = core.infer(b)?;
        if !core.conv(ty, other)? {
            return Ok(peeled && core.conv(a, b)?);
        }
        let Some(ty) = core.as_pi(ty)? else {
            return Ok(peeled && core.conv(a, b)?);
        };
        core.tick()?;
        let domain = core.domain(ty)?;
        let local = core.open_with(&[a, b], domain)?;
        a = core.applied(a, local)?;
        b = core.applied(b, local)?;
        peeled = true;
    }
    if !peeled {
        return Ok(false);
    }
    core.conv(a, b)
}

fn with_flags(mut script: Script, wanted: InductiveFlags) -> Script {
    for item in &mut script.items {
        for decl in item {
            if let Declaration::Inductive { flags, .. } = decl {
                *flags = wanted;
            }
        }
    }
    script
}

fn struct_script(count: usize, dep: bool) -> Made<Script> {
    let mut text = String::from("(axiom A () Type) (axiom P () (-> A Type)) (axiom x0 () A)\n");
    let mut binders = String::new();
    let mut args = String::new();
    for idx in 0..count {
        if dep && idx > 0 {
            let _ = write!(binders, " (f{idx} (P f0))");
        } else {
            let _ = write!(binders, " (f{idx} A)");
        }
        let _ = write!(args, " f{idx}");
    }
    let _ = writeln!(
        text,
        "(data S () 0 0 0 - Type ((S.mk {count} (!{binders} S)))\n\
         ((S.rec (u) n 1 1 ((m (-> S (S u))) (i (!{binders} (m (S.mk{args})))))\n\
         (! (t S) (m t)) ((S.mk {count} (\\{binders} (i{args})))))))"
    );
    let _ = writeln!(text, "(axiom alt () (!{binders} S))");
    let _ = writeln!(text, "(axiom s0 () A)");
    Script::parse(&text)
}

fn k_rec_script(extra_params: usize) -> Made<Script> {
    let mut text = String::from("(axiom A () Type) (axiom x0 () A)\n");
    let mut params_b = String::new();
    let mut params_a = String::new();
    for idx in 0..extra_params {
        let _ = write!(params_b, " (p{idx} A)");
        let _ = write!(params_a, " p{idx}");
    }
    let np = extra_params.saturating_add(1);
    let _ = writeln!(
        text,
        "(data KE () {np} 1 0 - (!{params_b} (y A) (-> A Prop))\n\
         ((KE.rfl 0 (!{params_b} (y A) (KE{params_a} y y))))\n\
         ((KE.rec (u) k 1 1 ({params_b} (y A) (m (! (z A) (h (KE{params_a} y z)) (S u))) (i (m y (KE.rfl{params_a} y))))\n\
         (! (z A) (h (KE{params_a} y z)) (m z h)) ((KE.rfl 0 i)))))"
    );
    let _ = writeln!(
        text,
        "(axiom neut () (!{params_b} (y A) (m (! (z A) (h (KE{params_a} y z)) Type)) (i (m y (KE.rfl{params_a} y))) (z A) (h (KE{params_a} y z)) (m z h)))"
    );
    Script::parse(&text)
}

fn check_partial_eta_parity_with_levels(
    script: &Script,
    lhs_name: &str,
    lhs_sort1: bool,
    rhs_name: &str,
    prefix: usize,
    setup: Setup,
    expect: Option<bool>,
) -> Made<()> {
    let run = |use_ref: bool| -> Made<Result<bool, Code>> {
        let mut session = Session::open(script, setup).map_err(|err| format!("{err:?}"))?;
        session.run(script).map_err(|err| format!("{err:?}"))?;
        let mut out = Err(Code::from(Fail::Invalid));
        session
            .checker
            .inside(&mut session.own.store, |core| {
                core.reset();
                let lhs = if lhs_sort1 {
                    let Some(id) = core.names.lookup(lhs_name) else {
                        return;
                    };
                    let zero = core.levels.zero();
                    let Some(one) = core.levels.succ(zero) else {
                        return;
                    };
                    let Ok(levels) = core.heap.terms.level_list(&[one]) else {
                        return;
                    };
                    let Ok(val) = core.heap.make(Cell::Const { name: id, levels }) else {
                        return;
                    };
                    val
                } else {
                    let Ok((_, val)) = lookup_const(core, lhs_name) else {
                        return;
                    };
                    val
                };
                let Ok((_, mut rhs)) = lookup_const(core, rhs_name) else {
                    return;
                };
                let mut lhs = lhs;
                if prefix > 0 {
                    let Ok((_, x0)) = lookup_const(core, "x0") else {
                        return;
                    };
                    let args = alloc::vec![x0; prefix];
                    let Ok(l) = core.heap.apply(lhs, &args) else {
                        return;
                    };
                    let Ok(r) = core.heap.apply(rhs, &args) else {
                        return;
                    };
                    lhs = l;
                    rhs = r;
                }
                core.steps = 0;
                let before_vars = core.heap.vars_len();
                let res = if use_ref {
                    partial_eta_ref(core, lhs, rhs)
                } else {
                    core.partial_eta(lhs, rhs)
                };
                assert_eq!(
                    core.heap.vars_len(),
                    before_vars,
                    "partial_eta vars leak {lhs_name} vs {rhs_name} prefix={prefix} ref={use_ref}"
                );
                out = res;
            })
            .map_err(|err| format!("{err:?}"))?;
        Ok(out)
    };
    let fast = run(false)?;
    let slow = run(true)?;
    assert_eq!(
        fast, slow,
        "partial_eta mismatch {lhs_name} vs {rhs_name} prefix={prefix} v320={}",
        setup.v320
    );
    if let Some(wanted) = expect {
        assert_eq!(fast, Ok(wanted), "{lhs_name} vs {rhs_name} prefix={prefix}");
    }
    Ok(())
}

fn check_partial_eta_parity(
    script: &Script,
    lhs_name: &str,
    rhs_name: &str,
    prefix: usize,
    setup: Setup,
    expect: Option<bool>,
) -> Made<()> {
    check_partial_eta_parity_with_levels(script, lhs_name, false, rhs_name, prefix, setup, expect)
}

fn unit_struct_script(count: usize) -> Made<Script> {
    let mut text = String::from("(axiom HP () Prop)\n");
    let mut binders = String::new();
    let mut args = String::new();
    for idx in 0..count {
        let _ = write!(binders, " (f{idx} HP)");
        let _ = write!(args, " f{idx}");
    }
    let _ = writeln!(
        text,
        "(data U () 0 0 0 - Type ((U.mk {count} (!{binders} U)))\n\
         ((U.rec (u) n 1 1 ((m (-> U (S u))) (i (!{binders} (m (U.mk{args})))))\n\
         (! (t U) (m t)) ((U.mk {count} (\\{binders} (i{args})))))))"
    );
    let _ = writeln!(text, "(axiom ualt () (!{binders} U))");
    let _ = writeln!(text, "(axiom hp0 () HP)");
    Script::parse(&text)
}

#[test]
fn partial_eta_struct_and_k_recursor_match_reference() -> Made<()> {
    for count in [4_usize, 16, 150] {
        let script = with_flags(struct_script(count, false)?, ETA_STRUCT_FLAGS);
        let script_off = with_flags(struct_script(count, false)?, InductiveFlags::V310);
        for share in [true, false] {
            check_partial_eta_parity(
                &script,
                "S.mk",
                "alt",
                0,
                v320_setup(share, LIMITS),
                Some(false),
            )?;
            check_partial_eta_parity(
                &script,
                "S.mk",
                "alt",
                2,
                v320_setup(share, LIMITS),
                Some(false),
            )?;
            let off = Setup {
                v320: false,
                ..v320_setup(share, LIMITS)
            };
            check_partial_eta_parity(&script_off, "S.mk", "alt", 0, off, Some(false))?;
        }
        let uscript = with_flags(unit_struct_script(count)?, ETA_STRUCT_FLAGS);
        check_partial_eta_parity(
            &uscript,
            "U.mk",
            "ualt",
            0,
            v320_setup(true, LIMITS),
            Some(true),
        )?;
        check_partial_eta_parity(
            &uscript,
            "U.mk",
            "ualt",
            0,
            v320_setup(false, LIMITS),
            Some(true),
        )?;
    }
    let big_limits = Limits {
        max_depth: 1 << 15,
        ..LIMITS
    };
    let big_struct = with_flags(struct_script(3200, false)?, ETA_STRUCT_FLAGS);
    let mut session = Session::open(&big_struct, v320_setup(true, big_limits))
        .map_err(|err| format!("{err:?}"))?;
    session.run(&big_struct).map_err(|err| format!("{err:?}"))?;
    session
        .checker
        .inside(&mut session.own.store, |core| {
            core.reset();
            let (Ok((_, mk)), Ok((_, alt))) =
                (lookup_const(core, "S.mk"), lookup_const(core, "alt"))
            else {
                return;
            };
            let before = core.heap.vars_len();
            let res = core.partial_eta(mk, alt);
            assert_eq!(core.heap.vars_len(), before);
            assert_eq!(res, Ok(false));
        })
        .map_err(|err| format!("{err:?}"))?;

    for extra_params in [0_usize, 4, 140] {
        let script = with_flags(k_rec_script(extra_params)?, K_REC_FLAGS);
        for share in [true, false] {
            check_partial_eta_parity_with_levels(
                &script,
                "KE.rec",
                true,
                "neut",
                0,
                v320_setup(share, LIMITS),
                Some(false),
            )?;
            if extra_params > 0 {
                check_partial_eta_parity_with_levels(
                    &script,
                    "KE.rec",
                    true,
                    "neut",
                    extra_params,
                    v320_setup(share, LIMITS),
                    Some(false),
                )?;
            }
        }
    }
    Ok(())
}

#[test]
fn tight_limits_never_leak_vars_and_random_cases_agree() -> Made<()> {
    let deep = build_eta_script(160, true, 0, false)?;
    let setup = v320_setup(true, LIMITS);
    for max_steps in [1_u64, 2, 5, 10, 20, 50, 128, 160, 256, 400, 1000] {
        let (res, _) = run_eta_with_steps(
            &deep,
            setup,
            EtaShape::plain(160, true),
            false,
            false,
            max_steps,
        )?;
        assert!(
            matches!(res, Ok(true) | Err(Code::STEPS)),
            "max_steps={max_steps}: {res:?}"
        );
        let neg = EtaShape {
            fault: Fault::MismatchDom(150),
            ..EtaShape::plain(160, true)
        };
        let (nres, _) = run_eta_with_steps(&deep, setup, neg, false, false, max_steps)?;
        assert!(
            matches!(nres, Ok(false) | Err(Code::STEPS)),
            "neg max_steps={max_steps}: {nres:?}"
        );
    }

    let mut base_size = 0_usize;
    {
        let mut session =
            Session::open(&deep, v320_setup(true, LIMITS)).map_err(|err| format!("{err:?}"))?;
        session.run(&deep).map_err(|err| format!("{err:?}"))?;
        session
            .checker
            .inside(&mut session.own.store, |core| {
                core.reset();
                if build_eta_pair(core, EtaShape::plain(160, true)).is_ok() {
                    base_size = core.heap.size();
                }
            })
            .map_err(|err| format!("{err:?}"))?;
    }
    for delta in [1_usize, 8, 32, 128, 512] {
        let max_nodes = u32::try_from(base_size.saturating_add(delta)).unwrap_or(LIMITS.max_nodes);
        let limits = Limits {
            max_nodes,
            ..LIMITS
        };
        let mut session =
            Session::open(&deep, v320_setup(true, limits)).map_err(|err| format!("{err:?}"))?;
        if session.run(&deep).is_err() {
            continue;
        }
        session
            .checker
            .inside(&mut session.own.store, |core| {
                core.reset();
                let Ok((lam, neutral)) = build_eta_pair(core, EtaShape::plain(160, true)) else {
                    return;
                };
                let before = core.heap.vars_len();
                let res = core.eta(lam, neutral);
                assert_eq!(core.heap.vars_len(), before, "nodes delta={delta}");
                assert!(
                    res == Ok(true) || res == Err(Code::from(Fail::Nodes)),
                    "nodes delta={delta}: {res:?}"
                );
            })
            .map_err(|err| format!("{err:?}"))?;
    }

    let mut random = Random::new(0xE7A0_3590);
    for _ in 0..24 {
        let count = 2_usize.saturating_add(random.below(150));
        let dependent = random.below(2) == 0;
        let share = random.below(2) == 0;
        let script = build_eta_script(count, dependent, 0, false)?;
        let fault = match random.below(5) {
            0 => Fault::None,
            1 => Fault::MismatchDom(random.below(count)),
            2 => Fault::SwapArgs(random.below(count), random.below(count)),
            3 => Fault::ExtraLam,
            _ => Fault::WrongHead,
        };
        let case_shape = EtaShape {
            fault,
            ..EtaShape::plain(count, dependent)
        };
        let setup = v320_setup(share, LIMITS);
        let (fast, _) = run_eta(&script, setup, case_shape, false, false)?;
        let (slow, _) = run_eta(&script, setup, case_shape, true, false)?;
        assert_eq!(
            fast, slow,
            "random count={count} dep={dependent} share={share}"
        );
    }
    Ok(())
}
