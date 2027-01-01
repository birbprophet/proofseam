use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;
use core::fmt::Write as _;

use super::super::super::fail::{Code, Fail};
use super::super::super::model::script::{Made, Script, Session};
use super::super::super::state::{Core, Mode, Switches};
use super::super::super::value::Cell;
use super::{
    ETA_FLAGS, alias_script, assert_cliff_le, build_pi_chain, check_conv_fg, lookup_val,
    make_syn_script, measure_cliff, parse_unit_script, run_in_fresh, setup_v320,
    with_inductive_flags,
};
use crate::limits::Limits;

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
