use alloc::string::String;
use alloc::vec::Vec;
use alloc::{format, vec};

use super::super::super::constant::{Kind, Traits};
use super::super::super::fail::{Code, Fail, Res};
use super::super::super::model::script::{Made, Script, Session, Setup};
use super::super::super::state::{Core, Mode};
use super::super::super::table::index;
use super::super::super::value::Val;
use super::{Expect, format_val, lookup_const, struct_script};
use crate::level::NameId;

fn projected_type_ref(
    core: &mut Core<'_>,
    name: NameId,
    idx: u32,
    subject: Val,
    ty: Val,
) -> Res<Val> {
    core.fault = idx;
    let fail = Fail::Projection(name, idx);
    let ty = core.whnf(ty, Mode::Full)?;
    let (found, levels) = core.head_const(ty).ok_or(fail)?;
    let info = core.inductive(found).ok_or(fail)?;
    let (params, guarded) = (info.params, info.traits.has(Traits::GUARDED));
    let valid = found == name && info.traits.has(Traits::PROJECTIONS);
    let &[ctor] = info.ctors.as_slice() else {
        return Err(fail.into());
    };
    let Some(Kind::Constructor(shape)) = core.constant(ctor).map(|c| c.kind) else {
        return Err(fail.into());
    };
    if !valid || core.arity(ty) != params || index(idx) >= shape.fields {
        return Err(fail.into());
    }
    let mut at = core.ctor_type(ctor, levels, ty)?;
    let strict = guarded && core.is_prop(ty)?;
    for field in 0..=idx {
        at = core.as_pi(at)?.ok_or(fail)?;
        let dependent = core.uses_bound(at);
        if strict && (field == idx || dependent) {
            let domain = core.domain(at)?;
            if !core.is_prop(domain)? {
                return Err(fail.into());
            }
        }
        if field == idx {
            return core.domain(at);
        }
        let value = if dependent {
            core.projection(name, field, subject)?
        } else {
            Val::NONE
        };
        at = core.codomain(at, value)?;
    }
    Err(fail.into())
}

fn chain_field_tys(count: usize) -> Vec<String> {
    let mut tys = Vec::with_capacity(count);
    let mut cur = String::from("f0");
    if count > 0 {
        tys.push(String::from("A"));
    }
    for idx in 1..count {
        tys.push(format!("(P {cur})"));
        cur = format!("(step {cur} f{idx})");
    }
    tys
}

fn check_proj_expect(
    struct_name: &str,
    idx: u32,
    expect: Expect,
    fast: (Result<String, Code>, u64, usize),
    slow: (Result<String, Code>, u64, usize),
) -> Made<()> {
    let (f_res, f_steps, f_vars) = fast;
    let (s_res, s_steps, s_vars) = slow;
    let faster_under_limit =
        matches!(expect, Expect::Any | Expect::Steps) && f_res.is_ok() && s_res == Err(Code::STEPS);
    if !faster_under_limit {
        assert_eq!(
            f_res.is_ok(),
            s_res.is_ok(),
            "{struct_name} idx={idx}: {f_res:?} vs {s_res:?}"
        );
        assert_eq!(f_res, s_res, "{struct_name} idx={idx} val mismatch");
    }
    match expect {
        Expect::Ok => assert!(f_res.is_ok(), "{struct_name} idx={idx}: {f_res:?}"),
        Expect::Proj => {
            let err = f_res
                .as_ref()
                .err()
                .copied()
                .ok_or("missing projection error")?;
            assert!(
                matches!(err.fail(idx), Fail::Projection(_, got) if got == idx),
                "{struct_name} idx={idx}: unexpected error {:?}",
                err.fail(idx)
            );
        }
        Expect::Steps => {
            if !faster_under_limit {
                assert_eq!(
                    f_res,
                    Err(Code::STEPS),
                    "{struct_name} idx={idx}: expected STEPS"
                );
            }
        }
        Expect::Any => {}
    }
    assert!(
        f_steps <= s_steps,
        "{struct_name} idx={idx} regressed steps: {f_steps} > {s_steps}"
    );
    assert_eq!(f_vars, s_vars, "{struct_name} idx={idx} vars mismatch");
    Ok(())
}

pub(super) fn check_proj_parity(
    script: &Script,
    struct_name: &str,
    fields: &[u32],
    max_steps: u64,
    expect: Expect,
) -> Made<()> {
    let mut fast = Session::open(script, Setup::PLAIN).map_err(|err| format!("{err:?}"))?;
    let mut slow = Session::open(script, Setup::PLAIN).map_err(|err| format!("{err:?}"))?;
    fast.run(script).map_err(|err| format!("{err:?}"))?;
    slow.run(script).map_err(|err| format!("{err:?}"))?;
    let run = |session: &mut Session,
               use_frame: bool,
               idx: u32|
     -> Made<(Result<String, Code>, u64, usize)> {
        let mut out = (Err(Code::from(Fail::Invalid)), 0, 0);
        session
            .checker
            .inside(&mut session.own.store, |core| {
                core.reset();
                core.limits.max_steps = max_steps;
                core.ceiling = max_steps;
                core.steps = 0;
                let (name, _) = match lookup_const(core, struct_name) {
                    Ok(pair) => pair,
                    Err(code) => {
                        out = (Err(code), core.steps, core.heap.vars_len());
                        return;
                    }
                };
                let (_, subject) = match lookup_const(core, "s") {
                    Ok(pair) => pair,
                    Err(code) => {
                        out = (Err(code), core.steps, core.heap.vars_len());
                        return;
                    }
                };
                let ty = match core.infer(subject) {
                    Ok(val) => val,
                    Err(code) => {
                        out = (Err(code), core.steps, core.heap.vars_len());
                        return;
                    }
                };
                core.steps = 0;
                let before_vars = core.heap.vars_len();
                let res = if use_frame {
                    core.projected_type(name, idx, subject, ty)
                } else {
                    projected_type_ref(core, name, idx, subject, ty)
                };
                let after_vars = core.heap.vars_len();
                assert_eq!(
                    after_vars, before_vars,
                    "{struct_name} idx={idx} frame={use_frame}"
                );
                let formatted = res.map(|v| {
                    let mut buf = String::new();
                    format_val(core, v, &mut buf);
                    buf
                });
                out = (formatted, core.steps, after_vars);
            })
            .map_err(|err| format!("{err:?}"))?;
        Ok(out)
    };
    for &idx in fields {
        let fast_out = run(&mut fast, true, idx)?;
        let slow_out = run(&mut slow, false, idx)?;
        check_proj_expect(struct_name, idx, expect, fast_out, slow_out)?;
    }
    Ok(())
}

fn check_good_dep_prop(unlimited: u64) -> Made<()> {
    let dep_prop_tys = vec![String::from("HP"), String::from("(R f0)")];
    let dep_prop = struct_script("GoodDepProp", "", &dep_prop_tys, "Prop", true)?;
    let mut exact = None;
    for limit in 1_u64..=40 {
        let mut s = Session::open(&dep_prop, Setup::PLAIN).map_err(|err| format!("{err:?}"))?;
        s.run(&dep_prop).map_err(|err| format!("{err:?}"))?;
        let mut ok = false;
        s.checker
            .inside(&mut s.own.store, |core| {
                core.reset();
                core.limits.max_steps = limit;
                core.ceiling = limit;
                core.steps = 0;
                if let (Ok(name), Ok(ty)) = (
                    core.names.lookup("GoodDepProp").ok_or(Fail::Invalid),
                    lookup_const(core, "GoodDepProp").map(|(_, v)| v),
                ) && let Ok(subj) = lookup_const(core, "s").map(|(_, v)| v)
                {
                    ok = core.projected_type(name, 1, subj, ty).is_ok();
                }
            })
            .map_err(|err| format!("{err:?}"))?;
        if ok {
            exact = Some(limit);
            break;
        }
    }
    let threshold = exact.ok_or("GoodDepProp idx=1 never succeeded within 40 steps")?;
    assert!(
        threshold <= 15,
        "GoodDepProp threshold regressed: {threshold}"
    );
    for limit in [
        1_u64,
        5,
        threshold.saturating_sub(1),
        threshold,
        14,
        15,
        16,
        40,
        unlimited,
    ] {
        let expect = if limit >= 15 {
            Expect::Ok
        } else if limit >= threshold {
            Expect::Any
        } else {
            Expect::Steps
        };
        check_proj_parity(&dep_prop, "GoodDepProp", &[1], limit, expect)?;
    }
    Ok(())
}

pub(super) fn check_proj_cases(unlimited: u64) -> Made<()> {
    for count in [16_usize, 32, 64, 120] {
        let last = u32::try_from(count).map_err(|_| "count")?;
        let mid = last.wrapping_shr(1);
        let probes = [0, 1, 2, mid, last.saturating_sub(2), last.saturating_sub(1)];
        let dep_tys: Vec<String> = (0..count)
            .map(|idx| {
                if idx == 0 {
                    String::from("A")
                } else {
                    String::from("(P f0)")
                }
            })
            .collect();
        let dep_script = struct_script("Dep", "", &dep_tys, "Type", true)?;
        check_proj_parity(&dep_script, "Dep", &probes, unlimited, Expect::Ok)?;
        check_proj_parity(&dep_script, "Dep", &[last], unlimited, Expect::Proj)?;

        let nondep_tys = vec![String::from("A"); count];
        let nondep0 = struct_script("NonDep0", "", &nondep_tys, "Type", true)?;
        check_proj_parity(&nondep0, "NonDep0", &probes, unlimited, Expect::Ok)?;
        check_proj_parity(&nondep0, "NonDep0", &[last], unlimited, Expect::Proj)?;

        let nondep_p_tys = vec![String::from("X"); count];
        let nondep_p = struct_script("NonDepP", "X", &nondep_p_tys, "Type", true)?;
        check_proj_parity(&nondep_p, "NonDepP", &probes, unlimited, Expect::Ok)?;
        check_proj_parity(&nondep_p, "NonDepP", &[last], unlimited, Expect::Proj)?;
    }

    for count in [16_usize, 32, 48] {
        let last = u32::try_from(count).map_err(|_| "count")?;
        let mid = last.wrapping_shr(1);
        let probes = [0, 1, mid, last.saturating_sub(2), last.saturating_sub(1)];
        let chain_tys = chain_field_tys(count);
        let chain_script = struct_script("Chain", "", &chain_tys, "Type", true)?;
        check_proj_parity(&chain_script, "Chain", &probes, unlimited, Expect::Ok)?;
        check_proj_parity(&chain_script, "Chain", &[last], unlimited, Expect::Proj)?;
    }

    let prop_ok_tys = vec![String::from("HP"); 24];
    let prop_ok = struct_script("GoodProp", "", &prop_ok_tys, "Prop", true)?;
    check_proj_parity(&prop_ok, "GoodProp", &[0, 1, 12, 23], unlimited, Expect::Ok)?;

    check_good_dep_prop(unlimited)?;

    let mut bad_prop_tys = vec![String::from("HP"); 20];
    if let Some(slot) = bad_prop_tys.get_mut(19) {
        *slot = String::from("A");
    }
    let bad_prop = struct_script("BadPropLast", "", &bad_prop_tys, "Prop", false)?;
    check_proj_parity(&bad_prop, "BadPropLast", &[19], unlimited, Expect::Proj)?;

    let mut bad_prop_dep_tys = vec![String::from("HP"); 20];
    if let Some(first) = bad_prop_dep_tys.get_mut(0) {
        *first = String::from("A");
    }
    if let Some(last) = bad_prop_dep_tys.get_mut(19) {
        *last = String::from("(Q f0)");
    }
    let bad_prop_dep = struct_script("BadPropDep", "", &bad_prop_dep_tys, "Prop", false)?;
    check_proj_parity(&bad_prop_dep, "BadPropDep", &[19], unlimited, Expect::Proj)?;

    let non_struct = Script::parse("(axiom A () Type) (axiom s () A)")?;
    check_proj_parity(&non_struct, "A", &[0], unlimited, Expect::Proj)
}
