use alloc::format;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;
use core::fmt::Write as _;

use super::super::constant::{Kind, Traits};
use super::super::fail::{Code, Fail, Res};
use super::super::model::script::{LIMITS, Made, Random, Script, Session, Setup};
use super::super::state::{Core, Mode, Switches};
use super::super::table::index;
use super::super::term::Node;
use super::super::value::{Cell, Val};
use crate::level::{Level as Known, LevelId, NameId};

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

fn without(bit: u32) -> Switches {
    Switches(Switches::ALL.0 & !(1_u32.wrapping_shl(bit)))
}

fn struct_script(
    name: &str,
    params: &str,
    field_tys: &[String],
    target: &str,
    large_elim: bool,
) -> Made<Script> {
    let mut text = String::from(
        "(axiom A () Type) (axiom P () (-> A Type)) (axiom step () (! (x A) (y (P x)) A))\n\
         (axiom Q () (-> A Prop)) (axiom HP () Prop) (axiom R () (-> HP Prop))\n",
    );
    let mut mk_binders = String::new();
    let mut args = String::new();
    for (idx, ty) in field_tys.iter().enumerate() {
        let _ = write!(mk_binders, " (f{idx} {ty})");
        let _ = write!(args, " f{idx}");
    }
    let count = field_tys.len();
    let (np, ind_ty, param_binders, param_args) = if params.is_empty() {
        (0_usize, String::from(target), String::new(), String::new())
    } else {
        (
            1_usize,
            format!("(-> Type {target})"),
            format!("({params} Type) "),
            format!(" {params}"),
        )
    };
    let applied = if params.is_empty() {
        String::from(name)
    } else {
        format!("({name}{param_args})")
    };
    let ctor = format!("{name}.mk");
    let ctor_applied = if params.is_empty() {
        format!("({ctor}{args})")
    } else {
        format!("({ctor}{param_args}{args})")
    };
    let (rec_params, rec_sort) = if large_elim {
        ("(u)", "(S u)")
    } else {
        ("()", "Prop")
    };
    let _ = writeln!(
        text,
        "(data {name} () {np} 0 0 - {ind_ty} (({ctor} {count} (! {param_binders}{mk_binders} {applied})))\n\
         (({name}.rec {rec_params} n 1 1 ({param_binders}(m (-> {applied} {rec_sort})) (i (! {mk_binders} (m {ctor_applied}))))\n\
         (! (t {applied}) (m t)) (({ctor} {count} (\\ {mk_binders} (i{args})))))))"
    );
    if params.is_empty() {
        let _ = writeln!(text, "(axiom s () {name})");
    } else {
        let _ = writeln!(text, "(axiom s () ({name} A))");
    }
    Script::parse(&text)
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

fn lookup_const(core: &mut Core<'_>, name: &str) -> Result<(NameId, Val), Code> {
    let id = core.names.lookup(name).ok_or(Fail::Invalid)?;
    let val = core.heap.make(Cell::Const {
        name: id,
        levels: 0,
    })?;
    Ok((id, val))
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

fn format_val(core: &Core<'_>, val: Val, out: &mut String) {
    match core.heap.cell(val) {
        Cell::App { .. } | Cell::AppStep { .. } => {
            out.push('(');
            format_val(core, core.heap.head(val), out);
            let mut args = Vec::new();
            assert!(core.heap.extend_args(val, &mut args).is_ok());
            for arg in args.into_iter().rev() {
                out.push(' ');
                format_val(core, arg, out);
            }
            out.push(')');
        }
        Cell::Const { name, levels } => {
            let _ = write!(out, "{}", core.names.get(name).unwrap_or("?"));
            let list = core.heap.terms.levels(levels);
            if !list.is_empty() {
                out.push('[');
                for (at, &lvl) in list.iter().enumerate() {
                    if at > 0 {
                        out.push(',');
                    }
                    format_level(core, lvl, out);
                }
                out.push(']');
            }
        }
        Cell::Sort(level) => {
            out.push_str("(Sort ");
            format_level(core, level, out);
            out.push(')');
        }
        Cell::Proj { name, idx, value } => {
            let _ = write!(out, "(proj {} {idx} ", core.names.get(name).unwrap_or("?"));
            format_val(core, value, out);
            out.push(')');
        }
        Cell::Local { level, ty } => {
            let _ = write!(out, "(loc {level} ");
            format_val(core, ty, out);
            out.push(')');
        }
        other => {
            let _ = write!(out, "{other:?}");
        }
    }
}

fn build_pi_chain(
    core: &mut Core<'_>,
    count: usize,
    seed: u64,
    bad_at: Option<usize>,
) -> Result<Val, Code> {
    let mut random = Random::new(seed);
    let sort0 = core.levels.zero();
    let sort1 = core.levels.succ(sort0).ok_or(Fail::Nodes)?;
    let sort2 = core.levels.succ(sort1).ok_or(Fail::Nodes)?;
    let (a_name, _) = lookup_const(core, "A")?;
    let (p_name, _) = lookup_const(core, "P")?;
    let (q_name, _) = lookup_const(core, "Q")?;
    let (x_name, _) = lookup_const(core, "x0")?;
    let a_term = core.make(Node::Const {
        name: a_name,
        levels: 0,
    })?;
    let p_term = core.make(Node::Const {
        name: p_name,
        levels: 0,
    })?;
    let q_term = core.make(Node::Const {
        name: q_name,
        levels: 0,
    })?;
    let x_term = core.make(Node::Const {
        name: x_name,
        levels: 0,
    })?;
    let s0_term = core.make(Node::Sort(sort0))?;
    let s1_term = core.make(Node::Sort(sort1))?;
    let s2_term = core.make(Node::Sort(sort2))?;
    let mut a_positions = Vec::new();
    let mut doms = Vec::with_capacity(count);
    for idx in 0..count {
        if bad_at == Some(idx) {
            doms.push(x_term);
            continue;
        }
        let dom = match random.below(5) {
            0 => {
                a_positions.push(idx);
                a_term
            }
            1 if !a_positions.is_empty() => {
                let target_idx = a_positions
                    .get(random.below(a_positions.len()))
                    .copied()
                    .unwrap_or(0);
                let shift = u32::try_from(idx.saturating_sub(target_idx).saturating_sub(1))
                    .map_err(|_| Fail::Nodes)?;
                let bv = core.make(Node::BVar(shift))?;
                core.make(Node::App(p_term, bv))?
            }
            2 if !a_positions.is_empty() => {
                let target_idx = a_positions
                    .get(random.below(a_positions.len()))
                    .copied()
                    .unwrap_or(0);
                let shift = u32::try_from(idx.saturating_sub(target_idx).saturating_sub(1))
                    .map_err(|_| Fail::Nodes)?;
                let bv = core.make(Node::BVar(shift))?;
                core.make(Node::App(q_term, bv))?
            }
            3 => s0_term,
            _ if random.below(4) == 0 => s2_term,
            _ => s1_term,
        };
        doms.push(dom);
    }
    let mut body = match random.below(3) {
        0 => s0_term,
        1 if !a_positions.is_empty() => {
            let target_idx = a_positions
                .get(random.below(a_positions.len()))
                .copied()
                .unwrap_or(0);
            let shift = u32::try_from(count.saturating_sub(target_idx).saturating_sub(1))
                .map_err(|_| Fail::Nodes)?;
            let bv = core.make(Node::BVar(shift))?;
            core.make(Node::App(q_term, bv))?
        }
        _ => a_term,
    };
    for &dom in doms.iter().rev() {
        body = core.make(Node::Pi(dom, body))?;
    }
    let scope = core.heap.scope(0)?;
    core.eval(body, &scope)
}

#[derive(Clone, Copy)]
enum Expect {
    Ok,
    Proj,
    Steps,
    Any,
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

fn check_proj_parity(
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

#[derive(Clone, Copy)]
struct PiCase {
    count: usize,
    seed: u64,
    bad_at: Option<usize>,
    max_steps: u64,
    pi_of: bool,
    setup: Setup,
    exact_steps: bool,
}

fn build_pi_of(core: &mut Core<'_>, count: usize) -> Result<Val, Code> {
    let (a_name, _) = lookup_const(core, "A")?;
    let (p_name, _) = lookup_const(core, "P")?;
    let a_term = core.make(Node::Const {
        name: a_name,
        levels: 0,
    })?;
    let p_term = core.make(Node::Const {
        name: p_name,
        levels: 0,
    })?;
    let mut body = core.make(Node::BVar(0))?;
    for idx in (1..count).rev() {
        let shift = u32::try_from(idx.saturating_sub(1)).unwrap_or(0);
        let bv = core.make(Node::BVar(shift))?;
        let dom = core.make(Node::App(p_term, bv))?;
        body = core.make(Node::Lam(dom, body))?;
    }
    let lam_term = core.make(Node::Lam(a_term, body))?;
    let scope = core.heap.scope(0)?;
    let lam = core.eval(lam_term, &scope)?;
    core.heap.make(Cell::PiOf(lam))
}

fn check_pi_parity(script: &Script, case: PiCase) -> Made<()> {
    let mut fast = Session::open(script, case.setup).map_err(|err| format!("{err:?}"))?;
    let mut slow = Session::open(script, case.setup).map_err(|err| format!("{err:?}"))?;
    fast.run(script).map_err(|err| format!("{err:?}"))?;
    slow.run(script).map_err(|err| format!("{err:?}"))?;
    let run = |session: &mut Session, use_frame: bool| -> Made<(Result<String, Code>, u64)> {
        let mut out = (Err(Code::from(Fail::Invalid)), 0);
        session
            .checker
            .inside(&mut session.own.store, |core| {
                core.reset();
                core.limits.max_steps = case.max_steps;
                core.ceiling = case.max_steps;
                core.steps = 0;
                let term = if case.pi_of {
                    build_pi_of(core, case.count)
                } else {
                    build_pi_chain(core, case.count, case.seed, case.bad_at)
                };
                let term = match term {
                    Ok(v) => v,
                    Err(code) => {
                        out = (Err(code), 0);
                        return;
                    }
                };
                core.steps = 0;
                let before_vars = core.heap.vars_len();
                let res = if use_frame {
                    core.infer_pi(term)
                } else {
                    infer_pi_ref(core, term)
                };
                assert_eq!(
                    core.heap.vars_len(),
                    before_vars,
                    "count={} seed={} frame={use_frame}",
                    case.count,
                    case.seed
                );
                let formatted = res.map(|v| {
                    let mut buf = String::new();
                    format_val(core, v, &mut buf);
                    buf
                });
                out = (formatted, core.steps);
            })
            .map_err(|err| format!("{err:?}"))?;
        Ok(out)
    };
    let (f_res, f_steps) = run(&mut fast, true)?;
    let (s_res, s_steps) = run(&mut slow, false)?;
    assert_eq!(
        f_res.is_ok(),
        s_res.is_ok(),
        "pi count={} seed={} bad={:?} exact={}: {f_res:?} vs {s_res:?}",
        case.count,
        case.seed,
        case.bad_at,
        case.exact_steps
    );
    if case.bad_at.is_some() {
        let err = f_res.as_ref().err().copied().ok_or("expected rejection")?;
        assert!(
            matches!(err.fail(0), Fail::NotSort(_)),
            "pi count={} seed={} bad={:?}: unexpected error {:?}",
            case.count,
            case.seed,
            case.bad_at,
            err.fail(0)
        );
    }
    assert_eq!(
        f_res, s_res,
        "pi count={} seed={} bad={:?} exact={} verdict mismatch",
        case.count, case.seed, case.bad_at, case.exact_steps
    );
    if case.pi_of && case.max_steps == 3 {
        assert_eq!(
            f_res,
            Err(Code::STEPS),
            "pi_of count={} max_steps=3 expected STEPS",
            case.count
        );
    }
    if case.exact_steps {
        assert_eq!(
            f_steps, s_steps,
            "pi count={} seed={} bad={:?} step mismatch",
            case.count, case.seed, case.bad_at
        );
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

fn check_proj_cases(unlimited: u64) -> Made<()> {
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

fn check_deep_pi_cases(pi_script: &Script, no_share: Setup, unlimited: u64) -> Made<()> {
    let mut exact = 0_u64;
    let mut probe = Session::open(pi_script, Setup::PLAIN).map_err(|err| format!("{err:?}"))?;
    probe.run(pi_script).map_err(|err| format!("{err:?}"))?;
    probe
        .checker
        .inside(&mut probe.own.store, |core| {
            core.reset();
            core.limits.max_steps = unlimited;
            core.ceiling = unlimited;
            core.steps = 0;
            if let Ok(term) = build_pi_chain(core, 150, 419, None) {
                core.steps = 0;
                if core.infer_pi(term).is_ok() {
                    exact = core.steps;
                }
            }
        })
        .map_err(|err| format!("{err:?}"))?;
    assert!(
        exact > 1 && exact <= 256,
        "expected step cost in (1, 256] for count=150 seed=419, got {exact}"
    );
    for (max_steps, expect_steps) in [
        (exact.saturating_sub(1), true),
        (exact, false),
        (unlimited, false),
    ] {
        let case = PiCase {
            count: 150,
            seed: 419,
            bad_at: None,
            max_steps,
            pi_of: false,
            setup: Setup::PLAIN,
            exact_steps: true,
        };
        check_pi_parity(pi_script, case)?;
        if expect_steps {
            let mut fast =
                Session::open(pi_script, Setup::PLAIN).map_err(|err| format!("{err:?}"))?;
            fast.run(pi_script).map_err(|err| format!("{err:?}"))?;
            let mut got = Ok(Val::NONE);
            fast.checker
                .inside(&mut fast.own.store, |core| {
                    core.reset();
                    core.limits.max_steps = max_steps;
                    core.ceiling = max_steps;
                    core.steps = 0;
                    if let Ok(term) = build_pi_chain(core, 150, 419, None) {
                        core.steps = 0;
                        got = core.infer_pi(term);
                    }
                })
                .map_err(|err| format!("{err:?}"))?;
            assert_eq!(
                got,
                Err(Code::STEPS),
                "count=150 seed=419 max_steps={max_steps}"
            );
        }
    }
    for count in [130_usize, 150, 180] {
        for seed in 0..16_u64 {
            let base = PiCase {
                count,
                seed,
                bad_at: None,
                max_steps: unlimited,
                pi_of: false,
                setup: Setup::PLAIN,
                exact_steps: true,
            };
            check_pi_parity(pi_script, base)?;
            check_pi_parity(
                pi_script,
                PiCase {
                    setup: no_share,
                    ..base
                },
            )?;
        }
    }
    Ok(())
}

#[test]
fn infer_frame_stepping_matches_closure_stepping_and_steps() -> Made<()> {
    let unlimited = LIMITS.max_steps;
    check_proj_cases(unlimited)?;

    let no_share = Setup {
        switches: without(8),
        ..Setup::PLAIN
    };
    let pi_script = Script::parse(
        "(axiom A () Type) (axiom P () (-> A Type)) (axiom Q () (-> A Prop)) (axiom x0 () A)",
    )?;
    for count in [16_usize, 32, 64, 120] {
        for seed in 0..8_u64 {
            let base = PiCase {
                count,
                seed,
                bad_at: None,
                max_steps: unlimited,
                pi_of: false,
                setup: Setup::PLAIN,
                exact_steps: true,
            };
            check_pi_parity(&pi_script, base)?;
            check_pi_parity(
                &pi_script,
                PiCase {
                    setup: no_share,
                    ..base
                },
            )?;
        }
        for bad_at in [0_usize, count.wrapping_shr(1), count.saturating_sub(1)] {
            let base = PiCase {
                count,
                seed: 7,
                bad_at: Some(bad_at),
                max_steps: unlimited,
                pi_of: false,
                setup: Setup::PLAIN,
                exact_steps: true,
            };
            check_pi_parity(&pi_script, base)?;
            check_pi_parity(
                &pi_script,
                PiCase {
                    setup: no_share,
                    ..base
                },
            )?;
        }
    }
    for limit in [1_u64, 2, 3, 5, 10, 20, 40, unlimited] {
        let pi_of_case = PiCase {
            count: 24,
            seed: 0,
            bad_at: None,
            max_steps: limit,
            pi_of: true,
            setup: Setup::PLAIN,
            exact_steps: true,
        };
        check_pi_parity(&pi_script, pi_of_case)?;
        check_pi_parity(
            &pi_script,
            PiCase {
                setup: no_share,
                ..pi_of_case
            },
        )?;
    }

    let budget_tys: Vec<String> = (0..32)
        .map(|idx| {
            if idx == 0 {
                String::from("A")
            } else {
                String::from("(P f0)")
            }
        })
        .collect();
    let budget_struct = struct_script("Budget", "", &budget_tys, "Type", true)?;
    for limit in [1_u64, 5, 16, 40, 80, 140, 200, 400] {
        check_proj_parity(&budget_struct, "Budget", &[31], limit, Expect::Any)?;
        check_pi_parity(
            &pi_script,
            PiCase {
                count: 32,
                seed: 3,
                bad_at: None,
                max_steps: limit,
                pi_of: false,
                setup: no_share,
                exact_steps: true,
            },
        )?;
    }
    check_deep_pi_cases(&pi_script, no_share, unlimited)
}
