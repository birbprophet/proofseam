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
use super::super::value::{Cell, Val};
use crate::env::{Declaration, InductiveFlags};
use crate::level::{Level as Known, LevelId, NameId};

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

const fn without(bit: u32) -> Switches {
    Switches(Switches::ALL.0 & !(1_u32.wrapping_shl(bit)))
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
        Cell::App { .. } => {
            out.push('(');
            format_val(core, core.heap.head(val), out);
            for &arg in core.heap.args(val).iter().rev() {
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

struct StructSpec<'a> {
    name: &'a str,
    universe_params: &'a str,
    param_binders: &'a [(String, String)],
    field_tys: &'a [String],
    target: &'a str,
    large_elim: bool,
    subject_args: &'a str,
    v320: bool,
    subject_count: usize,
}

fn apply_v320_flags(script: &mut Script, has_projections: bool, large_elim: bool) {
    for item in &mut script.items {
        for decl in item {
            if let Declaration::Inductive { flags, .. } = decl {
                *flags = InductiveFlags::V320 {
                    is_impredicative: !large_elim,
                    is_k: false,
                    has_projections,
                    has_eta: has_projections,
                    has_large_elim: large_elim,
                };
            }
        }
    }
}

fn struct_script_ex(spec: &StructSpec<'_>) -> Made<Script> {
    let StructSpec {
        name,
        universe_params,
        param_binders,
        field_tys,
        target,
        large_elim,
        subject_args,
        v320,
        subject_count,
    } = *spec;
    let mut text = String::from(
        "(axiom A () Type) (axiom B () Type) (axiom P () (-> A Type)) (axiom Q () (-> Type Type))\n\
         (axiom HP () Prop) (axiom HQ () (-> HP Prop)) (axiom QP () (-> A Prop))\n\
         (axiom UBox (u) (-> (S u) (S u)))\n",
    );
    let (mut mk_binders, mut mk_args) = (String::new(), String::new());
    for (idx, ty) in field_tys.iter().enumerate() {
        let _ = write!(mk_binders, " (f{idx} {ty})");
        let _ = write!(mk_args, " f{idx}");
    }
    let (mut p_binders, mut p_args) = (String::new(), String::new());
    for (pname, pty) in param_binders {
        let _ = write!(p_binders, " ({pname} {pty})");
        let _ = write!(p_args, " {pname}");
    }
    let (count, np) = (field_tys.len(), param_binders.len());
    let ind_ty = if np == 0 {
        String::from(target)
    } else {
        format!("(!{p_binders} {target})")
    };
    let applied = if np == 0 {
        String::from(name)
    } else {
        format!("({name}{p_args})")
    };
    let ctor = format!("{name}.mk");
    let ctor_applied = if np == 0 {
        format!("({ctor}{mk_args})")
    } else {
        format!("({ctor}{p_args}{mk_args})")
    };
    let (rec_params, rec_sort) = match (large_elim, universe_params.is_empty()) {
        (true, true) => ("(u)", "(S u)"),
        (true, false) => ("(v u)", "(S v)"),
        (false, true) => ("()", "Prop"),
        (false, false) => ("(u)", "Prop"),
    };
    let rules = if v320 && !large_elim {
        String::new()
    } else {
        format!("({ctor} {count} (\\{mk_binders} (i{mk_args})))")
    };
    let _ = writeln!(
        text,
        "(data {name} ({universe_params}) {np} 0 0 - {ind_ty} (({ctor} {count} (!{p_binders}{mk_binders} {applied})))\n\
         (({name}.rec {rec_params} n 1 1 ({p_binders}(m (-> {applied} {rec_sort})) (i (!{mk_binders} (m {ctor_applied}))))\n\
         (! (t {applied}) (m t)) ({rules}))))"
    );
    let subject_ty = if subject_args.is_empty() {
        String::from(name)
    } else {
        format!("({name} {subject_args})")
    };
    for i in 0..subject_count {
        let _ = writeln!(text, "(axiom s{i} () {subject_ty})");
    }
    let mut script = Script::parse(&text)?;
    if v320 {
        apply_v320_flags(&mut script, true, large_elim);
    }
    Ok(script)
}

fn open_and_run(script: &Script, setup: Setup) -> Made<Session> {
    let mut session = Session::open(script, setup).map_err(|err| format!("{err:?}"))?;
    session.run(script).map_err(|err| format!("{err:?}"))?;
    Ok(session)
}

type ProbeOut = (Result<String, Code>, u64, usize, usize, u32);

fn run_sequence(
    session: &mut Session,
    struct_name: &str,
    queries: &[(&str, u32)],
    use_fast: bool,
    max_steps: u64,
    max_nodes: u32,
) -> Made<Vec<ProbeOut>> {
    let mut outs = Vec::with_capacity(queries.len());
    session
        .checker
        .inside(&mut session.own.store, |core| {
            core.reset();
            let saved_limits = core.limits;
            let Ok((name, _)) = lookup_const(core, struct_name) else {
                return;
            };
            for &(subj_name, idx) in queries {
                core.limits = saved_limits;
                core.ceiling = saved_limits.max_steps;
                let Ok((_, subject)) = lookup_const(core, subj_name) else {
                    outs.push((Err(Fail::Invalid.into()), 0, 0, 0, 0));
                    continue;
                };
                let Ok(ty) = core.infer(subject) else {
                    outs.push((Err(Fail::Invalid.into()), 0, 0, 0, 0));
                    continue;
                };
                core.limits.max_steps = max_steps;
                core.limits.max_nodes = max_nodes;
                core.ceiling = max_steps;
                core.steps = 0;
                let before_vars = core.heap.vars_len();
                let before_args = core.args.len();
                let before_depth = core.depth;
                let res = if use_fast {
                    core.projected_type(name, idx, subject, ty)
                } else {
                    projected_type_ref(core, name, idx, subject, ty)
                };
                let after_vars = core.heap.vars_len();
                let after_args = core.args.len();
                let after_depth = core.depth;
                assert_eq!(after_vars, before_vars, "vars leak on {subj_name}.{idx}");
                assert_eq!(after_args, before_args, "args leak on {subj_name}.{idx}");
                assert_eq!(after_depth, before_depth, "depth leak on {subj_name}.{idx}");
                let formatted = res.map(|v| {
                    let mut buf = String::new();
                    format_val(core, v, &mut buf);
                    buf
                });
                outs.push((formatted, core.steps, after_vars, after_args, after_depth));
            }
            core.limits = saved_limits;
        })
        .map_err(|err| format!("{err:?}"))?;
    Ok(outs)
}

fn assert_seq_parity(
    script: &Script,
    struct_name: &str,
    queries: &[(&str, u32)],
    setup: Setup,
) -> Made<u64> {
    let mut fast = open_and_run(script, setup)?;
    let mut slow = open_and_run(script, setup)?;
    let fast_out = run_sequence(
        &mut fast,
        struct_name,
        queries,
        true,
        LIMITS.max_steps,
        LIMITS.max_nodes,
    )?;
    let slow_out = run_sequence(
        &mut slow,
        struct_name,
        queries,
        false,
        LIMITS.max_steps,
        LIMITS.max_nodes,
    )?;
    assert_eq!(fast_out.len(), slow_out.len());
    let mut total_fast_steps = 0_u64;
    for (&(subj, idx), ((f_res, f_steps, _, _, _), (s_res, _, _, _, _))) in
        queries.iter().zip(fast_out.iter().zip(slow_out.iter()))
    {
        assert_eq!(
            f_res, s_res,
            "{struct_name} {subj}.{idx} mismatch (switches={:?})",
            setup.switches
        );
        total_fast_steps = total_fast_steps.saturating_add(*f_steps);
    }
    Ok(total_fast_steps)
}

fn check_count_parity(
    count: usize,
    setups: &[Setup],
    deep_limits: crate::limits::Limits,
) -> Made<()> {
    let count_u32 = u32::try_from(count).map_err(|_| "count")?;
    let nondep_tys = vec![String::from("A"); count];
    let nondep = struct_script_ex(&StructSpec {
        name: "ND",
        universe_params: "",
        param_binders: &[],
        field_tys: &nondep_tys,
        target: "Type",
        large_elim: true,
        subject_args: "",
        v320: false,
        subject_count: 2,
    })?;
    let param_tys = vec![String::from("X"); count];
    let param_binders = [(String::from("X"), String::from("Type"))];
    let param = struct_script_ex(&StructSpec {
        name: "NP",
        universe_params: "",
        param_binders: &param_binders,
        field_tys: &param_tys,
        target: "Type",
        large_elim: true,
        subject_args: "A",
        v320: false,
        subject_count: 2,
    })?;
    let param_app_tys = vec![String::from("(Q X)"); count];
    let param_app = struct_script_ex(&StructSpec {
        name: "NPA",
        universe_params: "",
        param_binders: &param_binders,
        field_tys: &param_app_tys,
        target: "Type",
        large_elim: true,
        subject_args: "A",
        v320: false,
        subject_count: 2,
    })?;
    let dep_tys: Vec<String> = (0..count)
        .map(|i| {
            if i == 0 {
                String::from("A")
            } else {
                String::from("(P f0)")
            }
        })
        .collect();
    let dep = struct_script_ex(&StructSpec {
        name: "Dep",
        universe_params: "",
        param_binders: &[],
        field_tys: &dep_tys,
        target: "Type",
        large_elim: true,
        subject_args: "",
        v320: false,
        subject_count: 2,
    })?;
    let probes = build_probes(count, count_u32);
    for &setup in setups {
        let _ = assert_seq_parity(&nondep, "ND", &probes, setup)?;
        let _ = assert_seq_parity(&param, "NP", &probes, setup)?;
        if count <= 512 || setup.switches == Switches::ALL {
            let _ = assert_seq_parity(&param_app, "NPA", &probes, setup)?;
            let _ = assert_seq_parity(&dep, "Dep", &probes, setup)?;
        }
    }
    if count == 2048 {
        assert_linear_2048(&dep, count, count_u32, deep_limits)?;
    }
    Ok(())
}

fn build_probes(count: usize, count_u32: u32) -> Vec<(&'static str, u32)> {
    if count == 2048 {
        return vec![
            ("s0", 0),
            ("s0", 1),
            ("s0", 2),
            ("s0", 127),
            ("s0", 128),
            ("s0", 512),
            ("s0", 1024),
            ("s0", 2047),
            ("s1", 2047),
            ("s1", 1024),
            ("s1", 0),
        ];
    }
    let mut rng = Random::new(u64::try_from(count).unwrap_or(0));
    let mut q = Vec::new();
    for i in 0..count_u32 {
        q.push(("s0", i));
    }
    for _ in 0..32 {
        let idx = u32::try_from(rng.below(count)).unwrap_or(0);
        q.push(("s1", idx));
    }
    q.push(("s0", count_u32));
    q
}

fn assert_linear_2048(
    dep: &Script,
    count: usize,
    count_u32: u32,
    deep_limits: crate::limits::Limits,
) -> Made<()> {
    let mut session = open_and_run(
        dep,
        Setup {
            limits: deep_limits,
            ..Setup::PLAIN
        },
    )?;
    let forward_q: Vec<(&str, u32)> = (0..count_u32).map(|i| ("s0", i)).collect();
    let forward_out = run_sequence(
        &mut session,
        "Dep",
        &forward_q,
        true,
        deep_limits.max_steps,
        deep_limits.max_nodes,
    )?;
    let forward_steps: u64 = forward_out.iter().map(|(_, s, _, _, _)| *s).sum();
    assert!(
        forward_steps < 50_000,
        "2048-field dependent forward scan took {forward_steps} steps (expected linear)"
    );
    let reverse_q: Vec<(&str, u32)> = (0..count_u32).rev().map(|i| ("s1", i)).collect();
    let reverse_out = run_sequence(
        &mut session,
        "Dep",
        &reverse_q,
        true,
        deep_limits.max_steps,
        deep_limits.max_nodes,
    )?;
    let reverse_steps: u64 = reverse_out.iter().map(|(_, s, _, _, _)| *s).sum();
    assert!(
        reverse_steps < 50_000,
        "2048-field dependent reverse scan took {reverse_steps} steps (expected linear)"
    );
    assert_eq!(forward_out.len(), count);
    for (i, ((f_res, _, _, _, _), (r_res, _, _, _, _))) in
        forward_out.iter().zip(reverse_out.iter().rev()).enumerate()
    {
        assert!(f_res.is_ok(), "forward {i} failed: {f_res:?}");
        assert!(r_res.is_ok(), "reverse {i} failed: {r_res:?}");
    }
    Ok(())
}

#[test]
fn large_structures_match_reference_and_scale_linearly() -> Made<()> {
    let deep_limits = crate::limits::Limits {
        max_depth: 1 << 14,
        max_steps: 200_000_000,
        max_nodes: 2_000_000,
    };
    let setups = [
        Setup {
            limits: deep_limits,
            ..Setup::PLAIN
        },
        Setup {
            limits: deep_limits,
            switches: without(0),
            ..Setup::PLAIN
        },
        Setup {
            limits: deep_limits,
            switches: without(8),
            ..Setup::PLAIN
        },
        Setup {
            limits: deep_limits,
            switches: Switches::NONE,
            ..Setup::PLAIN
        },
    ];
    for count in [150_usize, 512, 2048] {
        check_count_parity(count, &setups, deep_limits)?;
    }
    Ok(())
}

fn check_v320_prop_variants() -> Made<()> {
    let mut v320_type_tys = vec![String::from("HP"); 8];
    if let Some(slot) = v320_type_tys.get_mut(7) {
        *slot = String::from("A");
    }
    let v320_type = struct_script_ex(&StructSpec {
        name: "V320T",
        universe_params: "",
        param_binders: &[],
        field_tys: &v320_type_tys,
        target: "Type",
        large_elim: true,
        subject_args: "",
        v320: true,
        subject_count: 1,
    })?;
    let v320_setup = Setup {
        v320: true,
        ..Setup::PLAIN
    };
    let _ = assert_seq_parity(
        &v320_type,
        "V320T",
        &[("s0", 0), ("s0", 7), ("s0", 8)],
        v320_setup,
    )?;
    let mut v320_prop = struct_script_ex(&StructSpec {
        name: "V320P",
        universe_params: "",
        param_binders: &[],
        field_tys: &v320_type_tys,
        target: "Prop",
        large_elim: false,
        subject_args: "",
        v320: true,
        subject_count: 1,
    })?;
    apply_v320_flags(&mut v320_prop, false, false);
    let _ = assert_seq_parity(
        &v320_prop,
        "V320P",
        &[("s0", 0), ("s0", 7), ("s0", 8)],
        v320_setup,
    )?;
    Ok(())
}

#[test]
fn prop_restrictions_and_mixed_dependencies_match_reference() -> Made<()> {
    let mut mixed_tys = vec![String::from("HP"); 16];
    if let Some(slot) = mixed_tys.get_mut(3) {
        *slot = String::from("A");
    }
    if let Some(slot) = mixed_tys.get_mut(8) {
        *slot = String::from("(HQ f0)");
    }
    let mixed = struct_script_ex(&StructSpec {
        name: "Mixed",
        universe_params: "",
        param_binders: &[],
        field_tys: &mixed_tys,
        target: "Prop",
        large_elim: false,
        subject_args: "",
        v320: false,
        subject_count: 2,
    })?;
    let queries = [
        ("s0", 8),
        ("s0", 3),
        ("s0", 0),
        ("s0", 15),
        ("s0", 8),
        ("s1", 3),
        ("s1", 8),
        ("s1", 0),
    ];
    for setup in [
        Setup::PLAIN,
        Setup {
            switches: Switches::NONE,
            ..Setup::PLAIN
        },
    ] {
        let _ = assert_seq_parity(&mixed, "Mixed", &queries, setup)?;
    }
    let mut bad_dep_tys = vec![String::from("HP"); 16];
    if let Some(slot) = bad_dep_tys.get_mut(2) {
        *slot = String::from("A");
    }
    if let Some(slot) = bad_dep_tys.get_mut(10) {
        *slot = String::from("(QP f2)");
    }
    let bad_dep = struct_script_ex(&StructSpec {
        name: "BadDep",
        universe_params: "",
        param_binders: &[],
        field_tys: &bad_dep_tys,
        target: "Prop",
        large_elim: false,
        subject_args: "",
        v320: false,
        subject_count: 2,
    })?;
    let bad_queries = [
        ("s0", 0),
        ("s0", 2),
        ("s0", 3),
        ("s0", 15),
        ("s0", 10),
        ("s0", 1),
        ("s0", 12),
    ];
    for setup in [
        Setup::PLAIN,
        Setup {
            switches: Switches::NONE,
            ..Setup::PLAIN
        },
    ] {
        let _ = assert_seq_parity(&bad_dep, "BadDep", &bad_queries, setup)?;
    }
    check_v320_prop_variants()
}

fn check_cache_eviction_and_hygiene() -> Made<()> {
    let dep_tys: Vec<String> = (0..64)
        .map(|i| {
            if i == 0 {
                String::from("A")
            } else {
                String::from("(P f0)")
            }
        })
        .collect();
    let many_subj = struct_script_ex(&StructSpec {
        name: "Evict",
        universe_params: "",
        param_binders: &[],
        field_tys: &dep_tys,
        target: "Type",
        large_elim: true,
        subject_args: "",
        v320: false,
        subject_count: 48,
    })?;
    let mut rng = Random::new(2026);
    let mut queries = Vec::with_capacity(240);
    let names: Vec<String> = (0..48).map(|i| format!("s{i}")).collect();
    let mut session = open_and_run(&many_subj, Setup::PLAIN)?;
    let mut ref_session = open_and_run(&many_subj, Setup::PLAIN)?;
    for _ in 0..240 {
        let s = rng.below(48);
        let idx = u32::try_from(rng.below(64)).unwrap_or(0);
        if let Some(sn) = names.get(s) {
            queries.push((sn.as_str(), idx));
        }
    }
    let fast_out = run_sequence(
        &mut session,
        "Evict",
        &queries,
        true,
        LIMITS.max_steps,
        LIMITS.max_nodes,
    )?;
    let slow_out = run_sequence(
        &mut ref_session,
        "Evict",
        &queries,
        false,
        LIMITS.max_steps,
        LIMITS.max_nodes,
    )?;
    for (k, ((f, _, _, _, _), (s, _, _, _, _))) in fast_out.iter().zip(slow_out.iter()).enumerate()
    {
        assert_eq!(f, s, "eviction probe {k} mismatch");
    }
    session
        .checker
        .inside(&mut session.own.store, |core| {
            core.caches.begin_pending();
            assert_eq!(core.caches.held().iter().sum::<usize>(), 0);
            core.caches.end_pending();
            assert_eq!(core.caches.held().iter().sum::<usize>(), 0);
            core.reset();
            assert_eq!(core.caches.held().iter().sum::<usize>(), 0);
        })
        .map_err(|err| format!("{err:?}"))?;
    Ok(())
}

#[test]
fn universe_polymorphic_alias_telescope_and_eviction_match_reference() -> Made<()> {
    let poly_text = "\
        (axiom A () Type)\n\
        (axiom Pu (u) (-> (S (s u)) (S (s u))))\n\
        (data Poly (u) 1 0 0 - (! (X (S (s u))) (S (s u)))\n\
          ((Poly.mk 4 (! (X (S (s u))) (f0 X) (f1 ((@ Pu u) X)) (f2 X) (f3 ((@ Pu u) X)) ((@ Poly u) X))))\n\
          ((Poly.rec (v u) n 1 1 ((X (S (s u))) (m (-> ((@ Poly u) X) (S v)))\n\
            (i (! (f0 X) (f1 ((@ Pu u) X)) (f2 X) (f3 ((@ Pu u) X)) (m ((@ Poly.mk u) X f0 f1 f2 f3)))))\n\
            (! (t ((@ Poly u) X)) (m t))\n\
            ((Poly.mk 4 (\\ (f0 X) (f1 ((@ Pu u) X)) (f2 X) (f3 ((@ Pu u) X)) (i f0 f1 f2 f3)))))))\n\
        (axiom s0 () ((@ Poly 0) A))\n\
        (axiom s1 () ((@ Poly 1) (S 1)))\n";
    let poly = Script::parse(poly_text)?;
    let _ = assert_seq_parity(
        &poly,
        "Poly",
        &[
            ("s0", 0),
            ("s0", 1),
            ("s0", 2),
            ("s0", 3),
            ("s1", 0),
            ("s1", 1),
            ("s1", 2),
            ("s1", 3),
            ("s0", 1),
            ("s0", 4),
        ],
        Setup::PLAIN,
    )?;

    let alias_tail_text = "\
        (axiom A () Type)\n\
        (axiom P () (-> A Type))\n\
        (def Wrap () (-> Type Type) (\\ (T Type) T))\n\
        (data Alias () 0 0 0 - Type\n\
          ((Alias.mk 3 (! (f0 A) (f1 (P f0)) (Wrap (-> A Alias)))))\n\
          ((Alias.rec (u) n 1 1 ((m (-> Alias (S u)))\n\
            (i (! (f0 A) (f1 (P f0)) (f2 A) (m (Alias.mk f0 f1 f2)))))\n\
            (! (t Alias) (m t))\n\
            ((Alias.mk 3 (\\ (f0 A) (f1 (P f0)) (f2 A) (i f0 f1 f2)))))))\n\
        (axiom s0 () Alias)\n";
    let alias_tail = Script::parse(alias_tail_text)?;
    let _ = assert_seq_parity(
        &alias_tail,
        "Alias",
        &[("s0", 0), ("s0", 1), ("s0", 2), ("s0", 3)],
        Setup::PLAIN,
    )?;
    check_cache_eviction_and_hygiene()
}

#[test]
fn tight_limits_fail_closed_and_resume_cleanly() -> Made<()> {
    let dep_tys: Vec<String> = (0..48)
        .map(|i| {
            if i == 0 {
                String::from("A")
            } else {
                String::from("(P f0)")
            }
        })
        .collect();
    let script = struct_script_ex(&StructSpec {
        name: "Tight",
        universe_params: "",
        param_binders: &[],
        field_tys: &dep_tys,
        target: "Type",
        large_elim: true,
        subject_args: "",
        v320: false,
        subject_count: 1,
    })?;
    let mut session = open_and_run(&script, Setup::PLAIN)?;
    let mut ref_session = open_and_run(&script, Setup::PLAIN)?;
    let expected = run_sequence(
        &mut ref_session,
        "Tight",
        &[("s0", 47)],
        false,
        LIMITS.max_steps,
        LIMITS.max_nodes,
    )?;
    let expected_val = expected.first().and_then(|(r, _, _, _, _)| r.as_ref().ok());
    assert!(expected_val.is_some());
    for limit in [1_u64, 3, 10, 25, 60, 120, 240, 1000] {
        let out = run_sequence(
            &mut session,
            "Tight",
            &[("s0", 47)],
            true,
            limit,
            LIMITS.max_nodes,
        )?;
        if let Some((res, _, _, _, _)) = out.first() {
            match res {
                Ok(val) => assert_eq!(Some(val), expected_val, "limit={limit}"),
                Err(code) => assert_eq!(*code, Code::STEPS, "limit={limit}"),
            }
        }
    }
    for nodes in [4_u32, 16, 48, 96, LIMITS.max_nodes] {
        let out = run_sequence(
            &mut session,
            "Tight",
            &[("s0", 47)],
            true,
            LIMITS.max_steps,
            nodes,
        )?;
        if let Some((res, _, _, _, _)) = out.first() {
            match res {
                Ok(val) => assert_eq!(Some(val), expected_val, "nodes={nodes}"),
                Err(code) => assert_eq!(*code, Code::from(Fail::Nodes), "nodes={nodes}"),
            }
        }
    }
    let final_out = run_sequence(
        &mut session,
        "Tight",
        &[("s0", 47)],
        true,
        LIMITS.max_steps,
        LIMITS.max_nodes,
    )?;
    assert_eq!(
        final_out
            .first()
            .and_then(|(r, _, _, _, _)| r.as_ref().ok()),
        expected_val
    );
    Ok(())
}

#[test]
fn non_structure_wrong_name_and_out_of_range_fail_closed() -> Made<()> {
    let tys = vec![String::from("A"); 8];
    let script = struct_script_ex(&StructSpec {
        name: "Good",
        universe_params: "",
        param_binders: &[],
        field_tys: &tys,
        target: "Type",
        large_elim: true,
        subject_args: "",
        v320: false,
        subject_count: 1,
    })?;
    let mut session = open_and_run(&script, Setup::PLAIN)?;
    let mut checked = false;
    session
        .checker
        .inside(&mut session.own.store, |core| {
            core.reset();
            let (Ok((good, _)), Ok((other, other_val)), Ok((_, subj))) = (
                lookup_const(core, "Good"),
                lookup_const(core, "A"),
                lookup_const(core, "s0"),
            ) else {
                return;
            };
            let Ok(ty) = core.infer(subj) else {
                return;
            };
            let before_vars = core.heap.vars_len();
            let before_args = core.args.len();
            let before_depth = core.depth;
            let r_wrong_name = core.projected_type(other, 2, subj, ty);
            assert!(matches!(
                r_wrong_name.err().map(|e| e.fail(core.fault)),
                Some(Fail::Projection(n, 2)) if n == other
            ));
            let r_oob = core.projected_type(good, 8, subj, ty);
            assert!(matches!(
                r_oob.err().map(|e| e.fail(core.fault)),
                Some(Fail::Projection(n, 8)) if n == good
            ));
            let r_non_struct = core.projected_type(other, 0, subj, other_val);
            assert!(matches!(
                r_non_struct.err().map(|e| e.fail(core.fault)),
                Some(Fail::Projection(n, 0)) if n == other
            ));
            assert_eq!(core.heap.vars_len(), before_vars);
            assert_eq!(core.args.len(), before_args);
            assert_eq!(core.depth, before_depth);
            checked = true;
        })
        .map_err(|err| format!("{err:?}"))?;
    assert!(checked);
    Ok(())
}
