use alloc::format;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;
use core::fmt::Write as _;

use super::super::constant::{
    Kind, ProjHost, ProjIndMeta, ProjSlot, TickOp, Traits, ValOp, projected_type_entry,
};
use super::super::fail::{Code, Fail, Res};
use super::super::model::script::{LIMITS, Made, Random, Script, Session, Setup};
use super::super::state::{Core, Mode, Switches};
use super::super::table::index;
use super::super::term::{Node, TermId};
use super::super::value::{Cell, Heap, Shape, Val};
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
        Cell::Pi { term, .. } | Cell::Lam { term, .. } => {
            let tag = if matches!(core.heap.cell(val), Cell::Pi { .. }) {
                "Pi"
            } else {
                "Lam"
            };
            let _ = write!(out, "({tag} {}", term.0);
            if let Ok(scope) = core.heap.opened(val) {
                let info = core.heap.terms.get(term);
                let range = core.heap.terms.range(term, info);
                let _ = write!(out, " r={} [", scope.root());
                for idx in 0..range {
                    if idx > 0 {
                        out.push(',');
                    }
                    let captured = core.heap.peek(&scope, idx);
                    if captured == Val::NONE {
                        out.push('_');
                    } else {
                        format_val(core, captured, out);
                    }
                }
                out.push(']');
            }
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
    run_sequence_with_after(
        session,
        struct_name,
        queries,
        use_fast,
        max_steps,
        max_nodes,
        |_| {},
    )
}

fn run_sequence_with_after(
    session: &mut Session,
    struct_name: &str,
    queries: &[(&str, u32)],
    use_fast: bool,
    max_steps: u64,
    max_nodes: u32,
    after: impl FnOnce(&mut Core<'_>),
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
            after(core);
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

fn check_def_steps(script: &Script, max_steps: u64) -> Made<(Result<(), Code>, u64)> {
    let mut session = open_and_run(script, Setup::PLAIN)?;
    let mut total_steps = 0_u64;
    let mut status = Ok(());
    session
        .checker
        .inside(&mut session.own.store, |core| {
            let saved = core.limits;
            core.limits.max_steps = max_steps;
            core.ceiling = max_steps;
            core.steps = 0;
            let scope = super::super::value::Scope::empty();
            let Some(name) = core.names.lookup("probe") else {
                status = Err(Fail::Invalid.into());
                return;
            };
            let Some(constant) = core.constant(name) else {
                status = Err(Fail::Invalid.into());
                return;
            };
            let ty_term = constant.ty;
            let super::super::constant::Kind::Definition { value, .. } = constant.kind else {
                status = Err(Fail::Invalid.into());
                return;
            };
            let res = core.open_term(ty_term).and_then(|expected| {
                core.check_goal(value, &scope, expected, false)?;
                Ok(())
            });
            total_steps = core.steps;
            status = res;
            core.limits = saved;
        })
        .map_err(|err| format!("{err:?}"))?;
    Ok((status, total_steps))
}

fn measure_proj_ref_vs_head(
    script: &Script,
    struct_name: &str,
    subject_count: usize,
    idx: u32,
) -> Made<(u64, u64)> {
    let names: Vec<String> = (0..subject_count).map(|i| format!("s{i}")).collect();
    let queries: Vec<(&str, u32)> = names.iter().map(|s| (s.as_str(), idx)).collect();
    let mut fast = open_and_run(script, Setup::PLAIN)?;
    let mut slow = open_and_run(script, Setup::PLAIN)?;
    let fast_out = run_sequence(
        &mut fast,
        struct_name,
        &queries,
        true,
        LIMITS.max_steps,
        LIMITS.max_nodes,
    )?;
    let slow_out = run_sequence(
        &mut slow,
        struct_name,
        &queries,
        false,
        LIMITS.max_steps,
        LIMITS.max_nodes,
    )?;
    for (k, ((f, _, _, _, _), (s, _, _, _, _))) in fast_out.iter().zip(slow_out.iter()).enumerate()
    {
        assert!(f.is_ok(), "{struct_name} probe {k} fast failed: {f:?}");
        assert_eq!(f, s, "{struct_name} probe {k} mismatch");
    }
    let f_steps: u64 = fast_out.iter().map(|(_, s, _, _, _)| *s).sum();
    let s_steps: u64 = slow_out.iter().map(|(_, s, _, _, _)| *s).sum();
    Ok((f_steps, s_steps))
}

#[test]
fn closed_field_fold_does_not_overcharge_steps() -> Made<()> {
    let mut text = String::from(
        "(axiom A () Type)\n\
         (axiom op () (-> A (-> A A)))\n\
         (data Box () 0 0 0 - Type\n\
           ((Box.mk 1 (! (f0 A) Box)))\n\
           ((Box.rec (u) n 1 1 ((m (-> Box (S u))) (i (! (f0 A) (m (Box.mk f0)))))\n\
             (! (t Box) (m t)) ((Box.mk 1 (\\ (f0 A) (i f0)))))))\n",
    );
    let mut body = String::from("(. Box 0 b0)");
    for i in 1..64_usize {
        body = format!("(op {body} (. Box 0 b{i}))");
    }
    let mut binders = String::new();
    let mut ty = String::from("A");
    for i in 0..64_usize {
        let _ = write!(binders, " (b{i} Box)");
        let _ = writeln!(text, "(axiom s{i} () Box)");
        ty = format!("(-> Box {ty})");
    }
    let _ = writeln!(text, "(def probe () {ty} (\\{binders} {body}))");
    let script = Script::parse(&text)?;
    let (f_steps, s_steps) = measure_proj_ref_vs_head(&script, "Box", 64, 0)?;
    assert!(
        f_steps <= s_steps,
        "closed-field projections overcharged: head={f_steps} > ref={s_steps}"
    );
    let (res, steps) = check_def_steps(&script, 461)?;
    assert_eq!(
        res,
        Ok(()),
        "closed-field fold rejected at 461 steps (took {steps})"
    );
    assert!(
        steps <= 461,
        "closed-field fold took {steps} steps (expected <= 461)"
    );
    Ok(())
}

#[test]
fn open_let_domain_does_not_double_charge_steps() -> Made<()> {
    let mut text = String::from(
        "(axiom A () Type)\n\
         (axiom P () (-> A Type))\n\
         (axiom op () (-> A (-> A A)))\n\
         (axiom use () (! (x A) (-> (P x) A)))\n\
         (data LetBox () 0 0 0 - Type\n\
           ((LetBox.mk 2 (! (x A) (z (let y A x (P y))) LetBox)))\n\
           ((LetBox.rec (u) n 1 1 ((m (-> LetBox (S u))) (i (! (x A) (z (let y A x (P y))) (m (LetBox.mk x z)))))\n\
             (! (t LetBox) (m t)) ((LetBox.mk 2 (\\ (x A) (z (let y A x (P y))) (i x z)))))))\n",
    );
    let mut body = String::from("(use (. LetBox 0 b0) (. LetBox 1 b0))");
    for i in 1..16_usize {
        body = format!("(op {body} (use (. LetBox 0 b{i}) (. LetBox 1 b{i})))");
    }
    let mut binders = String::new();
    let mut ty = String::from("A");
    for i in 0..16_usize {
        let _ = write!(binders, " (b{i} LetBox)");
        let _ = writeln!(text, "(axiom s{i} () LetBox)");
        ty = format!("(-> LetBox {ty})");
    }
    let _ = writeln!(text, "(def probe () {ty} (\\{binders} {body}))");
    let script = Script::parse(&text)?;
    let (f_steps, s_steps) = measure_proj_ref_vs_head(&script, "LetBox", 16, 1)?;
    assert!(
        f_steps <= s_steps,
        "open let domain double-charged: head={f_steps} > ref={s_steps}"
    );
    let (res, steps) = check_def_steps(&script, 258)?;
    assert_eq!(
        res,
        Ok(()),
        "open let domain rejected at 258 steps (took {steps})"
    );
    assert!(
        steps <= 258,
        "open let domain took {steps} steps (expected <= 258)"
    );
    Ok(())
}

fn shift_shape(shape: &mut super::super::model::script::Shape, at: u32, delta: u32) {
    use super::super::model::script::Shape;
    let shift = |id: &mut u32| {
        if *id >= at {
            *id = id.saturating_add(delta);
        }
    };
    match shape {
        Shape::App(f, x) | Shape::Lam(f, x) | Shape::Pi(f, x) => {
            shift(f);
            shift(x);
        }
        Shape::Let(t, v, b) => {
            shift(t);
            shift(v);
            shift(b);
        }
        Shape::Proj(_, _, v) => shift(v),
        _ => {}
    }
}

fn shift_decl(decl: &mut Declaration, at: u32, delta: u32) {
    let shift = |id: &mut crate::expr::ExprId| {
        if id.0 >= at {
            id.0 = id.0.saturating_add(delta);
        }
    };
    match decl {
        Declaration::Axiom { header, .. }
        | Declaration::Opaque { header, .. }
        | Declaration::Quot { header, .. }
        | Declaration::Inductive { header, .. }
        | Declaration::Constructor { header, .. } => shift(&mut header.ty),
        Declaration::Definition { header, value, .. } => {
            shift(&mut header.ty);
            shift(value);
        }
        Declaration::Theorem { header, value, .. } => {
            shift(&mut header.ty);
            if let crate::expr::Proof::Term(expr) = value {
                shift(expr);
            }
        }
        Declaration::Recursor { header, rules, .. } => {
            shift(&mut header.ty);
            for rule in rules {
                shift(&mut rule.rhs);
            }
        }
    }
}

fn rewrite_dag_script() -> Made<Script> {
    use super::super::model::script::Shape;
    let mut text = String::from(
        "(axiom A () Type)\n\
         (axiom op () (-> A (-> A A)))\n\
         (axiom P () (-> A Type))\n\
         (axiom use () (! (x A) (-> (P x) A)))\n\
         (data DagBox () 0 0 0 - Type\n\
           ((DagBox.mk 2 (! (x A) (z (P x)) DagBox)))\n\
           ((DagBox.rec (u) n 1 1 ((m (-> DagBox (S u))) (i (! (x A) (z (P x)) (m (DagBox.mk x z)))))\n\
             (! (t DagBox) (m t)) ((DagBox.mk 2 (\\ (x A) (z (P x)) (i x z)))))))\n",
    );
    let mut body = String::from("(use (. DagBox 0 b0) (. DagBox 1 b0))");
    for i in 1..16_usize {
        body = format!("(op {body} (use (. DagBox 0 b{i}) (. DagBox 1 b{i})))");
    }
    let mut binders = String::new();
    let mut ty = String::from("A");
    for i in 0..16_usize {
        let _ = write!(binders, " (b{i} DagBox)");
        let _ = writeln!(text, "(axiom s{i} () DagBox)");
        ty = format!("(-> DagBox {ty})");
    }
    let _ = writeln!(text, "(def probe () {ty} (\\{binders} {body}))");
    let mut script = Script::parse(&text)?;
    let find_const = |shapes: &[Shape], target: &str| -> Option<u32> {
        shapes
            .iter()
            .enumerate()
            .find_map(|(at, shape)| match shape {
                Shape::Const(name, ls) if name == target && ls.is_empty() => u32::try_from(at).ok(),
                _ => None,
            })
    };
    let p_id = find_const(&script.shapes, "P").ok_or("missing P")?;
    let px_at = script
        .shapes
        .iter()
        .position(|shape| matches!(shape, Shape::App(fn_id, _) if *fn_id == p_id))
        .ok_or("missing P x")?;
    let Some(&Shape::App(_, var_id)) = script.shapes.get(px_at) else {
        return Err(String::from("bad P x shape"));
    };
    let insert_at = u32::try_from(px_at).map_err(|_| "len")?;
    let mut dag = Vec::with_capacity(19);
    let op_slot = insert_at;
    dag.push(Shape::Const(String::from("op"), Vec::new()));
    let mut cur = var_id;
    for _ in 0..9_usize {
        let f = insert_at.saturating_add(u32::try_from(dag.len()).map_err(|_| "len")?);
        dag.push(Shape::App(op_slot, cur));
        let next = insert_at.saturating_add(u32::try_from(dag.len()).map_err(|_| "len")?);
        dag.push(Shape::App(f, cur));
        cur = next;
    }
    let delta = u32::try_from(dag.len()).map_err(|_| "delta")?;
    let p_targets: Vec<usize> = script
        .shapes
        .iter()
        .enumerate()
        .filter_map(|(at, shape)| match shape {
            Shape::App(fn_id, arg_id)
                if matches!(script.shapes.get(index(*fn_id)), Some(Shape::Const(n, ls)) if n == "P" && ls.is_empty())
                    && matches!(script.shapes.get(index(*arg_id)), Some(Shape::Var(0))) =>
            {
                Some(at)
            }
            _ => None,
        })
        .collect();
    for shape in &mut script.shapes {
        shift_shape(shape, insert_at, delta);
    }
    for item in &mut script.items {
        for decl in item {
            shift_decl(decl, insert_at, delta);
        }
    }
    for at in p_targets {
        if let Some(slot) = script.shapes.get_mut(at) {
            *slot = Shape::App(p_id, cur);
        }
    }
    script.shapes.splice(px_at..px_at, dag);
    Ok(script)
}

#[test]
fn shared_dependent_app_dag_preserves_memoization() -> Made<()> {
    let script = rewrite_dag_script()?;
    let (f_steps, s_steps) = measure_proj_ref_vs_head(&script, "DagBox", 16, 1)?;
    assert!(
        f_steps <= s_steps,
        "shared dependent app DAG lost memoization: head={f_steps} > ref={s_steps}"
    );
    let (res, steps) = check_def_steps(&script, 2000)?;
    assert_eq!(
        res,
        Ok(()),
        "shared dependent app DAG rejected at 2000 steps (took {steps})"
    );
    assert!(
        steps <= 752,
        "shared dependent app DAG took {steps} steps (expected <= 752)"
    );
    Ok(())
}

fn assert_sample_matrix(
    script: &Script,
    name: &str,
    field_count: usize,
    names: &[String],
    deep_limits: crate::limits::Limits,
) -> Made<()> {
    let mut sample_queries = Vec::new();
    let mut rng = Random::new(0x0691_425b);
    let sample_fields: Vec<u32> = [
        0_usize,
        1,
        16,
        128,
        129,
        256,
        field_count.wrapping_shr(1),
        field_count.saturating_sub(1),
    ]
    .into_iter()
    .filter(|&i| i < field_count)
    .filter_map(|i| u32::try_from(i).ok())
    .collect();
    for &idx in &sample_fields {
        for _ in 0..4 {
            let s = rng.below(names.len());
            if let Some(sn) = names.get(s) {
                sample_queries.push((sn.as_str(), idx));
            }
        }
    }
    let full = Setup {
        limits: deep_limits,
        ..Setup::PLAIN
    };
    let none = Setup {
        limits: deep_limits,
        switches: Switches::NONE,
        ..Setup::PLAIN
    };
    let mut fast_sample = open_and_run(script, full)?;
    let mut ref_sample = open_and_run(script, full)?;
    let mut none_sample = open_and_run(script, none)?;
    let f_s = run_sequence(
        &mut fast_sample,
        name,
        &sample_queries,
        true,
        deep_limits.max_steps,
        deep_limits.max_nodes,
    )?;
    let r_s = run_sequence(
        &mut ref_sample,
        name,
        &sample_queries,
        false,
        deep_limits.max_steps,
        deep_limits.max_nodes,
    )?;
    let n_s = run_sequence(
        &mut none_sample,
        name,
        &sample_queries,
        true,
        deep_limits.max_steps,
        deep_limits.max_nodes,
    )?;
    for (k, (((f, f_steps, ..), (r, r_steps, ..)), (n, n_steps, ..))) in
        f_s.iter().zip(r_s.iter()).zip(n_s.iter()).enumerate()
    {
        assert!(f.is_ok(), "{name} sample {k} unexpectedly failed: {f:?}");
        assert_eq!(f, r, "{name} sample {k} mismatch vs ref");
        assert_eq!(f, n, "{name} sample {k} mismatch vs Switches::NONE");
        let _ = (f_steps, r_steps, n_steps);
    }
    Ok(())
}

fn check_subjects_and_fields_parity(
    name: &str,
    field_count: usize,
    subject_count: usize,
    pi_domains: bool,
    with_param: bool,
    deep_limits: crate::limits::Limits,
) -> Made<u64> {
    let field_tys: Vec<String> = (0..field_count)
        .map(|i| {
            if i == 0 {
                String::from("A")
            } else if pi_domains {
                if with_param && i.wrapping_rem(7) == 0 {
                    String::from("(-> X ((@ UBox 1) (P f0)))")
                } else if with_param && i.wrapping_rem(5) == 0 {
                    String::from("(-> X (P f0))")
                } else {
                    String::from("(-> A (P f0))")
                }
            } else {
                String::from("(P f0)")
            }
        })
        .collect();
    let param_binders: Vec<(String, String)> = if with_param {
        vec![(String::from("X"), String::from("Type"))]
    } else {
        Vec::new()
    };
    let script = struct_script_ex(&StructSpec {
        name,
        universe_params: "",
        param_binders: &param_binders,
        field_tys: &field_tys,
        target: "Type",
        large_elim: true,
        subject_args: if with_param { "A" } else { "" },
        v320: false,
        subject_count,
    })?;
    let names: Vec<String> = (0..subject_count).map(|i| format!("s{i}")).collect();
    let mut queries = Vec::new();
    for i in 0..field_count {
        let idx = u32::try_from(i).map_err(|_| "idx")?;
        for sn in &names {
            queries.push((sn.as_str(), idx));
        }
    }
    let mut fast = open_and_run(
        &script,
        Setup {
            limits: deep_limits,
            ..Setup::PLAIN
        },
    )?;
    let fast_out = run_sequence(
        &mut fast,
        name,
        &queries,
        true,
        deep_limits.max_steps,
        deep_limits.max_nodes,
    )?;
    let fast_steps: u64 = fast_out.iter().map(|(_, s, _, _, _)| *s).sum();
    for (k, (res, _, _, _, _)) in fast_out.iter().enumerate() {
        assert!(res.is_ok(), "{name} query {k} failed: {res:?}");
    }
    assert_sample_matrix(&script, name, field_count, &names, deep_limits)?;
    Ok(fast_steps)
}

#[test]
fn wide_subject_sets_large_telescopes_and_pi_domains_scale_without_thrashing() -> Made<()> {
    let deep_limits = crate::limits::Limits {
        max_depth: 1 << 14,
        max_steps: 200_000_000,
        max_nodes: 2_000_000,
    };
    for (name, n, k, pi, param) in [
        ("Thrash33", 200, 33, false, false),
        ("Thrash64", 160, 64, false, false),
        ("Wide1600", 1600, 32, false, false),
        ("PiDom", 220, 33, true, false),
        ("PiParam", 220, 12, true, true),
    ] {
        let steps = check_subjects_and_fields_parity(name, n, k, pi, param, deep_limits)?;
        let expected_linear_cap =
            u64::try_from(n.saturating_mul(k).saturating_mul(24)).unwrap_or(u64::MAX);
        assert!(
            steps < expected_linear_cap,
            "{name} (N={n}, K={k}, pi={pi}) took {steps} steps (cap {expected_linear_cap})"
        );
    }
    Ok(())
}

fn assert_pi_prop_pair(
    bad_script: &Script,
    good_script: &Script,
    queries: &[(&str, u32)],
    setup: Setup,
    deep_limits: crate::limits::Limits,
) -> Made<()> {
    let mut bad_fast = open_and_run(bad_script, setup)?;
    let mut bad_ref = open_and_run(bad_script, setup)?;
    let bf = run_sequence(
        &mut bad_fast,
        "PiBadProp",
        queries,
        true,
        deep_limits.max_steps,
        deep_limits.max_nodes,
    )?;
    let br = run_sequence(
        &mut bad_ref,
        "PiBadProp",
        queries,
        false,
        deep_limits.max_steps,
        deep_limits.max_nodes,
    )?;
    for (k, ((f, ..), (r, ..))) in bf.iter().zip(br.iter()).enumerate() {
        let expected_err = matches!(queries.get(k), Some(&(_, 10 | 150 | 160 | 179)));
        let expected_ok = matches!(queries.get(k), Some(&("s1", 0)));
        if expected_err {
            assert!(
                f.is_err(),
                "PiBadProp query {k} ({:?}) must fail closed, got {f:?}",
                queries.get(k)
            );
        } else if expected_ok {
            assert!(
                f.is_ok(),
                "PiBadProp query {k} ({:?}) must succeed, got {f:?}",
                queries.get(k)
            );
        }
        assert_eq!(f, r, "PiBadProp query {k} mismatch");
    }
    let mut good_fast = open_and_run(good_script, setup)?;
    let mut good_ref = open_and_run(good_script, setup)?;
    let gf = run_sequence(
        &mut good_fast,
        "PiGoodProp",
        queries,
        true,
        deep_limits.max_steps,
        deep_limits.max_nodes,
    )?;
    let gr = run_sequence(
        &mut good_ref,
        "PiGoodProp",
        queries,
        false,
        deep_limits.max_steps,
        deep_limits.max_nodes,
    )?;
    for (k, ((f, fs, ..), (r, rs, ..))) in gf.iter().zip(gr.iter()).enumerate() {
        assert!(f.is_ok(), "PiGoodProp query {k} must succeed, got {f:?}");
        assert_eq!(f, r, "PiGoodProp query {k} mismatch");
        assert!(
            fs <= rs,
            "PiGoodProp query {k} overcharged: head={fs} > ref={rs}"
        );
    }
    Ok(())
}

#[test]
fn pi_domain_backward_hit_and_prop_strict_negative_control() -> Made<()> {
    let deep_limits = crate::limits::Limits {
        max_depth: 1 << 14,
        max_steps: 20_000_000,
        max_nodes: 500_000,
    };
    let mut bad_tys: Vec<String> = (0..180_usize)
        .map(|i| {
            if i == 0 {
                String::from("HP")
            } else if i == 10 {
                String::from("A")
            } else if i == 150 {
                String::from("(-> HP (QP f10))")
            } else {
                String::from("(-> HP (HQ f0))")
            }
        })
        .collect();
    if let Some(slot) = bad_tys.get_mut(179) {
        *slot = String::from("(-> HP (HQ f0))");
    }
    let bad_script = struct_script_ex(&StructSpec {
        name: "PiBadProp",
        universe_params: "",
        param_binders: &[],
        field_tys: &bad_tys,
        target: "Prop",
        large_elim: false,
        subject_args: "",
        v320: false,
        subject_count: 2,
    })?;
    let mut good_tys: Vec<String> = (0..180_usize)
        .map(|i| {
            if i == 0 {
                String::from("HP")
            } else {
                String::from("(-> HP (HQ f0))")
            }
        })
        .collect();
    if let Some(slot) = good_tys.get_mut(10) {
        *slot = String::from("HP");
    }
    let good_script = struct_script_ex(&StructSpec {
        name: "PiGoodProp",
        universe_params: "",
        param_binders: &[],
        field_tys: &good_tys,
        target: "Prop",
        large_elim: true,
        subject_args: "",
        v320: false,
        subject_count: 2,
    })?;
    let queries = [
        ("s0", 179),
        ("s0", 150),
        ("s0", 10),
        ("s0", 140),
        ("s1", 0),
        ("s1", 179),
        ("s1", 160),
    ];
    for switches in [Switches::ALL, Switches::NONE] {
        assert_pi_prop_pair(
            &bad_script,
            &good_script,
            &queries,
            Setup {
                limits: deep_limits,
                switches,
                ..Setup::PLAIN
            },
            deep_limits,
        )?;
    }
    Ok(())
}

fn probe_proj_held(
    core: &mut Core<'_>,
    struct_name: &str,
    subj_name: &str,
    idx: u32,
) -> Result<(), String> {
    let (Ok((name, _)), Ok((_, subj))) = (
        lookup_const(core, struct_name),
        lookup_const(core, subj_name),
    ) else {
        return Err(format!("lookup {subj_name} failed"));
    };
    let Ok(ty) = core.infer(subj) else {
        return Err(format!("infer {subj_name} failed"));
    };
    let res = core.projected_type(name, idx, subj, ty);
    if res.is_err() {
        return Err(format!("proj {subj_name}.{idx} failed: {res:?}"));
    }
    assert!(core.caches.proj.held() > 0);
    Ok(())
}

fn check_reset_isolation(script: &Script, deep_limits: crate::limits::Limits) -> Made<()> {
    let mut session = open_and_run(script, Setup::PLAIN)?;
    let mut check_err: Option<String> = None;
    session
        .checker
        .inside(&mut session.own.store, |core| {
            core.reset();
            core.steps = 0;
            core.ceiling = deep_limits.max_steps;
            core.limits = deep_limits;
            if let Err(err) = probe_proj_held(core, "PolyPi", "s0", 150) {
                check_err = Some(err);
                return;
            }
            core.reset();
            assert_eq!(core.caches.proj.held(), 0);
            if let Err(err) = probe_proj_held(core, "PolyPi", "s1", 150) {
                check_err = Some(err);
                return;
            }
            core.caches.begin_pending();
            assert_eq!(core.caches.proj.held(), 0);
            core.caches.end_pending();
            assert_eq!(core.caches.proj.held(), 0);
        })
        .map_err(|err| format!("{err:?}"))?;
    check_err.map_or(Ok(()), Err)
}

#[test]
fn proj_cache_reset_isolation_and_poly_param_root_guard() -> Made<()> {
    let mut text = String::from(
        "(axiom A () Type)\n\
         (axiom Pu (u) (-> (S (s u)) (S (s u))))\n\
         (data PolyPi (u) 1 0 0 - (! (X (S (s u))) (S (s u)))\n\
           ((PolyPi.mk 160 (! (X (S (s u))) ",
    );
    let mut mk_args = String::new();
    let mut mk_binders = String::new();
    for i in 0..160_usize {
        if i == 0 {
            let _ = write!(mk_binders, "(f0 X) ");
        } else if i & 1 == 0 {
            let _ = write!(mk_binders, "(f{i} (-> X ((@ Pu u) X))) ");
        } else {
            let _ = write!(mk_binders, "(f{i} (-> A X)) ");
        }
        let _ = write!(mk_args, " f{i}");
    }
    let _ = writeln!(
        text,
        "{mk_binders}((@ PolyPi u) X))))\n\
         ((PolyPi.rec (v u) n 1 1 ((X (S (s u))) (m (-> ((@ PolyPi u) X) (S v)))\n\
           (i (! {mk_binders}(m ((@ PolyPi.mk u) X{mk_args})))))\n\
           (! (t ((@ PolyPi u) X)) (m t))\n\
           ((PolyPi.mk 160 (\\ {mk_binders}(i{mk_args})))))))\n\
         (axiom s0 () ((@ PolyPi 0) A))\n\
         (axiom s1 () ((@ PolyPi 1) (S 1)))"
    );
    let script = Script::parse(&text)?;
    let deep_limits = crate::limits::Limits {
        max_depth: 1 << 14,
        max_steps: 20_000_000,
        max_nodes: 500_000,
    };
    let queries = [
        ("s0", 0),
        ("s0", 130),
        ("s0", 145),
        ("s0", 159),
        ("s1", 130),
        ("s1", 145),
        ("s1", 159),
        ("s0", 158),
    ];
    for switches in [Switches::ALL, Switches::NONE] {
        let mut fast = open_and_run(
            &script,
            Setup {
                limits: deep_limits,
                switches,
                ..Setup::PLAIN
            },
        )?;
        let mut slow = open_and_run(
            &script,
            Setup {
                limits: deep_limits,
                switches,
                ..Setup::PLAIN
            },
        )?;
        let fo = run_sequence(
            &mut fast,
            "PolyPi",
            &queries,
            true,
            deep_limits.max_steps,
            deep_limits.max_nodes,
        )?;
        let so = run_sequence(
            &mut slow,
            "PolyPi",
            &queries,
            false,
            deep_limits.max_steps,
            deep_limits.max_nodes,
        )?;
        for (k, ((f, fs, ..), (s, ss, ..))) in fo.iter().zip(so.iter()).enumerate() {
            assert!(f.is_ok(), "PolyPi query {k} must succeed, got {f:?}");
            assert_eq!(f, s, "PolyPi query {k} mismatch (switches={switches:?})");
            assert!(
                fs <= ss,
                "PolyPi query {k} overcharged: head={fs} > ref={ss}"
            );
        }
    }
    check_reset_isolation(&script, deep_limits)
}

fn review_decl_script(second_idx: u32) -> Made<Script> {
    let mut field_tys = vec![String::from("A"); 131];
    if let Some(slot) = field_tys.get_mut(129) {
        *slot = String::from("(let y A f0 (-> A (P f0)))");
    }
    if let Some(slot) = field_tys.get_mut(130) {
        *slot = String::from("(-> A (P f128))");
    }
    let mut full = String::from("(axiom A () Type) (axiom P () (-> A Type))\n");
    let (mut mk_binders, mut mk_args) = (String::new(), String::new());
    for (idx, ty) in field_tys.iter().enumerate() {
        let _ = write!(mk_binders, " (f{idx} {ty})");
        let _ = write!(mk_args, " f{idx}");
    }
    let _ = writeln!(
        full,
        "(data Review () 0 0 0 - Type ((Review.mk 131 (!{mk_binders} Review)))\n\
         ((Review.rec (u) n 1 1 ((m (-> Review (S u))) (i (!{mk_binders} (m (Review.mk{mk_args})))))\n\
         (! (t Review) (m t)) ((Review.mk 131 (\\{mk_binders} (i{mk_args})))))))\n\
         (axiom s0 () Review)\n\
         (axiom use () (-> (-> A (P (. Review 0 s0))) (-> (-> A (P (. Review {second_idx} s0))) A)))\n\
         (def probe () A (use (. Review 129 s0) (. Review 130 s0)))"
    );
    Script::parse(&full)
}

#[test]
fn deep_let_domain_does_not_corrupt_proj_anchor() -> Made<()> {
    let valid_script = review_decl_script(128)?;
    let invalid_script = review_decl_script(0)?;
    for switches in [Switches::ALL, Switches::NONE] {
        let setup = Setup {
            switches,
            ..Setup::PLAIN
        };
        let valid_res = open_and_run(&valid_script, setup);
        assert_eq!(
            valid_res.err(),
            None,
            "Review valid j=128 rejected (switches={switches:?})"
        );
        let invalid_res = open_and_run(&invalid_script, setup);
        assert!(
            invalid_res.is_err(),
            "Review invalid j=0 falsely accepted (switches={switches:?})"
        );
    }
    let mut normal = open_and_run(&valid_script, Setup::PLAIN)?;
    let mut nocache = open_and_run(
        &valid_script,
        Setup {
            switches: Switches::NONE,
            ..Setup::PLAIN
        },
    )?;
    let mut normal_steps = 0_u64;
    let mut nocache_steps = 0_u64;
    normal
        .checker
        .inside(&mut normal.own.store, |core| {
            normal_steps = core.steps;
        })
        .map_err(|err| format!("{err:?}"))?;
    nocache
        .checker
        .inside(&mut nocache.own.store, |core| {
            nocache_steps = core.steps;
        })
        .map_err(|err| format!("{err:?}"))?;
    assert!(
        normal_steps <= nocache_steps,
        "Review budget regression: normal={normal_steps} > none={nocache_steps}"
    );
    Ok(())
}

fn check_mixed_deep_domains(switches: Switches) -> Made<()> {
    let mut full = String::from(
        "(axiom A () Type) (axiom P () (-> A Type))\n\
         (data Wrap () 0 0 0 - Type ((Wrap.mk 1 (! (x A) Wrap)))\n\
         ((Wrap.rec (u) n 1 1 ((m (-> Wrap (S u))) (i (! (x A) (m (Wrap.mk x)))))\n\
         (! (t Wrap) (m t)) ((Wrap.mk 1 (\\ (x A) (i x)))))))\n",
    );
    let field_tys: Vec<String> = (0..160_usize)
        .map(|i| match i {
            0 | 128 => String::from("A"),
            129 => String::from("(let y A f0 (-> A (P f0)))"),
            130 => String::from("(-> A (P f128))"),
            135 => String::from("(let y A f128 (-> A (P y)))"),
            140 => String::from("(let y A f0 (P y))"),
            145 => String::from("(-> A (P f0))"),
            150 => String::from("(let y A f128 (-> A (P f0)))"),
            155 => String::from("(-> A (P (. Wrap 0 (Wrap.mk f0))))"),
            _ if i.trailing_zeros() >= 2 => String::from("(-> A (P f0))"),
            _ if i & 3 == 1 => String::from("(let y A f0 (-> A (P f0)))"),
            _ => String::from("(P f0)"),
        })
        .collect();
    let (mut mk_binders, mut mk_args) = (String::new(), String::new());
    for (idx, ty) in field_tys.iter().enumerate() {
        let _ = write!(mk_binders, " (f{idx} {ty})");
        let _ = write!(mk_args, " f{idx}");
    }
    let _ = writeln!(
        full,
        "(data MixDeep () 0 0 0 - Type ((MixDeep.mk 160 (!{mk_binders} MixDeep)))\n\
         ((MixDeep.rec (u) n 1 1 ((m (-> MixDeep (S u))) (i (!{mk_binders} (m (MixDeep.mk{mk_args})))))\n\
         (! (t MixDeep) (m t)) ((MixDeep.mk 160 (\\{mk_binders} (i{mk_args})))))))\n\
         (axiom s0 () MixDeep) (axiom s1 () MixDeep)"
    );
    let script = Script::parse(&full)?;
    let mut rng = Random::new(0x1357_2468);
    let mut queries = vec![
        ("s0", 129_u32),
        ("s0", 130),
        ("s0", 135),
        ("s0", 140),
        ("s0", 145),
        ("s0", 150),
        ("s0", 155),
        ("s0", 159),
        ("s0", 158),
        ("s0", 130),
        ("s0", 129),
    ];
    for _ in 0..40 {
        let idx = u32::try_from(rng.below(160)).unwrap_or(0);
        let subj = if rng.below(2) == 0 { "s0" } else { "s1" };
        queries.push((subj, idx));
    }
    let setup = Setup {
        switches,
        ..Setup::PLAIN
    };
    let mut fast = open_and_run(&script, setup)?;
    let mut slow = open_and_run(&script, setup)?;
    let fo = run_sequence(
        &mut fast,
        "MixDeep",
        &queries,
        true,
        LIMITS.max_steps,
        LIMITS.max_nodes,
    )?;
    let so = run_sequence(
        &mut slow,
        "MixDeep",
        &queries,
        false,
        LIMITS.max_steps,
        LIMITS.max_nodes,
    )?;
    for (k, ((f, fs, ..), (s, ss, ..))) in fo.iter().zip(so.iter()).enumerate() {
        assert!(f.is_ok(), "MixDeep query {k} must succeed, got {f:?}");
        assert_eq!(f, s, "MixDeep query {k} mismatch (switches={switches:?})");
        assert!(
            fs <= ss,
            "MixDeep query {k} overcharged: head={fs} > ref={ss}"
        );
    }
    Ok(())
}

#[test]
fn mixed_deep_let_app_proj_pi_domains_preserve_exact_semantics() -> Made<()> {
    for switches in [Switches::ALL, Switches::NONE] {
        check_mixed_deep_domains(switches)?;
    }
    Ok(())
}

fn sample_indices(kept: usize, len: usize, rewind: usize) -> Vec<usize> {
    let mut idxs: Vec<usize> = Vec::new();
    if kept <= 512 {
        idxs.extend(0..=kept.saturating_add(2));
    } else {
        idxs.extend(0..35);
        let mid = kept.wrapping_shr(1);
        idxs.extend(mid.saturating_sub(2)..=mid.saturating_add(2));
        idxs.extend(kept.saturating_sub(35)..=kept.saturating_add(2));
        let seed =
            0x9e37_79b9 ^ u64::try_from(len).unwrap_or(0) ^ u64::try_from(rewind).unwrap_or(0);
        let mut rng = Random::new(seed);
        for _ in 0..64 {
            idxs.push(rng.below(kept.saturating_add(3)));
        }
    }
    idxs
}

fn check_scope_ranges_and_close(
    core: &mut Core<'_>,
    chain_scope: &super::super::value::Scope,
    ref_scope: &super::super::value::Scope,
    vars: &[Val],
    len: usize,
    rewind: usize,
    probe_term: TermId,
) -> Result<(), String> {
    let kept = len.checked_sub(rewind).ok_or("rewind underflow")?;
    let extra = [
        vars.first().copied().unwrap_or(Val::NONE),
        Val::NONE,
        vars.last().copied().unwrap_or(Val::NONE),
    ];
    let mut chain_ext = *chain_scope;
    let mut ref_ext = *ref_scope;
    for &v in &extra {
        core.heap
            .extend(&mut chain_ext, v)
            .map_err(|err| format!("extend chain failed: {err:?}"))?;
        core.heap
            .extend(&mut ref_ext, v)
            .map_err(|err| format!("extend ref failed: {err:?}"))?;
    }
    for probe in [0_u32, 1, 2, 3, 4, 32] {
        assert_eq!(
            core.heap.peek(&chain_ext, probe),
            core.heap.peek(&ref_ext, probe),
            "extended peek mismatch len={len} rewind={rewind} probe={probe}"
        );
    }
    let ext_end = u32::try_from(kept.saturating_add(6)).unwrap_or(u32::MAX);
    let starts: &[u32] = if kept <= 512 {
        &[0, 1, 2, 3, 31]
    } else {
        &[31]
    };
    for &raw_start in starts {
        let start = raw_start.min(ext_end);
        let got_ext: Vec<Val> = core.heap.peek_range(&chain_ext, start, ext_end).collect();
        let want_ext: Vec<Val> = (start..ext_end)
            .map(|i| core.heap.peek(&ref_ext, i))
            .collect();
        assert_eq!(
            got_ext, want_ext,
            "peek_range mismatch len={len} rewind={rewind} start={start}"
        );
        if kept <= 512 {
            let got_base: Vec<Val> = core.heap.peek_range(chain_scope, start, ext_end).collect();
            let want_base: Vec<Val> = (start..ext_end)
                .map(|i| core.heap.peek(ref_scope, i))
                .collect();
            assert_eq!(
                got_base, want_base,
                "chain peek_range mismatch len={len} rewind={rewind} start={start}"
            );
        }
    }
    if kept >= 129 {
        let reach_chain = core
            .heap
            .reach(probe_term, chain_scope)
            .map_err(|err| format!("reach chain failed: {err:?}"))?;
        let reach_ref = core
            .heap
            .reach(probe_term, ref_scope)
            .map_err(|err| format!("reach ref failed: {err:?}"))?;
        let max_all = vars
            .get(..kept)
            .unwrap_or_default()
            .iter()
            .copied()
            .filter(|&v| v != Val::NONE)
            .map(|v| core.heap.level(v))
            .fold(0_u32, u32::max);
        assert_eq!(
            reach_chain, max_all,
            "chain_scope reach should equal chain max level len={len} rewind={rewind}"
        );
        assert!(
            reach_chain >= reach_ref,
            "reach_chain < reach_ref len={len} rewind={rewind}: {reach_chain} < {reach_ref}"
        );
        assert!(
            core.heap.capture_chain(chain_scope, 129).is_some(),
            "capture_chain should succeed for kept={kept}"
        );
        let lam_chain = core
            .heap
            .close(Shape::Lam, probe_term, chain_scope)
            .map_err(|err| format!("close chain failed: {err:?}"))?;
        let lam_ref = core
            .heap
            .close(Shape::Lam, probe_term, ref_scope)
            .map_err(|err| format!("close ref failed: {err:?}"))?;
        assert_eq!(
            core.heap.level(lam_chain),
            core.heap.level(lam_ref),
            "close level mismatch len={len} rewind={rewind}"
        );
    }
    Ok(())
}

fn check_scope_pair(
    core: &mut Core<'_>,
    root: u32,
    chain: u32,
    vars: &[Val],
    len: usize,
    rewind: usize,
    probe_term: TermId,
) -> Result<(), String> {
    let kept = len.checked_sub(rewind).ok_or("rewind underflow")?;
    let rewind_u32 = u32::try_from(rewind).map_err(|_| "rewind u32 overflow")?;
    let saved = core.heap.vars_len();
    let chain_scope = core
        .heap
        .chain_scope(root, chain, rewind_u32)
        .map_err(|err| format!("chain_scope failed len={len} rewind={rewind}: {err:?}"))?;
    let mut ref_frame = core
        .heap
        .root_frame(root)
        .map_err(|err| format!("root_frame failed root={root}: {err:?}"))?;
    for &v in vars.get(..kept).unwrap_or_default() {
        core.heap
            .grow(&mut ref_frame, v)
            .map_err(|err| format!("grow failed: {err:?}"))?;
    }
    let ref_scope = *ref_frame.scope();
    assert_eq!(
        chain_scope.root(),
        ref_scope.root(),
        "root mismatch len={len} rewind={rewind}"
    );
    for idx in sample_indices(kept, len, rewind) {
        let Ok(i) = u32::try_from(idx) else {
            continue;
        };
        let expected = if idx < kept {
            vars.get(kept.wrapping_sub(idx).wrapping_sub(1))
                .copied()
                .unwrap_or(Val::NONE)
        } else {
            Val::NONE
        };
        assert_eq!(
            core.heap.peek(&chain_scope, i),
            expected,
            "chain_scope peek mismatch len={len} rewind={rewind} idx={i}"
        );
        assert_eq!(
            core.heap.peek(&ref_scope, i),
            expected,
            "root_frame peek mismatch len={len} rewind={rewind} idx={i}"
        );
        assert_eq!(
            core.heap.lookup(&chain_scope, i),
            core.heap.lookup(&ref_scope, i),
            "lookup mismatch len={len} rewind={rewind} idx={i}"
        );
    }
    check_scope_ranges_and_close(
        core,
        &chain_scope,
        &ref_scope,
        vars,
        len,
        rewind,
        probe_term,
    )?;
    core.heap.truncate_vars(saved);
    if kept > 0 {
        let want = vars.get(kept.wrapping_sub(1)).copied().unwrap_or(Val::NONE);
        assert_eq!(
            core.heap.peek(&chain_scope, 0),
            want,
            "chain_scope damaged by truncate_vars len={len} rewind={rewind}"
        );
    }
    Ok(())
}

fn check_invalid_chain_calls(core: &mut Core<'_>, chain: u32) {
    assert_eq!(
        core.heap.chain_scope(0, chain, 34).err(),
        Some(Code::from(Fail::Invalid))
    );
    assert_eq!(
        core.heap.chain_scope(u32::MAX, chain, 0).err(),
        Some(Code::from(Fail::Invalid))
    );
    assert_eq!(
        core.heap.chain_scope(0, u32::MAX, 0).err(),
        Some(Code::from(Fail::Invalid))
    );
    assert_eq!(
        core.heap.extend_chain(u32::MAX, &[]).err(),
        Some(Code::from(Fail::Invalid))
    );
    assert_eq!(
        core.heap
            .extend_chain(0, &[Val(u32::MAX.wrapping_sub(1))])
            .err(),
        Some(Code::from(Fail::Invalid))
    );
}

fn populate_test_vars(core: &mut Core<'_>, a_val: Val) -> Result<Vec<Val>, String> {
    let mut locals: Vec<Val> = Vec::new();
    for i in 0..64_u32 {
        locals.push(
            core.heap
                .local(i, a_val)
                .map_err(|_| String::from("local failed"))?,
        );
    }
    let mut vars: Vec<Val> = Vec::with_capacity(16_385);
    for i in 0..16_385_usize {
        let v = if i % 17 == 0 {
            Val::NONE
        } else if i % 5 == 0 {
            locals.get(i % 64).copied().unwrap_or(Val::NONE)
        } else {
            core.heap
                .make(Cell::Nat(u32::try_from(i % 256).unwrap_or(0)))
                .unwrap_or(Val::NONE)
        };
        vars.push(v);
    }
    Ok(vars)
}

#[test]
fn chain_scope_matches_root_frame_grow_across_lengths_rewinds_and_roots() -> Made<()> {
    let script = Script::parse(
        "(axiom A () Type)\n\
         (axiom Pu (u) (S u))\n\
         (def c0 (u) (S u) (@ Pu u))",
    )?;
    let big_limits = crate::limits::Limits {
        max_steps: 20_000_000,
        max_depth: 1 << 14,
        max_nodes: 1 << 18,
    };
    let mut session = open_and_run(
        &script,
        Setup {
            limits: big_limits,
            ..Setup::PLAIN
        },
    )?;
    let mut check_err: Option<String> = None;
    session
        .checker
        .inside(&mut session.own.store, |core| {
            core.reset();
            core.steps = 0;
            core.ceiling = big_limits.max_steps;
            core.limits = big_limits;
            let Ok((_, a_val)) = lookup_const(core, "A") else {
                check_err = Some(String::from("lookup A failed"));
                return;
            };
            let Ok(poly_root) = core.heap.root(1, 0) else {
                check_err = Some(String::from("poly root failed"));
                return;
            };
            assert_ne!(poly_root, 0);
            let Ok(bvar_128) = core.make(Node::BVar(128)) else {
                check_err = Some(String::from("bvar_128 failed"));
                return;
            };
            let vars = match populate_test_vars(core, a_val) {
                Ok(v) => v,
                Err(err) => {
                    check_err = Some(err);
                    return;
                }
            };
            for len in [0_usize, 1, 31, 32, 33, 128, 129, 512, 3_000, 16_385] {
                let Ok(Some(chain)) = core
                    .heap
                    .extend_chain(0, vars.get(..len).unwrap_or_default())
                else {
                    check_err = Some(format!("extend_chain failed for len={len}"));
                    return;
                };
                let mut rewinds = vec![0_usize, 1, len.wrapping_shr(1), len.saturating_sub(1), len];
                rewinds.retain(|&r| r <= len);
                rewinds.sort_unstable();
                rewinds.dedup();
                for root in [0_u32, poly_root] {
                    for &rewind in &rewinds {
                        if let Err(err) =
                            check_scope_pair(core, root, chain, &vars, len, rewind, bvar_128)
                        {
                            check_err = Some(err);
                            return;
                        }
                    }
                }
                if len == 33 {
                    check_invalid_chain_calls(core, chain);
                }
            }
            let stale = core.heap.chain_scope(0, 1, 0).ok();
            core.heap.clear();
            if let Some(s) = stale {
                assert_eq!(core.heap.peek(&s, 0), Val::NONE);
                assert_eq!(
                    core.heap.peek_range(&s, 0, 4).collect::<Vec<_>>(),
                    vec![Val::NONE; 4]
                );
                assert_eq!(
                    core.heap.lookup(&s, 0).err(),
                    Some(Code::from(Fail::Invalid))
                );
            }
        })
        .map_err(|err| format!("{err:?}"))?;
    check_err.map_or(Ok(()), Err)
}

fn verify_isolated_anchor_cap() -> Made<()> {
    let tight_limits = crate::limits::Limits {
        max_steps: 20_000_000,
        max_depth: 1 << 14,
        max_nodes: 100,
    };
    let mut headroom_session = open_and_run(
        &Script::parse("(axiom A () Type)")?,
        Setup {
            limits: tight_limits,
            ..Setup::PLAIN
        },
    )?;
    let mut check_err: Option<String> = None;
    headroom_session
        .checker
        .inside(&mut headroom_session.own.store, |core| {
            core.reset();
            core.steps = 0;
            core.ceiling = tight_limits.max_steps;
            core.limits = tight_limits;
            let cap = core.heap.anchor_context_cap();
            let Ok(cap_u32) = u32::try_from(cap) else {
                check_err = Some(String::from("cap overflow"));
                return;
            };
            assert_eq!(cap, 1 << 16);
            let Ok((_, a_val)) = lookup_const(core, "A") else {
                check_err = Some(String::from("lookup A failed"));
                return;
            };
            let Ok(b_val) = core.heap.local(1, a_val) else {
                check_err = Some(String::from("local b failed"));
                return;
            };
            let past_half = vec![a_val; 50];
            let Ok(Some(prefix)) = core.heap.extend_chain(0, &past_half) else {
                check_err = Some(String::from("expected Ok(Some) beyond max_nodes / 2"));
                return;
            };
            assert_eq!(core.heap.anchor_contexts(), 50);
            let mut at = prefix;
            let mut remaining = cap.saturating_sub(50);
            let mut toggle = false;
            while remaining > 0 {
                let chunk = remaining.min(1024);
                let vals: Vec<Val> = (0..chunk)
                    .map(|_| {
                        toggle = !toggle;
                        if toggle { b_val } else { a_val }
                    })
                    .collect();
                let Ok(Some(next)) = core.heap.extend_chain(at, &vals) else {
                    check_err = Some(format!(
                        "expected Ok(Some) before cap, remaining={remaining}"
                    ));
                    return;
                };
                at = next;
                remaining = remaining.saturating_sub(chunk);
            }
            assert_eq!(core.heap.anchor_contexts(), cap_u32);
            assert_eq!(core.heap.extend_chain(at, &[b_val]), Ok(None));
            assert_eq!(core.heap.anchor_contexts(), cap_u32);
            core.heap.clear();
            assert_eq!(core.heap.anchor_contexts(), 0);
        })
        .map_err(|err| format!("{err:?}"))?;
    check_err.map_or(Ok(()), Err)
}

fn find_proj_cliff(script: &Script, queries: &[(&str, u32)], switches: Switches, kind: u8) -> u64 {
    let run_cap = |max_steps: u64, max_nodes: u32, max_depth: u32| -> Res<bool> {
        let lim = crate::limits::Limits {
            max_steps,
            max_depth,
            max_nodes,
        };
        let Ok(mut s) = open_and_run(
            script,
            Setup {
                limits: lim,
                switches,
                ..Setup::PLAIN
            },
        ) else {
            return Err(Fail::Nodes.into());
        };
        let out = run_sequence(&mut s, "LetDeep", queries, true, max_steps, max_nodes)
            .map_err(|_| Code::from(Fail::Nodes))?;
        for (res, ..) in out {
            res?;
        }
        Ok(true)
    };
    let (mut lo, mut hi) = (
        0_u64,
        if kind == 0 {
            2_000_000_u64
        } else if kind == 1 {
            200_000
        } else {
            4_096
        },
    );
    while lo < hi {
        let mid = lo.midpoint(hi);
        let ok = match kind {
            0 => run_cap(mid, 200_000, 4_096),
            1 => run_cap(2_000_000, u32::try_from(mid).unwrap_or(u32::MAX), 4_096),
            _ => run_cap(2_000_000, 200_000, u32::try_from(mid).unwrap_or(u32::MAX)),
        }
        .is_ok();
        if ok {
            hi = mid;
        } else {
            lo = mid.saturating_add(1);
        }
    }
    lo
}

fn verify_let_deep_equivalence(script: &Script, queries: &[(&str, u32)]) -> Made<()> {
    let mut fast = open_and_run(script, Setup::PLAIN)?;
    let mut ref_s = open_and_run(script, Setup::PLAIN)?;
    let fo = run_sequence(
        &mut fast,
        "LetDeep",
        queries,
        true,
        LIMITS.max_steps,
        LIMITS.max_nodes,
    )?;
    let ro = run_sequence(
        &mut ref_s,
        "LetDeep",
        queries,
        false,
        LIMITS.max_steps,
        LIMITS.max_nodes,
    )?;
    for (k, ((f, fs, ..), (r, rs, ..))) in fo.iter().zip(ro.iter()).enumerate() {
        assert!(f.is_ok(), "LetDeep query {k} failed: {f:?}");
        assert_eq!(f, r, "LetDeep query {k} mismatch");
        assert!(fs <= rs, "LetDeep query {k} overcharged: {fs} > {rs}");
    }
    let mut none_s = open_and_run(
        script,
        Setup {
            switches: Switches::NONE,
            ..Setup::PLAIN
        },
    )?;
    let mut none_proj_held = usize::MAX;
    let mut none_anchor_contexts = u32::MAX;
    let no = run_sequence_with_after(
        &mut none_s,
        "LetDeep",
        queries,
        true,
        LIMITS.max_steps,
        LIMITS.max_nodes,
        |core| {
            none_proj_held = core.caches.proj.held();
            none_anchor_contexts = core.heap.anchor_contexts();
        },
    )?;
    for (k, ((f, fs, ..), (n, ns, ..))) in fo.iter().zip(no.iter()).enumerate() {
        assert_eq!(f, n, "LetDeep query {k} mismatch vs Switches::NONE");
        assert!(fs <= ns, "LetDeep query {k} ALL={fs} > NONE={ns}");
    }
    assert_eq!(none_proj_held, 0);
    assert_eq!(none_anchor_contexts, 0);
    let mut check_err: Option<String> = None;
    fast.checker
        .inside(&mut fast.own.store, |core| {
            core.reset();
            core.steps = 0;
            core.ceiling = LIMITS.max_steps;
            core.limits = LIMITS;
            if let Err(err) = probe_proj_held(core, "LetDeep", "s0", 179) {
                check_err = Some(err);
                return;
            }
            core.reset();
            assert_eq!(core.caches.proj.held(), 0);
        })
        .map_err(|err| format!("{err:?}"))?;
    check_err.map_or(Ok(()), Err)
}

#[test]
fn extend_chain_headroom_fallback_and_unanchored_let_cli_budget() -> Made<()> {
    let mut field_tys: Vec<String> = (0..180_usize)
        .map(|i| {
            if i == 0 {
                String::from("A")
            } else if i % 4 == 1 {
                String::from("(let y A f0 (P f0))")
            } else if i % 4 == 2 {
                String::from("(P f0)")
            } else if i % 4 == 3 {
                String::from("(-> A (P f0))")
            } else {
                String::from("(let y A f0 (P y))")
            }
        })
        .collect();
    if let Some(slot) = field_tys.get_mut(179) {
        *slot = String::from("(let y A f0 (P f0))");
    }
    let script = struct_script_ex(&StructSpec {
        name: "LetDeep",
        universe_params: "",
        param_binders: &[],
        field_tys: &field_tys,
        target: "Type",
        large_elim: true,
        subject_args: "",
        v320: false,
        subject_count: 2,
    })?;
    verify_isolated_anchor_cap()?;
    let queries = [
        ("s0", 130_u32),
        ("s0", 145),
        ("s0", 179),
        ("s0", 150),
        ("s0", 131),
        ("s0", 178),
        ("s1", 179),
    ];
    let (all_steps, none_steps) = (
        find_proj_cliff(&script, &queries, Switches::ALL, 0),
        find_proj_cliff(&script, &queries, Switches::NONE, 0),
    );
    let (all_nodes, none_nodes) = (
        find_proj_cliff(&script, &queries, Switches::ALL, 1),
        find_proj_cliff(&script, &queries, Switches::NONE, 1),
    );
    let (all_depth, none_depth) = (
        find_proj_cliff(&script, &queries, Switches::ALL, 2),
        find_proj_cliff(&script, &queries, Switches::NONE, 2),
    );
    assert!(
        all_steps < 2_000_000 && all_nodes < 200_000 && all_depth < 4_096,
        "LetDeep cliff hit upper bound: ALL=({all_steps},{all_nodes},{all_depth})"
    );
    assert!(
        all_steps <= none_steps && all_nodes <= none_nodes && all_depth <= none_depth,
        "LetDeep budget regression: ALL=({all_steps},{all_nodes},{all_depth}) > NONE=({none_steps},{none_nodes},{none_depth})"
    );
    verify_let_deep_equivalence(&script, &queries)
}

#[test]
fn unanchored_pure_let_deep_chain_extends_rewinds_and_isolates_epochs() -> Made<()> {
    let mut field_tys: Vec<String> = (0..200_usize)
        .map(|i| {
            if i == 0 {
                String::from("A")
            } else {
                String::from("(let y A f0 (P f0))")
            }
        })
        .collect();
    if let Some(slot) = field_tys.get_mut(199) {
        *slot = String::from("(let y A f0 (P y))");
    }
    let script = struct_script_ex(&StructSpec {
        name: "PureLetDeep",
        universe_params: "",
        param_binders: &[],
        field_tys: &field_tys,
        target: "Type",
        large_elim: true,
        subject_args: "",
        v320: false,
        subject_count: 2,
    })?;
    let deep_limits = crate::limits::Limits {
        max_depth: 1 << 14,
        max_steps: 20_000_000,
        max_nodes: 500_000,
    };
    let queries = [
        ("s0", 129_u32),
        ("s0", 130),
        ("s0", 145),
        ("s0", 170),
        ("s0", 199),
        ("s0", 150),
        ("s0", 130),
        ("s0", 195),
        ("s1", 199),
    ];
    let setup = Setup {
        limits: deep_limits,
        ..Setup::PLAIN
    };
    let mut fast = open_and_run(&script, setup)?;
    let mut slow = open_and_run(&script, setup)?;
    let fo = run_sequence(
        &mut fast,
        "PureLetDeep",
        &queries,
        true,
        deep_limits.max_steps,
        deep_limits.max_nodes,
    )?;
    let so = run_sequence(
        &mut slow,
        "PureLetDeep",
        &queries,
        false,
        deep_limits.max_steps,
        deep_limits.max_nodes,
    )?;
    for (k, ((f, fs, ..), (s, ss, ..))) in fo.iter().zip(so.iter()).enumerate() {
        assert!(f.is_ok(), "PureLetDeep query {k} failed: {f:?}");
        assert_eq!(f, s, "PureLetDeep query {k} mismatch");
        assert!(fs <= ss, "PureLetDeep query {k} overcharged: {fs} > {ss}");
    }
    let mut check_err: Option<String> = None;
    fast.checker
        .inside(&mut fast.own.store, |core| {
            core.reset();
            core.steps = 0;
            core.ceiling = deep_limits.max_steps;
            core.limits = deep_limits;
            if let Err(err) = probe_proj_held(core, "PureLetDeep", "s0", 195) {
                check_err = Some(err);
                return;
            }
            core.caches.begin_pending();
            assert_eq!(core.caches.proj.held(), 0);
            core.caches.end_pending();
            assert_eq!(core.caches.proj.held(), 0);
            if let Err(err) = probe_proj_held(core, "PureLetDeep", "s1", 150) {
                check_err = Some(err);
                return;
            }
            core.reset();
            assert_eq!(core.caches.proj.held(), 0);
            assert_eq!(core.heap.anchor_contexts(), 0);
            if let Err(err) = probe_proj_held(core, "PureLetDeep", "s0", 199) {
                check_err = Some(err);
            }
        })
        .map_err(|err| format!("{err:?}"))?;
    check_err.map_or(Ok(()), Err)
}

fn pure_let_deep_script() -> Made<Script> {
    let mut field_tys: Vec<String> = (0..200_usize)
        .map(|i| {
            if i == 0 {
                String::from("A")
            } else {
                String::from("(let y A f0 (P f0))")
            }
        })
        .collect();
    if let Some(slot) = field_tys.get_mut(199) {
        *slot = String::from("(let y A f0 (P y))");
    }
    struct_script_ex(&StructSpec {
        name: "PureLetDeep",
        universe_params: "",
        param_binders: &[],
        field_tys: &field_tys,
        target: "Type",
        large_elim: true,
        subject_args: "",
        v320: false,
        subject_count: 2,
    })
}

fn run_astra_r1_same_heap(
    script: &Script,
    switches: Switches,
    copies: usize,
) -> Made<Result<u32, Code>> {
    let tight = crate::limits::Limits {
        max_depth: 1 << 14,
        max_steps: 20_000_000,
        max_nodes: 20_000,
    };
    let mut session = open_and_run(
        script,
        Setup {
            limits: tight,
            switches,
            ..Setup::PLAIN
        },
    )?;
    let mut outcome: Option<Result<u32, Code>> = None;
    let mut check_err: Option<String> = None;
    session
        .checker
        .inside(&mut session.own.store, |core| {
            core.reset();
            core.steps = 0;
            core.ceiling = tight.max_steps;
            core.limits = tight;
            let (Ok((name, _)), Ok((_, subj))) =
                (lookup_const(core, "PureLetDeep"), lookup_const(core, "s0"))
            else {
                check_err = Some(String::from("lookup PureLetDeep/s0 failed"));
                return;
            };
            let Ok(ty) = core.infer(subj) else {
                check_err = Some(String::from("infer s0 failed"));
                return;
            };
            if let Err(err) = core.projected_type(name, 199, subj, ty) {
                check_err = Some(format!("proj s0.199 failed: {err:?}"));
                return;
            }
            if switches == Switches::NONE {
                assert_eq!(core.caches.proj.held(), 0);
                assert_eq!(core.heap.anchor_contexts(), 0);
            } else {
                assert!(core.caches.proj.held() > 0);
                assert!(core.heap.anchor_contexts() > 0);
            }
            let Ok((_, a_val)) = lookup_const(core, "A") else {
                check_err = Some(String::from("lookup A failed"));
                return;
            };
            let Ok(bvar_128) = core.make(Node::BVar(128)) else {
                check_err = Some(String::from("bvar_128 failed"));
                return;
            };
            let Ok(mut frame) = core.heap.root_frame(0) else {
                check_err = Some(String::from("root_frame failed"));
                return;
            };
            for _ in 0..copies {
                if let Err(err) = core.heap.grow(&mut frame, a_val) {
                    check_err = Some(format!("grow failed: {err:?}"));
                    return;
                }
            }
            outcome = Some(
                core.heap
                    .close(Shape::Lam, bvar_128, frame.scope())
                    .map(|v| core.heap.level(v)),
            );
        })
        .map_err(|err| format!("{err:?}"))?;
    if let Some(err) = check_err {
        return Err(err);
    }
    outcome.ok_or_else(|| String::from("missing close outcome"))
}

fn verify_anchor_promotion_boundary() -> Made<()> {
    let tight = crate::limits::Limits {
        max_depth: 1 << 14,
        max_steps: 20_000_000,
        max_nodes: 200,
    };
    let mut promo_session = open_and_run(
        &Script::parse("(axiom A () Type)")?,
        Setup {
            limits: tight,
            ..Setup::PLAIN
        },
    )?;
    let mut check_err: Option<String> = None;
    promo_session
        .checker
        .inside(&mut promo_session.own.store, |core| {
            core.reset();
            core.steps = 0;
            core.ceiling = tight.max_steps;
            core.limits = tight;
            let Ok((_, a_val)) = lookup_const(core, "A") else {
                check_err = Some(String::from("lookup A failed"));
                return;
            };
            let Ok(b_val) = core.heap.local(1, a_val) else {
                check_err = Some(String::from("local b failed"));
                return;
            };
            let Ok(bvar_128) = core.make(Node::BVar(128)) else {
                check_err = Some(String::from("bvar_128 failed"));
                return;
            };
            let Ok(Some(anchor_chain)) = core.heap.extend_chain(0, &[b_val]) else {
                check_err = Some(String::from("anchor [b] failed"));
                return;
            };
            assert_eq!(core.heap.anchor_contexts(), 1);
            let Ok(mut frame) = core.heap.root_frame(0) else {
                check_err = Some(String::from("root_frame failed"));
                return;
            };
            for _ in 0..199 {
                if let Err(err) = core.heap.grow(&mut frame, a_val) {
                    check_err = Some(format!("grow a failed: {err:?}"));
                    return;
                }
            }
            assert!(core.heap.close(Shape::Lam, bvar_128, frame.scope()).is_ok());
            assert_eq!(core.heap.anchor_contexts(), 1);
            let Ok(mut hit_frame) = core.heap.root_frame(0) else {
                check_err = Some(String::from("hit_frame failed"));
                return;
            };
            for _ in 0..129 {
                if let Err(err) = core.heap.grow(&mut hit_frame, b_val) {
                    check_err = Some(format!("grow b failed: {err:?}"));
                    return;
                }
            }
            assert_eq!(
                core.heap.close(Shape::Lam, bvar_128, hit_frame.scope()),
                Err(Fail::Nodes.into())
            );
            assert_eq!(core.heap.anchor_contexts(), 1);
            let Ok(anchor_scope) = core.heap.chain_scope(0, anchor_chain, 0) else {
                check_err = Some(String::from("anchor_scope failed"));
                return;
            };
            assert_eq!(core.heap.peek(&anchor_scope, 0), b_val);
            core.heap.clear();
            let Ok((_, a2)) = lookup_const(core, "A") else {
                check_err = Some(String::from("lookup A2 failed"));
                return;
            };
            let Ok(bvar_128_b) = core.make(Node::BVar(128)) else {
                check_err = Some(String::from("bvar_128_b failed"));
                return;
            };
            let vals = vec![a2; 150];
            let Ok(Some(c150)) = core.heap.extend_chain(0, &vals) else {
                check_err = Some(String::from("extend_chain 150 failed"));
                return;
            };
            assert_eq!(core.heap.anchor_contexts(), 150);
            let Ok(s150) = core.heap.chain_scope(0, c150, 0) else {
                check_err = Some(String::from("chain_scope 150 failed"));
                return;
            };
            assert!(core.heap.close(Shape::Lam, bvar_128_b, &s150).is_ok());
            assert_eq!(core.heap.anchor_contexts(), 0);
        })
        .map_err(|err| format!("{err:?}"))?;
    check_err.map_or(Ok(()), Err)
}

#[test]
fn astra_r1_pure_let_deep_does_not_starve_mandatory_close() -> Made<()> {
    let script = pure_let_deep_script()?;
    let all_ok = run_astra_r1_same_heap(&script, Switches::ALL, 19_900)?;
    let none_ok = run_astra_r1_same_heap(&script, Switches::NONE, 19_900)?;
    assert!(all_ok.is_ok(), "ALL failed at 19_900 copies: {all_ok:?}");
    assert_eq!(all_ok, none_ok);

    let all_edge = run_astra_r1_same_heap(&script, Switches::ALL, 19_999)?;
    let none_edge = run_astra_r1_same_heap(&script, Switches::NONE, 19_999)?;
    assert_eq!(all_edge, none_edge);
    assert!(
        all_edge.is_ok(),
        "ALL failed at exact max_nodes edge: {all_edge:?}"
    );

    let all_over = run_astra_r1_same_heap(&script, Switches::ALL, 20_000)?;
    let none_over = run_astra_r1_same_heap(&script, Switches::NONE, 20_000)?;
    assert_eq!(all_over, Err(Fail::Nodes.into()));
    assert_eq!(none_over, Err(Fail::Nodes.into()));

    verify_anchor_promotion_boundary()
}

#[test]
fn reach_and_capture_chain_upper_bound_and_budget() -> Made<()> {
    let script = pure_let_deep_script()?;
    let big_limits = crate::limits::Limits {
        max_steps: 20_000_000,
        max_depth: 1 << 14,
        max_nodes: 1 << 18,
    };
    let mut session = open_and_run(
        &script,
        Setup {
            limits: big_limits,
            ..Setup::PLAIN
        },
    )?;
    let mut check_err: Option<String> = None;
    session
        .checker
        .inside(&mut session.own.store, |core| {
            core.reset();
            core.steps = 0;
            core.ceiling = big_limits.max_steps;
            core.limits = big_limits;
            let Ok((_, a_val)) = lookup_const(core, "A") else {
                check_err = Some(String::from("lookup A failed"));
                return;
            };
            let Ok(hi) = core.heap.local(5_000, a_val) else {
                check_err = Some(String::from("high local failed"));
                return;
            };
            let Ok(lo) = core.heap.local(2, a_val) else {
                check_err = Some(String::from("low local failed"));
                return;
            };
            let Ok(bvar_128) = core.make(Node::BVar(128)) else {
                check_err = Some(String::from("bvar_128 failed"));
                return;
            };
            let mut vars = vec![lo; 129];
            if let Some(last) = vars.last_mut() {
                *last = hi;
            }
            let Ok(Some(chain)) = core.heap.extend_chain(0, &vars) else {
                check_err = Some(String::from("extend_chain failed"));
                return;
            };
            let Ok(chain_scope) = core.heap.chain_scope(0, chain, 0) else {
                check_err = Some(String::from("chain_scope failed"));
                return;
            };
            let Ok(mut frame) = core.heap.root_frame(0) else {
                check_err = Some(String::from("root_frame failed"));
                return;
            };
            for &v in &vars {
                if let Err(err) = core.heap.grow(&mut frame, v) {
                    check_err = Some(format!("grow failed: {err:?}"));
                    return;
                }
            }
            let ref_scope = *frame.scope();
            let Ok(reach_chain) = core.heap.reach(bvar_128, &chain_scope) else {
                check_err = Some(String::from("reach chain failed"));
                return;
            };
            let Ok(reach_ref) = core.heap.reach(bvar_128, &ref_scope) else {
                check_err = Some(String::from("reach ref failed"));
                return;
            };
            assert_eq!(reach_chain, core.heap.level(hi));
            assert_eq!(reach_ref, core.heap.level(lo));
            assert!(reach_chain > reach_ref);
            assert!(core.heap.capture_chain(&chain_scope, 129).is_some());
            assert!(core.heap.capture_chain(&ref_scope, 129).is_none());
            let Ok(lam_chain) = core.heap.close(Shape::Lam, bvar_128, &chain_scope) else {
                check_err = Some(String::from("close chain failed"));
                return;
            };
            let Ok(lam_ref) = core.heap.close(Shape::Lam, bvar_128, &ref_scope) else {
                check_err = Some(String::from("close ref failed"));
                return;
            };
            assert_eq!(core.heap.level(lam_chain), core.heap.level(lam_ref));
        })
        .map_err(|err| format!("{err:?}"))?;
    check_err.map_or(Ok(()), Err)
}

fn verify_lookup_growth_failure_case(
    core: &mut Core<'_>,
    parent: u32,
    val: Val,
    expected_size: usize,
) {
    let ctx_before = core.heap.contexts_len();
    let anchors_before = core.heap.anchor_contexts();
    let stats_before = core.heap.known_contexts_stats();
    let mut requested = None;
    assert_eq!(
        core.heap.link_anchor_with(parent, val, |size| {
            requested = Some(size);
            false
        }),
        Ok(None)
    );
    assert_eq!(requested, Some(expected_size));
    assert_eq!(core.heap.contexts_len(), ctx_before);
    assert_eq!(core.heap.anchor_contexts(), anchors_before);
    assert_eq!(core.heap.known_contexts_stats(), stats_before);
    assert!(core.heap.known_contexts_seek(parent, val).is_err());
}

#[test]
fn link_anchor_lookup_growth_failure_rolls_back_cleanly() -> Made<()> {
    let script = pure_let_deep_script()?;
    let limits = crate::limits::Limits {
        max_steps: 20_000_000,
        max_depth: 1 << 14,
        max_nodes: 20_000,
    };
    let mut session = open_and_run(
        &script,
        Setup {
            limits,
            ..Setup::PLAIN
        },
    )?;
    let mut check_err: Option<String> = None;
    session
        .checker
        .inside(&mut session.own.store, |core| {
            core.reset();
            core.steps = 0;
            core.ceiling = limits.max_steps;
            core.limits = limits;
            core.heap.clear();
            let Ok((_, a_val)) = lookup_const(core, "A") else {
                check_err = Some(String::from("lookup A failed"));
                return;
            };
            let Ok(b_val) = core.heap.local(1, a_val) else {
                check_err = Some(String::from("local b failed"));
                return;
            };
            let Ok(bvar_128) = core.make(Node::BVar(128)) else {
                check_err = Some(String::from("bvar_128 failed"));
                return;
            };
            verify_lookup_growth_failure_case(core, 0, a_val, 64);

            let mut inserted = Vec::new();
            let mut parent = 0_u32;
            for step in 0..32_usize {
                let val = if step % 2 == 0 { a_val } else { b_val };
                let Ok(Some(id)) = core.heap.link_anchor_with(parent, val, |_| true) else {
                    check_err = Some(format!("link_anchor_with step={step} failed"));
                    return;
                };
                inserted.push((parent, val, id));
                parent = id;
            }
            assert_eq!(core.heap.known_contexts_stats().0, 64);
            assert_eq!(core.heap.known_contexts_stats().1, 32);
            assert_eq!(core.heap.anchor_contexts(), 32);

            verify_lookup_growth_failure_case(core, parent, a_val, 128);
            for &(p, v, id) in &inserted {
                assert_eq!(core.heap.known_contexts_seek(p, v), Ok(id));
            }

            let Ok(Some(grown_id)) = core.heap.link_anchor_with(parent, a_val, |_| true) else {
                check_err = Some(String::from("recovery link_anchor_with failed"));
                return;
            };
            assert_eq!(core.heap.known_contexts_stats().0, 128);
            assert_eq!(core.heap.known_contexts_stats().1, 33);
            assert_eq!(core.heap.known_contexts_seek(parent, a_val), Ok(grown_id));
            assert_eq!(core.heap.anchor_contexts(), 33);

            let mut vars = vec![a_val; 96];
            vars.push(b_val);
            let Ok(Some(chain)) = core.heap.extend_chain(grown_id, &vars) else {
                check_err = Some(String::from("recovery extend_chain failed"));
                return;
            };
            let Ok(scope) = core.heap.chain_scope(0, chain, 0) else {
                check_err = Some(String::from("recovery chain_scope failed"));
                return;
            };
            assert!(core.heap.close(Shape::Lam, bvar_128, &scope).is_ok());
            assert_eq!(core.heap.anchor_contexts(), 0);
        })
        .map_err(|err| format!("{err:?}"))?;
    check_err.map_or(Ok(()), Err)
}

#[test]
fn anchor_cap_bounded_by_id_limit_and_zero_at_limit() -> Made<()> {
    let id_limit = (1_u32 << 31) - 1;
    assert_eq!(Heap::anchor_cap_for_test(id_limit), 0);
    assert_eq!(Heap::anchor_cap_for_test(u32::MAX), 0);
    assert_eq!(Heap::anchor_cap_for_test(id_limit - 1), 1);
    assert_eq!(Heap::anchor_cap_for_test(id_limit - 5), 5);
    assert_eq!(Heap::anchor_cap_for_test(20_000), 1 << 16);

    let script = pure_let_deep_script()?;
    let limits = crate::limits::Limits {
        max_steps: 20_000_000,
        max_depth: 1 << 14,
        max_nodes: 20_000,
    };
    let mut session = open_and_run(
        &script,
        Setup {
            limits,
            ..Setup::PLAIN
        },
    )?;
    let mut check_err: Option<String> = None;
    session
        .checker
        .inside(&mut session.own.store, |core| {
            core.reset();
            core.heap.clear();
            core.heap.set_max_nodes_for_test(id_limit);
            assert_eq!(core.heap.anchor_context_cap(), 0);
            let Ok((_, a_val)) = lookup_const(core, "A") else {
                check_err = Some(String::from("lookup A failed"));
                return;
            };
            let Ok(bvar_128) = core.make(Node::BVar(128)) else {
                check_err = Some(String::from("bvar_128 failed"));
                return;
            };
            assert_eq!(core.heap.extend_chain(0, &[a_val]), Ok(None));
            assert_eq!(core.heap.anchor_contexts(), 0);
            assert_eq!(core.heap.contexts_len(), 1);
            let Ok(mut frame) = core.heap.root_frame(0) else {
                check_err = Some(String::from("root_frame failed"));
                return;
            };
            for _ in 0..129 {
                if let Err(err) = core.heap.grow(&mut frame, a_val) {
                    check_err = Some(format!("grow failed: {err:?}"));
                    return;
                }
            }
            assert!(core.heap.close(Shape::Lam, bvar_128, frame.scope()).is_ok());
            assert_eq!(core.heap.anchor_contexts(), 0);
            assert!(core.heap.contexts_len() > 1);
        })
        .map_err(|err| format!("{err:?}"))?;
    check_err.map_or(Ok(()), Err)?;

    let source = super::super::source::Source::new(1024);
    let mut shared = Heap::new(&source, u32::MAX, true, true);
    let mut unshared = Heap::new(&source, u32::MAX, true, false);
    assert_eq!(shared.anchor_context_cap(), 0);
    assert_eq!(unshared.anchor_context_cap(), 0);
    let s_ty = shared
        .make(Cell::Sort(LevelId(0)))
        .map_err(|e| format!("{e:?}"))?;
    let u_ty = unshared
        .make(Cell::Sort(LevelId(0)))
        .map_err(|e| format!("{e:?}"))?;
    let s1 = shared.local(0, s_ty).map_err(|e| format!("{e:?}"))?;
    let s2 = shared.local(0, s_ty).map_err(|e| format!("{e:?}"))?;
    let u1 = unshared.local(0, u_ty).map_err(|e| format!("{e:?}"))?;
    let u2 = unshared.local(0, u_ty).map_err(|e| format!("{e:?}"))?;
    assert_eq!(s1, s2);
    assert_ne!(u1, u2);
    Ok(())
}

struct Lookup<'c, 'a> {
    core: &'c mut Core<'a>,
    hit: bool,
    evaluations: usize,
    checks: usize,
}

impl<'a> ProjHost<'a> for Lookup<'_, 'a> {
    fn heap_and_args(&mut self) -> (&mut Heap<'a>, &mut Vec<Val>) {
        self.core.heap_and_args()
    }
    fn heap_ref(&self) -> &Heap<'a> {
        self.core.heap_ref()
    }
    fn tick_op(&mut self, op: TickOp) -> Res<()> {
        self.core.tick_op(op)
    }
    fn val_op(&mut self, op: ValOp<'_>) -> Res<Val> {
        if self.hit {
            match op {
                ValOp::Eval(..) => self.evaluations = self.evaluations.saturating_add(1),
                ValOp::IsProp(_) => self.checks = self.checks.saturating_add(1),
                _ => {}
            }
        }
        self.core.val_op(op)
    }
    fn uses_bound_val(&self, at: Val) -> bool {
        self.core.uses_bound_val(at)
    }
    fn ind_meta(&self, found: NameId, name: NameId) -> Option<ProjIndMeta> {
        self.core.ind_meta(found, name)
    }
    fn cache_take(&mut self, key: u64) -> ProjSlot {
        let slot = self.core.cache_take(key);
        self.hit = matches!(slot, ProjSlot::Hit(_));
        slot
    }
}

fn check_cached_refusal(
    core: &mut Core<'_>,
    width: usize,
    failed: u32,
    warm: &mut Option<u64>,
) -> Res<()> {
    core.reset();
    let (name, _) = lookup_const(core, "BadPrefix")?;
    let (_, subject) = lookup_const(core, "s0")?;
    let ty = core.infer(subject)?;
    let fail = |idx| Err(Fail::Projection(name, idx).into());
    let last = failed.saturating_add(2);
    assert_eq!(core.projected_type(name, last, subject, ty), fail(last));
    let next = failed.saturating_add(1);
    for idx in (next..u32::try_from(width).map_err(|_| Fail::Invalid)?).chain([failed, next]) {
        let before = core.steps;
        core.fault = idx;
        let mut lookup = Lookup {
            core,
            hit: false,
            evaluations: 0,
            checks: 0,
        };
        assert_eq!(
            projected_type_entry(&mut lookup, name, idx, subject, ty),
            fail(idx)
        );
        assert!(lookup.hit);
        let cost = lookup.core.steps.checked_sub(before).ok_or(Fail::Invalid)?;
        let work = (lookup.evaluations, lookup.checks);
        if idx == failed {
            assert_eq!(work, (1, 1));
        } else {
            assert_eq!(work, (0, 0), "width {width}, field {idx}, steps {cost}");
            assert_eq!(
                cost,
                *warm.get_or_insert(cost),
                "width {width}, field {idx}"
            );
        }
    }
    Ok(())
}

#[test]
fn replay_invariant_cached_strict_failure_matches_warm_lookup_without_rechecking() -> Made<()> {
    let mut warm = None;
    for width in [4_usize, 8, 16, 32] {
        for failed in [1_u32, 3, 5]
            .into_iter()
            .filter(|f| index(*f).saturating_add(2) < width)
        {
            let mut fields = vec![String::from("HP"); index(failed)];
            fields.extend([
                String::from("(-> (HQ f0) A)"),
                String::from("(HQ f0)"),
                format!("(QP (f{failed} f{}))", failed.saturating_add(1)),
            ]);
            fields.resize(width, String::from("HP"));
            let script = struct_script_ex(&StructSpec {
                name: "BadPrefix",
                universe_params: "",
                param_binders: &[],
                field_tys: &fields,
                target: "Prop",
                large_elim: false,
                subject_args: "",
                v320: false,
                subject_count: 1,
            })?;
            let mut session = open_and_run(&script, Setup::PLAIN)?;
            let mut ran = Err(Fail::Invalid.into());
            session
                .checker
                .inside(&mut session.own.store, |core| {
                    ran = check_cached_refusal(core, width, failed, &mut warm);
                })
                .map_err(|e| format!("{e:?}"))?;
            ran.map_err(|e| format!("{e:?}"))?;
        }
    }
    Ok(())
}
