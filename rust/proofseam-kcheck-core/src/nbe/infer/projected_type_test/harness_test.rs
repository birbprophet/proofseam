use alloc::collections::BTreeSet;
use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;
use core::fmt::Write as _;

use super::super::super::constant::{Kind, Traits};
use super::super::super::fail::{Code, Fail, Res};
use super::super::super::model::script::{LIMITS, Made, Script, Session, Setup};
use super::super::super::state::{Core, Mode};
use super::super::super::table::index;
use super::super::super::term::{Node, TermId};
use super::super::super::value::{Cell, Val};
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

pub(super) fn lookup_const(core: &mut Core<'_>, name: &str) -> Result<(NameId, Val), Code> {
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

fn uses(core: &Core<'_>, term: TermId, idx: u32, seen: &mut BTreeSet<(TermId, u32)>) -> bool {
    if !seen.insert((term, idx)) {
        return false;
    }
    let inner = idx.saturating_add(1);
    match core.node(term) {
        Node::BVar(own) => own == idx,
        Node::App(a, b, _) => uses(core, a, idx, seen) || uses(core, b, idx, seen),
        Node::Lam(a, b, _) | Node::Pi(a, b, _) => {
            uses(core, a, idx, seen) || uses(core, b, inner, seen)
        }
        Node::Let(a, b, c) => {
            uses(core, a, idx, seen) || uses(core, b, idx, seen) || uses(core, c, inner, seen)
        }
        Node::Proj { value, .. } => uses(core, value, idx, seen),
        _ => false,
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
                    if captured == Val::NONE || !uses(core, term, idx, &mut BTreeSet::new()) {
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

pub(super) struct StructSpec<'a> {
    pub(super) name: &'a str,
    pub(super) universe_params: &'a str,
    pub(super) param_binders: &'a [(String, String)],
    pub(super) field_tys: &'a [String],
    pub(super) target: &'a str,
    pub(super) large_elim: bool,
    pub(super) subject_args: &'a str,
    pub(super) v320: bool,
    pub(super) subject_count: usize,
}

pub(super) fn apply_v320_flags(script: &mut Script, has_projections: bool, large_elim: bool) {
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

pub(super) fn struct_script_ex(spec: &StructSpec<'_>) -> Made<Script> {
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

pub(super) fn open_and_run(script: &Script, setup: Setup) -> Made<Session> {
    let mut session = Session::open(script, setup).map_err(|err| format!("{err:?}"))?;
    session.run(script).map_err(|err| format!("{err:?}"))?;
    Ok(session)
}

pub(super) type ProbeOut = (Result<String, Code>, u64, usize, usize, u32);

pub(super) fn run_sequence(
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

pub(super) fn run_sequence_with_after(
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

pub(super) fn assert_seq_parity(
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

pub(super) fn probe_proj_held(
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

pub(super) fn pure_let_deep_script() -> Made<Script> {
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
