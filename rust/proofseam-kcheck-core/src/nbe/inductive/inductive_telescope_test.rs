use alloc::collections::{BTreeMap, BTreeSet};
use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;
use core::fmt::Write as _;

use super::super::fail::{Code, Fail, Res};
use super::super::model::script::{LIMITS, Made, Script, Session, Setup};
use super::super::state::Core;
use super::super::term::{Node, TermId};
use super::super::value::{Cell, Scope, Shape};
use super::super::words::Word;
use super::{
    Reason, binder, call_telescope, call_telescope_val, case_telescope, fvar_val, mentions_cached,
    telescope_term, telescope_val,
};
use crate::level::NameId;
use crate::limits::Limits;

fn inst_at_ref(
    core: &mut Core<'_>,
    term: TermId,
    value: Option<TermId>,
    root: u32,
    depth: u32,
) -> Res<TermId> {
    let info = *core.heap.terms.get(term);
    if (value.is_none() || core.heap.terms.range(term, &info) <= depth)
        && (root == 0 || info.params() == 0)
    {
        return Ok(term);
    }
    let next = depth.checked_add(1).ok_or(Fail::Nodes)?;
    let keep = !term.is_base();
    match info.node {
        Node::BVar(idx) if idx < depth => Ok(term),
        Node::BVar(idx) if idx == depth => value.ok_or_else(|| Fail::Invalid.into()),
        Node::BVar(idx) => core.make(Node::BVar(idx.checked_sub(1).ok_or(Fail::Invalid)?)),
        Node::App(f, x) => {
            let f2 = inst_at_ref(core, f, value, root, depth)?;
            let x2 = inst_at_ref(core, x, value, root, depth)?;
            if keep && f2 == f && x2 == x {
                Ok(term)
            } else {
                core.heap.terms.app(f2, x2)
            }
        }
        Node::Proj {
            name,
            idx,
            value: inner,
        } => {
            let inner2 = inst_at_ref(core, inner, value, root, depth)?;
            if keep && inner2 == inner {
                Ok(term)
            } else {
                core.make(Node::Proj {
                    name,
                    idx,
                    value: inner2,
                })
            }
        }
        Node::Lam(ty, body) => {
            let ty2 = inst_at_ref(core, ty, value, root, depth)?;
            let body2 = inst_at_ref(core, body, value, root, next)?;
            if keep && ty2 == ty && body2 == body {
                Ok(term)
            } else {
                core.make(Node::Lam(ty2, body2))
            }
        }
        Node::Pi(ty, body) => {
            let ty2 = inst_at_ref(core, ty, value, root, depth)?;
            let body2 = inst_at_ref(core, body, value, root, next)?;
            if keep && ty2 == ty && body2 == body {
                Ok(term)
            } else {
                core.make(Node::Pi(ty2, body2))
            }
        }
        Node::Let(ty, bound, body) => {
            let ty2 = inst_at_ref(core, ty, value, root, depth)?;
            let bound2 = inst_at_ref(core, bound, value, root, depth)?;
            let body2 = inst_at_ref(core, body, value, root, next)?;
            if keep && ty2 == ty && bound2 == bound && body2 == body {
                Ok(term)
            } else {
                core.make(Node::Let(ty2, bound2, body2))
            }
        }
        Node::Sort(level) => {
            let level2 = core.level_at(level, root)?;
            if keep && level2 == level {
                Ok(term)
            } else {
                core.make(Node::Sort(level2))
            }
        }
        Node::Const { name, levels } => {
            let levels2 = core.list_at(levels, root)?;
            if keep && levels2 == levels {
                Ok(term)
            } else {
                core.make(Node::Const {
                    name,
                    levels: levels2,
                })
            }
        }
        node => {
            if keep {
                Ok(term)
            } else {
                core.make(node)
            }
        }
    }
}

fn telescope_ref(core: &mut Core<'_>, mut ty: TermId, arity: u32) -> Res<(Vec<TermId>, TermId)> {
    let mut vars = Vec::new();
    for _ in 0..arity {
        core.tick()?;
        ty = core.reduce(ty)?;
        let Node::Pi(domain, body) = core.node(ty) else {
            return Err(Fail::Inductive(Reason::TruncatedTelescope).into());
        };
        let var = binder(core, domain)?;
        vars.push(var);
        ty = inst_at_ref(core, body, Some(var), 0, 0)?;
    }
    Ok((vars, core.reduce(ty)?))
}

fn case_ref_ty(
    core: &mut Core<'_>,
    mut ty: TermId,
    params: &[TermId],
    fields: u32,
) -> Res<(Vec<TermId>, TermId)> {
    for &param in params {
        let pi = core.reduce(ty)?;
        let Node::Pi(domain, body) = core.node(pi) else {
            return Err(Fail::Inductive(Reason::ConstructorMissingParameter).into());
        };
        let expected = core.type_of(param)?;
        if !core.equal(domain, expected)? {
            return Err(Fail::Inductive(Reason::ConstructorParameterTypeMismatch).into());
        }
        ty = inst_at_ref(core, body, Some(param), 0, 0)?;
    }
    telescope_ref(core, ty, fields)
}

fn call_ref(core: &mut Core<'_>, domain: TermId, pending: &[NameId]) -> Res<(Vec<TermId>, TermId)> {
    let mut binders = Vec::new();
    let mut ty = core.reduce(domain)?;
    while let Node::Pi(dom, body) = core.node(ty) {
        if mentions_cached(core, dom, pending, &mut BTreeMap::new())? {
            return Err(Fail::Inductive(Reason::NonPositiveOccurrenceInDomainOrIndex).into());
        }
        let var = binder(core, dom)?;
        binders.push(var);
        let next = inst_at_ref(core, body, Some(var), 0, 0)?;
        ty = core.reduce(next)?;
    }
    Ok((binders, ty))
}

fn base_script() -> Made<Script> {
    Script::parse(
        "(axiom A () Type)\n\
         (axiom P () (-> A Type))\n\
         (axiom B () Type)\n\
         (axiom defaultA () A)\n\
         (def outParam (u) (! (a (S u)) (S u)) (\\ (a (S u)) a))\n\
         (def semiOutParam (u) (! (a (S u)) (S u)) (\\ (a (S u)) a))\n\
         (def optParam (u) (! (a (S u)) (v a) (S u)) (\\ (a (S u)) (v a) a))\n\
         (def autoParam (u) (! (a (S u)) (t A) (S u)) (\\ (a (S u)) (t A) a))\n\
         (def outId (u) (-> (S u) (S u)) (\\ (a (S u)) a))\n\
         (def piAlias () (-> Type Type) (\\ (x Type) (! (y x) x)))\n\
         (def midAlias () (-> A (S 2)) (\\ (x A) (! (y (P x)) (z (P x)) Type)))\n\
         (def callAlias () (-> Type Type) (\\ (x Type) (! (y A) (P y))))\n\
         (axiom badTarget () A)\n",
    )
}

fn mk_const(core: &mut Core<'_>, name: &str) -> Res<(NameId, TermId)> {
    let id = core.names.lookup(name).ok_or(Fail::Invalid)?;
    let term = core.make(Node::Const {
        name: id,
        levels: 0,
    })?;
    Ok((id, term))
}

fn mk_dep_pi(
    core: &mut Core<'_>,
    count: usize,
    with_wrappers: bool,
    with_let: bool,
    tail: TermId,
) -> Res<TermId> {
    let (_, a_term) = mk_const(core, "A")?;
    let (_, p_term) = mk_const(core, "P")?;
    let (_, def_a) = mk_const(core, "defaultA")?;
    let (opt_id, _) = mk_const(core, "optParam")?;
    let (auto_id, _) = mk_const(core, "autoParam")?;
    let (output_id, _) = mk_const(core, "outParam")?;
    let (semi_id, _) = mk_const(core, "semiOutParam")?;
    let sort1 = core.levels.succ(core.levels.zero()).ok_or(Fail::Nodes)?;
    let sort1_term = core.make(Node::Sort(sort1))?;
    let one_list = core.heap.terms.level_list(&[sort1])?;
    let opt_c = core.make(Node::Const {
        name: opt_id,
        levels: one_list,
    })?;
    let auto_c = core.make(Node::Const {
        name: auto_id,
        levels: one_list,
    })?;
    let output_c = core.make(Node::Const {
        name: output_id,
        levels: one_list,
    })?;
    let semi_c = core.make(Node::Const {
        name: semi_id,
        levels: one_list,
    })?;
    let mut doms = Vec::with_capacity(count);
    for idx in 0..count {
        let mut dom = if idx == 0 {
            a_term
        } else {
            let bv = core.make(Node::BVar(
                u32::try_from(idx.saturating_sub(1)).map_err(|_| Fail::Nodes)?,
            ))?;
            let p_bv = core.app(p_term, bv)?;
            if with_let && idx % 5 == 0 {
                let bv0 = core.make(Node::BVar(0))?;
                core.make(Node::Let(sort1_term, p_bv, bv0))?
            } else {
                p_bv
            }
        };
        if with_wrappers && idx == 0 {
            dom = core.apps(opt_c, &[dom, def_a])?;
        } else if with_wrappers && idx % 7 == 1 {
            dom = core.app(output_c, dom)?;
        } else if with_wrappers && idx % 7 == 2 {
            dom = core.app(semi_c, dom)?;
        } else if with_wrappers && idx % 7 == 3 {
            dom = core.apps(auto_c, &[dom, def_a])?;
        }
        doms.push(dom);
    }
    let mut ty = tail;
    for &dom in doms.iter().rev() {
        ty = core.make(Node::Pi(dom, ty))?;
    }
    Ok(ty)
}

fn format_term(core: &Core<'_>, term: TermId, out: &mut String, seen: &mut BTreeSet<TermId>) {
    match core.node(term) {
        Node::BVar(idx) => {
            let _ = write!(out, "#{idx}");
        }
        Node::FVar { id, .. } => match core.var_types.get(&id).copied() {
            Some(ty) if seen.insert(ty) => {
                out.push_str("(fv:");
                format_term(core, ty, out, seen);
                out.push(')');
                seen.remove(&ty);
            }
            _ => {
                let _ = write!(out, "(fv#{id})");
            }
        },
        Node::Sort(lvl) => {
            let _ = write!(out, "(S {})", lvl.0);
        }
        Node::Const { name, levels } => {
            let _ = write!(out, "({}@{levels})", core.names.get(name).unwrap_or("?"));
        }
        Node::App(f, x) => {
            out.push('(');
            format_term(core, f, out, seen);
            out.push(' ');
            format_term(core, x, out, seen);
            out.push(')');
        }
        Node::Lam(ty, body) => {
            out.push_str("(\\ ");
            format_term(core, ty, out, seen);
            out.push(' ');
            format_term(core, body, out, seen);
            out.push(')');
        }
        Node::Pi(ty, body) => {
            out.push_str("(! ");
            format_term(core, ty, out, seen);
            out.push(' ');
            format_term(core, body, out, seen);
            out.push(')');
        }
        Node::Let(ty, val, body) => {
            out.push_str("(let ");
            format_term(core, ty, out, seen);
            out.push(' ');
            format_term(core, val, out, seen);
            out.push(' ');
            format_term(core, body, out, seen);
            out.push(')');
        }
        Node::Nat(id) => {
            let _ = write!(out, "(nat {id})");
        }
        Node::Str(id) => {
            let _ = write!(out, "(str {id})");
        }
        Node::Bytes(id) => {
            let _ = write!(out, "(bytes {id})");
        }
        Node::Proj { name, idx, value } => {
            let _ = write!(out, "(. {} {idx} ", core.names.get(name).unwrap_or("?"));
            format_term(core, value, out, seen);
            out.push(')');
        }
    }
}

fn describe_telescope(core: &Core<'_>, vars: &[TermId], tail: TermId) -> Res<Vec<String>> {
    let mut parts = Vec::with_capacity(vars.len().saturating_add(1));
    for &var in vars {
        let ty = core.var_type(var)?;
        let mut s = String::new();
        format_term(core, ty, &mut s, &mut BTreeSet::new());
        parts.push(s);
    }
    let mut s = String::new();
    format_term(core, tail, &mut s, &mut BTreeSet::new());
    parts.push(s);
    Ok(parts)
}

#[test]
fn differential_telescope_and_call_match_eager_reference_past_deep() -> Made<()> {
    let script = base_script()?;
    for count in [16_usize, 127, 128, 129, 256, 512] {
        let mut fast = Session::open(&script, Setup::PLAIN).map_err(|err| format!("{err:?}"))?;
        let mut slow = Session::open(&script, Setup::PLAIN).map_err(|err| format!("{err:?}"))?;
        fast.run(&script).map_err(|err| format!("{err:?}"))?;
        slow.run(&script).map_err(|err| format!("{err:?}"))?;

        let mut fast_desc = Vec::new();
        let mut slow_desc = Vec::new();
        let mut fast_call = Vec::new();
        let mut slow_call = Vec::new();
        let mut vars_after = (0_usize, 0_usize);
        let arity = u32::try_from(count).map_err(|_| String::from("arity overflow"))?;

        let run_fast: Made<()> = (|| {
            let mut err = None;
            fast.checker
                .inside(&mut fast.own.store, |core| {
                    let res: Res<()> = (|| {
                        core.reset();
                        let (_, p_term) = mk_const(core, "P")?;
                        let (b_id, _) = mk_const(core, "B")?;
                        let bv0 = core.make(Node::BVar(
                            u32::try_from(count.saturating_sub(1)).map_err(|_| Fail::Nodes)?,
                        ))?;
                        let tail = core.app(p_term, bv0)?;
                        let ty = mk_dep_pi(core, count, true, true, tail)?;
                        let (vars, ret) = telescope_term(core, ty, 0, &[], arity)?;
                        assert_eq!(core.heap.vars_len(), 0);
                        fast_desc = describe_telescope(core, &vars, ret)?;
                        let (case_vars, case_ret) = case_telescope(core, ty, 0, &vars, 0)?;
                        assert_eq!(core.heap.vars_len(), 0);
                        let mut case_desc = describe_telescope(core, &case_vars, case_ret)?;
                        fast_desc.append(&mut case_desc);
                        let (call_vars, call_ret) =
                            call_telescope(core, ty, &[b_id], &mut BTreeMap::new())?;
                        assert_eq!(core.heap.vars_len(), 0);
                        fast_call = describe_telescope(core, &call_vars, call_ret)?;
                        vars_after.0 = core.heap.vars_len();
                        Ok(())
                    })();
                    err = res.err();
                })
                .map_err(|e| format!("{e:?}"))?;
            err.map_or(Ok(()), |code| Err(format!("fast count={count}: {code:?}")))
        })();
        run_fast?;

        let run_slow: Made<()> = (|| {
            let mut err = None;
            slow.checker
                .inside(&mut slow.own.store, |core| {
                    let res: Res<()> = (|| {
                        core.reset();
                        let (_, p_term) = mk_const(core, "P")?;
                        let (b_id, _) = mk_const(core, "B")?;
                        let bv0 = core.make(Node::BVar(
                            u32::try_from(count.saturating_sub(1)).map_err(|_| Fail::Nodes)?,
                        ))?;
                        let tail = core.app(p_term, bv0)?;
                        let ty = mk_dep_pi(core, count, true, true, tail)?;
                        let (vars, ret) = telescope_ref(core, ty, arity)?;
                        slow_desc = describe_telescope(core, &vars, ret)?;
                        let (case_vars, case_ret) = case_ref_ty(core, ty, &vars, 0)?;
                        let mut case_desc = describe_telescope(core, &case_vars, case_ret)?;
                        slow_desc.append(&mut case_desc);
                        let (call_vars, call_ret) = call_ref(core, ty, &[b_id])?;
                        slow_call = describe_telescope(core, &call_vars, call_ret)?;
                        vars_after.1 = core.heap.vars_len();
                        Ok(())
                    })();
                    err = res.err();
                })
                .map_err(|e| format!("{e:?}"))?;
            err.map_or(Ok(()), |code| Err(format!("slow count={count}: {code:?}")))
        })();
        run_slow?;

        assert_eq!(vars_after, (0, 0), "vars leak count={count}");
        assert_eq!(fast_desc.len(), count.saturating_add(2), "count={count}");
        assert_eq!(
            fast_desc.len(),
            slow_desc.len(),
            "len mismatch count={count}"
        );
        assert_eq!(
            fast_call.len(),
            slow_call.len(),
            "call len mismatch count={count}"
        );
        assert_eq!(
            fast_desc.last(),
            slow_desc.last(),
            "tail mismatch count={count}"
        );
        for (idx, (f, s)) in fast_desc.iter().zip(&slow_desc).enumerate() {
            assert_eq!(f, s, "binder {idx} mismatch count={count}");
        }
        for (idx, (f, s)) in fast_call.iter().zip(&slow_call).enumerate() {
            assert_eq!(f, s, "call binder {idx} mismatch count={count}");
        }
    }
    Ok(())
}

#[test]
fn reduced_pi_and_pi_of_fallbacks_preserve_exact_semantics() -> Made<()> {
    let script = base_script()?;
    let mut session = Session::open(&script, Setup::PLAIN).map_err(|err| format!("{err:?}"))?;
    session.run(&script).map_err(|err| format!("{err:?}"))?;
    let mut out = Ok(());
    session
        .checker
        .inside(&mut session.own.store, |core| {
            let res: Res<()> = (|| {
                core.reset();
                let (_, a_term) = mk_const(core, "A")?;
                let (_, p_term) = mk_const(core, "P")?;
                let (_, alias_term) = mk_const(core, "midAlias")?;
                let (b_id, b_term) = mk_const(core, "B")?;
                let (_, call_alias) = mk_const(core, "callAlias")?;

                let bv0 = core.make(Node::BVar(0))?;
                let mid_app = core.app(alias_term, bv0)?;
                let ty = core.make(Node::Pi(a_term, mid_app))?;
                let (vars, ret) = telescope_term(core, ty, 0, &[], 3)?;
                assert_eq!(core.heap.vars_len(), 0);
                assert_eq!(vars.len(), 3);
                let sort1 = core.levels.succ(core.levels.zero()).ok_or(Fail::Nodes)?;
                assert_eq!(core.node(ret), Node::Sort(sort1));
                let v0 = *vars.first().ok_or(Fail::Invalid)?;
                let expected_v1 = core.app(p_term, v0)?;
                assert_eq!(
                    core.var_type(*vars.get(1).ok_or(Fail::Invalid)?),
                    Ok(expected_v1)
                );
                assert_eq!(
                    core.var_type(*vars.get(2).ok_or(Fail::Invalid)?),
                    Ok(expected_v1)
                );

                let call_tail = core.app(call_alias, a_term)?;
                let call_ty = core.make(Node::Pi(a_term, call_tail))?;
                let (call_vars, call_ret) =
                    call_telescope(core, call_ty, &[b_id], &mut BTreeMap::new())?;
                assert_eq!(core.heap.vars_len(), 0);
                assert_eq!(call_vars.len(), 2);
                let c1 = *call_vars.get(1).ok_or(Fail::Invalid)?;
                assert_eq!(call_ret, core.app(p_term, c1)?);

                let sort1_term = core.make(Node::Sort(sort1))?;
                let lam_body = core.make(Node::Lam(a_term, b_term))?;
                let lam_outer = core.make(Node::Lam(a_term, lam_body))?;
                let lam_val = core.eval(lam_outer, &Scope::empty())?;
                let pi_of = core.heap.make(Cell::PiOf(lam_val))?;
                let (pi_vars, pi_ret) = telescope_val(core, pi_of, Vec::new(), 2)?;
                assert_eq!(core.heap.vars_len(), 0);
                assert_eq!(pi_vars.len(), 2);
                assert_eq!(
                    core.var_type(*pi_vars.first().ok_or(Fail::Invalid)?),
                    Ok(a_term)
                );
                assert_eq!(
                    core.var_type(*pi_vars.get(1).ok_or(Fail::Invalid)?),
                    Ok(a_term)
                );
                assert_eq!(pi_ret, sort1_term);

                let (c_vars, c_ret) =
                    call_telescope_val(core, pi_of, Vec::new(), &[b_id], &mut BTreeMap::new())?;
                assert_eq!(core.heap.vars_len(), 0);
                assert_eq!(c_vars.len(), 2);
                assert_eq!(c_ret, sort1_term);

                let _ = core.heap.cell(lam_val);
                let lam_closed = core.heap.close(Shape::Lam, lam_outer, &Scope::empty())?;
                assert_eq!(lam_closed, lam_val);
                Ok(())
            })();
            out = res;
        })
        .map_err(|e| format!("{e:?}"))?;
    out.map_err(|code| format!("{code:?}"))
}

fn assert_negative_controls(core: &mut Core<'_>) -> Res<()> {
    core.reset();
    let (_, a_term) = mk_const(core, "A")?;
    let (_, p_term) = mk_const(core, "P")?;
    let (b_id, b_term) = mk_const(core, "B")?;
    let (_, bad_target) = mk_const(core, "badTarget")?;
    let sort1 = core.levels.succ(core.levels.zero()).ok_or(Fail::Nodes)?;
    let sort1_term = core.make(Node::Sort(sort1))?;

    let dead_let = core.make(Node::Let(sort1_term, b_term, a_term))?;
    let call_ty = core.make(Node::Pi(dead_let, b_term))?;
    let before = core.heap.vars_len();
    assert_eq!(
        call_telescope(core, call_ty, &[b_id], &mut BTreeMap::new()),
        Err(Code::from(Fail::Inductive(
            Reason::NonPositiveOccurrenceInDomainOrIndex
        )))
    );
    assert_eq!(core.heap.vars_len(), before);

    let short_ty = mk_dep_pi(core, 4, false, false, sort1_term)?;
    assert_eq!(
        telescope_term(core, short_ty, 0, &[], 5),
        Err(Code::from(Fail::Inductive(Reason::TruncatedTelescope)))
    );
    assert_eq!(core.heap.vars_len(), before);

    let (_, alias_term) = mk_const(core, "piAlias")?;
    let alias_app = core.app(alias_term, a_term)?;
    assert_eq!(
        telescope_term(core, alias_app, 0, &[], 2),
        Err(Code::from(Fail::Inductive(Reason::TruncatedTelescope)))
    );
    assert_eq!(core.heap.vars_len(), before);

    let (vars, _) = telescope_term(core, short_ty, 0, &[], 4)?;
    assert_eq!(
        case_telescope(core, a_term, 0, &vars, 0),
        Err(Code::from(Fail::Inductive(
            Reason::ConstructorMissingParameter
        )))
    );
    assert_eq!(core.heap.vars_len(), before);
    assert_eq!(
        case_telescope(core, alias_app, 0, &vars, 0),
        Err(Code::from(Fail::Inductive(
            Reason::ConstructorMissingParameter
        )))
    );
    assert_eq!(core.heap.vars_len(), before);

    assert_deep_negative_controls(core, a_term, p_term, b_id, b_term, bad_target, sort1_term)
}

fn assert_deep_negative_controls(
    core: &mut Core<'_>,
    a_term: TermId,
    p_term: TermId,
    b_id: NameId,
    b_term: TermId,
    bad_target: TermId,
    sort1_term: TermId,
) -> Res<()> {
    let before = core.heap.vars_len();
    let deep = 140_usize;
    let good_ty = mk_dep_pi(core, deep, false, false, sort1_term)?;
    let (deep_vars, _) = telescope_term(
        core,
        good_ty,
        0,
        &[],
        u32::try_from(deep).map_err(|_| Fail::Nodes)?,
    )?;
    let mut bad_params = deep_vars;
    let target_idx = bad_params.len().saturating_sub(1);
    *bad_params.get_mut(target_idx).ok_or(Fail::Invalid)? = bad_target;
    assert_eq!(
        case_telescope(core, good_ty, 0, &bad_params, 0),
        Err(Code::from(Fail::Inductive(
            Reason::ConstructorParameterTypeMismatch
        )))
    );
    assert_eq!(core.heap.vars_len(), before);

    let mut doms = Vec::with_capacity(deep);
    for idx in 0..deep {
        if idx == deep.saturating_sub(5) {
            doms.push(b_term);
        } else if idx == 0 {
            doms.push(a_term);
        } else {
            let bv0 = core.make(Node::BVar(
                u32::try_from(idx.saturating_sub(1)).map_err(|_| Fail::Nodes)?,
            ))?;
            doms.push(core.app(p_term, bv0)?);
        }
    }
    let mut neg_deep = b_term;
    for &d in doms.iter().rev() {
        neg_deep = core.make(Node::Pi(d, neg_deep))?;
    }
    assert_eq!(
        call_telescope(core, neg_deep, &[b_id], &mut BTreeMap::new()),
        Err(Code::from(Fail::Inductive(
            Reason::NonPositiveOccurrenceInDomainOrIndex
        )))
    );
    assert_eq!(core.heap.vars_len(), before);
    let _ = fvar_val(core, *deep_vars_first(&bad_params)?)?;
    Ok(())
}

#[test]
fn dead_let_mention_and_negative_controls_report_exact_reasons() -> Made<()> {
    let script = base_script()?;
    let mut session = Session::open(&script, Setup::PLAIN).map_err(|err| format!("{err:?}"))?;
    session.run(&script).map_err(|err| format!("{err:?}"))?;
    let mut out = Ok(());
    session
        .checker
        .inside(&mut session.own.store, |core| {
            out = assert_negative_controls(core);
        })
        .map_err(|e| format!("{e:?}"))?;
    out.map_err(|code| format!("{code:?}"))
}

fn deep_vars_first(vars: &[TermId]) -> Res<&TermId> {
    vars.first().ok_or_else(|| Fail::Invalid.into())
}

fn measure_step_budget(script: &Script, count: usize, arity: u32, label: &str) -> Made<u64> {
    let mut measure = Session::open(script, Setup::PLAIN).map_err(|err| format!("{err:?}"))?;
    measure.run(script).map_err(|err| format!("{err:?}"))?;
    let mut steps = 0_u64;
    let mut err = None;
    measure
        .checker
        .inside(&mut measure.own.store, |core| {
            let res: Res<()> = (|| {
                core.reset();
                let sort1 = core.levels.succ(core.levels.zero()).ok_or(Fail::Nodes)?;
                let sort1_term = core.make(Node::Sort(sort1))?;
                let ty = mk_dep_pi(core, count, false, false, sort1_term)?;
                let vars = if label == "case" {
                    telescope_term(core, ty, 0, &[], arity)?.0
                } else {
                    Vec::new()
                };
                let b_id = mk_const(core, "B")?.0;
                core.steps = 0;
                match label {
                    "tel" => {
                        let _ = telescope_term(core, ty, 0, &[], arity)?;
                    }
                    "case" => {
                        let _ = case_telescope(core, ty, 0, &vars, 0)?;
                    }
                    _ => {
                        let _ = call_telescope(core, ty, &[b_id], &mut BTreeMap::new())?;
                    }
                }
                steps = core.steps;
                assert_eq!(core.heap.vars_len(), 0);
                Ok(())
            })();
            err = res.err();
        })
        .map_err(|e| format!("{e:?}"))?;
    err.map_or(Ok(steps), |code| {
        Err(format!("measure {label} failed: {code:?}"))
    })
}

fn check_step_budget(
    script: &Script,
    count: usize,
    arity: u32,
    label: &str,
    budget: u64,
    target: u64,
) -> Made<()> {
    let mut session = Session::open(script, Setup::PLAIN).map_err(|err| format!("{err:?}"))?;
    session.run(script).map_err(|err| format!("{err:?}"))?;
    let mut check_err = None;
    session
        .checker
        .inside(&mut session.own.store, |core| {
            let res: Res<()> = (|| {
                core.reset();
                let sort1 = core.levels.succ(core.levels.zero()).ok_or(Fail::Nodes)?;
                let sort1_term = core.make(Node::Sort(sort1))?;
                let ty = mk_dep_pi(core, count, false, false, sort1_term)?;
                let vars = if label == "case" {
                    telescope_term(core, ty, 0, &[], arity)?.0
                } else {
                    Vec::new()
                };
                let b_id = mk_const(core, "B")?.0;
                core.limits.max_steps = budget;
                core.ceiling = budget;
                core.steps = 0;
                let before = core.heap.vars_len();
                let got = match label {
                    "tel" => telescope_term(core, ty, 0, &[], arity).map(|_| ()),
                    "case" => case_telescope(core, ty, 0, &vars, 0).map(|_| ()),
                    _ => call_telescope(core, ty, &[b_id], &mut BTreeMap::new()).map(|_| ()),
                };
                assert_eq!(
                    core.heap.vars_len(),
                    before,
                    "{label} vars leak budget={budget}"
                );
                if budget < target {
                    assert_eq!(
                        got.err(),
                        Some(Code::STEPS),
                        "{label} budget={budget} target={target}"
                    );
                } else {
                    assert_eq!(got, Ok(()), "{label} budget={budget} target={target}");
                }
                Ok(())
            })();
            check_err = res.err();
        })
        .map_err(|e| format!("{e:?}"))?;
    check_err.map_or(Ok(()), |code| {
        Err(format!("{label} budget={budget}: {code:?}"))
    })
}

#[test]
fn tight_max_steps_and_max_nodes_fail_closed_with_zero_vars_leak() -> Made<()> {
    let script = base_script()?;
    let count = 160_usize;
    let arity = u32::try_from(count).map_err(|_| String::from("overflow"))?;

    for label in ["tel", "case", "call"] {
        let target = measure_step_budget(&script, count, arity, label)?;
        for budget in [
            0_u64,
            1,
            16,
            target.wrapping_shr(2),
            target.wrapping_shr(1),
            target.saturating_sub(1),
            target,
        ] {
            check_step_budget(&script, count, arity, label, budget, target)?;
        }
    }

    let tight_nodes = Limits {
        max_steps: LIMITS.max_steps,
        max_depth: LIMITS.max_depth,
        max_nodes: 512,
    };
    let mut session = Session::open(
        &script,
        Setup {
            limits: tight_nodes,
            ..Setup::PLAIN
        },
    )
    .map_err(|err| format!("{err:?}"))?;
    let mut node_err = None;
    let _ = session.run(&script);
    let _ = session.checker.inside(&mut session.own.store, |core| {
        let res: Res<()> = (|| {
            core.reset();
            let sort1 = core.levels.succ(core.levels.zero()).ok_or(Fail::Nodes)?;
            let sort1_term = core.make(Node::Sort(sort1))?;
            if let Ok(ty) = mk_dep_pi(core, count, false, false, sort1_term) {
                let before = core.heap.vars_len();
                let got = telescope_term(core, ty, 0, &[], arity);
                assert_eq!(core.heap.vars_len(), before);
                assert_eq!(got.err(), Some(Code::from(Fail::Nodes)));
            }
            Ok(())
        })();
        node_err = res.err();
    });
    node_err.map_or(Ok(()), |code| Err(format!("node limit: {code:?}")))
}

fn ind_script(
    count: usize,
    with_let: bool,
    drop_let_in_rec: bool,
    bad_result: bool,
) -> Made<Script> {
    let mut text = String::from(
        "(axiom A () Type)\n\
         (axiom P () (-> A Type))\n",
    );
    let mut ind_binders = String::new();
    let mut app_args = String::new();
    for idx in 0..count {
        let dom = if idx == 0 {
            String::from("A")
        } else if with_let && idx == 1 {
            String::from("(let y Type (P p0) y)")
        } else {
            String::from("(P p0)")
        };
        let _ = write!(ind_binders, " (p{idx} {dom})");
        let _ = write!(app_args, " p{idx}");
    }
    let mut rec_binders = ind_binders.clone();
    if drop_let_in_rec {
        rec_binders = rec_binders.replace("(let y Type (P p0) y)", "(P p0)");
    }
    let mut ctor_res = format!("(I{app_args})");
    if bad_result && count >= 2 {
        ctor_res = ctor_res.replace("p1", "p0");
    }
    let _ = writeln!(
        text,
        "(data I () {count} 0 0 - (!{ind_binders} Type)\n\
         ((I.mk 0 (!{ind_binders} {ctor_res})))\n\
         ((I.rec (u) n 1 1 ({rec_binders} (m (-> (I{app_args}) (S u))) (h (m (I.mk{app_args}))))\n\
         (! (t (I{app_args})) (m t))\n\
         ((I.mk 0 h)))))"
    );
    Script::parse(&text)
}

#[test]
fn end_to_end_inductive_admit_matches_reference_and_rejects_bad_results() -> Made<()> {
    for count in [16_usize, 130] {
        let ok_script = ind_script(count, true, false, false)?;
        let mut session =
            Session::open(&ok_script, Setup::PLAIN).map_err(|err| format!("{err:?}"))?;
        session
            .run(&ok_script)
            .map_err(|err| format!("count={count}: {err:?}"))?;
    }

    let rec_mismatch = ind_script(4, true, true, false)?;
    let mut session =
        Session::open(&rec_mismatch, Setup::PLAIN).map_err(|err| format!("{err:?}"))?;
    let res = session.run(&rec_mismatch);
    assert!(
        res.is_err(),
        "expected RecursorSignatureMismatch when let is dropped"
    );

    let bad_ctor = ind_script(4, false, false, true)?;
    let mut session = Session::open(&bad_ctor, Setup::PLAIN).map_err(|err| format!("{err:?}"))?;
    let res = session.run(&bad_ctor);
    assert!(
        res.is_err(),
        "expected WrongConstructorResultOrNonuniformParameters"
    );

    let _ = (
        Word::OptParam,
        Word::AutoParam,
        Reason::InvalidIndexTelescope,
    );
    Ok(())
}

#[test]
fn huge_untrusted_arities_fail_closed_with_truncated_telescope() -> Made<()> {
    let script = base_script()?;
    let mut session = Session::open(&script, Setup::PLAIN).map_err(|err| format!("{err:?}"))?;
    session.run(&script).map_err(|err| format!("{err:?}"))?;
    let mut out = Ok(());
    session
        .checker
        .inside(&mut session.own.store, |core| {
            let res: Res<()> = (|| {
                core.reset();
                let sort1 = core.levels.succ(core.levels.zero()).ok_or(Fail::Nodes)?;
                let sort1_term = core.make(Node::Sort(sort1))?;
                let before = core.heap.vars_len();
                for arity in [u32::MAX, u32::MAX.saturating_sub(1), 1_u32 << 28] {
                    assert_eq!(
                        telescope_term(core, sort1_term, 0, &[], arity),
                        Err(Code::from(Fail::Inductive(Reason::TruncatedTelescope)))
                    );
                    assert_eq!(core.heap.vars_len(), before);
                    assert_eq!(
                        case_telescope(core, sort1_term, 0, &[], arity),
                        Err(Code::from(Fail::Inductive(Reason::TruncatedTelescope)))
                    );
                    assert_eq!(core.heap.vars_len(), before);
                }
                Ok(())
            })();
            out = res;
        })
        .map_err(|e| format!("{e:?}"))?;
    out.map_err(|code| format!("{code:?}"))?;

    for (num_params, num_indices, num_fields) in
        [(u32::MAX, 0_u32, 0_u32), (0, u32::MAX, 0), (0, 0, u32::MAX)]
    {
        let text = format!(
            "(data Huge () {num_params} {num_indices} 0 - Type\n\
             ((Huge.mk {num_fields} Huge))\n\
             ((Huge.rec (u) n 1 1 ((m (-> Huge (S u))) (h (m Huge.mk)))\n\
             (! (t Huge) (m t)) ((Huge.mk 0 h)))))"
        );
        let huge = Script::parse(&text)?;
        let mut s = Session::open(&huge, Setup::PLAIN).map_err(|err| format!("{err:?}"))?;
        let res = s.run(&huge);
        assert!(
            res.is_err(),
            "expected TruncatedTelescope for ({num_params}, {num_indices}, {num_fields})"
        );
    }
    Ok(())
}

fn format_single(core: &Core<'_>, term: TermId) -> String {
    let mut out = String::new();
    format_term(core, term, &mut out, &mut BTreeSet::new());
    out
}

fn check_syntactic_pi_tail(core: &mut Core<'_>, max_steps: u64) -> Res<()> {
    core.reset();
    let (_, a_term) = mk_const(core, "A")?;
    let (_, b_term) = mk_const(core, "B")?;
    let sort1 = core.levels.succ(core.levels.zero()).ok_or(Fail::Nodes)?;
    let sort1_term = core.make(Node::Sort(sort1))?;
    let let_dom = core.make(Node::Let(sort1_term, a_term, b_term))?;
    let pi_tail = core.make(Node::Pi(let_dom, sort1_term))?;
    let pi_after_one = core.make(Node::Pi(a_term, pi_tail))?;
    let bv0 = core.make(Node::BVar(0))?;
    let dep_let_dom = core.make(Node::Let(a_term, bv0, b_term))?;
    let dep_tail = core.make(Node::Pi(dep_let_dom, sort1_term))?;
    let dep_after_one = core.make(Node::Pi(a_term, dep_tail))?;

    let before = core.heap.vars_len();
    core.limits.max_steps = max_steps;
    core.ceiling = max_steps;
    core.steps = 0;
    let fast_zero = telescope_term(core, pi_tail, 0, &[], 0);
    assert_eq!(core.heap.vars_len(), before);
    core.steps = 0;
    let ref_zero = telescope_ref(core, pi_tail, 0);
    assert_eq!(core.heap.vars_len(), before);
    assert_eq!(fast_zero, ref_zero);
    let (_, fast_ret) = fast_zero?;
    assert_eq!(format_single(core, fast_ret), format_single(core, pi_tail));

    core.steps = 0;
    let fast_case = case_telescope(core, pi_tail, 0, &[], 0);
    assert_eq!(core.heap.vars_len(), before);
    core.steps = 0;
    let ref_case = case_ref_ty(core, pi_tail, &[], 0);
    assert_eq!(fast_case, ref_case);

    if max_steps > 100 {
        for ty in [pi_after_one, dep_after_one] {
            let (fv, fr) = telescope_term(core, ty, 0, &[], 1)?;
            assert_eq!(core.heap.vars_len(), before);
            let (rv, rr) = telescope_ref(core, ty, 1)?;
            assert_eq!(
                describe_telescope(core, &fv, fr)?,
                describe_telescope(core, &rv, rr)?
            );
            assert!(
                format_single(core, fr).starts_with("(! (let "),
                "expected syntactic let inside Pi tail: {}",
                format_single(core, fr)
            );
            let (cfv, cfr) = case_telescope(core, ty, 0, &fv, 0)?;
            assert_eq!(core.heap.vars_len(), before);
            let (crv, crr) = case_ref_ty(core, ty, &fv, 0)?;
            assert_eq!(
                describe_telescope(core, &cfv, cfr)?,
                describe_telescope(core, &crv, crr)?
            );
        }
    }
    Ok(())
}

#[test]
fn syntactic_pi_tail_and_tight_steps_match_reference_without_vars_leak() -> Made<()> {
    let script = base_script()?;
    for max_steps in [4_u64, LIMITS.max_steps] {
        let mut session = Session::open(&script, Setup::PLAIN).map_err(|err| format!("{err:?}"))?;
        session.run(&script).map_err(|err| format!("{err:?}"))?;
        let mut out = Ok(());
        session
            .checker
            .inside(&mut session.own.store, |core| {
                out = check_syntactic_pi_tail(core, max_steps);
            })
            .map_err(|e| format!("{e:?}"))?;
        out.map_err(|code| format!("max_steps={max_steps}: {code:?}"))?;
    }

    for max_steps in 0_u64..=8 {
        let mut session = Session::open(&script, Setup::PLAIN).map_err(|err| format!("{err:?}"))?;
        session.run(&script).map_err(|err| format!("{err:?}"))?;
        let mut out = Ok(());
        session
            .checker
            .inside(&mut session.own.store, |core| {
                let res: Res<()> = (|| {
                    core.reset();
                    let (_, a_term) = mk_const(core, "A")?;
                    let (_, b_term) = mk_const(core, "B")?;
                    let sort1 = core.levels.succ(core.levels.zero()).ok_or(Fail::Nodes)?;
                    let sort1_term = core.make(Node::Sort(sort1))?;
                    let let_dom = core.make(Node::Let(sort1_term, a_term, b_term))?;
                    let pi_tail = core.make(Node::Pi(let_dom, sort1_term))?;
                    let pi_val = core.eval(pi_tail, &Scope::empty())?;
                    let before = core.heap.vars_len();
                    core.limits.max_steps = max_steps;
                    core.ceiling = max_steps;
                    core.steps = 0;
                    let _ = core.quote(pi_val);
                    assert_eq!(core.heap.vars_len(), before, "quote leak steps={max_steps}");
                    core.steps = 0;
                    let _ = core.eval(let_dom, &Scope::empty());
                    assert_eq!(
                        core.heap.vars_len(),
                        before,
                        "eval let leak steps={max_steps}"
                    );
                    Ok(())
                })();
                out = res;
            })
            .map_err(|e| format!("{e:?}"))?;
        out.map_err(|code| format!("leak check max_steps={max_steps}: {code:?}"))?;
    }
    Ok(())
}

fn check_lambda_param_tails(core: &mut Core<'_>) -> Res<()> {
    core.reset();
    let (_, a_term) = mk_const(core, "A")?;
    let (_, b_term) = mk_const(core, "B")?;
    let (_, default_a) = mk_const(core, "defaultA")?;
    let (_, n_term) = mk_const(core, "N")?;
    let (pair_id, _) = mk_const(core, "Pair")?;
    let sort1 = core.levels.succ(core.levels.zero()).ok_or(Fail::Nodes)?;
    let sort1_term = core.make(Node::Sort(sort1))?;

    let f_ty = core.make(Node::Pi(a_term, a_term))?;
    let bv0 = core.make(Node::BVar(0))?;
    let bv1 = core.make(Node::BVar(1))?;
    let f_app = core.app(bv1, default_a)?;
    let res_ty = core.apps(n_term, &[bv1, bv0, f_app])?;
    let ctor_x = core.make(Node::Pi(sort1_term, res_ty))?;
    let ctor_ty = core.make(Node::Pi(f_ty, ctor_x))?;

    let lam_id = core.make(Node::Lam(a_term, bv0))?;
    let params = [lam_id, b_term];
    let before = core.heap.vars_len();

    let (fast_vars, fast_ret) = case_telescope(core, ctor_ty, 0, &params, 0)?;
    assert_eq!(core.heap.vars_len(), before);
    let (ref_vars, ref_ret) = case_ref_ty(core, ctor_ty, &params, 0)?;
    assert_eq!(
        describe_telescope(core, &fast_vars, fast_ret)?,
        describe_telescope(core, &ref_vars, ref_ret)?
    );
    let rendered = format_single(core, fast_ret);
    assert!(
        rendered.contains("((\\ "),
        "expected unreduced lambda application in result index, got: {rendered}"
    );

    let (tel_vars, tel_ret) = telescope_term(core, ctor_ty, 0, &params, 0)?;
    assert_eq!(core.heap.vars_len(), before);
    assert_eq!(
        describe_telescope(core, &tel_vars, tel_ret)?,
        describe_telescope(core, &ref_vars, ref_ret)?
    );

    let let_arg = core.make(Node::Let(a_term, default_a, bv0))?;
    let let_arg_res = core.apps(n_term, &[bv1, bv0, let_arg])?;
    let let_x = core.make(Node::Pi(sort1_term, let_arg_res))?;
    let let_ctor = core.make(Node::Pi(f_ty, let_x))?;

    let (_, pair_mk) = mk_const(core, "Pair.mk")?;
    let pair_val = core.apps(pair_mk, &[f_app, default_a])?;
    let proj_arg = core.make(Node::Proj {
        name: pair_id,
        idx: 0,
        value: pair_val,
    })?;
    let proj_res = core.apps(n_term, &[bv1, bv0, proj_arg])?;
    let proj_x = core.make(Node::Pi(sort1_term, proj_res))?;
    let proj_ctor = core.make(Node::Pi(f_ty, proj_x))?;

    let app_nested_res = core.apps(n_term, &[bv1, bv0, f_app])?;
    let app_x = core.make(Node::Pi(sort1_term, app_nested_res))?;
    let app_ctor = core.make(Node::Pi(f_ty, app_x))?;

    for ctor in [let_ctor, proj_ctor, app_ctor] {
        let (got_vars, got_ret) = case_telescope(core, ctor, 0, &params, 0)?;
        assert_eq!(core.heap.vars_len(), before);
        let (exp_vars, exp_ret) = case_ref_ty(core, ctor, &params, 0)?;
        assert_eq!(
            describe_telescope(core, &got_vars, got_ret)?,
            describe_telescope(core, &exp_vars, exp_ret)?
        );
    }
    Ok(())
}

#[test]
fn lambda_param_in_constructor_result_and_redex_tails_match_reference() -> Made<()> {
    let script = Script::parse(
        "(axiom A () Type)\n\
         (axiom B () Type)\n\
         (axiom defaultA () A)\n\
         (axiom N () (! (F (-> A A)) (X Type) (a A) Type))\n\
         (data Pair () 0 0 0 - Type\n\
         ((Pair.mk 2 (! (x A) (y A) Pair)))\n\
         ((Pair.rec (u) n 1 1 ((m (-> Pair (S u))) (h (! (x A) (y A) (m (Pair.mk x y)))))\n\
         (! (t Pair) (m t))\n\
         ((Pair.mk 2 (\\ (x A) (y A) (h x y)))))))\n",
    )?;
    let mut session = Session::open(&script, Setup::PLAIN).map_err(|err| format!("{err:?}"))?;
    session.run(&script).map_err(|err| format!("{err:?}"))?;
    let mut out = Ok(());
    session
        .checker
        .inside(&mut session.own.store, |core| {
            out = check_lambda_param_tails(core);
        })
        .map_err(|e| format!("{e:?}"))?;
    out.map_err(|code| format!("{code:?}"))
}
