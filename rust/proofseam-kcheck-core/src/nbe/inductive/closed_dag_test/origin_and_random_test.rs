use alloc::collections::BTreeMap;
use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;

use super::super::super::fail::{Fail, Res};
use super::super::super::model::script::{Made, Session, Setup};
use super::super::super::recall::QuoteMap;
use super::super::super::state::{Core, Switches};
use super::super::super::table::index;
use super::super::super::term::{Node, TermId};
use super::super::{CLOSED_CACHE_LIMIT, instantiate_in_frame, telescope_term_with};
use super::{
    ALL_SETUP, LIMITS, NONE_SETUP, Rng, base_script, inst_ref, intern_name, make_root_for,
    push_level, push_node, push_shared_closed_dag, reuse_ref,
};
use crate::expr::{ExportId, ExportNode};
use crate::level::{Level, LevelId, NameId};

#[derive(Clone, Copy)]
struct OriginSubst<'a> {
    bound: &'a [TermId],
    root: u32,
    persist: bool,
}

fn inst_main_origin(core: &mut Core<'_>, term: TermId, bound: &[TermId], root: u32) -> Res<TermId> {
    let info = *core.heap.terms.get(term);
    if core.heap.terms.range(term, &info) == 0 && (root == 0 || info.params() == 0) {
        return core.imported(term);
    }
    let subst = OriginSubst {
        bound,
        root,
        persist: core.caches.enabled(7),
    };
    core.quote_map.begin();
    inst_main_origin_at(core, term, subst, 0)
}

fn inst_main_origin_at(
    core: &mut Core<'_>,
    term: TermId,
    subst: OriginSubst<'_>,
    depth: u32,
) -> Res<TermId> {
    let info = *core.heap.terms.get(term);
    let keep = !term.is_base();
    if core.heap.terms.range(term, &info) <= depth && (subst.root == 0 || info.params() == 0) {
        if keep {
            return Ok(term);
        }
        if subst.persist {
            return core.import_at(term, true);
        }
    }
    let next = depth.checked_add(1).ok_or(Fail::Nodes)?;
    if let Some(known) = core.quote_map.find(term, next) {
        return Ok(known);
    }
    core.tick()?;
    core.enter()?;
    let result = inst_main_origin_node(core, term, info.node(), subst, depth, next);
    core.leave();
    let result = result?;
    core.quote_map.note(term, next, result);
    Ok(result)
}

fn inst_main_origin_node(
    core: &mut Core<'_>,
    term: TermId,
    node: Node,
    subst: OriginSubst<'_>,
    depth: u32,
    next: u32,
) -> Res<TermId> {
    let keep = !term.is_base();
    match node {
        Node::BVar(idx) if idx < depth => reuse_ref(core, term, node, keep),
        Node::BVar(idx) => {
            let rel = index(idx.checked_sub(depth).ok_or(Fail::Invalid)?);
            let at = subst
                .bound
                .len()
                .checked_sub(1)
                .and_then(|last| last.checked_sub(rel))
                .ok_or(Fail::Loose)?;
            let value = subst.bound.get(at).copied().ok_or(Fail::Loose)?;
            if !core.heap.terms.get(value).closed() {
                return Err(Fail::Loose.into());
            }
            Ok(value)
        }
        Node::App(f, x, _) => {
            let f2 = inst_main_origin_at(core, f, subst, depth)?;
            let x2 = inst_main_origin_at(core, x, subst, depth)?;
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
            let inner2 = inst_main_origin_at(core, inner, subst, depth)?;
            reuse_ref(
                core,
                term,
                Node::Proj {
                    name,
                    idx,
                    value: inner2,
                },
                keep && inner2 == inner,
            )
        }
        Node::Lam(ty, body, _) => {
            let ty2 = inst_main_origin_at(core, ty, subst, depth)?;
            let body2 = inst_main_origin_at(core, body, subst, next)?;
            reuse_ref(
                core,
                term,
                Node::lam(ty2, body2),
                keep && ty2 == ty && body2 == body,
            )
        }
        Node::Pi(ty, body, _) => {
            let ty2 = inst_main_origin_at(core, ty, subst, depth)?;
            let body2 = inst_main_origin_at(core, body, subst, next)?;
            reuse_ref(
                core,
                term,
                Node::pi(ty2, body2),
                keep && ty2 == ty && body2 == body,
            )
        }
        Node::Let(ty, val, body) => {
            let ty2 = inst_main_origin_at(core, ty, subst, depth)?;
            let val2 = inst_main_origin_at(core, val, subst, depth)?;
            let body2 = inst_main_origin_at(core, body, subst, next)?;
            reuse_ref(
                core,
                term,
                Node::Let(ty2, val2, body2),
                keep && ty2 == ty && val2 == val && body2 == body,
            )
        }
        Node::Sort(level) => {
            let level2 = core.level_at(level, subst.root)?;
            reuse_ref(core, term, Node::Sort(level2), keep && level2 == level)
        }
        Node::Const { name, levels } => {
            let levels2 = core.list_at(levels, subst.root)?;
            reuse_ref(
                core,
                term,
                Node::Const {
                    name,
                    levels: levels2,
                },
                keep && levels2 == levels,
            )
        }
        other => reuse_ref(core, term, other, keep),
    }
}

fn build_box_with_shared_closed_binders(
    session: &mut Session,
    v_id: NameId,
    binders: usize,
    dag_depth: usize,
) -> Made<(ExportId, ExportId, Vec<ExportId>)> {
    let l_v = push_level(session, Level::Param(v_id))?;
    let l_v1 = push_level(session, Level::Succ(l_v))?;
    let shared = push_shared_closed_dag(session, l_v, l_v1, dag_depth)?;
    let sort_v = push_node(session, ExportNode::Sort(l_v))?;
    let mut doms = Vec::with_capacity(binders);
    let mut tel = sort_v;
    for _ in 0..binders {
        doms.push(shared);
    }
    for &dom in doms.iter().rev() {
        tel = push_node(session, ExportNode::Forall(dom, tel))?;
    }
    Ok((shared, tel, doms))
}

fn build_random_pool(
    session: &mut Session,
    u_id: NameId,
    v_id: NameId,
) -> Made<(Vec<ExportId>, LevelId, LevelId, LevelId)> {
    let f_name = intern_name(session, "F")?;
    let g_name = intern_name(session, "G")?;
    let l_zero = push_level(session, Level::Zero)?;
    let l_one = push_level(session, Level::Succ(l_zero))?;
    let l_two = push_level(session, Level::Succ(l_one))?;
    let l_u = push_level(session, Level::Param(u_id))?;
    let l_v = push_level(session, Level::Param(v_id))?;
    let l_max = push_level(session, Level::Max(l_u, l_v))?;
    let both_levels = session
        .own
        .store
        .intern_levels(&[l_u, l_v])
        .ok_or_else(|| String::from("both levels"))?;
    let first_levels = session
        .own
        .store
        .intern_levels(&[l_u])
        .ok_or_else(|| String::from("first levels"))?;
    let second_levels = session
        .own
        .store
        .intern_levels(&[l_v])
        .ok_or_else(|| String::from("second levels"))?;
    let mut pool = alloc::vec![
        push_node(session, ExportNode::Sort(l_zero))?,
        push_node(session, ExportNode::Sort(l_u))?,
        push_node(session, ExportNode::Sort(l_v))?,
        push_node(session, ExportNode::Sort(l_max))?,
        push_node(session, ExportNode::Const(f_name, both_levels))?,
        push_node(session, ExportNode::Const(g_name, first_levels))?,
        push_node(session, ExportNode::Const(g_name, second_levels))?,
        push_node(session, ExportNode::BVar(0))?,
        push_node(session, ExportNode::BVar(1))?,
        push_node(session, ExportNode::BVar(2))?,
    ];
    let mut rng = Rng::new(0x9e37_79b9_7f4a_7c15);
    for _ in 0..90_usize {
        let len = pool.len();
        let a = pool
            .get(rng.below(len))
            .copied()
            .ok_or_else(|| String::from("a"))?;
        let b = pool
            .get(rng.below(len))
            .copied()
            .ok_or_else(|| String::from("b"))?;
        let c = pool
            .get(rng.below(len))
            .copied()
            .ok_or_else(|| String::from("c"))?;
        let node = match rng.below(5) {
            0 => ExportNode::App(a, b),
            1 => ExportNode::Forall(a, b),
            2 => ExportNode::Lam(a, b),
            3 => ExportNode::Let(a, b, c),
            _ => ExportNode::Forall(a, push_node(session, ExportNode::App(b, a))?),
        };
        pool.push(push_node(session, node)?);
    }
    Ok((pool, l_zero, l_one, l_two))
}

#[test]
fn random_dag_differential_against_reference_and_switches_none() -> Made<()> {
    let script = base_script()?;
    for switches in [Switches::ALL, Switches::NONE] {
        let setup = Setup {
            switches,
            ..ALL_SETUP
        };
        let mut session = Session::open(&script, setup).map_err(|e| format!("{e:?}"))?;
        session.run(&script).map_err(|e| format!("{e:?}"))?;
        let u_id = intern_name(&mut session, "u")?;
        let v_id = intern_name(&mut session, "v")?;
        let (pool, l_zero, l_one, l_two) = build_random_pool(&mut session, u_id, v_id)?;

        let mut out = Ok(());
        session
            .checker
            .inside(&mut session.own.store, |core| {
                let res: Res<()> = (|| {
                    core.limits = LIMITS;
                    core.ceiling = LIMITS.max_steps;
                    let mut closed_cache = QuoteMap::new(CLOSED_CACHE_LIMIT);
                    let r1 = make_root_for(core, "F", &[l_zero, l_one])?;
                    let r2 = make_root_for(core, "F", &[l_two, l_zero])?;
                    let a_id = core.names.lookup("A").ok_or(Fail::Invalid)?;
                    let b_id = core.names.lookup("B").ok_or(Fail::Invalid)?;
                    let a_term = core.make(Node::Const {
                        name: a_id,
                        levels: 0,
                    })?;
                    let b_term = core.make(Node::Const {
                        name: b_id,
                        levels: 0,
                    })?;
                    let var_a = core.var(a_term)?;
                    let var_b = core.var(b_term)?;
                    let bounds: Vec<Vec<TermId>> = alloc::vec![
                        alloc::vec![],
                        alloc::vec![var_a],
                        alloc::vec![var_a, var_b],
                        alloc::vec![var_a, var_b, var_a],
                    ];
                    let import_before = core.import_cache.held();
                    for &expr in &pool {
                        let tid = TermId(expr.0);
                        for &root in &[0, r1, r2] {
                            for bound in &bounds {
                                let actual = instantiate_in_frame(
                                    core,
                                    tid,
                                    bound,
                                    root,
                                    Some(&mut closed_cache),
                                );
                                let mut memo = BTreeMap::new();
                                let expected = inst_ref(core, tid, bound, root, 0, &mut memo);
                                assert_eq!(
                                    actual, expected,
                                    "switches={switches:?} expr={} root={root}",
                                    expr.0
                                );
                            }
                        }
                    }
                    if switches == Switches::NONE {
                        assert_eq!(closed_cache.held(), 0);
                        assert_eq!(core.import_cache.held(), import_before);
                    }
                    Ok(())
                })();
                out = res;
            })
            .map_err(|e| format!("{e:?}"))?;
        out.map_err(|e| format!("{e:?}"))?;
    }
    Ok(())
}

#[test]
fn monotone_valid_budget_and_linear_scaling_for_shared_closed_binders() -> Made<()> {
    let script = base_script()?;
    let mut all_sess = Session::open(&script, ALL_SETUP).map_err(|e| format!("{e:?}"))?;
    all_sess.run(&script).map_err(|e| format!("{e:?}"))?;
    let mut none_sess = Session::open(&script, NONE_SETUP).map_err(|e| format!("{e:?}"))?;
    none_sess.run(&script).map_err(|e| format!("{e:?}"))?;

    let v_all = intern_name(&mut all_sess, "u")?;
    let v_none = intern_name(&mut none_sess, "u")?;
    let (_, tel_all, doms_all) =
        build_box_with_shared_closed_binders(&mut all_sess, v_all, 64, 40)?;
    let (_, tel_none, doms_none) =
        build_box_with_shared_closed_binders(&mut none_sess, v_none, 64, 40)?;
    let l0_all = push_level(&mut all_sess, Level::Zero)?;
    let l1_all = push_level(&mut all_sess, Level::Succ(l0_all))?;
    let l0_none = push_level(&mut none_sess, Level::Zero)?;
    let l1_none = push_level(&mut none_sess, Level::Succ(l0_none))?;

    let mut head_steps = 0_u64;
    let mut origin_steps = 0_u64;
    let mut out_all = Ok(());
    all_sess
        .checker
        .inside(&mut all_sess.own.store, |core| {
            let res: Res<()> = (|| {
                core.limits = LIMITS;
                core.ceiling = LIMITS.max_steps;
                let root = make_root_for(core, "G", &[l1_all])?;
                let mut closed_cache = QuoteMap::new(CLOSED_CACHE_LIMIT);
                let mut results_head = Vec::new();
                core.steps = 0;
                for &dom in &doms_all {
                    results_head.push(instantiate_in_frame(
                        core,
                        TermId(dom.0),
                        &[],
                        root,
                        Some(&mut closed_cache),
                    )?);
                }
                head_steps = core.steps;

                core.reset();
                let root2 = make_root_for(core, "G", &[l1_all])?;
                let mut results_origin = Vec::new();
                core.steps = 0;
                for &dom in &doms_all {
                    results_origin.push(inst_main_origin(core, TermId(dom.0), &[], root2)?);
                }
                origin_steps = core.steps;
                assert_eq!(results_head, results_origin);
                assert!(
                    head_steps.saturating_mul(20) < origin_steps,
                    "head_steps={head_steps} origin_steps={origin_steps}"
                );

                let mut tel_cache = QuoteMap::new(CLOSED_CACHE_LIMIT);
                let (vars_head, tail_head) = telescope_term_with(
                    core,
                    TermId(tel_all.0),
                    root2,
                    &[],
                    64,
                    Some(&mut tel_cache),
                )?;
                assert_eq!(vars_head.len(), 64);
                let _ = tail_head;
                Ok(())
            })();
            out_all = res;
        })
        .map_err(|e| format!("{e:?}"))?;
    out_all.map_err(|e| format!("{e:?}"))?;

    let mut none_steps = 0_u64;
    let mut out_none = Ok(());
    none_sess
        .checker
        .inside(&mut none_sess.own.store, |core| {
            let res: Res<()> = (|| {
                core.limits = LIMITS;
                core.ceiling = LIMITS.max_steps;
                let root = make_root_for(core, "G", &[l1_none])?;
                core.steps = 0;
                let _ = telescope_term_with(core, TermId(tel_none.0), root, &[], 64, None)?;
                none_steps = core.steps;
                let first_dom = doms_none.first().copied().ok_or(Fail::Invalid)?;
                let got = instantiate_in_frame(core, TermId(first_dom.0), &[], root, None)?;
                let mut memo = BTreeMap::new();
                let want = inst_ref(core, TermId(first_dom.0), &[], root, 0, &mut memo)?;
                assert_eq!(got, want);
                Ok(())
            })();
            out_none = res;
        })
        .map_err(|e| format!("{e:?}"))?;
    out_none.map_err(|e| format!("{e:?}"))?;
    assert!(
        head_steps < none_steps,
        "head={head_steps} none={none_steps}"
    );
    Ok(())
}
