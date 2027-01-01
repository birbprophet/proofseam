use alloc::collections::BTreeMap;
use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;

use super::super::super::fail::{Code, Fail, Res};
use super::super::super::model::script::{Made, Script, Session, Setup};
use super::super::super::recall::QuoteMap;
use super::super::super::state::{Core, Switches};
use super::super::super::term::{Node, TermId};
use super::super::{CLOSED_CACHE_LIMIT, instantiate_in_frame};
use super::{
    ALL_SETUP, LIMITS, base_script, inst_ref, intern_name, make_root_for, push_level, push_node,
    push_open_shared_dag, push_shared_closed_dag,
};
use crate::expr::ExportNode;
use crate::level::Level;

struct MixedDeepArgs {
    mixed_tid: TermId,
    deep_tid: TermId,
    roots: [u32; 4],
    sorts: [TermId; 3],
    vars: [TermId; 2],
}

fn check_mixed_and_deep_dags(
    core: &mut Core<'_>,
    args: &MixedDeepArgs,
    switches: Switches,
    closed_cache: &mut QuoteMap,
) -> Res<()> {
    for &root in &args.roots {
        for bound in &[
            alloc::vec![args.sorts[0]],
            alloc::vec![args.sorts[1], args.sorts[2]],
        ] {
            let actual =
                instantiate_in_frame(core, args.mixed_tid, bound, root, Some(closed_cache))?;
            let mut memo = BTreeMap::new();
            let want = inst_ref(core, args.mixed_tid, bound, root, 0, &mut memo)?;
            assert_eq!(actual, want, "mixed switches={switches:?} root={root}");
        }
    }
    let mut big_bound = Vec::with_capacity(40);
    for idx in 0..40_usize {
        big_bound.push(if idx % 2 == 0 {
            args.vars[0]
        } else {
            args.vars[1]
        });
    }
    let actual_deep = instantiate_in_frame(
        core,
        args.deep_tid,
        &big_bound,
        args.roots[3],
        Some(closed_cache),
    )?;
    let mut memo = BTreeMap::new();
    let want_deep = inst_ref(core, args.deep_tid, &big_bound, args.roots[3], 0, &mut memo)?;
    assert_eq!(actual_deep, want_deep);
    Ok(())
}

fn run_shared_dags_for_switches(script: &Script, switches: Switches) -> Made<()> {
    let setup = Setup {
        switches,
        ..ALL_SETUP
    };
    let mut session = Session::open(script, setup).map_err(|e| format!("{e:?}"))?;
    session.run(script).map_err(|e| format!("{e:?}"))?;
    let u_id = intern_name(&mut session, "u")?;
    let v_id = intern_name(&mut session, "v")?;
    let g_name = intern_name(&mut session, "G")?;
    let l_zero = push_level(&mut session, Level::Zero)?;
    let l_one = push_level(&mut session, Level::Succ(l_zero))?;
    let l_two = push_level(&mut session, Level::Succ(l_one))?;
    let l_u = push_level(&mut session, Level::Param(u_id))?;
    let l_v = push_level(&mut session, Level::Param(v_id))?;
    let l_u1 = push_level(&mut session, Level::Succ(l_u))?;
    let l_max = push_level(&mut session, Level::Max(l_u, l_one))?;
    let closed_dag = push_shared_closed_dag(&mut session, l_u, l_v, 18)?;
    let (mixed_open, deep_open) = push_open_shared_dag(&mut session, l_u, g_name)?;
    let sort_zero = push_node(&mut session, ExportNode::Sort(l_zero))?;
    let sort_one = push_node(&mut session, ExportNode::Sort(l_one))?;
    let sort_two = push_node(&mut session, ExportNode::Sort(l_two))?;

    let mut out = Ok(());
    session
        .checker
        .inside(&mut session.own.store, |core| {
            let res: Res<()> = (|| {
                core.limits = LIMITS;
                core.ceiling = LIMITS.max_steps;
                let mut closed_cache = QuoteMap::new(CLOSED_CACHE_LIMIT);
                let r_zero = make_root_for(core, "F", &[l_zero, l_one])?;
                let r_swap = make_root_for(core, "F", &[l_two, l_zero])?;
                let r_poly = make_root_for(core, "F", &[l_u1, l_max])?;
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
                let bounds: Vec<Vec<TermId>> =
                    alloc::vec![alloc::vec![], alloc::vec![var_a], alloc::vec![var_a, var_b],];
                let closed_tid = TermId(closed_dag.0);
                let import_before = core.import_cache.held();
                let mut seen_by_root = Vec::new();
                for &root in &[r_zero, r_swap, r_poly] {
                    let mut expected = None;
                    for bound in &bounds {
                        let actual = instantiate_in_frame(
                            core,
                            closed_tid,
                            bound,
                            root,
                            Some(&mut closed_cache),
                        )?;
                        let mut memo = BTreeMap::new();
                        let want = inst_ref(core, closed_tid, bound, root, 0, &mut memo)?;
                        assert_eq!(actual, want, "switches={switches:?} root={root}");
                        assert_eq!(*expected.get_or_insert(actual), actual);
                    }
                    seen_by_root.push(expected.ok_or(Fail::Invalid)?);
                }
                if switches == Switches::NONE {
                    assert_eq!(core.import_cache.held(), import_before);
                    assert_eq!(closed_cache.held(), 0);
                } else {
                    assert!(closed_cache.held() > 0);
                    for &root in &[r_zero, r_swap, r_poly] {
                        assert!(closed_cache.find(closed_tid, root).is_some());
                        assert_eq!(core.import_cache.find(closed_tid, root), None);
                        assert_eq!(
                            core.import_cache.find(closed_tid, root.saturating_add(1)),
                            None
                        );
                    }
                }
                assert_ne!(seen_by_root.first(), seen_by_root.get(1));
                assert_ne!(seen_by_root.first(), seen_by_root.get(2));
                assert_ne!(seen_by_root.get(1), seen_by_root.get(2));
                let args = MixedDeepArgs {
                    mixed_tid: TermId(mixed_open.0),
                    deep_tid: TermId(deep_open.0),
                    roots: [0, r_zero, r_swap, r_poly],
                    sorts: [TermId(sort_zero.0), TermId(sort_one.0), TermId(sort_two.0)],
                    vars: [var_a, var_b],
                };
                check_mixed_and_deep_dags(core, &args, switches, &mut closed_cache)?;
                core.reset();
                assert_eq!(core.quote_map.held(), 0);
                assert_eq!(core.import_cache.held(), 0);
                Ok(())
            })();
            out = res;
        })
        .map_err(|e| format!("{e:?}"))?;
    out.map_err(|e| format!("{e:?}"))
}

#[test]
fn closed_and_open_shared_dags_match_reference_and_never_leak_across_roots() -> Made<()> {
    let script = base_script()?;
    for switches in [Switches::ALL, Switches::NONE] {
        run_shared_dags_for_switches(&script, switches)?;
    }
    Ok(())
}

#[test]
fn closed_at_depth_cache_never_collides_with_open_depth_zero() -> Made<()> {
    let script = base_script()?;
    let mut session = Session::open(&script, ALL_SETUP).map_err(|e| format!("{e:?}"))?;
    session.run(&script).map_err(|e| format!("{e:?}"))?;
    let u_id = intern_name(&mut session, "u")?;
    let _ = u_id;
    for switches in [Switches::ALL, Switches::NONE] {
        let setup = Setup {
            switches,
            ..ALL_SETUP
        };
        let mut s = Session::open(&script, setup).map_err(|e| format!("{e:?}"))?;
        s.run(&script).map_err(|e| format!("{e:?}"))?;
        let mut out = Ok(());
        let u_local = intern_name(&mut s, "u")?;
        let g_local = intern_name(&mut s, "G")?;
        let l0 = push_level(&mut s, Level::Zero)?;
        let l1 = push_level(&mut s, Level::Succ(l0))?;
        let l2 = push_level(&mut s, Level::Succ(l1))?;
        let lu = push_level(&mut s, Level::Param(u_local))?;
        let gul = s
            .own
            .store
            .intern_levels(&[lu])
            .ok_or_else(|| String::from("gul"))?;
        let gu = push_node(&mut s, ExportNode::Const(g_local, gul))?;
        let su = push_node(&mut s, ExportNode::Sort(lu))?;
        let s0 = push_node(&mut s, ExportNode::Sort(l0))?;
        let s1 = push_node(&mut s, ExportNode::Sort(l1))?;
        let bv0 = push_node(&mut s, ExportNode::BVar(0))?;
        let sub = push_node(&mut s, ExportNode::App(gu, bv0))?;
        let u1 = push_node(&mut s, ExportNode::Forall(su, sub))?;
        let u2 = push_node(&mut s, ExportNode::Lam(su, u1))?;
        let case_a = push_node(&mut s, ExportNode::App(u2, sub))?;
        let case_b = push_node(&mut s, ExportNode::App(sub, u2))?;
        let case_c = push_node(&mut s, ExportNode::Forall(u2, sub))?;
        s.checker
            .inside(&mut s.own.store, |core| {
                let res: Res<()> = (|| {
                    core.limits = LIMITS;
                    core.ceiling = LIMITS.max_steps;
                    let r_one = make_root_for(core, "G", &[l1])?;
                    let r_two = make_root_for(core, "G", &[l2])?;
                    let bound = alloc::vec![TermId(s0.0), TermId(s1.0)];
                    for &term_e in &[case_a, case_b, case_c] {
                        for &root in &[0, r_one, r_two] {
                            let mut closed_cache = QuoteMap::new(CLOSED_CACHE_LIMIT);
                            let tid = TermId(term_e.0);
                            let got = instantiate_in_frame(
                                core,
                                tid,
                                &bound,
                                root,
                                Some(&mut closed_cache),
                            )?;
                            let mut memo = BTreeMap::new();
                            let want = inst_ref(core, tid, &bound, root, 0, &mut memo)?;
                            assert_eq!(got, want, "switches={switches:?} root={root}");
                        }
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
fn failed_and_aborted_instantiations_never_poison_caches() -> Made<()> {
    let script = base_script()?;
    let mut session = Session::open(&script, ALL_SETUP).map_err(|e| format!("{e:?}"))?;
    session.run(&script).map_err(|e| format!("{e:?}"))?;
    let u_id = intern_name(&mut session, "u")?;
    let v_id = intern_name(&mut session, "v")?;
    let l_zero = push_level(&mut session, Level::Zero)?;
    let l_one = push_level(&mut session, Level::Succ(l_zero))?;
    let l_u = push_level(&mut session, Level::Param(u_id))?;
    let l_v = push_level(&mut session, Level::Param(v_id))?;
    let dag = push_shared_closed_dag(&mut session, l_u, l_v, 14)?;
    let loose = push_node(&mut session, ExportNode::BVar(5))?;
    let wrapped_loose = push_node(&mut session, ExportNode::Forall(dag, loose))?;

    let mut out = Ok(());
    session
        .checker
        .inside(&mut session.own.store, |core| {
            let res: Res<()> = (|| {
                core.limits = LIMITS;
                core.ceiling = LIMITS.max_steps;
                let r_a = make_root_for(core, "F", &[l_zero, l_one])?;
                let r_b = make_root_for(core, "F", &[l_one, l_zero])?;
                let dag_tid = TermId(dag.0);
                let loose_tid = TermId(wrapped_loose.0);

                let mut closed_cache = QuoteMap::new(CLOSED_CACHE_LIMIT);
                core.steps = 0;
                core.limits.max_steps = 5;
                core.ceiling = 5;
                assert_eq!(
                    instantiate_in_frame(core, dag_tid, &[], r_a, Some(&mut closed_cache)),
                    Err(Code::STEPS)
                );

                core.limits = LIMITS;
                core.ceiling = LIMITS.max_steps;
                core.steps = 0;
                core.limits.max_depth = 3;
                assert_eq!(
                    instantiate_in_frame(core, dag_tid, &[], r_a, Some(&mut closed_cache)),
                    Err(Code::DEPTH)
                );

                core.limits = LIMITS;
                core.ceiling = LIMITS.max_steps;
                assert_eq!(
                    instantiate_in_frame(core, loose_tid, &[], r_a, Some(&mut closed_cache)),
                    Err(Fail::Loose.into())
                );

                let got_a = instantiate_in_frame(core, dag_tid, &[], r_a, Some(&mut closed_cache))?;
                let mut memo_a = BTreeMap::new();
                let want_a = inst_ref(core, dag_tid, &[], r_a, 0, &mut memo_a)?;
                assert_eq!(got_a, want_a);

                let got_b = instantiate_in_frame(core, dag_tid, &[], r_b, Some(&mut closed_cache))?;
                let mut memo_b = BTreeMap::new();
                let want_b = inst_ref(core, dag_tid, &[], r_b, 0, &mut memo_b)?;
                assert_eq!(got_b, want_b);
                assert_ne!(got_a, got_b);
                Ok(())
            })();
            out = res;
        })
        .map_err(|e| format!("{e:?}"))?;
    out.map_err(|e| format!("{e:?}"))
}
