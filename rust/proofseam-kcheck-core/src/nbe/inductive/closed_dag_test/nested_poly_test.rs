use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;

use super::super::super::fail::{Fail, Res};
use super::super::super::model::script::{Made, Script, Session, Setup};
use super::super::super::recall::QuoteMap;
use super::super::super::state::Switches;
use super::super::super::term::TermId;
use super::super::{CLOSED_CACHE_LIMIT, admit_family, instantiate_in_frame, open_declared_type};
use super::nested_builders_test::{NestedSpec, build_poly_nested_block};
use super::{
    ALL_SETUP, LIMITS, NONE_SETUP, base_script, intern_name, make_root_for, push_level, push_node,
};
use crate::expr::{ExportId, ExportNode};
use crate::level::{Level, LevelId};
use crate::limits::Limits;

#[test]
fn nested_poly_inductive_negative_controls_match_across_switches() -> Made<()> {
    for (non_positive, bad_universe) in [(true, false), (false, true)] {
        let mut results = Vec::new();
        for switches in [Switches::ALL, Switches::NONE] {
            let script = base_script()?;
            let setup = Setup {
                switches,
                ..ALL_SETUP
            };
            let mut session = Session::open(&script, setup).map_err(|e| format!("{e:?}"))?;
            session.run(&script).map_err(|e| format!("{e:?}"))?;
            let u_id = intern_name(&mut session, "u")?;
            let box_name = intern_name(&mut session, "Box")?;
            let box_ctor = intern_name(&mut session, "Box.mk")?;
            let block = build_poly_nested_block(
                &mut session,
                NestedSpec {
                    u_id,
                    box_name,
                    box_ctor,
                    pad_count: 4,
                    pad_depth: 8,
                    non_positive,
                    bad_universe,
                },
            )?;
            let mut out = Ok(None);
            session
                .checker
                .inside(&mut session.own.store, |core| {
                    core.limits = LIMITS;
                    core.ceiling = LIMITS.max_steps;
                    out = admit_family(core, &block);
                })
                .map_err(|e| format!("{e:?}"))?;
            assert!(
                out.is_err(),
                "expected rejection switches={switches:?} np={non_positive} bad_u={bad_universe}"
            );
            results.push(out);
        }
        assert_eq!(
            results.first(),
            results.get(1),
            "np={non_positive} bad_u={bad_universe}"
        );
    }
    Ok(())
}

#[test]
fn nested_poly_inductive_accepts_under_origin_minimum_budgets() -> Made<()> {
    let script = base_script()?;
    let mut ref_sess = Session::open(&script, NONE_SETUP).map_err(|e| format!("{e:?}"))?;
    ref_sess.run(&script).map_err(|e| format!("{e:?}"))?;
    let u_ref = intern_name(&mut ref_sess, "u")?;
    let box_ref = intern_name(&mut ref_sess, "Box")?;
    let ctor_ref = intern_name(&mut ref_sess, "Box.mk")?;
    let block_ref = build_poly_nested_block(
        &mut ref_sess,
        NestedSpec {
            u_id: u_ref,
            box_name: box_ref,
            box_ctor: ctor_ref,
            pad_count: 8,
            pad_depth: 16,
            non_positive: false,
            bad_universe: false,
        },
    )?;

    let mut head_sess = Session::open(&script, ALL_SETUP).map_err(|e| format!("{e:?}"))?;
    head_sess.run(&script).map_err(|e| format!("{e:?}"))?;
    let u_head = intern_name(&mut head_sess, "u")?;
    let box_head = intern_name(&mut head_sess, "Box")?;
    let ctor_head = intern_name(&mut head_sess, "Box.mk")?;
    let block_head = build_poly_nested_block(
        &mut head_sess,
        NestedSpec {
            u_id: u_head,
            box_name: box_head,
            box_ctor: ctor_head,
            pad_count: 8,
            pad_depth: 16,
            non_positive: false,
            bad_universe: false,
        },
    )?;

    let mut ref_steps = 0_u64;
    let mut ref_res = Ok(None);
    ref_sess
        .checker
        .inside(&mut ref_sess.own.store, |core| {
            core.limits = LIMITS;
            core.ceiling = LIMITS.max_steps;
            ref_res = admit_family(core, &block_ref);
            ref_steps = core.steps;
        })
        .map_err(|e| format!("{e:?}"))?;
    ref_res.map_err(|e| format!("ref failed: {e:?}"))?;

    let mut head_steps = 0_u64;
    let mut head_res = Ok(None);
    head_sess
        .checker
        .inside(&mut head_sess.own.store, |core| {
            let tight = Limits {
                max_steps: ref_steps,
                max_depth: LIMITS.max_depth,
                max_nodes: LIMITS.max_nodes,
            };
            core.limits = tight;
            core.ceiling = tight.max_steps;
            head_res = admit_family(core, &block_head);
            head_steps = core.steps;
        })
        .map_err(|e| format!("{e:?}"))?;
    head_res.map_err(|e| format!("head failed under ref_steps={ref_steps}: {e:?}"))?;
    assert!(head_steps <= ref_steps, "head={head_steps} ref={ref_steps}");

    let box_id_chk = head_sess
        .own
        .store
        .intern_name("Box")
        .ok_or_else(|| String::from("box"))?;
    let mut root_res = Ok(());
    head_sess
        .checker
        .inside(&mut head_sess.own.store, |core| {
            let res: Res<()> = (|| {
                let l_zero = core.levels.zero();
                let l_one = core.levels.succ(l_zero).ok_or(Fail::Nodes)?;
                let list_id = core.heap.terms.level_list(&[l_one])?;
                let (box_ty, root) = open_declared_type(core, box_id_chk, list_id)?;
                assert!(root != 0);
                let _ = box_ty;
                Ok(())
            })();
            root_res = res;
        })
        .map_err(|e| format!("{e:?}"))?;
    root_res.map_err(|e| format!("{e:?}"))
}

fn push_balanced_sort_forall(
    session: &mut Session,
    level: LevelId,
    leaves: usize,
) -> Made<ExportId> {
    let mut layer = Vec::with_capacity(leaves);
    for _ in 0..leaves {
        layer.push(push_node(session, ExportNode::Sort(level))?);
    }
    while layer.len() > 1 {
        let mut next = Vec::with_capacity(layer.len().saturating_add(1).wrapping_shr(1));
        let mut iter = layer.into_iter();
        while let Some(left) = iter.next() {
            if let Some(right) = iter.next() {
                next.push(push_node(session, ExportNode::Forall(left, right))?);
            } else {
                next.push(left);
            }
        }
        layer = next;
    }
    layer
        .into_iter()
        .next()
        .ok_or_else(|| String::from("empty balanced tree"))
}

fn push_ordinary_imports(session: &mut Session, count: usize) -> Made<Vec<ExportId>> {
    let l0 = push_level(session, Level::Zero)?;
    let sort0 = push_node(session, ExportNode::Sort(l0))?;
    let mut cur = sort0;
    let mut items = Vec::with_capacity(count);
    for _ in 0..count {
        cur = push_node(session, ExportNode::Forall(sort0, cur))?;
        items.push(cur);
    }
    Ok(items)
}

#[test]
fn balanced_forall_65508_leaves_does_not_evict_import_cache() -> Made<()> {
    let script = Script::parse("(axiom H (w u) (-> (S w) (S u)))\n")?;
    let limits = Limits {
        max_steps: 295_545,
        max_depth: 32_768,
        max_nodes: 2_097_152,
    };
    let setup = Setup {
        switches: Switches::ALL,
        limits,
        v320: true,
        resets: false,
    };
    let mut session = Session::open(&script, setup).map_err(|e| format!("{e:?}"))?;
    session.run(&script).map_err(|e| format!("{e:?}"))?;
    let u_id = intern_name(&mut session, "u")?;
    let l_u = push_level(&mut session, Level::Param(u_id))?;
    let l_zero = push_level(&mut session, Level::Zero)?;
    let l_one = push_level(&mut session, Level::Succ(l_zero))?;
    let l_two = push_level(&mut session, Level::Succ(l_one))?;
    let ordinary = push_ordinary_imports(&mut session, 128)?;
    let big_dom = push_balanced_sort_forall(&mut session, l_u, 65_508)?;

    let mut out = Ok(());
    session
        .checker
        .inside(&mut session.own.store, |core| {
            let res: Res<()> = (|| {
                core.limits = limits;
                core.ceiling = limits.max_steps;
                for &expr in &ordinary {
                    let _ = core.imported(TermId(expr.0))?;
                }
                let import_before = core.import_cache.held();
                assert!(import_before >= 128);

                let root = make_root_for(core, "H", &[l_one, l_two])?;
                let mut closed_cache = QuoteMap::new(CLOSED_CACHE_LIMIT);
                core.steps = 0;
                let first = instantiate_in_frame(
                    core,
                    TermId(big_dom.0),
                    &[],
                    root,
                    Some(&mut closed_cache),
                )?;
                for _ in 1..8_usize {
                    let again = instantiate_in_frame(
                        core,
                        TermId(big_dom.0),
                        &[],
                        root,
                        Some(&mut closed_cache),
                    )?;
                    assert_eq!(again, first);
                }
                let inst_steps = core.steps;
                assert!(
                    inst_steps <= 295_545,
                    "inst_steps={inst_steps} exceeded 295_545"
                );
                assert_eq!(
                    core.import_cache.held(),
                    import_before,
                    "closed instantiation cache must not pollute or evict core.import_cache"
                );

                core.steps = 0;
                for &expr in &ordinary {
                    let _ = core.imported(TermId(expr.0))?;
                }
                assert_eq!(
                    core.steps, 0,
                    "ordinary imports must remain cached without eviction"
                );
                Ok(())
            })();
            out = res;
        })
        .map_err(|e| format!("{e:?}"))?;
    out.map_err(|e| format!("{e:?}"))
}
