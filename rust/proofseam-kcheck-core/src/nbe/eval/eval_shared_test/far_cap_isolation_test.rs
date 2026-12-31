use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;

use super::super::super::fail::{Code, Fail};
use super::super::super::model::script::{LIMITS, Made};
use super::super::super::state::Switches;
use super::super::super::value::{Scope, Val};
use super::helpers_test::{build_pure_wide_dag, target_far};
use super::{
    VALUE_ONLY, WideSpec, bind_locals, build_let_dag, build_proj_dag, build_wide_let_dag,
    eval_twice, make_core, min_limit, push_node, setup_base, term_of,
};
use crate::expr::ExportNode;
use crate::limits::Limits;

#[test]
fn isolated_soft_far_never_evicts_cells_or_inline_app_entries() -> Made<()> {
    use super::super::super::recall::{Found, Key, Recall, WIDE};
    use super::super::super::table::{hash1, pair};

    let mut recall = Recall::new();
    let k_cell = Key {
        words: [0; WIDE],
        hash: 0,
        used: 0,
        cell: Val(77),
    };
    let cell_found = Found {
        value: Val(101),
        ty: Val(202),
    };
    recall.store(&k_cell, cell_found, false);
    let mut inline_keys = Vec::new();
    for (idx, used) in [2_usize, 4, 8, WIDE].into_iter().enumerate() {
        let mut words = [0_u32; WIDE];
        words[0] = u32::try_from(idx.saturating_add(10)).unwrap_or(10);
        let key = Key {
            words,
            hash: hash1(pair(words[0], 99)),
            used,
            cell: Val::NONE,
        };
        let found = Found {
            value: Val(300_u32.saturating_add(u32::try_from(idx).unwrap_or(0))),
            ty: Val(400_u32.saturating_add(u32::try_from(idx).unwrap_or(0))),
        };
        recall.store(&key, found, false);
        inline_keys.push((key, found));
    }
    for i in 0_u32..5_000 {
        let base = recall.soft_far.buf.len();
        for w in 0_u32..60 {
            recall
                .soft_far
                .buf
                .push(i.wrapping_mul(131).wrapping_add(w));
        }
        let end = recall.soft_far.buf.len();
        let hash = hash1(pair(i.wrapping_add(1), 555));
        let pending = i.trailing_zeros() >= 3;
        super::super::shared::store_far(
            &mut recall.soft_far,
            (base, end),
            hash,
            Val(i.saturating_add(10_000)),
            pending,
        );
        recall.soft_far.buf.truncate(base);
    }
    recall.forget_noted();
    let got_cell = recall.find(&k_cell);
    assert_eq!(
        (got_cell.value, got_cell.ty),
        (cell_found.value, cell_found.ty)
    );
    for (key, expected) in &inline_keys {
        let got = recall.find(key);
        assert_eq!((got.value, got.ty), (expected.value, expected.ty));
    }
    recall.clear();
    assert_eq!(recall.held(), 0);
    assert_eq!(recall.find(&k_cell).value, Val::NONE);

    let (mut tables, library, comb, _, prop) = setup_base(LIMITS)?;
    let empty = tables.intern_levels(&[]).ok_or("empty")?;
    let f = push_node(&mut tables, ExportNode::Const(comb, empty))?;
    let bv0 = push_node(&mut tables, ExportNode::BVar(0))?;
    let mut app_base = bv0;
    for _ in 0..6 {
        let a = push_node(&mut tables, ExportNode::App(f, app_base))?;
        app_base = push_node(&mut tables, ExportNode::App(a, bv0))?;
    }
    let _ = push_node(&mut tables, ExportNode::App(f, app_base))?;
    let _ = push_node(&mut tables, ExportNode::App(f, app_base))?;
    let far_let = build_let_dag(&mut tables, comb, prop, 31, 10)?;
    let app_term = term_of(&tables, app_base)?;
    let far_term = term_of(&tables, far_let)?;
    let prop_term = term_of(&tables, prop)?;
    let mut core = make_core(&tables, &library, LIMITS, Switches::ALL);
    let ty = core
        .eval(prop_term, &Scope::empty())
        .map_err(|e| format!("{e:?}"))?;
    let scope = bind_locals(&mut core, 32, ty).map_err(|e| format!("{e:?}"))?;
    let a1 = core.eval(app_term, &scope).map_err(|e| format!("{e:?}"))?;
    let _ = core.eval(far_term, &scope).map_err(|e| format!("{e:?}"))?;
    let s_before = core.steps;
    let a2 = core.eval(app_term, &scope).map_err(|e| format!("{e:?}"))?;
    assert_eq!(a1, a2);
    assert_eq!(core.steps.saturating_sub(s_before), 1);
    Ok(())
}

#[test]
fn adversarial_far_let_and_proj_errors_and_stale_scope() -> Made<()> {
    for is_proj in [false, true] {
        for (free_count, far_var) in [(1, Some(31)), (1, Some(64)), (1, Some(512)), (16, None)] {
            let (mut tables, library, comb, struct_name, prop) = setup_base(LIMITS)?;
            let dag = build_wide_let_dag(
                &mut tables,
                &WideSpec {
                    comb,
                    ty: prop,
                    free_count,
                    far_var,
                    depth: 6,
                    use_proj: is_proj.then_some(struct_name),
                    share_inner_app: false,
                },
            )?;
            let term = term_of(&tables, dag)?;
            let prop_term = term_of(&tables, prop)?;
            let bind_count = far_var.map_or(free_count, |f| f.saturating_add(1));
            for fail_limits in [
                Limits {
                    max_steps: 4,
                    ..LIMITS
                },
                Limits {
                    max_depth: 3,
                    ..LIMITS
                },
                Limits {
                    max_nodes: 40,
                    ..LIMITS
                },
            ] {
                let mut ca = make_core(&tables, &library, fail_limits, Switches::ALL);
                let mut cn = make_core(&tables, &library, fail_limits, Switches::NONE);
                let (Ok(ta), Ok(tn)) = (
                    ca.eval(prop_term, &Scope::empty()),
                    cn.eval(prop_term, &Scope::empty()),
                ) else {
                    continue;
                };
                let (Ok(sa), Ok(sn)) = (
                    bind_locals(&mut ca, bind_count, ta),
                    bind_locals(&mut cn, bind_count, tn),
                ) else {
                    continue;
                };
                let (d0, a0, v0) = (ca.depth, ca.args.len(), ca.heap.vars_len());
                assert_eq!(ca.eval(term, &sa), cn.eval(term, &sn));
                assert_eq!(
                    (
                        ca.depth,
                        ca.args.len(),
                        ca.heap.vars_len(),
                        ca.caches.recall.soft_far.buf.len(),
                        ca.caches.recall.soft_deep.buf.len(),
                    ),
                    (d0, a0, v0, 0, 0)
                );
            }
            let mut core = make_core(&tables, &library, LIMITS, Switches::ALL);
            let stale_ty = core
                .eval(prop_term, &Scope::empty())
                .map_err(|e| format!("{e:?}"))?;
            let stale_scope =
                bind_locals(&mut core, bind_count, stale_ty).map_err(|e| format!("{e:?}"))?;
            assert_eq!(
                core.eval(term, &Scope::empty()),
                Err(Code::from(Fail::Loose))
            );
            assert_eq!(
                (
                    core.caches.recall.soft_far.buf.len(),
                    core.caches.recall.soft_deep.buf.len(),
                ),
                (0, 0)
            );
            core.heap.clear();
            let err = core.eval(term, &stale_scope);
            assert_eq!(err, Err(Code::from(Fail::Invalid)));
            assert_eq!(
                (
                    core.caches.recall.soft_far.buf.len(),
                    core.caches.recall.soft_deep.buf.len(),
                ),
                (0, 0)
            );
        }
    }
    Ok(())
}

#[test]
fn ranges_past_the_far_cap_fall_back_without_touching_soft_far() -> Made<()> {
    for is_proj in [false, true] {
        for (far, in_far, in_deep) in [
            (511_u32, true, false),
            (512, false, true),
            (16_383, false, true),
            (16_384, false, false),
            (20_000, false, false),
        ] {
            let (mut tables, library, comb, struct_name, prop) = setup_base(LIMITS)?;
            let dag = if is_proj {
                build_proj_dag(&mut tables, comb, struct_name, far, 10)?
            } else {
                build_let_dag(&mut tables, comb, prop, far, 10)?
            };
            let term = term_of(&tables, dag)?;
            let prop_term = term_of(&tables, prop)?;
            let mut runs = Vec::new();
            for switches in [Switches::ALL, Switches::NONE] {
                let mut core = make_core(&tables, &library, LIMITS, switches);
                assert_eq!(core.caches.recall.soft_chain.tables_size(), 0);
                let ty = core
                    .eval(prop_term, &Scope::empty())
                    .map_err(|e| format!("{e:?}"))?;
                let scope = bind_locals(&mut core, far.saturating_add(1), ty)
                    .map_err(|e| format!("{e:?}"))?;
                let (v1, v2, steps) =
                    eval_twice(&mut core, term, &scope).map_err(|e| format!("{e:?}"))?;
                assert_eq!(v1, v2);
                assert_eq!(core.caches.recall.soft_chain.tables_size(), 0);
                if (in_far || in_deep) && switches == Switches::ALL {
                    assert_eq!(steps, 35_u64.saturating_add(u64::from(is_proj)));
                    let sf = target_far(&core.caches.recall, in_deep);
                    let words = usize::try_from(far.saturating_sub(28)).map_err(|_| "range")?;
                    let slots = if is_proj { 8 } else { 16 };
                    assert_eq!(sf.words.capacity(), words.saturating_mul(slots));
                    assert_eq!(sf.buf.capacity(), words.saturating_add(1));
                    assert_eq!(sf.slots.capacity(), 256);
                }
                let held_far = core.caches.recall.soft_far.held();
                let held_deep = core.caches.recall.soft_deep.held();
                assert_eq!(core.caches.recall.soft_far.buf.len(), 0);
                assert_eq!(core.caches.recall.soft_deep.buf.len(), 0);
                runs.push((v1, steps, core.heap.size(), held_far, held_deep));
            }
            let (Some(&(va, sa, ha, far_all, deep_all)), Some(&(vn, sn, hn, far_none, deep_none))) =
                (runs.first(), runs.get(1))
            else {
                return Err(String::from("runs"));
            };
            assert_eq!(
                (va, ha, far_none, deep_none),
                (vn, hn, 0, 0),
                "far={far} proj={is_proj}"
            );
            assert!(sa <= sn, "far={far} proj={is_proj} all={sa} none={sn}");
            assert_eq!(
                (far_all > 0, deep_all > 0),
                (in_far, in_deep),
                "far={far} proj={is_proj}"
            );
            if in_far || in_deep {
                assert!(sn > sa.saturating_mul(16), "far={far} proj={is_proj}");
            }
        }
    }
    Ok(())
}

#[test]
fn far_cliffs_past_range_512_stay_monotone_under_every_switch() -> Made<()> {
    for (far, depth, is_proj) in [
        (511_u32, 3_usize, false),
        (512, 3, false),
        (512, 3, true),
        (1023, 2, false),
        (1023, 2, true),
        (16_383, 2, true),
    ] {
        let (mut tables, library, comb, struct_name, prop) = setup_base(LIMITS)?;
        let dag = build_pure_wide_dag(
            &mut tables,
            &WideSpec {
                comb,
                ty: prop,
                free_count: 3,
                far_var: Some(far),
                depth,
                use_proj: is_proj.then_some(struct_name),
                share_inner_app: false,
            },
        )?;
        let term = term_of(&tables, dag)?;
        let ty_term = term_of(&tables, prop)?;
        let bind_count = far.saturating_add(1);
        for kind in [0_u8, 1, 2] {
            let cliff =
                |switches| min_limit(&tables, &library, term, ty_term, bind_count, switches, kind);
            let none = cliff(Switches::NONE)?;
            let all = cliff(Switches::ALL)?;
            let value = cliff(VALUE_ONLY)?;
            assert!(
                all <= none && value <= none,
                "kind={kind} far={far} d={depth} proj={is_proj}: all={all} value={value} none={none}"
            );
        }
    }
    Ok(())
}
