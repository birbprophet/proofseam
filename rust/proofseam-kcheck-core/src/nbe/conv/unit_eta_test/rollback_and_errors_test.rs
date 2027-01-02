use alloc::format;
use alloc::vec::Vec;

use super::super::super::constant::{Constant, Form, Kind, Proof};
use super::super::super::fail::{Code, Fail};
use super::super::super::model::script::{Made, Session};
use super::super::super::state::{Core, Side, Switches};
use super::super::super::term::Node;
use super::super::super::value::{Cell, Val};
use super::{
    BIG_LIMITS, alias_script, build_consecutive_let_pi, build_pi_chain, check_conv_fg, check_unit,
    lookup_term, make_syn_script, measure_core_cliff, parse_unit_script, run_core_tight,
    run_in_fresh, setup_v320, with_base,
};
use crate::level::NameId;
use crate::limits::Limits;

fn without(bit: u32) -> Switches {
    Switches(Switches::ALL.0 & !(1_u32.wrapping_shl(bit)))
}

#[test]
fn cyclic_alias_exhausts_steps_without_poisoning_or_leaking() -> Made<()> {
    let script = parse_unit_script("")?;
    for switches in [Switches::ALL, Switches::NONE] {
        let (res, before, after) =
            run_in_fresh(&script, setup_v320(switches, Limits::DEFAULT), |core| {
                let a = lookup_term(core, "A")?;
                let ty_sort = lookup_term(core, "Type")?;
                let self_cyc = NameId(u32::MAX.saturating_sub(1));
                let left_cyc = NameId(u32::MAX.saturating_sub(2));
                let right_cyc = NameId(u32::MAX.saturating_sub(3));
                let self_const = core.make(Node::Const {
                    name: self_cyc,
                    levels: 0,
                })?;
                let left_const = core.make(Node::Const {
                    name: left_cyc,
                    levels: 0,
                })?;
                let right_const = core.make(Node::Const {
                    name: right_cyc,
                    levels: 0,
                })?;
                let self_body = core.make(Node::pi(a, self_const))?;
                let left_body = core.make(Node::pi(a, right_const))?;
                let right_body = core.make(Node::pi(a, left_const))?;
                for (name, body) in [
                    (self_cyc, self_body),
                    (left_cyc, left_body),
                    (right_cyc, right_body),
                ] {
                    let idx = core.own.constants.len();
                    core.own.by_name.insert(name, idx);
                    core.own.constants.push(Constant {
                        params: 0,
                        arity: 0,
                        ty: ty_sort,
                        kind: Kind::Definition {
                            value: body,
                            rank: 1,
                            native: None,
                            method: 0,
                        },
                        proof: Proof::Never,
                        skip: 0,
                        pmask: 0,
                        form: Form::plain(body),
                    });
                }
                let v1 = core.heap.make(Cell::Const {
                    name: self_cyc,
                    levels: 0,
                })?;
                let v2 = core.heap.make(Cell::Const {
                    name: left_cyc,
                    levels: 0,
                })?;
                for v in [v1, v2] {
                    let vars_before = core.heap.vars_len();
                    core.limits.max_steps = 64;
                    core.ceiling = 64;
                    core.steps = 0;
                    let err = core.unit_like(v);
                    assert_eq!(err, Err(Code::STEPS));
                    assert_eq!(core.heap.vars_len(), vars_before);
                    assert_eq!(core.caches.get(Side::Unit, v), Val::NONE);
                }
                core.limits = Limits::DEFAULT;
                core.ceiling = Limits::DEFAULT.max_steps;
                core.steps = 0;
                let ok_ty = build_pi_chain(core, 8, false, false, "U")?;
                core.unit_like(ok_ty)
            })?;
        assert_eq!(after, before);
        assert_eq!(res, Ok(true));
    }
    Ok(())
}

#[test]
fn vars_len_restored_on_steps_nodes_and_depth_errors() -> Made<()> {
    let syn_script = make_syn_script(128, "U")?;
    let al_script = alias_script(64, "U")?;
    let base_script = parse_unit_script("")?;
    for (label, script) in [("syn", &syn_script), ("alias", &al_script)] {
        let mut s = Session::open(script, setup_v320(Switches::ALL, BIG_LIMITS))
            .map_err(|e| format!("{e:?}"))?;
        s.run(script).map_err(|e| format!("{e:?}"))?;
        s.checker
            .inside(&mut s.own.store, |outer| {
                let cliff = measure_core_cliff(
                    outer,
                    Switches::ALL,
                    true,
                    |_| Ok(()),
                    |c, ()| check_conv_fg(c),
                );
                assert!(cliff.steps > 1, "{label} steps={}", cliff.steps);
                assert!(cliff.nodes > 1, "{label} nodes={}", cliff.nodes);
                assert!(cliff.depth > 0, "{label} depth={}", cliff.depth);
            })
            .map_err(|e| format!("{e:?}"))?;
    }
    let mut s = Session::open(&base_script, setup_v320(Switches::ALL, BIG_LIMITS))
        .map_err(|e| format!("{e:?}"))?;
    s.run(&base_script).map_err(|e| format!("{e:?}"))?;
    s.checker
        .inside(&mut s.own.store, |outer| {
            let prep_dep = |c: &mut Core<'_>| build_pi_chain(c, 64, true, false, "U");
            let dep_cliff = measure_core_cliff(outer, Switches::ALL, true, prep_dep, check_unit);
            assert!(dep_cliff.steps > 1);
            assert!(dep_cliff.nodes > 1);
            assert!(dep_cliff.depth > 0);
            for tight_nodes in [
                dep_cliff.nodes.saturating_sub(1),
                dep_cliff.nodes.saturating_sub(4),
                dep_cliff.nodes >> 1,
            ] {
                let res = run_core_tight(
                    outer,
                    Switches::ALL,
                    Limits {
                        max_nodes: tight_nodes,
                        ..BIG_LIMITS
                    },
                    prep_dep,
                    check_unit,
                );
                assert_eq!(res, Err(Code::from(Fail::Nodes)));
            }
            for tight_depth in [0_u32, dep_cliff.depth.saturating_sub(1)] {
                let res = run_core_tight(
                    outer,
                    Switches::ALL,
                    Limits {
                        max_depth: tight_depth,
                        ..BIG_LIMITS
                    },
                    prep_dep,
                    check_unit,
                );
                assert_eq!(res, Err(Code::DEPTH));
            }
            let prep_let = |c: &mut Core<'_>| build_consecutive_let_pi(c, 64, "U");
            let let_cliff = measure_core_cliff(outer, Switches::ALL, true, prep_let, check_unit);
            assert!(let_cliff.steps > 1);
            assert!(let_cliff.depth > 0);
        })
        .map_err(|e| format!("{e:?}"))?;
    Ok(())
}

#[test]
fn unit_cache_unwinds_in_order_only_on_success_and_resets() -> Made<()> {
    with_base(|outer| {
        for switches in [Switches::ALL, without(6), Switches::NONE] {
            for (len, cod, expected) in [
                (32_usize, "Bool", false),
                (4096, "U", true),
                (4500, "U", true),
            ] {
                let result = run_core_tight(
                    outer,
                    switches,
                    BIG_LIMITS,
                    |_| Ok(()),
                    |c, ()| {
                        let a = lookup_term(c, "A")?;
                        let mut term = lookup_term(c, cod)?;
                        let scope = c.heap.scope(0)?;
                        let mut suffixes = Vec::new();
                        for _ in 0..len {
                            suffixes.push(c.eval(term, &scope)?);
                            term = c.make(Node::pi(a, term))?;
                        }
                        let ty = c.eval(term, &scope)?;
                        c.caches.begin_pending();
                        c.limits.max_steps = 16;
                        c.ceiling = 16;
                        c.steps = 0;
                        assert_eq!(c.unit_like(ty), Err(Code::STEPS));
                        assert!(
                            c.caches
                                .pending
                                .iter()
                                .flatten()
                                .all(|&(side, _)| side != Side::Unit)
                        );
                        c.limits = BIG_LIMITS;
                        c.ceiling = BIG_LIMITS.max_steps;
                        c.steps = 0;
                        assert_eq!(c.unit_like(ty)?, expected);
                        let writes = c
                            .caches
                            .pending
                            .iter()
                            .flatten()
                            .filter_map(|&(side, v)| (side == Side::Unit).then_some(v));
                        if switches.has(6) {
                            assert!(
                                writes.eq(suffixes
                                    .iter()
                                    .skip(len.saturating_sub(4096))
                                    .copied()
                                    .chain([ty]))
                            );
                            assert_eq!(
                                c.caches.get(Side::Unit, ty),
                                Val(if expected { 2 } else { 1 })
                            );
                        } else {
                            assert_eq!(writes.count(), 0);
                            assert_eq!(c.caches.get(Side::Unit, ty), Val::NONE);
                        }
                        c.caches.end_pending();
                        assert_eq!(c.caches.get(Side::Unit, ty), Val::NONE);
                        assert!(
                            suffixes
                                .into_iter()
                                .all(|v| c.caches.get(Side::Unit, v) == Val::NONE)
                        );
                        assert_eq!(c.unit_like(ty)?, expected);
                        c.reset();
                        assert_eq!(c.caches.held().iter().sum::<usize>(), 0);
                        Ok(())
                    },
                );
                assert_eq!(result, Ok(()));
            }
        }
    })
}
