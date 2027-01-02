use alloc::format;
use alloc::vec::Vec;

use super::super::super::fail::{Code, Fail, Res};
use super::super::super::library::Library;
use super::super::super::model::script::{LIMITS, Made};
use super::super::super::state::{Core, Switches};
use super::super::super::tables::Tables;
use super::super::super::term::Node;
use super::super::super::value::{Cell, Scope, Val};
use super::super::super::{Checker, Entry};
use super::{make_core, push_node, setup_base, term_of};
use crate::env::ReducibilityHint;
use crate::expr::ExportNode;
use crate::level::{Level, NameId};
use crate::limits::Limits;
use crate::policy::AxiomPolicy;

#[derive(Clone, Copy, Debug)]
enum ErasedLets {
    Identity,
    Allocating,
    Open,
}

fn erased_let_pair(core: &mut Core<'_>, shape: ErasedLets) -> Res<(Val, Val)> {
    use super::super::super::constant::{Constant, Form, Kind, Proof};
    let zero = core.levels.zero();
    let one = core.levels.succ(zero).ok_or(Fail::Nodes)?;
    let prop = core.make(Node::Sort(zero))?;
    let ty = core.make(Node::Sort(one))?;
    let var = core.make(Node::BVar(0))?;
    let open = matches!(shape, ErasedLets::Open);
    let mut body = prop;
    let mut pi = prop;
    for _ in 0..if open { 1024 } else { 128 } {
        body = match shape {
            ErasedLets::Allocating => {
                pi = core.make(Node::pi(prop, pi))?;
                core.make(Node::Let(ty, body, pi))?
            }
            ErasedLets::Open => core.make(Node::Let(ty, var, body))?,
            ErasedLets::Identity => core.make(Node::Let(ty, body, var))?,
        };
    }
    let dom = if open { ty } else { prop };
    let simple = if matches!(shape, ErasedLets::Allocating) {
        core.make(Node::pi(prop, prop))?
    } else {
        prop
    };
    let left = core.make(Node::pi(dom, simple))?;
    let right = core.make(Node::pi(dom, body))?;
    let first = core.eval(left, &Scope::empty())?;
    let second = core.eval(right, &Scope::empty())?;
    let arrow = core.make(Node::pi(ty, ty))?;
    let value = core.make(Node::lam(ty, prop))?;
    let name = NameId(u32::MAX.saturating_sub(1));
    core.own.by_name.insert(name, core.own.constants.len());
    core.own.constants.push(Constant {
        params: 0,
        arity: 0,
        ty: arrow,
        kind: Kind::Definition {
            value,
            rank: u64::MAX,
            native: None,
            method: 0,
        },
        proof: Proof::Never,
        skip: 0,
        pmask: 0,
        form: Form::plain(value),
    });
    let erase = core.heap.make(Cell::Const { name, levels: 0 })?;
    Ok((
        core.heap.apply(erase, &[first])?,
        core.heap.apply(erase, &[second])?,
    ))
}

#[test]
fn speculative_let_comparison_preserves_erasing_fallback() -> Res<()> {
    let tables = Tables::new(Limits::DEFAULT, Limits::DEFAULT.max_nodes);
    let library = Library::new(Vec::new());
    for switches in [Switches::ALL, Switches::NONE] {
        for (shape, cached, nodes) in [
            (ErasedLets::Identity, 11, 1),
            (ErasedLets::Allocating, 12, 2),
            (ErasedLets::Open, 12, 3),
        ] {
            let steps = if switches == Switches::ALL {
                cached
            } else {
                15_u64
            };
            for cap in [16, steps, steps.saturating_sub(1)] {
                let mut core = make_core(&tables, &library, Limits::DEFAULT, switches);
                let (left, right) = erased_let_pair(&mut core, shape)?;
                core.steps = 0;
                core.limits.max_depth = 4;
                core.limits.max_steps = cap;
                core.ceiling = cap;
                let before = core.heap.size();
                let recall = format!("{:?}", core.caches.recall);
                let result = core.conv(left, right);
                assert_eq!(
                    result,
                    if cap < steps {
                        Err(Code::STEPS)
                    } else {
                        Ok(true)
                    },
                    "{shape:?} {switches:?} {cap}"
                );
                assert_eq!(core.steps, steps);
                if result.is_ok() {
                    assert_eq!(core.heap.size().saturating_sub(before), nodes);
                }
                assert_eq!(core.caches.recall.held(), 0);
                assert_eq!(format!("{:?}", core.caches.recall), recall);
                assert_eq!(
                    (
                        core.depth,
                        core.elided_depth,
                        core.outer_eval_frames,
                        core.heap.vars_len()
                    ),
                    (0, 0, 0, 0)
                );
                assert!(!core.speculating);
            }
        }
    }
    Ok(())
}

#[test]
fn nested_apps_and_beta_share_the_live_frame_budget() -> Made<()> {
    for beta in [false, true] {
        let (mut tables, library, _, _, prop) = setup_base(LIMITS)?;
        let zero = tables.push_level(Level::Zero).ok_or("zero")?;
        let one = tables.push_level(Level::Succ(zero)).ok_or("one")?;
        let ty = push_node(&mut tables, ExportNode::Sort(one))?;
        let var = push_node(&mut tables, ExportNode::BVar(0))?;
        let mut inner = var;
        for _ in 0..9 {
            inner = push_node(&mut tables, ExportNode::Let(ty, var, inner))?;
            let _ = push_node(&mut tables, ExportNode::Lam(ty, inner))?;
        }
        let lambda = push_node(
            &mut tables,
            ExportNode::Lam(ty, if beta { inner } else { var }),
        )?;
        let mut outer = push_node(
            &mut tables,
            ExportNode::App(var, if beta { prop } else { inner }),
        )?;
        for _ in 0..7 {
            outer = push_node(&mut tables, ExportNode::Let(ty, outer, var))?;
            let _ = push_node(&mut tables, ExportNode::Lam(ty, outer))?;
        }
        let lambda = term_of(&tables, lambda)?;
        let prop = term_of(&tables, prop)?;
        let outer = term_of(&tables, outer)?;
        let inner = term_of(&tables, inner)?;
        for switches in [Switches::ALL, Switches::NONE] {
            for max_nodes in [9, 15, 16, 17] {
                let mut core = make_core(
                    &tables,
                    &library,
                    Limits {
                        max_nodes,
                        ..LIMITS
                    },
                    switches,
                );
                let setup = |c: &mut Core<'_>| -> Res<_> {
                    let f = c.eval(lambda, &Scope::empty())?;
                    let x = c.eval(prop, &Scope::empty())?;
                    Ok((c.heap.bind(&Scope::empty(), f)?, if beta { x } else { f }))
                };
                let (scope, expected) = setup(&mut core).map_err(|e| format!("{e:?}"))?;
                for _ in 0..2 {
                    let result = core.eval(outer, &scope);
                    assert_eq!(
                        result,
                        if max_nodes < 16 {
                            Err(Fail::Nodes.into())
                        } else {
                            Ok(expected)
                        }
                    );
                    assert_eq!(
                        (
                            core.outer_eval_frames,
                            core.depth,
                            core.args.len(),
                            core.heap.vars_len()
                        ),
                        (0, 0, 0, 1)
                    );
                }
                let scope = core
                    .heap
                    .bind(&scope, expected)
                    .map_err(|e| format!("{e:?}"))?;
                assert_eq!(core.eval(inner, &scope), Ok(expected));
                assert_eq!(core.outer_eval_frames, 0);
            }
        }
    }
    Ok(())
}

#[test]
fn checker_accepts_deep_let_bodies_and_rejects_changed_witnesses() -> Made<()> {
    use crate::error::KernelError;
    for (depth, max_depth) in [(512, 512), (32_770, 32_768)] {
        for switches in [Switches::ALL, Switches::NONE] {
            let limits = Limits {
                max_depth,
                ..Limits::DEFAULT
            };
            let mut tables = Tables::new(limits, limits.max_nodes);
            let zero = tables.push_level(Level::Zero).ok_or("zero")?;
            let one = tables.push_level(Level::Succ(zero)).ok_or("one")?;
            let two = tables.push_level(Level::Succ(one)).ok_or("two")?;
            let prop = push_node(&mut tables, ExportNode::Sort(zero))?;
            let ty = push_node(&mut tables, ExportNode::Sort(one))?;
            let domain = push_node(&mut tables, ExportNode::Sort(two))?;
            let var = push_node(&mut tables, ExportNode::BVar(0))?;
            let mut body = var;
            for _ in 0..depth {
                body = push_node(&mut tables, ExportNode::Let(domain, var, body))?;
                let _ = push_node(&mut tables, ExportNode::Lam(domain, body))?;
            }
            let f = tables.intern_name("identity").ok_or("identity")?;
            let good = tables.intern_name("good").ok_or("good")?;
            let bad = tables.intern_name("bad").ok_or("bad")?;
            let empty = tables.intern_levels(&[]).ok_or("empty")?;
            let id = push_node(&mut tables, ExportNode::Const(f, empty))?;
            let arrow = push_node(&mut tables, ExportNode::Forall(domain, domain))?;
            let identity = push_node(&mut tables, ExportNode::Lam(domain, var))?;
            let applied = push_node(&mut tables, ExportNode::App(identity, body))?;
            let lambda = push_node(&mut tables, ExportNode::Lam(domain, applied))?;
            let goal = push_node(&mut tables, ExportNode::App(id, ty))?;
            let entry = |name, ty, value| Entry {
                name,
                params: &[],
                ty,
                value,
                hints: Some(ReducibilityHint::Regular(0)),
            };
            let mut checker =
                Checker::new(&mut tables, AxiomPolicy::strict(), limits, switches, true)
                    .map_err(|e| format!("{e:?}"))?;
            assert_eq!(
                checker.admit_entry(&mut tables, &entry(f, arrow, lambda)),
                Ok(())
            );
            assert_eq!(
                checker.admit_entry(&mut tables, &entry(good, goal, prop)),
                Ok(())
            );
            assert!(matches!(
                checker.admit_entry(&mut tables, &entry(bad, goal, ty)),
                Err(KernelError::TypeMismatch { .. })
            ));
            assert_eq!(checker.checked(), 2);
        }
    }
    Ok(())
}
