use alloc::vec::Vec;

use super::super::super::fail::{Code, Fail, Res};
use super::super::super::library::Library;
use super::super::super::model::script::{LIMITS, Random};
use super::super::super::recall::WarmBinders;
use super::super::super::state::{Core, Switches};
use super::super::super::tables::Tables;
use super::super::super::term::Node;
use super::super::super::value::{Scope, Val};
use super::{BIG_LIMITS, Capture, without};
use crate::limits::Limits;

#[derive(Clone, Copy, Debug)]
struct OpenDag {
    depth: u32,
    index: u32,
    lam: bool,
    count: u32,
}

impl OpenDag {
    fn run(self, switches: Switches, limits: Limits, capture: Capture) -> Res<(bool, u64)> {
        let tables = Tables::new(BIG_LIMITS, BIG_LIMITS.max_nodes);
        let library = Library::new(Vec::new());
        let mut core = Core::new(&tables, &library, limits, switches, true, None);
        let binder = if self.lam { Node::lam } else { Node::pi };
        let zero = core.levels.zero();
        let prop = core.make(Node::Sort(zero))?;
        let dom = core.eval(prop, &Scope::empty())?;
        let mut tail = core.make(Node::BVar(self.depth.saturating_add(self.index)))?;
        for _ in 0..self.depth {
            tail = core.make(binder(prop, tail))?;
        }
        let left = core.make(binder(prop, tail))?;
        let level = core.levels.succ(zero).ok_or(Fail::Nodes)?;
        for occurrence in 0..self.count {
            let var = core.make(Node::BVar(self.index.saturating_add(occurrence)))?;
            let right = core.make(binder(var, tail))?;
            let capture = if occurrence.saturating_add(1) == self.count {
                capture
            } else {
                Capture::Equal
            };
            let value = if capture == Capture::Missing {
                Val::NONE
            } else {
                core.sort(level)?
            };
            let mut close = |term, val| {
                let mut scope = Scope::empty();
                for _ in 0..=occurrence {
                    core.heap.extend(&mut scope, dom)?;
                }
                core.heap.extend(&mut scope, val)?;
                for _ in 1..self.index {
                    core.heap.extend(&mut scope, dom)?;
                }
                core.eval(term, &scope)
            };
            let a = close(left, value)?;
            let b = if capture == Capture::Different {
                close(left, dom)?
            } else {
                close(right, value)?
            };
            assert_ne!(a, b);
            if switches == Switches::ALL && core.heap.terms.get(tail).uses_bound() {
                core.heap.local(0, dom)?;
            }
            let before = (core.heap.vars_len(), core.heap.size(), core.steps);
            let result = core.conv(a, b);
            assert_eq!(core.heap.vars_len(), before.0);
            if !result? {
                return Ok((false, core.steps));
            }
            if switches == Switches::ALL && occurrence != 0 && self.depth >= 4 && self.index < 256 {
                assert_eq!(core.steps.saturating_sub(before.2), 3, "{self:?}");
                assert_eq!(core.heap.size(), before.1);
            }
        }
        Ok((true, core.steps))
    }
}

#[test]
fn shared_open_binders_scale_with_occurrences_and_respect_limits() -> Res<()> {
    for lam in [false, true] {
        for index in [2, 30, 31, 63, 64, 129] {
            for depth in [32_u32, 96] {
                let dag = OpenDag {
                    depth,
                    index,
                    lam,
                    count: depth,
                };
                let (ok, fast) = dag.run(Switches::ALL, BIG_LIMITS, Capture::Equal)?;
                let (slow_ok, slow) = dag.run(Switches::NONE, BIG_LIMITS, Capture::Equal)?;
                let n = u64::from(depth);
                assert!(ok && slow_ok);
                assert_eq!(fast, 1_u64.saturating_add(n.saturating_mul(6)));
                assert_eq!(
                    slow,
                    1_u64.saturating_add(n.saturating_mul(n.saturating_mul(3).saturating_add(6)))
                );
                assert!(
                    dag.run(without(4), BIG_LIMITS, Capture::Equal)?.1 > fast.saturating_mul(5)
                );
            }
        }
    }
    for depth in 1..=3 {
        let tiny = OpenDag {
            depth,
            index: 2,
            lam: false,
            count: 3,
        };
        assert_eq!(
            tiny.run(Switches::ALL, BIG_LIMITS, Capture::Equal),
            tiny.run(without(4), BIG_LIMITS, Capture::Equal)
        );
    }
    let dag = OpenDag {
        depth: 40,
        index: 64,
        lam: false,
        count: 3,
    };
    for switches in [Switches::NONE, Switches::ALL] {
        let (ok, max_steps) = dag.run(switches, BIG_LIMITS, Capture::Equal)?;
        assert!(ok);
        let tight = Limits {
            max_steps,
            max_nodes: 267,
            max_depth: 1,
        };
        assert_eq!(
            dag.run(switches, tight, Capture::Equal),
            Ok((true, max_steps))
        );
        for (limits, error) in [
            (
                Limits {
                    max_steps: max_steps.saturating_sub(1),
                    ..tight
                },
                Code::STEPS,
            ),
            (
                Limits {
                    max_nodes: tight.max_nodes.saturating_sub(1),
                    ..tight
                },
                Fail::Nodes.into(),
            ),
            (
                Limits {
                    max_depth: 0,
                    ..tight
                },
                Code::DEPTH,
            ),
        ] {
            assert_eq!(dag.run(switches, limits, Capture::Equal), Err(error));
        }
        assert!(dag.run(Switches::ALL, tight, Capture::Equal)?.0);
    }
    Ok(())
}

#[test]
fn open_binder_dags_differentiate_live_missing_and_tampered_captures() -> Res<()> {
    let mut rng = Random::new(0x0359_F26B);
    for index in [2, 30, 31, 63, 64, 130, 256].into_iter().chain(
        (0..32).map(|_| 2_u32.saturating_add(u32::try_from(rng.below(160)).unwrap_or_default())),
    ) {
        for lam in [false, true] {
            let dag = OpenDag {
                depth: index.wrapping_rem(47).saturating_add(4),
                index,
                lam,
                count: 3,
            };
            for switches in [Switches::ALL, Switches::NONE] {
                for dag in [OpenDag { count: 1, ..dag }, dag] {
                    assert!(dag.run(switches, BIG_LIMITS, Capture::Equal)?.0);
                    assert!(!dag.run(switches, BIG_LIMITS, Capture::Different)?.0);
                    assert_eq!(
                        dag.run(switches, BIG_LIMITS, Capture::Missing),
                        Err(Fail::Loose.into())
                    );
                }
            }
        }
    }
    Ok(())
}

fn chained_open_budget(switches: Switches, max_depth: u32, skip_first: bool) -> Res<bool> {
    let limits = Limits {
        max_depth,
        ..LIMITS
    };
    let tables = Tables::new(limits, limits.max_nodes);
    let library = Library::new(Vec::new());
    let mut core = Core::new(&tables, &library, limits, switches, true, None);
    let zero = core.levels.zero();
    let one = core.levels.succ(zero).ok_or(Fail::Nodes)?;
    let prop = core.make(Node::Sort(zero))?;
    let ty = core.make(Node::Sort(one))?;
    let var = core.make(Node::BVar(0))?;
    let d = core.make(Node::Let(ty, prop, var))?;
    let top = Scope::empty();
    if !skip_first {
        let leaf = core.make(Node::BVar(3))?;
        let inner = core.make(Node::pi(prop, leaf))?;
        let body = core.make(Node::pi(prop, inner))?;
        let tail = core.make(Node::pi(d, body))?;
        let left = core.make(Node::pi(ty, tail))?;
        let right = core.make(Node::pi(var, tail))?;
        let value = core.eval(ty, &top)?;
        let scope = core.heap.bind(&top, value)?;
        let a = core.eval(left, &scope)?;
        let b = core.eval(right, &scope)?;
        assert!(core.conv(a, b)?);
        assert_eq!(core.fixed.get(d) != Val::NONE, switches == Switches::ALL);
        assert_eq!(
            !core.heap.warm_binders.slots.is_empty(),
            switches == Switches::ALL
        );
    }
    let mut outer = |term| {
        let dom = core.make(Node::pi(term, prop))?;
        let pi = core.make(Node::pi(dom, prop))?;
        core.eval(pi, &top)
    };
    let (a, b) = (outer(d)?, outer(prop)?);
    let result = core.conv(a, b);
    core.reset();
    assert_eq!(core.heap.warm_binders, WarmBinders::default());
    result
}

#[test]
fn first_open_walk_preserves_later_closed_evaluation_depth() {
    for switches in [Switches::ALL, Switches::NONE] {
        for skip_first in [false, true] {
            let warm = !skip_first && switches == Switches::ALL;
            assert_eq!(
                chained_open_budget(switches, 2, skip_first),
                if warm { Ok(true) } else { Err(Code::DEPTH) }
            );
            assert_eq!(chained_open_budget(switches, 3, skip_first), Ok(true));
        }
    }
}

fn changed_function_budget(switches: Switches, max_depth: u32, change: bool) -> Res<bool> {
    let limits = Limits {
        max_depth,
        ..LIMITS
    };
    let tables = Tables::new(limits, limits.max_nodes);
    let library = Library::new(Vec::new());
    let mut core = Core::new(&tables, &library, limits, switches, true, None);
    let zero = core.levels.zero();
    let one = core.levels.succ(zero).ok_or(Fail::Nodes)?;
    let prop = core.make(Node::Sort(zero))?;
    let ty = core.make(Node::Sort(one))?;
    let var = core.make(Node::BVar(0))?;
    let d = core.make(Node::Let(ty, prop, var))?;
    let function = core.make(Node::BVar(2))?;
    let app = core.make(Node::app(function, prop))?;
    let leaf = core.make(Node::BVar(3))?;
    let inner = core.make(Node::pi(prop, leaf))?;
    let body = core.make(Node::pi(prop, inner))?;
    let tail = core.make(Node::pi(app, body))?;
    let left = core.make(Node::pi(ty, tail))?;
    let right = core.make(Node::pi(var, tail))?;
    let top = Scope::empty();
    let value = core.eval(ty, &top)?;
    for result in [prop, if change { d } else { prop }] {
        let lam = core.make(Node::lam(ty, result))?;
        let captured = core.eval(lam, &top)?;
        let scope = core.heap.bind(&top, captured)?;
        let scope = core.heap.bind(&scope, value)?;
        let a = core.eval(left, &scope)?;
        let b = core.eval(right, &scope)?;
        assert!(core.conv(a, b)?);
        assert_eq!(
            core.fixed.get(d) != Val::NONE,
            result == d && switches == Switches::ALL
        );
    }
    let mut outer = |mut term| {
        for _ in 0..3 {
            term = core.make(Node::pi(term, prop))?;
        }
        core.eval(term, &top)
    };
    let (a, b) = (outer(d)?, outer(prop)?);
    core.conv(a, b)
}

#[test]
fn changed_open_function_capture_preserves_later_beta_warmup() {
    for switches in [Switches::ALL, Switches::NONE] {
        for change in [false, true] {
            let warm = change && switches == Switches::ALL;
            assert_eq!(
                changed_function_budget(switches, 3, change),
                if warm { Ok(true) } else { Err(Code::DEPTH) }
            );
            assert_eq!(changed_function_budget(switches, 4, change), Ok(true));
        }
    }
}
