use alloc::vec::Vec;

use super::super::super::fail::{Fail, Res};
use super::super::super::library::Library;
use super::super::super::recall::WarmBinders;
use super::super::super::state::{Core, Switches};
use super::super::super::tables::Tables;
use super::super::super::term::Node;
use super::super::super::value::{Scope, Val};
use super::{BIG_LIMITS, Capture};
use crate::limits::Limits;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Warmth {
    Warm,
    OneSlot,
    Cold,
}

#[derive(Clone, Copy, Debug)]
struct TailMix {
    tails: u32,
    depth: u32,
    index: u32,
    lam: bool,
    count: u32,
}

type Spent = Vec<(u64, usize)>;

impl TailMix {
    fn run(
        self,
        switches: Switches,
        limits: Limits,
        warmth: Warmth,
        last: Capture,
    ) -> Res<(bool, Spent)> {
        let tables = Tables::new(BIG_LIMITS, BIG_LIMITS.max_nodes);
        let library = Library::new(Vec::new());
        let mut core = Core::new(&tables, &library, limits, switches, true, None);
        let binder = if self.lam { Node::Lam } else { Node::Pi };
        let zero = core.levels.zero();
        let one = core.levels.succ(zero).ok_or(Fail::Nodes)?;
        let two = core.levels.succ(one).ok_or(Fail::Nodes)?;
        let prop = core.make(Node::Sort(zero))?;
        let dom = core.eval(prop, &Scope::empty())?;
        let values = (core.sort(one)?, core.sort(two)?);
        let leaf = core.make(Node::BVar(self.depth.saturating_add(self.index)))?;
        let mut tails = Vec::new();
        for pattern in 0..self.tails {
            let mut tail = leaf;
            for nest in (0..self.depth).rev() {
                let bit = self.depth.saturating_sub(nest.saturating_add(1));
                let ty = if bit < 6 && pattern.wrapping_shr(bit) & 1 == 1 {
                    core.make(Node::BVar(nest.saturating_add(self.index)))?
                } else {
                    prop
                };
                tail = core.make(binder(ty, tail))?;
            }
            tails.push(tail);
        }
        let mut spent = Vec::new();
        for occurrence in 0..self.count {
            let pick = occurrence.checked_rem(self.tails).unwrap_or_default();
            let tail = tails
                .get(usize::try_from(pick).unwrap_or(usize::MAX))
                .copied()
                .ok_or(Fail::Nodes)?;
            let capture = if occurrence.saturating_add(1) == self.count {
                last
            } else {
                Capture::Equal
            };
            let even = pick & 1 == 0;
            let value = match capture {
                Capture::Missing => Val::NONE,
                Capture::Swapped if even => values.1,
                Capture::Swapped => values.0,
                _ if even => values.0,
                _ => values.1,
            };
            let left = core.make(binder(prop, tail))?;
            let var = core.make(Node::BVar(self.index.saturating_add(occurrence)))?;
            let right = core.make(binder(var, tail))?;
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
            if warmth == Warmth::Cold {
                core.heap.warm_binders = WarmBinders::default();
            }
            let before = (core.heap.vars_len(), core.heap.size(), core.steps);
            let result = core.conv(a, b);
            assert_eq!(core.heap.vars_len(), before.0);
            if !result? {
                return Ok((false, spent));
            }
            if warmth == Warmth::OneSlot {
                for slot in &mut core.heap.warm_binders.slots {
                    if slot.first() != Some(&tail.0) {
                        *slot = Default::default();
                    }
                }
            }
            spent.push((
                core.steps.saturating_sub(before.2),
                core.heap.size().saturating_sub(before.1),
            ));
        }
        Ok((true, spent))
    }
}

fn total(spent: &[(u64, usize)]) -> u64 {
    spent
        .iter()
        .map(|&(steps, _)| steps)
        .fold(0, u64::saturating_add)
}

#[test]
fn alternating_open_tails_stay_warm_in_one_bounded_table() -> Res<()> {
    for lam in [false, true] {
        for index in [2, 30, 31, 64, 130] {
            let mix = TailMix {
                tails: 64,
                depth: 24,
                index,
                lam,
                count: 256,
            };
            let (ok, warm) = mix.run(Switches::ALL, BIG_LIMITS, Warmth::Warm, Capture::Equal)?;
            let (cold_ok, cold) =
                mix.run(Switches::ALL, BIG_LIMITS, Warmth::Cold, Capture::Equal)?;
            let (none_ok, none) =
                mix.run(Switches::NONE, BIG_LIMITS, Warmth::Cold, Capture::Equal)?;
            assert!(ok && cold_ok && none_ok);
            let (first, rest) = warm.split_at(64);
            assert!(
                first.iter().zip(&cold).all(|(hot, cold)| hot.0 <= cold.0),
                "{mix:?}"
            );
            assert!(
                rest.iter().all(|&spent| spent == (3, 0)),
                "{mix:?} {rest:?}"
            );
            assert!(
                cold.iter().chain(&none).all(|&(steps, _)| steps > 24),
                "{mix:?} {cold:?}"
            );
            assert!(total(&warm).saturating_mul(3) < total(&cold), "{mix:?}");
            assert!(total(&cold) <= total(&none), "{mix:?}");
        }
    }
    Ok(())
}

fn chain_spent(core: &mut Core<'_>, length: u32, order: &[u32], warmth: Warmth) -> Res<Spent> {
    let zero = core.levels.zero();
    let prop = core.make(Node::Sort(zero))?;
    let near = core.make(Node::BVar(0))?;
    let far = core.make(Node::BVar(1))?;
    let mut chain = alloc::vec![near];
    for _ in 0..length {
        let inner = chain.last().copied().ok_or(Fail::Nodes)?;
        chain.push(core.make(Node::Pi(near, inner))?);
    }
    chain.reverse();
    let top = Scope::empty();
    let mut local = core.eval(prop, &top)?;
    let mut pairs = Vec::new();
    for &body in chain.iter().skip(1) {
        let (left, right) = (
            core.make(Node::Pi(near, body))?,
            core.make(Node::Pi(far, body))?,
        );
        let scope = core.heap.bind(&top, local)?;
        let a = core.eval(left, &scope)?;
        let scope = core.heap.bind(&scope, local)?;
        let b = core.eval(right, &scope)?;
        let level = core
            .heap
            .level(a)
            .max(core.heap.level(b))
            .max(core.heap.level(local));
        pairs.push((a, b));
        local = core.heap.local(level, local)?;
    }
    let mut spent = Vec::new();
    for &at in order {
        let (a, b) = pairs
            .get(usize::try_from(at).unwrap_or(usize::MAX))
            .copied()
            .ok_or(Fail::Nodes)?;
        assert_ne!(a, b);
        if warmth == Warmth::Cold {
            core.heap.warm_binders = WarmBinders::default();
        }
        let before = (core.heap.vars_len(), core.heap.size(), core.steps);
        assert!(core.conv(a, b)?);
        assert_eq!(core.heap.vars_len(), before.0);
        spent.push((
            core.steps.saturating_sub(before.2),
            core.heap.size().saturating_sub(before.1),
        ));
    }
    Ok(spent)
}

#[test]
fn nested_open_chains_hit_outer_to_inner_and_inner_to_outer() -> Res<()> {
    let length = 1024_u32;
    let inward: Vec<u32> = (0..length.saturating_sub(1)).collect();
    let outward: Vec<u32> = inward.iter().rev().copied().collect();
    let tables = Tables::new(BIG_LIMITS, BIG_LIMITS.max_nodes);
    let library = Library::new(Vec::new());
    for order in [&inward, &outward] {
        let mut runs = Vec::new();
        for (switches, warmth) in [
            (Switches::ALL, Warmth::Warm),
            (Switches::ALL, Warmth::Cold),
            (Switches::NONE, Warmth::Cold),
        ] {
            let mut core = Core::new(&tables, &library, BIG_LIMITS, switches, true, None);
            runs.push(chain_spent(&mut core, length, order, warmth)?);
        }
        let [warm, cold, none] = runs.as_slice() else {
            return Err(Fail::Nodes.into());
        };
        let n = u64::from(length);
        assert!(
            warm.iter()
                .skip(1)
                .all(|&spent| spent.1 == 0 && spent.0 <= 8),
            "{:?}",
            warm.get(..24)
        );
        assert!(total(warm) < n.saturating_mul(8), "{}", total(warm));
        assert!(
            total(cold) > n.saturating_mul(n).checked_div(4).unwrap_or_default(),
            "{}",
            total(cold)
        );
        assert!(total(cold) <= total(none));
    }
    let mut core = Core::new(&tables, &library, BIG_LIMITS, Switches::ALL, true, None);
    let warmed = chain_spent(&mut core, 64, &[0, 1], Warmth::Warm)?;
    assert_ne!(core.heap.warm_binders.slots.len(), 0);
    assert_ne!(core.heap.warm_binders.words.capacity(), 0);
    core.reset();
    assert_eq!(core.heap.warm_binders, WarmBinders::default());
    assert_eq!(core.heap.warm_binders.slots.capacity(), 0);
    assert_eq!(core.heap.warm_binders.words.capacity(), 0);
    let cleared = chain_spent(&mut core, 64, &[1], Warmth::Warm)?;
    let mut fresh = Core::new(&tables, &library, BIG_LIMITS, Switches::ALL, true, None);
    assert_eq!(cleared, chain_spent(&mut fresh, 64, &[1], Warmth::Warm)?);
    assert!(
        warmed
            .get(1)
            .zip(cleared.first())
            .is_some_and(|(hot, cold)| hot.0 < cold.0)
    );
    Ok(())
}

#[test]
fn multi_tail_controls_reject_tampered_missing_and_swapped_captures() -> Res<()> {
    for lam in [false, true] {
        for index in [2, 30, 31, 64, 130, 255] {
            let mix = TailMix {
                tails: 64,
                depth: 12,
                index,
                lam,
                count: 130,
            };
            for (switches, warmth) in [
                (Switches::ALL, Warmth::Warm),
                (Switches::ALL, Warmth::Cold),
                (Switches::NONE, Warmth::Cold),
            ] {
                assert!(!mix.run(switches, BIG_LIMITS, warmth, Capture::Different)?.0);
                assert_eq!(
                    mix.run(switches, BIG_LIMITS, warmth, Capture::Missing),
                    Err(Fail::Loose.into())
                );
                let (ok, spent) = mix.run(switches, BIG_LIMITS, warmth, Capture::Swapped)?;
                assert!(ok);
                assert!(
                    spent.last().is_some_and(|&(steps, _)| steps > 12),
                    "{mix:?}"
                );
            }
        }
    }
    Ok(())
}

fn least(high: u64, mut passes: impl FnMut(u64) -> bool) -> u64 {
    let (mut low, mut high) = (0_u64, high);
    assert!(passes(high));
    while low < high {
        let mid = low.midpoint(high);
        if passes(mid) {
            high = mid;
        } else {
            low = mid.saturating_add(1);
        }
    }
    for limit in high.saturating_sub(4)..=high.saturating_add(4) {
        assert_eq!(passes(limit), limit >= high, "{limit} around {high}");
    }
    assert!(passes(high.saturating_mul(2)));
    high
}

#[test]
fn multi_tail_budget_cliffs_are_monotone_in_fresh_checkers() -> Res<()> {
    for lam in [false, true] {
        for index in [2, 31, 130] {
            let mix = TailMix {
                tails: 8,
                depth: 12,
                index,
                lam,
                count: 40,
            };
            let mut cliffs = Vec::new();
            for (switches, warmth) in [
                (Switches::ALL, Warmth::Warm),
                (Switches::ALL, Warmth::OneSlot),
                (Switches::ALL, Warmth::Cold),
                (Switches::NONE, Warmth::Cold),
            ] {
                let passes = |limits: Limits| {
                    mix.run(switches, limits, warmth, Capture::Equal)
                        .is_ok_and(|(ok, _)| ok)
                };
                let steps = least(1 << 20, |max_steps| {
                    passes(Limits {
                        max_steps,
                        ..BIG_LIMITS
                    })
                });
                let nodes = least(1 << 20, |max_nodes| {
                    passes(Limits {
                        max_nodes: u32::try_from(max_nodes).unwrap_or(u32::MAX),
                        ..BIG_LIMITS
                    })
                });
                let depth = least(1 << 10, |max_depth| {
                    passes(Limits {
                        max_depth: u32::try_from(max_depth).unwrap_or(u32::MAX),
                        ..BIG_LIMITS
                    })
                });
                cliffs.push((steps, nodes, depth));
            }
            let [warm, single, cold, none] = cliffs.as_slice() else {
                return Err(Fail::Nodes.into());
            };
            assert!(
                warm.0 < single.0 && single.0 <= cold.0,
                "{mix:?} {cliffs:?}"
            );
            assert!(
                warm.1 <= single.1 && warm.2 <= single.2,
                "{mix:?} {cliffs:?}"
            );
            assert!(warm.0 < cold.0 && cold.0 <= none.0, "{mix:?} {cliffs:?}");
            assert!(warm.1 <= cold.1 && warm.1 <= none.1, "{mix:?} {cliffs:?}");
            assert!(warm.2 <= cold.2 && warm.2 <= none.2, "{mix:?} {cliffs:?}");
        }
    }
    Ok(())
}
