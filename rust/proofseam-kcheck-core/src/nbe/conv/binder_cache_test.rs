#[path = "binder_cache_test/deep_dag_and_random_test.rs"]
mod deep_dag_and_random_test;
#[path = "binder_cache_test/dense_and_shift_test.rs"]
mod dense_and_shift_test;
#[path = "binder_cache_test/reservation_and_reset_test.rs"]
mod reservation_and_reset_test;
#[path = "binder_cache_test/sparse_keys_test.rs"]
mod sparse_keys_test;
#[path = "binder_cache_test/wide_capture_test.rs"]
mod wide_capture_test;

use super::super::super::fail::{Fail, Res};
use super::super::super::state::Core;
use super::super::super::term::{Node, TermId};
use super::super::super::value::{Scope, Val};
use crate::limits::Limits;

const BIG: Limits = Limits {
    max_depth: 1 << 15,
    max_steps: 1 << 24,
    max_nodes: 1 << 20,
};

struct Rng(u64);

impl Rng {
    const fn next(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }

    fn below(&mut self, bound: u32) -> u32 {
        let lim = u64::from(bound.max(1));
        u32::try_from(self.next().checked_rem(lim).unwrap_or(0)).unwrap_or(0)
    }
}

fn build_none_far_tail(core: &mut Core<'_>, depth: u32, lam: bool) -> Res<(TermId, TermId)> {
    let zero = core.levels.zero();
    let prop = core.make(Node::Sort(zero))?;
    let binder = if lam { Node::lam } else { Node::pi };
    let cap_at_dom0 = depth.saturating_add(2);
    let cap_at_leaf = cap_at_dom0.saturating_add(depth);
    let mut tail = core.make(Node::BVar(cap_at_leaf))?;
    let mut step = 0_u32;
    while step.saturating_add(1) < depth {
        tail = core.make(binder(prop, tail))?;
        step = step.saturating_add(1);
    }
    let far = core.make(Node::BVar(cap_at_dom0))?;
    let tail = core.make(binder(far, tail))?;
    Ok((prop, tail))
}

fn build_live_far_tail(core: &mut Core<'_>, depth: u32, lam: bool) -> Res<(TermId, TermId)> {
    let zero = core.levels.zero();
    let prop = core.make(Node::Sort(zero))?;
    let one = core.levels.succ(zero).ok_or(Fail::Nodes)?;
    let ty = core.make(Node::Sort(one))?;
    let binder = if lam { Node::lam } else { Node::pi };
    let b1 = core.make(Node::BVar(1))?;
    let inner_k = core.make(Node::lam(ty, b1))?;
    let k = core.make(Node::lam(prop, inner_k))?;
    let prev = core.make(Node::BVar(0))?;
    let cap_at_dom0 = depth.saturating_add(2);
    let mut tail = core.make(Node::BVar(cap_at_dom0.saturating_add(depth)))?;
    let mut step = depth.saturating_sub(1);
    while step > 0 {
        let far = core.make(Node::BVar(cap_at_dom0.saturating_add(step)))?;
        let app = core.make(Node::app(k, far))?;
        let dom = core.make(Node::app(app, prev))?;
        tail = core.make(binder(dom, tail))?;
        step = step.saturating_sub(1);
    }
    let first = core.make(Node::BVar(cap_at_dom0))?;
    let tail = core.make(binder(first, tail))?;
    Ok((prop, tail))
}

fn build_sticky_far_tail(core: &mut Core<'_>, depth: u32, lam: bool) -> Res<(TermId, TermId)> {
    let zero = core.levels.zero();
    let prop = core.make(Node::Sort(zero))?;
    let binder = if lam { Node::lam } else { Node::pi };
    let mut tail = prop;
    let mut step = 0_u32;
    while step.saturating_add(1) < depth {
        tail = core.make(binder(prop, tail))?;
        step = step.saturating_add(1);
    }
    let far = core.make(Node::BVar(depth.saturating_add(2)))?;
    let tail = core.make(binder(far, tail))?;
    Ok((prop, tail))
}

fn close_with(
    core: &mut Core<'_>,
    root: u32,
    term: TermId,
    step0: Val,
    filler: Val,
    captured: Val,
    depth: u32,
) -> Res<Val> {
    let mut scope = core.heap.scope(root)?;
    core.heap.extend(&mut scope, captured)?;
    for _ in 0..depth {
        core.heap.extend(&mut scope, filler)?;
    }
    core.heap.extend(&mut scope, step0)?;
    core.eval(term, &scope)
}

fn distinct_outer_dom(core: &mut Core<'_>, prop: TermId, tag: u32) -> Res<TermId> {
    if tag == 0 {
        return core.make(Node::BVar(0));
    }
    let zero = core.levels.zero();
    let one = core.levels.succ(zero).ok_or(Fail::Nodes)?;
    let ty = core.make(Node::Sort(one))?;
    let mut cur = prop;
    for _ in 0..tag {
        cur = core.make(Node::Let(ty, prop, cur))?;
    }
    Ok(cur)
}

#[derive(Clone, Copy)]
struct PairSpec {
    root: u32,
    tail: TermId,
    prop: TermId,
    tag: u32,
    step0: Val,
    filler: Val,
    left_cap: Val,
    right_cap: Val,
    depth: u32,
    lam: bool,
}

fn wrap_pair(core: &mut Core<'_>, spec: PairSpec) -> Res<(Val, Val)> {
    let binder = if spec.lam { Node::lam } else { Node::pi };
    let left_term = core.make(binder(spec.prop, spec.tail))?;
    let right_dom = distinct_outer_dom(core, spec.prop, spec.tag)?;
    let right_term = core.make(binder(right_dom, spec.tail))?;
    let a = close_with(
        core,
        spec.root,
        left_term,
        spec.step0,
        spec.filler,
        spec.left_cap,
        spec.depth,
    )?;
    let b = close_with(
        core,
        spec.root,
        right_term,
        spec.step0,
        spec.filler,
        spec.right_cap,
        spec.depth,
    )?;
    Ok((a, b))
}

fn measure_conv(core: &mut Core<'_>, a: Val, b: Val) -> Res<(bool, u64, usize)> {
    let vars = core.heap.vars_len();
    let size = core.heap.size();
    let steps = core.steps;
    let eq = core.conv(a, b)?;
    assert_eq!(core.heap.vars_len(), vars);
    Ok((
        eq,
        core.steps.saturating_sub(steps),
        core.heap.size().saturating_sub(size),
    ))
}

fn build_three_slot_scope(
    core: &mut Core<'_>,
    outer_len: u32,
    slots: [(u32, Val); 3],
    step0: Val,
) -> Res<Scope> {
    let mut scope = Scope::empty();
    for pos in 0..outer_len {
        let idx_in_tail = outer_len.saturating_sub(pos);
        let val = slots
            .iter()
            .find_map(|&(slot_idx, slot_val)| (idx_in_tail == slot_idx).then_some(slot_val))
            .unwrap_or_else(|| {
                if pos.saturating_add(1) == outer_len {
                    step0
                } else {
                    Val::NONE
                }
            });
        core.heap.extend(&mut scope, val)?;
    }
    Ok(scope)
}

fn build_dense_capture_pair(
    core: &mut Core<'_>,
    captures: u32,
    offset: u32,
    replace_at: u32,
) -> Res<(TermId, TermId, TermId)> {
    let zero = core.levels.zero();
    let prop = core.make(Node::Sort(zero))?;
    let mut suffix = prop;
    for i in (replace_at.saturating_add(1)..captures).rev() {
        let idx = i.saturating_mul(2).saturating_add(offset);
        let v = core.make(Node::BVar(idx))?;
        suffix = core.make(Node::pi(v, suffix))?;
    }
    let orig_dom = core.make(Node::BVar(
        replace_at.saturating_mul(2).saturating_add(offset),
    ))?;
    let mut orig = core.make(Node::pi(orig_dom, suffix))?;
    let mut changed = core.make(Node::pi(prop, suffix))?;
    for i in (0..replace_at).rev() {
        let idx = i.saturating_mul(2).saturating_add(offset);
        let v = core.make(Node::BVar(idx))?;
        orig = core.make(Node::pi(v, orig))?;
        changed = core.make(Node::pi(v, changed))?;
    }
    Ok((prop, orig, changed))
}
