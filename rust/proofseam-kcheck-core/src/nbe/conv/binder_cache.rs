use alloc::vec::Vec;

use super::super::fail::{Fail, Res};
use super::super::recall::Fixed;
use super::super::table::{Memo, hash1, index, pair, split};
use super::super::tally::{Event, hit};
use super::super::term::{Node, Term, TermId};
use super::super::value::{Heap, Scope, Val, pair_key as key};

const LARGE: u32 = 8;
const MAX_CAPTURE_RANGE: u32 = 256;
const NEAR_VARS: u32 = 31;
const NEAR_MASK: u32 = u32::MAX.wrapping_shr(1);
const WARM_START: usize = 1 << 10;
const WARM_SLOTS: usize = 1 << 15;
pub(super) const WARM_WORDS: usize = 1 << 20;
const WARM_RUN: usize = 1 << 12;
const WARM_PROBE: usize = 8;
type Slot = [u32; 5];

pub(super) trait Host<'a> {
    fn parts(&mut self) -> (&mut Heap<'a>, &Fixed, (&Memo, &Memo), (bool, bool, u64));
    fn tick(&mut self) -> Res<()>;
    fn eval(&mut self, term: TermId, scope: &Scope) -> Res<Val>;
    fn conv(&mut self, a: Val, b: Val) -> Res<bool>;
}

enum Step {
    Decided(bool),
    Stuck(Val, Val),
}

struct Ctx<'a> {
    heap: &'a Heap<'a>,
    fixed: &'a Fixed,
    rooted: &'a Memo,
    conv: &'a Memo,
    level: u32,
    evictions: u64,
}

fn closed_val(ctx: &Ctx<'_>, term: TermId, info: &Term, root: u32) -> Option<Val> {
    let val = if root == 0 || info.params() == 0 {
        ctx.fixed.get(term)
    } else {
        Val(split(ctx.rooted.get(pair(term.0, root))?).1)
    };
    val.some()
}

fn home(term: u32, root: u32) -> usize {
    index(hash1(pair(term, root)))
}

fn window(len: usize, start: usize) -> impl Iterator<Item = usize> {
    let mask = len.wrapping_sub(1);
    (0..len.min(WARM_PROBE)).map(move |offset| start.wrapping_add(offset) & mask)
}

fn grow(slots: &mut Vec<Slot>) {
    let size = slots.len().saturating_mul(2).clamp(WARM_START, WARM_SLOTS);
    let old = core::mem::replace(slots, alloc::vec![[0; 5]; size]);
    let mask = old.len().wrapping_sub(1);
    for (at, entry @ [term, root, _, _, len]) in old.into_iter().enumerate() {
        if len == 0 {
            continue;
        }
        let start = home(term, root);
        let offset = at.wrapping_sub(start) & mask;
        if let Some(slot) = slots.get_mut(start.wrapping_add(offset) & size.wrapping_sub(1)) {
            *slot = entry;
        }
    }
}

impl Heap<'_> {
    fn captured(
        &self,
        term: TermId,
        info: &Term,
    ) -> Option<impl Iterator<Item = u32> + Clone + use<>> {
        let near = info.mask & NEAR_MASK;
        let far = if info.uses_far() {
            let range = self.terms.range(term, info);
            if range > MAX_CAPTURE_RANGE {
                return None;
            }
            NEAR_VARS..range
        } else {
            0..0
        };
        let near = (0..NEAR_VARS).filter(move |&idx| near & 1_u32.wrapping_shl(idx) != 0);
        Some(near.chain(far))
    }

    fn same(&self, scope: &Scope, frame: &Scope, idx: u32) -> Option<u32> {
        let value = self.peek(scope, idx);
        (value != Val::NONE && value == self.peek(frame, idx)).then_some(value.0)
    }

    fn warmed(
        &self,
        term: TermId,
        info: &Term,
        scope: &Scope,
        frame: &Scope,
        level: u32,
        evictions: u64,
    ) -> Option<u32> {
        let warm = &self.warm_binders;
        let slots = &warm.slots;
        let root = scope.root();
        let mut held = window(slots.len(), home(term.0, root))
            .filter_map(|at| slots.get(at))
            .filter(|&&[seen, owner, incoming, start, len]| {
                len != 0
                    && seen == term.0
                    && owner == root
                    && incoming == level
                    && (warm.evictions == evictions || warm.last_outer == Some(start))
            })
            .peekable();
        held.peek()?;
        let refs = self.captured(term, info)?;
        held.find(|&&[_, _, _, start, len]| {
            let start = index(start);
            warm.words
                .get(start..start.saturating_add(index(len)))
                .is_some_and(|stored| {
                    stored
                        .iter()
                        .map(|&word| Some(word))
                        .eq(refs.clone().map(|idx| self.same(scope, frame, idx)))
                })
        })
        .map(|&[_, _, _, start, _]| start)
    }

    fn capture<'b>(
        &self,
        term: TermId,
        scope: &Scope,
        frame: &Scope,
        buf: &'b mut [u32],
    ) -> Option<&'b [u32]> {
        let refs = self.captured(term, self.terms.get(term))?;
        let mut count = 0;
        for idx in refs {
            *buf.get_mut(count)? = self.same(scope, frame, idx)?;
            count = count.saturating_add(1);
        }
        buf.get(..count).filter(|words| !words.is_empty())
    }

    #[inline(never)]
    fn settle(&mut self, staged: &[(TermId, Scope, Scope, u32)], evictions: u64) {
        let mut budget = WARM_RUN;
        let mut outer = true;
        let mut buf = [0; 256];
        for &(term, scope, frame, level) in staged {
            let Some(fresh) = self.capture(term, &scope, &frame, &mut buf) else {
                continue;
            };
            if fresh.len() > budget {
                break;
            }
            budget = budget.saturating_sub(fresh.len());
            let warm = &mut self.warm_binders;
            if warm.evictions != evictions
                || warm.words.len().saturating_add(fresh.len()) > WARM_WORDS
            {
                if !outer {
                    break;
                }
                warm.words.clear();
                warm.slots.clear();
                warm.evictions = evictions;
                warm.last_outer = None;
            }
            let (Ok(start), Ok(len)) =
                (u32::try_from(warm.words.len()), u32::try_from(fresh.len()))
            else {
                break;
            };
            if self.place([term.0, scope.root(), level, start, len], fresh, outer) {
                self.warm_binders.words.extend_from_slice(fresh);
                if outer {
                    self.warm_binders.last_outer = Some(start);
                }
            }
            outer = false;
        }
    }

    fn place(&mut self, entry: Slot, fresh: &[u32], outer: bool) -> bool {
        let warm = &mut self.warm_binders;
        let (slots, words) = (&mut warm.slots, &warm.words);
        let [term, root, level, _, _] = entry;
        loop {
            if slots.is_empty() {
                grow(slots);
            }
            let start = home(term, root);
            let mut free = None;
            for at in window(slots.len(), start) {
                let Some(&[seen, owner, incoming, from, len]) = slots.get(at) else {
                    continue;
                };
                if len == 0 {
                    free = free.or(Some(at));
                    continue;
                }
                let from = index(from);
                let stored = words.get(from..from.saturating_add(index(len)));
                if seen == term && owner == root && incoming == level && stored == Some(fresh) {
                    return false;
                }
            }
            let full = slots.len() >= WARM_SLOTS;
            let mask = slots.len().wrapping_sub(1);
            let target = free.or_else(|| (full && outer).then_some(start & mask));
            if let Some(slot) = target.and_then(|at| slots.get_mut(at)) {
                *slot = entry;
                return true;
            }
            if full {
                return false;
            }
            grow(slots);
        }
    }
}

fn probe(
    ctx: &Ctx<'_>,
    left: (TermId, &Scope),
    right: (TermId, &Scope),
    matched: &mut Option<u32>,
) -> Option<bool> {
    let (li, ri) = (ctx.heap.terms.get(left.0), ctx.heap.terms.get(right.0));
    let large = li.size() > LARGE && ri.size() > LARGE;
    if large && left.0 == right.0 && (li.params() == 0 || left.1.root() == right.1.root()) {
        if li.closed() {
            return Some(true);
        }
        *matched = ctx
            .heap
            .warmed(left.0, li, left.1, right.1, ctx.level, ctx.evictions);
        return matched.map(|_| true);
    }
    if !li.closed() || !ri.closed() {
        return None;
    }
    let (lv, rv) = (
        closed_val(ctx, left.0, li, left.1.root())?,
        closed_val(ctx, right.0, ri, right.1.root())?,
    );
    if large && lv == rv {
        return Some(true);
    }
    if let Some(known) = ctx.conv.get(key(lv, rv)) {
        hit(Event::ConvCached);
        return Some(known != 0);
    }
    None
}

pub(super) fn run<'a>(
    host: &mut impl Host<'a>,
    a: Val,
    b: Val,
    mut left: TermId,
    mut right: TermId,
) -> Res<bool> {
    let (heap, _, _, (cache_conv, can_record, mut generation)) = host.parts();
    let start = heap.vars_len();
    let mut staged = Vec::new();
    let mut matched = None;
    let (mut scope, mut frame) = (heap.opened(a)?, heap.opened(b)?);
    let mut level = heap.level(a).max(heap.level(b));
    let result = (|| -> Res<Step> {
        let mut stepped = false;
        loop {
            let (ln, rn) = {
                let (heap, _, _, _) = host.parts();
                (heap.terms.node(left), heap.terms.node(right))
            };
            let ((ty, body), (own, inner)) = match (ln, rn) {
                (Node::Pi(dom_l, body_l), Node::Pi(dom_r, body_r))
                | (Node::Lam(dom_l, body_l), Node::Lam(dom_r, body_r)) => {
                    ((dom_l, body_l), (dom_r, body_r))
                }
                _ => break,
            };
            if stepped && cache_conv {
                let hit_val = {
                    let (heap, fixed, (rooted, conv), (_, _, evictions)) = host.parts();
                    if staged.is_empty() {
                        generation = evictions;
                    }
                    let ctx = Ctx {
                        heap,
                        fixed,
                        rooted,
                        conv,
                        level,
                        evictions,
                    };
                    probe(&ctx, (left, &scope), (right, &frame), &mut matched)
                };
                if let Some(eq) = hit_val {
                    return Ok(Step::Decided(eq));
                }
                let info = host.parts().0.terms.get(left);
                let rooted = info.params() == 0 || scope.root() == frame.root();
                let open = !info.closed() && info.size() > LARGE;
                if can_record && left == right && rooted && open && staged.len() < WARM_RUN {
                    staged.push((left, scope, frame, level));
                }
            }
            stepped = true;
            host.tick()?;
            let (dom, exp) = (host.eval(ty, &scope)?, host.eval(own, &frame)?);
            if !host.conv(dom, exp)? {
                return Ok(Step::Decided(false));
            }
            let (heap, _, _, _) = host.parts();
            let used = heap.terms.get(body).uses_bound() || heap.terms.get(inner).uses_bound();
            let local = if used {
                level = level.max(heap.level(dom));
                let local = heap.local(level, dom)?;
                level = level.checked_add(1).ok_or(Fail::Nodes)?;
                local
            } else {
                Val::NONE
            };
            heap.bind_pair(&mut scope, &mut frame, local)?;
            (left, right) = (body, inner);
        }
        Ok(Step::Stuck(
            host.eval(left, &scope)?,
            host.eval(right, &frame)?,
        ))
    })();
    let completed = matches!(result, Ok(Step::Decided(true)))
        || matches!(result, Ok(Step::Stuck(first, second)) if first == second);
    let (heap, _, _, (_, _, current)) = host.parts();
    if completed && can_record {
        if !staged.is_empty() {
            if matched.is_some() && generation == current {
                generation = heap.warm_binders.evictions;
            }
            heap.settle(&staged, generation);
        } else if matched.is_some() {
            heap.warm_binders.last_outer = matched;
        }
    }
    heap.truncate_vars(start);
    match result? {
        Step::Decided(eq) => Ok(eq),
        Step::Stuck(first, second) => host.conv(first, second),
    }
}
