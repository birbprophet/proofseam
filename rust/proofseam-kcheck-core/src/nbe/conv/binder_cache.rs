use super::super::fail::{Fail, Res};
use super::super::recall::Fixed;
use super::super::table::{Memo, index, pair, split};
use super::super::tally::{Event, hit};
use super::super::term::{Node, Term, TermId};
use super::super::value::{Heap, Scope, Val, pair_key as key};

const LARGE: u32 = 8;
const MAX_CAPTURE_RANGE: u32 = 256;

pub(super) trait Host<'a> {
    fn parts(&mut self) -> (&mut Heap<'a>, &Fixed, &Memo, &Memo, bool);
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
    cache_conv: bool,
}

fn closed_val(ctx: &Ctx<'_>, term: TermId, info: &Term, root: u32) -> Option<Val> {
    let val = if root == 0 || info.params() == 0 {
        ctx.fixed.get(term)
    } else {
        Val(split(ctx.rooted.get(pair(term.0, root))?).1)
    };
    val.some()
}

fn warm_slot(term: TermId) -> (usize, u32, u32) {
    let page = term.0 >> 5;
    (index(page & 127), page, 1_u32.wrapping_shl(term.0))
}

impl Heap<'_> {
    fn warmed(&self, term: TermId, root: u32) -> bool {
        let (slot, page, bit) = warm_slot(term);
        let Some(&entry) = self.warm_binders.1.get(slot) else {
            return false;
        };
        let (owner, bits) = split(entry);
        self.warm_binders.0 == root && owner == page && bits & bit != 0
    }

    fn mark_walk(&mut self, mut term: TermId, end: TermId, root: u32) {
        let (first, first_page, _) = warm_slot(term);
        if self.warm_binders.0 != root {
            self.warm_binders.0 = root;
            self.warm_binders.1.fill(0);
        }
        while term != end {
            let (slot, page, bit) = warm_slot(term);
            if slot == first && page != first_page {
                break;
            }
            let Some(entry) = self.warm_binders.1.get_mut(slot) else {
                break;
            };
            let (owner, bits) = split(*entry);
            *entry = pair(page, if owner == page { bits | bit } else { bit });
            let (Node::Pi(_, body) | Node::Lam(_, body)) = self.terms.node(term) else {
                break;
            };
            term = body;
        }
    }

    fn same_captures(&self, term: TermId, info: &Term, scope: &Scope, frame: &Scope) -> bool {
        let same = |idx| {
            let value = self.peek(scope, idx);
            value != Val::NONE && value == self.peek(frame, idx)
        };
        let mut mask = info.mask;
        while mask != 0 {
            let idx = mask.trailing_zeros();
            mask &= mask.wrapping_sub(1);
            if mask == 0 && info.uses_far() {
                let range = self.terms.range(term, info);
                return range <= MAX_CAPTURE_RANGE && (idx..range).all(same);
            }
            if !same(idx) {
                return false;
            }
        }
        true
    }
}

fn probe(ctx: &Ctx<'_>, left: (TermId, &Scope), right: (TermId, &Scope)) -> Option<bool> {
    if !ctx.cache_conv {
        return None;
    }
    let (li, ri) = (ctx.heap.terms.get(left.0), ctx.heap.terms.get(right.0));
    let large = li.size() > LARGE && ri.size() > LARGE;
    if large
        && left.0 == right.0
        && (li.params() == 0 || left.1.root() == right.1.root())
        && (li.closed()
            || ctx.heap.warmed(left.0, left.1.root())
                && ctx.heap.same_captures(left.0, li, left.1, right.1))
    {
        return Some(true);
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
    let (heap, _, _, _, cache_conv) = host.parts();
    let start = heap.vars_len();
    let (mut scope, mut frame) = (heap.opened(a)?, heap.opened(b)?);
    let mut level = heap.level(a).max(heap.level(b));
    let mut pending = None;
    let result = (|| -> Res<Step> {
        let mut stepped = false;
        loop {
            let (ln, rn) = {
                let (heap, _, _, _, _) = host.parts();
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
                    let (heap, fixed, rooted, conv, on) = host.parts();
                    if pending.is_none() && left == right {
                        let info = heap.terms.get(left);
                        if !info.closed()
                            && info.size() > LARGE
                            && (info.params() == 0 || scope.root() == frame.root())
                        {
                            pending = Some(left);
                        }
                    }
                    let ctx = Ctx {
                        heap,
                        fixed,
                        rooted,
                        conv,
                        cache_conv: on,
                    };
                    probe(&ctx, (left, &scope), (right, &frame))
                };
                if let Some(eq) = hit_val {
                    return Ok(Step::Decided(eq));
                }
            }
            stepped = true;
            host.tick()?;
            let (dom, exp) = (host.eval(ty, &scope)?, host.eval(own, &frame)?);
            if !host.conv(dom, exp)? {
                return Ok(Step::Decided(false));
            }
            let (heap, _, _, _, _) = host.parts();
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
    host.parts().0.truncate_vars(start);
    let equal = match result? {
        Step::Decided(eq) => eq,
        Step::Stuck(first, second) => host.conv(first, second)?,
    };
    if equal
        && let Some(first) = pending
        && first != left
    {
        host.parts().0.mark_walk(first, left, scope.root());
    }
    Ok(equal)
}
