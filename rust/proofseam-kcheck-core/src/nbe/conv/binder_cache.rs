use super::super::fail::{Fail, Res};
use super::super::recall::Fixed;
use super::super::table::{Memo, pair, split};
use super::super::tally::{Event, hit};
use super::super::term::{Node, Term, TermId, Terms};
use super::super::value::{Heap, Scope, Val, pair_key as key};

const LARGE: u32 = 8;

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
    terms: &'a Terms<'a>,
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

fn probe(ctx: &Ctx<'_>, left: (TermId, u32), right: (TermId, u32)) -> Option<bool> {
    if !ctx.cache_conv {
        return None;
    }
    let (li, ri) = (ctx.terms.get(left.0), ctx.terms.get(right.0));
    if !li.closed() || !ri.closed() {
        return None;
    }
    let large = li.size() > LARGE && ri.size() > LARGE;
    if large && left.0 == right.0 && (li.params() == 0 || left.1 == right.1) {
        return Some(true);
    }
    let (lv, rv) = (
        closed_val(ctx, left.0, li, left.1)?,
        closed_val(ctx, right.0, ri, right.1)?,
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
                    let ctx = Ctx {
                        terms: &heap.terms,
                        fixed,
                        rooted,
                        conv,
                        cache_conv: on,
                    };
                    probe(&ctx, (left, scope.root()), (right, frame.root()))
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
    match result? {
        Step::Decided(eq) => Ok(eq),
        Step::Stuck(first, second) => host.conv(first, second),
    }
}
