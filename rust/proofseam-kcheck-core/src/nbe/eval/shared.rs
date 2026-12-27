use super::super::fail::{Code, Fail, Res};
use super::super::recall::{Found, Key, Recall, WIDE};
use super::super::tally::{Event, hit};
use super::super::term::{Term, TermId};
use super::super::value::{Cell, Heap, Scope, Val};
use crate::level::NameId;

const LARGE: u32 = 8;

#[derive(Clone, Copy)]
pub(super) enum Op {
    App(TermId, TermId),
    Let(TermId, TermId),
    Proj(NameId, u32, TermId),
}

pub(super) enum Req<'s> {
    Eval(TermId, &'s Scope),
    EvalApp(TermId, TermId, &'s Scope),
    Enter,
    Leave,
}

pub(super) trait Host<'a> {
    fn parts(&mut self) -> (&mut Heap<'a>, &mut Recall, bool, bool);
    fn req(&mut self, req: Req<'_>) -> Res<Val>;
}

#[inline]
pub(super) fn eligible(enabled: bool, info: &Term, shared: bool, inline_only: bool) -> bool {
    enabled
        && info.size() > LARGE
        && !info.closed()
        && shared
        && (!inline_only
            || (!info.uses_far()
                && usize::try_from(info.mask.count_ones())
                    .is_ok_and(|n| n <= WIDE.saturating_sub(2))))
}

#[inline]
pub(super) fn dispatch<'a>(
    host: &mut impl Host<'a>,
    term: TermId,
    scope: &Scope,
    op: Op,
    inline_only: bool,
) -> Res<Val> {
    let (heap, _, enabled, _) = host.parts();
    let info = heap.terms.get(term);
    let shared = heap.terms.shared(term, info);
    if !eligible(enabled, info, shared, inline_only) {
        return run(host, scope, op);
    }
    hit(Event::EvalShared);
    let mut key = Key::EMPTY;
    let (heap, _, _, _) = host.parts();
    match heap.key(term, scope, &mut key) {
        Ok(()) => {}
        Err(err) if inline_only && err == Code::from(Fail::Nodes) => return run(host, scope, op),
        Err(err) => return Err(err),
    }
    let (_, recall, _, _) = host.parts();
    let known = if inline_only {
        recall.find_soft(&key)
    } else {
        recall.find(&key).value
    };
    if known != Val::NONE {
        hit(Event::EvalSharedHit);
        return Ok(known);
    }
    let value = run(host, scope, op)?;
    let (_, recall, on, pending) = host.parts();
    if on && inline_only {
        recall.store_soft(&key, value, pending);
    } else if on {
        let found = Found {
            value,
            ty: Val::NONE,
        };
        recall.store(&key, found, pending);
    }
    Ok(value)
}

#[inline]
fn run<'a>(host: &mut impl Host<'a>, scope: &Scope, op: Op) -> Res<Val> {
    match op {
        Op::App(f, x) => host.req(Req::EvalApp(f, x, scope)),
        Op::Let(value, body) => {
            let base = host.parts().0.vars_len();
            let _ = host.req(Req::Enter)?;
            let result = (|| {
                let value = host.req(Req::Eval(value, scope))?;
                let inner = host.parts().0.bind(scope, value)?;
                host.req(Req::Eval(body, &inner))
            })();
            let _ = host.req(Req::Leave);
            host.parts().0.truncate_vars(base);
            result
        }
        Op::Proj(name, idx, value) => {
            let _ = host.req(Req::Enter)?;
            let value = host.req(Req::Eval(value, scope));
            let _ = host.req(Req::Leave);
            let value = value?;
            host.parts().0.make(Cell::Proj { name, idx, value })
        }
    }
}
