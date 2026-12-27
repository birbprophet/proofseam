use super::super::fail::{Code, Fail, Res};
use super::super::recall::{Key, WIDE};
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
    Recalled(&'s Key),
    Recall(&'s Key, Val),
    Eval(TermId, &'s Scope),
    EvalApp(TermId, TermId, &'s Scope),
    Enter,
    Leave,
}

pub(super) trait Host<'a> {
    fn heap(&mut self) -> &mut Heap<'a>;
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
    enabled: bool,
    inline_only: bool,
) -> Res<Val> {
    let heap = host.heap();
    let info = heap.terms.get(term);
    let shared = heap.terms.shared(term, info);
    if !eligible(enabled, info, shared, inline_only) {
        return run(host, scope, op);
    }
    hit(Event::EvalShared);
    let mut key = Key::EMPTY;
    if let Err(err) = host.heap().key(term, scope, &mut key) {
        if err == Code::from(Fail::Nodes) {
            return run(host, scope, op);
        }
        return Err(err);
    }
    let known = host.req(Req::Recalled(&key))?;
    if known != Val::NONE {
        hit(Event::EvalSharedHit);
        return Ok(known);
    }
    let value = run(host, scope, op)?;
    let _ = host.req(Req::Recall(&key, value))?;
    Ok(value)
}

#[inline]
fn run<'a>(host: &mut impl Host<'a>, scope: &Scope, op: Op) -> Res<Val> {
    match op {
        Op::App(f, x) => host.req(Req::EvalApp(f, x, scope)),
        Op::Let(value, body) => {
            let base = host.heap().vars_len();
            let _ = host.req(Req::Enter)?;
            let result = (|| {
                let value = host.req(Req::Eval(value, scope))?;
                let inner = host.heap().bind(scope, value)?;
                host.req(Req::Eval(body, &inner))
            })();
            let _ = host.req(Req::Leave);
            host.heap().truncate_vars(base);
            result
        }
        Op::Proj(name, idx, value) => {
            let _ = host.req(Req::Enter)?;
            let value = host.req(Req::Eval(value, scope));
            let _ = host.req(Req::Leave);
            let value = value?;
            host.heap().make(Cell::Proj { name, idx, value })
        }
    }
}
