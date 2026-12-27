use alloc::vec::Vec;

use super::super::fail::{Fail, Res};
use super::super::term::{Node, TermId};
use super::super::value::{Cell, EtaEnv, Val};

const MAX_MEMO: usize = 1 << 12;

pub(super) trait Host<'a>: EtaEnv<'a> {
    fn flags(&self) -> (bool, bool);
    fn whnf_full(&mut self, at: Val) -> Res<Val>;
    fn tag(&self, at: Val) -> Val;
    fn set_tag(&mut self, at: Val, tag: Val);
    fn leaf(&mut self, at: Val) -> Res<bool>;
}

pub(super) fn decode(tag: Val) -> Option<bool> {
    (tag != Val::NONE).then_some(tag == Val(2))
}

pub(super) const fn encode(value: bool) -> Val {
    Val(if value { 2 } else { 1 })
}

fn open_local<'a>(host: &mut impl EtaEnv<'a>, near: Val, dom: Val) -> Res<Val> {
    let level = host.heap().level(near).max(host.heap().level(dom));
    host.heap_mut().local(level, dom)
}

fn record<'a>(host: &mut impl Host<'a>, seen: &[Val], value: bool) {
    let tag = encode(value);
    for &at in seen {
        host.set_tag(at, tag);
    }
}

fn peel<'a>(host: &mut impl EtaEnv<'a>, at: Val, term: TermId) -> Res<Val> {
    let (start, mut frame, mut level) = {
        let heap = host.heap();
        (heap.vars_len(), heap.frame(at)?, heap.level(at))
    };
    let result = (|| {
        let mut body = term;
        let mut stepped = false;
        while let Node::Pi(dom, inner) = host.heap().terms.node(body) {
            if stepped {
                host.tick()?;
            }
            stepped = true;
            let domain = host.eval(dom, frame.scope())?;
            let heap = host.heap_mut();
            let local = if heap.terms.get(inner).uses_bound() {
                level = level.max(heap.level(domain));
                let local = heap.local(level, domain)?;
                level = level.checked_add(1).ok_or(Fail::Nodes)?;
                local
            } else {
                Val::NONE
            };
            heap.grow(&mut frame, local)?;
            body = inner;
        }
        if !stepped {
            return Err(Fail::Invalid.into());
        }
        host.eval(body, frame.scope())
    })();
    host.heap_mut().truncate_vars(start);
    result
}

pub(super) fn fields<'a, H: EtaEnv<'a>>(
    host: &mut H,
    mut tail: Val,
    count: usize,
    mut ok: impl FnMut(&mut H, Val) -> Res<bool>,
) -> Res<bool> {
    for _ in 0..count {
        tail = host.as_pi(tail)?.ok_or(Fail::Invalid)?;
        let domain = host.domain(tail)?;
        if !ok(host, domain)? {
            return Ok(false);
        }
        let local = open_local(host, tail, domain)?;
        tail = host.codomain(tail, local)?;
    }
    Ok(true)
}

pub(super) fn run<'a>(host: &mut impl Host<'a>, ty: Val) -> Res<bool> {
    let (v320, memo) = host.flags();
    let mut cur = ty;
    let mut seen = Vec::new();
    let at = loop {
        host.tick()?;
        if cur != ty {
            if let Some(known) = decode(host.tag(cur)) {
                record(host, &seen, known);
                return Ok(known);
            }
            if memo && seen.len() < MAX_MEMO {
                seen.push(cur);
            }
        }
        let at = host.whnf_full(cur)?;
        if at != cur {
            if let Some(known) = decode(host.tag(at)) {
                record(host, &seen, known);
                return Ok(known);
            }
            if memo && seen.len() < MAX_MEMO {
                seen.push(at);
            }
        }
        if !v320 {
            break at;
        }
        match host.heap().cell(at) {
            Cell::Pi { term, .. } => cur = peel(host, at, term)?,
            Cell::PiOf(_) => {
                let dom = host.domain(at)?;
                let local = open_local(host, at, dom)?;
                cur = host.codomain(at, local)?;
            }
            _ => break at,
        }
    };
    let value = host.leaf(at)?;
    record(host, &seen, value);
    Ok(value)
}
