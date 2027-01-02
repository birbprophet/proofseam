use alloc::vec::Vec;

use super::super::fail::Code;
use super::super::table::{Val, pair};
use super::super::term::{self, TermId};
#[cfg(test)]
use super::heap_reserve_probe;
use super::{Cell, Heap, Reach, Scope, reserve_vec};

pub(in crate::nbe) fn pair_key(a: Val, b: Val) -> u64 {
    if a <= b {
        pair(a.0, b.0)
    } else {
        pair(b.0, a.0)
    }
}

pub(in crate::nbe) fn failed_key(a: Val, b: Val) -> u64 {
    if a <= b {
        pair(b.0, a.0)
    } else {
        pair(a.0, b.0)
    }
}

pub(in crate::nbe) trait EtaEnv<'a> {
    fn heap(&self) -> &Heap<'a>;
    fn heap_mut(&mut self) -> &mut Heap<'a>;
    fn tick(&mut self) -> Result<(), Code>;
    fn pay(&mut self, count: usize) -> Result<(), Code>;
    fn infer(&mut self, at: Val) -> Result<Val, Code>;
    fn as_pi(&mut self, at: Val) -> Result<Option<Val>, Code>;
    fn eval(&mut self, term: TermId, scope: &Scope) -> Result<Val, Code>;
    fn domain(&mut self, at: Val) -> Result<Val, Code>;
    fn codomain(&mut self, at: Val, value: Val) -> Result<Val, Code>;
    fn conv(&mut self, a: Val, b: Val) -> Result<bool, Code>;
    fn applied(&mut self, target: Val, arg: Val) -> Result<Val, Code>;
}

fn apply_eta<'a, E: EtaEnv<'a>>(env: &mut E, target: Val, locals: &[Val]) -> Result<Val, Code> {
    if let &[single] = locals {
        return env.applied(target, single);
    }
    if matches!(env.heap().cell(target), Cell::App { .. }) {
        let count = env.heap().args(target).len();
        env.pay(count)?;
    }
    env.heap_mut().apply(target, locals)
}

pub(in crate::nbe) fn run_eta<'a, E: EtaEnv<'a>>(
    env: &mut E,
    a: Val,
    b: Val,
) -> Result<bool, Code> {
    if !matches!(env.heap().cell(a), Cell::Lam { .. })
        || matches!(env.heap().cell(b), Cell::Lam { .. })
    {
        return Ok(false);
    }
    let ty = env.infer(b)?;
    let Some((tail, locals)) = peel_eta(env, a, b, ty, None)? else {
        return Ok(false);
    };
    let right = apply_eta(env, b, &locals)?;
    env.conv(tail, right)
}

pub(in crate::nbe) fn run_partial_eta<'a, E: EtaEnv<'a>>(
    env: &mut E,
    a: Val,
    b: Val,
    wanted: usize,
) -> Result<bool, Code> {
    let have = env.heap().app_arity(a);
    if have >= wanted {
        return Ok(false);
    }
    let ty = env.infer(a)?;
    let other = env.infer(b)?;
    if !env.conv(ty, other)? {
        return Ok(false);
    }
    let Some((_, locals)) = peel_eta(env, a, b, ty, Some(wanted.saturating_sub(have)))? else {
        return Ok(false);
    };
    let left = apply_eta(env, a, &locals)?;
    let right = apply_eta(env, b, &locals)?;
    env.conv(left, right)
}

fn peel_eta<'a, E: EtaEnv<'a>>(
    env: &mut E,
    mut a: Val,
    b: Val,
    mut ty: Val,
    mut limit: Option<usize>,
) -> Result<Option<(Val, Vec<Val>)>, Code> {
    let full = limit.is_none();
    let mut spine = EtaSpine::new(env.heap(), a, b, ty);
    while if full {
        matches!(env.heap().cell(a), Cell::Lam { .. })
    } else {
        limit.is_some_and(|n| n > 0)
    } {
        let Some(pi) = env.as_pi(ty)? else {
            if full {
                return Ok(None);
            }
            break;
        };
        spine.note(env.heap(), a, pi);
        let step = match (full, env.heap().cell(a), env.heap().cell(pi)) {
            (true, Cell::Lam { term: left, .. }, Cell::Pi { term: right, .. }) => {
                peel_eta_pair(env, a, left, pi, right, &mut spine)?
            }
            (false, _, Cell::Pi { term: right, .. }) => {
                Some((a, peel_pi_run(env, pi, right, &mut limit, &mut spine)?))
            }
            _ => {
                env.tick()?;
                let domain = env.domain(if full { a } else { pi })?;
                let expected = if full {
                    let exp = env.domain(pi)?;
                    if !env.conv(domain, exp)? {
                        return Ok(None);
                    }
                    exp
                } else {
                    domain
                };
                let local = spine.push(env.heap_mut(), domain, expected)?;
                let next_a = if full { env.codomain(a, local)? } else { a };
                if let Some(left) = &mut limit {
                    *left = left.saturating_sub(1);
                }
                let more = if full {
                    matches!(env.heap().cell(next_a), Cell::Lam { .. })
                } else {
                    limit.is_some_and(|n| n > 0)
                };
                let next_ty = if more {
                    env.codomain(pi, local)?
                } else {
                    Val::NONE
                };
                Some((next_a, next_ty))
            }
        };
        let Some((next_a, next_ty)) = step else {
            return Ok(None);
        };
        (a, ty) = (next_a, next_ty);
    }
    Ok((!spine.is_empty()).then(|| (a, spine.into_reversed())))
}

fn peel_eta_pair<'a, E: EtaEnv<'a>>(
    env: &mut E,
    a: Val,
    left: TermId,
    pi: Val,
    right: TermId,
    spine: &mut EtaSpine,
) -> Result<Option<(Val, Val)>, Code> {
    let start = env.heap().vars_len();
    let result: Result<Option<(Val, Val)>, Code> = (|| {
        let (mut scope, mut frame) = (env.heap().opened(a)?, env.heap().opened(pi)?);
        let (mut left, mut right) = (left, right);
        while let (term::Node::Lam(dom, body, _), term::Node::Pi(own, inner, _)) =
            (env.heap().terms.node(left), env.heap().terms.node(right))
        {
            env.tick()?;
            let (domain, expected) = (env.eval(dom, &scope)?, env.eval(own, &frame)?);
            if !env.conv(domain, expected)? {
                return Ok(None);
            }
            let local = spine.push(env.heap_mut(), domain, expected)?;
            env.heap_mut().bind_pair(&mut scope, &mut frame, local)?;
            (left, right) = (body, inner);
        }
        let next_a = env.eval(left, &scope)?;
        let next_ty = if matches!(env.heap().cell(next_a), Cell::Lam { .. }) {
            env.eval(right, &frame)?
        } else {
            Val::NONE
        };
        Ok(Some((next_a, next_ty)))
    })();
    env.heap_mut().truncate_vars(start);
    result
}

fn peel_pi_run<'a, E: EtaEnv<'a>>(
    env: &mut E,
    pi: Val,
    term: TermId,
    limit: &mut Option<usize>,
    spine: &mut EtaSpine,
) -> Result<Val, Code> {
    let start = env.heap().vars_len();
    let result: Result<Val, Code> = (|| {
        let (mut frame, mut body) = (env.heap().frame(pi)?, term);
        while limit.is_some_and(|n| n > 0)
            && let term::Node::Pi(dom, inner, _) = env.heap().terms.node(body)
        {
            env.tick()?;
            let domain = env.eval(dom, frame.scope())?;
            let local = spine.push(env.heap_mut(), domain, domain)?;
            env.heap_mut().grow(&mut frame, local)?;
            body = inner;
            if let Some(left) = limit {
                *left = left.saturating_sub(1);
            }
        }
        if limit.is_some_and(|n| n > 0) {
            env.eval(body, frame.scope())
        } else {
            Ok(Val::NONE)
        }
    })();
    env.heap_mut().truncate_vars(start);
    result
}

pub(super) struct EtaSpine {
    pub(super) level: Reach,
    pub(super) locals: Vec<Val>,
}

impl EtaSpine {
    pub(super) fn new(heap: &Heap<'_>, a: Val, b: Val, ty: Val) -> Self {
        Self {
            level: heap.level(a).max(heap.level(b)).max(heap.level(ty)),
            locals: Vec::new(),
        }
    }

    pub(super) fn note(&mut self, heap: &Heap<'_>, a: Val, b: Val) {
        self.level = self.level.max(heap.level(a)).max(heap.level(b));
    }

    pub(super) fn push(
        &mut self,
        heap: &mut Heap<'_>,
        domain: Val,
        expected: Val,
    ) -> Result<Val, Code> {
        reserve_vec(
            &mut self.locals,
            1,
            #[cfg(test)]
            heap_reserve_probe::Target::EtaLocals,
        )?;
        let current = self.level.max(heap.level(domain)).max(heap.level(expected));
        let local = heap.fresh(current, domain)?;
        self.level = current.max(heap.level(local));
        self.locals.push(local);
        Ok(local)
    }

    pub(super) fn into_reversed(mut self) -> Vec<Val> {
        self.locals.reverse();
        self.locals
    }

    pub(super) const fn is_empty(&self) -> bool {
        self.locals.is_empty()
    }
}
