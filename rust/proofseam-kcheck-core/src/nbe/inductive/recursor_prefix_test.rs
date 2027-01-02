mod mutation_and_limits_test;

use alloc::format;
use alloc::vec;
use alloc::vec::Vec;

use super::super::fail::{Fail, Res};
use super::super::model::script::{Made, Script, Session, Setup};
use super::super::state::Core;
use super::super::term::{Node, TermId};
use super::{BoundPrefix, Reason, exact, peel_prefix};
use crate::level::NameId;

struct Rng(u64);

impl Rng {
    const fn new(seed: u64) -> Self {
        Self(seed)
    }

    const fn next_u64(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }

    fn next_usize(&mut self, upper: usize) -> usize {
        if upper == 0 {
            return 0;
        }
        let denom = u64::try_from(upper).unwrap_or(1);
        let rem = self.next_u64().checked_rem(denom).unwrap_or(0);
        usize::try_from(rem).unwrap_or(0)
    }

    const fn next_bool(&mut self) -> bool {
        self.next_u64() & 1 == 1
    }
}

fn base_script() -> Made<Script> {
    Script::parse(
        "(axiom A () Type)\n\
         (axiom B () Type)\n\
         (axiom P () (-> A Type))\n\
         (axiom Q () (! (a A) (b (P a)) Type))\n\
         (axiom defaultA () A)\n\
         (data Pair () 0 0 0 - Type\n\
         ((Pair.mk 2 (! (x A) (y A) Pair)))\n\
         ((Pair.rec (u) n 1 1 ((m (-> Pair (S u))) (h (! (x A) (y A) (m (Pair.mk x y)))))\n\
         (! (t Pair) (m t))\n\
         ((Pair.mk 2 (\\ (x A) (y A) (h x y)))))))\n\
         (axiom mkDep () (! (x A) (P x)))\n",
    )
}

fn mk_const(core: &mut Core<'_>, name: &str) -> Res<(NameId, TermId)> {
    let id = core.names.lookup(name).ok_or(Fail::Invalid)?;
    let term = core.make(Node::Const {
        name: id,
        levels: 0,
    })?;
    Ok((id, term))
}

#[derive(Clone, Copy)]
struct Fixture {
    a_term: TermId,
    b_term: TermId,
    p_term: TermId,
    q_term: TermId,
    default_a: TermId,
    pair_id: NameId,
    pair_mk: TermId,
}

impl Fixture {
    fn load(core: &mut Core<'_>) -> Res<Self> {
        let (_, a_term) = mk_const(core, "A")?;
        let (_, b_term) = mk_const(core, "B")?;
        let (_, p_term) = mk_const(core, "P")?;
        let (_, q_term) = mk_const(core, "Q")?;
        let (_, default_a) = mk_const(core, "defaultA")?;
        let (pair_id, _) = mk_const(core, "Pair")?;
        let (_, pair_mk) = mk_const(core, "Pair.mk")?;
        Ok(Self {
            a_term,
            b_term,
            p_term,
            q_term,
            default_a,
            pair_id,
            pair_mk,
        })
    }
}

fn wrap_tail(
    core: &mut Core<'_>,
    fx: Fixture,
    kind: usize,
    head: TermId,
    arg: TermId,
) -> Res<TermId> {
    match kind {
        0 => core.app(head, arg),
        1 => {
            let bv0 = core.make(Node::BVar(0))?;
            let let_term = core.make(Node::Let(fx.a_term, fx.default_a, bv0))?;
            let lam = core.make(Node::lam(fx.a_term, let_term))?;
            let redex = core.app(lam, arg)?;
            core.app(head, redex)
        }
        2 => {
            let pair = core.apps(fx.pair_mk, &[arg, fx.default_a])?;
            let proj = core.make(Node::Proj {
                name: fx.pair_id,
                idx: 0,
                value: pair,
            })?;
            core.app(head, proj)
        }
        _ => {
            let bv0 = core.make(Node::BVar(0))?;
            let let_term = core.make(Node::Let(fx.a_term, arg, bv0))?;
            core.app(head, let_term)
        }
    }
}

fn build_dep_vars(
    core: &mut Core<'_>,
    fx: Fixture,
    prefix_len: usize,
    extra_len: usize,
) -> Res<(Vec<TermId>, Vec<TermId>)> {
    let mut prefix = Vec::with_capacity(prefix_len);
    for idx in 0..prefix_len {
        let dom = if idx == 0 {
            fx.a_term
        } else if idx % 3 == 1 {
            let prev = *prefix.get(idx.wrapping_sub(1)).ok_or(Fail::Invalid)?;
            core.app(fx.p_term, prev)?
        } else if idx % 3 == 2 && idx >= 2 {
            let prev_a = *prefix.get(idx.wrapping_sub(2)).ok_or(Fail::Invalid)?;
            let prev_b = *prefix.get(idx.wrapping_sub(1)).ok_or(Fail::Invalid)?;
            core.apps(fx.q_term, &[prev_a, prev_b])?
        } else {
            let first = *prefix.first().ok_or(Fail::Invalid)?;
            let inner = core.app(fx.p_term, first)?;
            core.make(Node::pi(fx.a_term, inner))?
        };
        prefix.push(core.var(dom)?);
    }

    let mut extra = Vec::with_capacity(extra_len);
    for idx in 0..extra_len {
        let dom = if idx == 0 {
            if let Some(&p0) = prefix.first() {
                core.app(fx.p_term, p0)?
            } else {
                fx.a_term
            }
        } else if idx % 2 == 1 {
            let slot = idx.checked_rem(prefix_len.max(1)).unwrap_or(0);
            let anchor = prefix
                .get(slot)
                .or_else(|| extra.first())
                .copied()
                .ok_or(Fail::Invalid)?;
            if idx % 4 == 1 && !prefix.is_empty() {
                core.app(fx.p_term, anchor)?
            } else {
                fx.a_term
            }
        } else {
            let prev = *extra.get(idx.wrapping_sub(1)).ok_or(Fail::Invalid)?;
            let pair = core.apps(fx.pair_mk, &[fx.default_a, fx.default_a])?;
            let proj = core.make(Node::Proj {
                name: fx.pair_id,
                idx: 0,
                value: pair,
            })?;
            let bv0 = core.make(Node::BVar(0))?;
            let let_ty = core.make(Node::pi(fx.a_term, fx.a_term))?;
            let let_val = core.make(Node::lam(fx.a_term, prev))?;
            let let_body = core.app(bv0, proj)?;
            core.make(Node::Let(let_ty, let_val, let_body))?
        };
        extra.push(core.var(dom)?);
    }
    Ok((prefix, extra))
}

fn check_prefix_vs_bound_once(
    core: &mut Core<'_>,
    prefix_len: usize,
    extra_len: usize,
    lambda: bool,
    tail_kind: usize,
) -> Res<()> {
    let fx = Fixture::load(core)?;
    let (prefix, extra) = build_dep_vars(core, fx, prefix_len, extra_len)?;

    let mut body = match (prefix.last(), extra.last()) {
        (Some(&p), Some(&e)) => core.apps(fx.q_term, &[p, e])?,
        (Some(&p), None) => p,
        (None, Some(&e)) => e,
        (None, None) => fx.default_a,
    };
    let arg = prefix
        .first()
        .or_else(|| extra.first())
        .copied()
        .unwrap_or(fx.default_a);
    body = wrap_tail(core, fx, tail_kind, body, arg)?;

    let before = core.heap.vars_len();
    let combined = [prefix.as_slice(), extra.as_slice()].concat();
    let expected = core.bound(&combined, body, lambda)?;
    assert_eq!(core.heap.vars_len(), before);

    let bound_prefix = BoundPrefix::build(core, &prefix)?;
    assert_eq!(core.heap.vars_len(), before);
    assert_eq!(bound_prefix.domains().len(), prefix.len());

    let got_tail = bound_prefix.bind(core, &extra, body, lambda)?;
    assert_eq!(core.heap.vars_len(), before);

    let mut rebuilt = got_tail;
    for &dom in bound_prefix.domains().iter().rev() {
        rebuilt = core.make(if lambda {
            Node::lam(dom, rebuilt)
        } else {
            Node::pi(dom, rebuilt)
        })?;
    }
    assert_eq!(rebuilt, expected);
    exact(core, rebuilt, expected, Reason::RecursorRuleMismatch)?;

    let mut verified = vec![None; bound_prefix.domains().len()];
    let peeled = peel_prefix(
        core,
        expected,
        bound_prefix.domains(),
        &mut verified,
        lambda,
        Reason::RecursorRuleMismatch,
    )?;
    assert_eq!(core.heap.vars_len(), before);
    exact(core, peeled, got_tail, Reason::RecursorRuleMismatch)?;

    let peeled_cached = peel_prefix(
        core,
        expected,
        bound_prefix.domains(),
        &mut verified,
        lambda,
        Reason::RecursorRuleMismatch,
    )?;
    assert_eq!(core.heap.vars_len(), before);
    assert_eq!(peeled_cached, peeled);
    exact(core, peeled_cached, got_tail, Reason::RecursorRuleMismatch)?;
    Ok(())
}

#[test]
fn differential_bound_prefix_and_peel_match_core_bound_past_deep() -> Made<()> {
    let script = base_script()?;
    let mut session = Session::open(&script, Setup::PLAIN).map_err(|err| format!("{err:?}"))?;
    session.run(&script).map_err(|err| format!("{err:?}"))?;
    let mut out: Res<()> = Ok(());
    session
        .checker
        .inside(&mut session.own.store, |core| {
            out = (|| {
                let cases = [
                    (0_usize, 0_usize),
                    (0, 1),
                    (1, 0),
                    (1, 16),
                    (16, 1),
                    (16, 16),
                    (17, 17),
                    (64, 64),
                    (127, 2),
                    (128, 1),
                    (129, 17),
                    (256, 32),
                ];
                for (prefix_len, extra_len) in cases {
                    for lambda in [true, false] {
                        let tail_kind = (prefix_len.wrapping_add(extra_len)) % 4;
                        core.reset();
                        check_prefix_vs_bound_once(core, prefix_len, extra_len, lambda, tail_kind)?;
                    }
                }
                Ok(())
            })();
        })
        .map_err(|e| format!("{e:?}"))?;
    out.map_err(|code| format!("{code:?}"))
}
