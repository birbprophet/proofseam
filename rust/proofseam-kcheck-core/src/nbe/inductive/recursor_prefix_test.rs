use alloc::format;
use alloc::vec;
use alloc::vec::Vec;

use super::super::fail::{Code, Fail, Res};
use super::super::model::script::{LIMITS, Made, Script, Session, Setup};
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
            let lam = core.make(Node::Lam(fx.a_term, let_term))?;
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
            core.make(Node::Pi(fx.a_term, inner))?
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
            let let_ty = core.make(Node::Pi(fx.a_term, fx.a_term))?;
            let let_val = core.make(Node::Lam(fx.a_term, prev))?;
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
            Node::Lam(dom, rebuilt)
        } else {
            Node::Pi(dom, rebuilt)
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

fn wrap_prefix_term(
    core: &mut Core<'_>,
    domains: &[TermId],
    tail: TermId,
    lambda: bool,
) -> Res<TermId> {
    let mut term = tail;
    for &dom in domains.iter().rev() {
        term = core.make(if lambda {
            Node::Lam(dom, term)
        } else {
            Node::Pi(dom, term)
        })?;
    }
    Ok(term)
}

fn mutate_prefix_term(
    core: &mut Core<'_>,
    fx: Fixture,
    rng: &mut Rng,
    prefix_domains: &[TermId],
    expected_tail: TermId,
    lambda: bool,
) -> Res<TermId> {
    let mut domains = prefix_domains.to_vec();
    match rng.next_usize(5) {
        0 => {
            let at = rng.next_usize(domains.len());
            let slot = domains.get_mut(at).ok_or(Fail::Invalid)?;
            *slot = if *slot == fx.b_term {
                fx.a_term
            } else {
                fx.b_term
            };
            wrap_prefix_term(core, &domains, expected_tail, lambda)
        }
        1 => {
            let at = rng.next_usize(domains.len());
            let mut inner = expected_tail;
            for (idx, &dom) in domains.iter().enumerate().rev() {
                let use_lam = if idx == at { !lambda } else { lambda };
                inner = core.make(if use_lam {
                    Node::Lam(dom, inner)
                } else {
                    Node::Pi(dom, inner)
                })?;
            }
            Ok(inner)
        }
        2 => {
            let keep = rng.next_usize(domains.len());
            wrap_prefix_term(
                core,
                domains.get(..keep).ok_or(Fail::Invalid)?,
                expected_tail,
                lambda,
            )
        }
        3 => {
            let alt = core.app(expected_tail, fx.default_a)?;
            wrap_prefix_term(core, &domains, alt, lambda)
        }
        _ => {
            let extra_dom = if lambda { fx.b_term } else { fx.a_term };
            let wrapped = core.make(if lambda {
                Node::Lam(extra_dom, expected_tail)
            } else {
                Node::Pi(extra_dom, expected_tail)
            })?;
            wrap_prefix_term(core, &domains, wrapped, lambda)
        }
    }
}

fn check_mutation_parity(core: &mut Core<'_>, rng: &mut Rng) -> Res<()> {
    let fx = Fixture::load(core)?;

    let prefix_len = 1_usize.saturating_add(rng.next_usize(36));
    let extra_len = rng.next_usize(20);
    let lambda = rng.next_bool();
    let reason = if lambda {
        Reason::RecursorRuleMismatch
    } else {
        Reason::RecursorSignatureMismatch
    };

    let mut prefix = Vec::with_capacity(prefix_len);
    for idx in 0..prefix_len {
        let dom = if idx == 0 {
            fx.a_term
        } else if rng.next_bool() {
            let prev = *prefix.get(rng.next_usize(idx)).ok_or(Fail::Invalid)?;
            if matches!(core.node(core.var_type(prev)?), Node::Const { .. }) {
                core.app(fx.p_term, prev)?
            } else {
                fx.a_term
            }
        } else {
            fx.b_term
        };
        prefix.push(core.var(dom)?);
    }

    let mut extra = Vec::with_capacity(extra_len);
    for idx in 0..extra_len {
        let dom = if idx == 0 && rng.next_bool() {
            let prev = *prefix.first().ok_or(Fail::Invalid)?;
            core.app(fx.p_term, prev)?
        } else {
            fx.a_term
        };
        extra.push(core.var(dom)?);
    }

    let head = prefix
        .last()
        .or_else(|| extra.last())
        .copied()
        .unwrap_or(fx.default_a);
    let body = wrap_tail(core, fx, rng.next_usize(4), head, fx.default_a)?;

    let combined = [prefix.as_slice(), extra.as_slice()].concat();
    let expected = core.bound(&combined, body, lambda)?;
    let bound_prefix = BoundPrefix::build(core, &prefix)?;
    let expected_tail = bound_prefix.bind(core, &extra, body, lambda)?;
    let mut verified = vec![None; bound_prefix.domains().len()];

    assert!(
        peel_prefix(
            core,
            expected,
            bound_prefix.domains(),
            &mut verified,
            lambda,
            reason,
        )
        .is_ok()
    );

    let mutated = mutate_prefix_term(core, fx, rng, bound_prefix.domains(), expected_tail, lambda)?;

    let before = core.heap.vars_len();
    let ref_res = exact(core, mutated, expected, reason);
    assert_eq!(core.heap.vars_len(), before);
    let fast_res = peel_prefix(
        core,
        mutated,
        bound_prefix.domains(),
        &mut verified,
        lambda,
        reason,
    )
    .and_then(|tail| {
        let own_tail = core.imported(tail)?;
        exact(core, own_tail, expected_tail, reason)
    });
    assert_eq!(core.heap.vars_len(), before);
    assert_eq!(fast_res.is_ok(), ref_res.is_ok());
    assert_eq!(fast_res.err(), ref_res.err());
    assert_eq!(fast_res.err(), Some(Code::from(Fail::Inductive(reason))));
    Ok(())
}

#[test]
fn property_peel_prefix_error_parity_and_no_stale_verified_cache() -> Made<()> {
    let script = base_script()?;
    let mut session = Session::open(&script, Setup::PLAIN).map_err(|err| format!("{err:?}"))?;
    session.run(&script).map_err(|err| format!("{err:?}"))?;
    let mut rng = Rng::new(0x9e37_79b9_7f4a_7c15);
    let mut out: Res<()> = Ok(());
    session
        .checker
        .inside(&mut session.own.store, |core| {
            out = (|| {
                for _ in 0..80 {
                    core.reset();
                    check_mutation_parity(core, &mut rng)?;
                }
                Ok(())
            })();
        })
        .map_err(|e| format!("{e:?}"))?;
    out.map_err(|code| format!("{code:?}"))
}

#[test]
fn tight_max_steps_never_leaks_vars_len_in_prefix_or_peel() -> Made<()> {
    let script = base_script()?;
    for max_steps in (0_u64..=32).chain([64, 128, 256, LIMITS.max_steps]) {
        let mut session = Session::open(&script, Setup::PLAIN).map_err(|err| format!("{err:?}"))?;
        session.run(&script).map_err(|err| format!("{err:?}"))?;
        let mut out = Ok(());
        session
            .checker
            .inside(&mut session.own.store, |core| {
                let res: Res<()> = (|| {
                    core.reset();
                    let (_, a_term) = mk_const(core, "A")?;
                    let (_, p_term) = mk_const(core, "P")?;
                    let mut prefix = Vec::with_capacity(24);
                    for idx in 0..24_usize {
                        let dom = if idx == 0 {
                            a_term
                        } else {
                            let prev = *prefix.first().ok_or(Fail::Invalid)?;
                            core.app(p_term, prev)?
                        };
                        prefix.push(core.var(dom)?);
                    }
                    let mut extra = Vec::with_capacity(18);
                    for _ in 0..18_usize {
                        let prev = *prefix.first().ok_or(Fail::Invalid)?;
                        let dom = core.app(p_term, prev)?;
                        extra.push(core.var(dom)?);
                    }
                    let body = core.app(
                        *prefix.last().ok_or(Fail::Invalid)?,
                        *extra.last().ok_or(Fail::Invalid)?,
                    )?;
                    let before = core.heap.vars_len();
                    let expected_prefix = BoundPrefix::build(core, &prefix)?;
                    let expected_tail = expected_prefix.bind(core, &extra, body, true)?;
                    let expected =
                        wrap_prefix_term(core, expected_prefix.domains(), expected_tail, true)?;

                    core.limits.max_steps = max_steps;
                    core.ceiling = max_steps;
                    core.steps = 0;

                    let bp = BoundPrefix::build(core, &prefix);
                    assert_eq!(core.heap.vars_len(), before);
                    if let Ok(bp) = bp {
                        let tail = bp.bind(core, &extra, body, true);
                        assert_eq!(core.heap.vars_len(), before);
                        let mut verified = vec![None; bp.domains().len()];
                        let peeled = peel_prefix(
                            core,
                            expected,
                            bp.domains(),
                            &mut verified,
                            true,
                            Reason::RecursorRuleMismatch,
                        );
                        assert_eq!(core.heap.vars_len(), before);
                        if max_steps == LIMITS.max_steps {
                            let tail = tail?;
                            let peeled = peeled?;
                            exact(core, peeled, tail, Reason::RecursorRuleMismatch)?;
                        }
                    }
                    Ok(())
                })();
                out = res;
            })
            .map_err(|e| format!("{e:?}"))?;
        out.map_err(|code| format!("max_steps={max_steps}: {code:?}"))?;
    }
    Ok(())
}

#[test]
fn non_canonical_level_domains_match_exact_and_cache() -> Made<()> {
    let script = Script::parse("(axiom T (u v) (S (max u v)))\n")?;
    let mut session = Session::open(&script, Setup::PLAIN).map_err(|err| format!("{err:?}"))?;
    session.run(&script).map_err(|err| format!("{err:?}"))?;
    let mut out = Ok(());
    session
        .checker
        .inside(&mut session.own.store, |core| {
            let res: Res<()> = (|| {
                core.reset();
                let u_name = core.names.lookup("u").ok_or(Fail::Invalid)?;
                let v_name = core.names.lookup("v").ok_or(Fail::Invalid)?;
                let u = core.levels.param(u_name).ok_or(Fail::Nodes)?;
                let v = core.levels.param(v_name).ok_or(Fail::Nodes)?;
                let uv = core.levels.max(u, v).ok_or(Fail::Nodes)?;
                let vu = core.levels.max(v, u).ok_or(Fail::Nodes)?;
                let s_uv = core.make(Node::Sort(uv))?;
                let s_vu = core.make(Node::Sort(vu))?;
                let var0 = core.var(s_uv)?;
                let var1 = core.var(var0)?;
                let bp = BoundPrefix::build(core, &[var0, var1])?;
                let body = var1;
                let expected_tail = bp.bind(core, &[], body, true)?;
                let bv0 = core.make(Node::BVar(0))?;
                let rule_alt = wrap_prefix_term(core, &[s_vu, bv0], expected_tail, true)?;
                let mut verified = vec![None; 2];
                let peeled = peel_prefix(
                    core,
                    rule_alt,
                    bp.domains(),
                    &mut verified,
                    true,
                    Reason::RecursorRuleMismatch,
                )?;
                exact(core, peeled, expected_tail, Reason::RecursorRuleMismatch)?;
                assert_eq!(verified, vec![Some(s_vu), Some(bv0)]);
                let peeled_again = peel_prefix(
                    core,
                    rule_alt,
                    bp.domains(),
                    &mut verified,
                    true,
                    Reason::RecursorRuleMismatch,
                )?;
                exact(
                    core,
                    peeled_again,
                    expected_tail,
                    Reason::RecursorRuleMismatch,
                )?;
                let wrong_sort = core.make(Node::Sort(u))?;
                let bad_rule = wrap_prefix_term(core, &[wrong_sort, bv0], expected_tail, true)?;
                let err = peel_prefix(
                    core,
                    bad_rule,
                    bp.domains(),
                    &mut verified,
                    true,
                    Reason::RecursorRuleMismatch,
                );
                assert_eq!(
                    err.err(),
                    Some(Code::from(Fail::Inductive(Reason::RecursorRuleMismatch)))
                );
                Ok(())
            })();
            out = res;
        })
        .map_err(|e| format!("{e:?}"))?;
    out.map_err(|code| format!("{code:?}"))
}

#[test]
fn shadowed_prefix_and_extra_fvars_match_core_bound() -> Made<()> {
    let script = base_script()?;
    let mut session = Session::open(&script, Setup::PLAIN).map_err(|err| format!("{err:?}"))?;
    session.run(&script).map_err(|err| format!("{err:?}"))?;
    let mut out = Ok(());
    session
        .checker
        .inside(&mut session.own.store, |core| {
            let res: Res<()> = (|| {
                core.reset();
                let (_, a_term) = mk_const(core, "A")?;
                let (_, b_term) = mk_const(core, "B")?;
                let v0 = core.var(a_term)?;
                let v1 = core.var(b_term)?;
                let v2 = core.var(a_term)?;
                let mut prefix = Vec::with_capacity(20);
                for idx in 0..20_usize {
                    prefix.push(match idx % 3 {
                        0 => v0,
                        1 => v1,
                        _ => v2,
                    });
                }
                let extra = [v1, v0];
                let body = core.apps(v0, &[v1, v2])?;
                let combined = [prefix.as_slice(), extra.as_slice()].concat();
                let expected = core.bound(&combined, body, true)?;
                let bp = BoundPrefix::build(core, &prefix)?;
                let tail = bp.bind(core, &extra, body, true)?;
                let rebuilt = wrap_prefix_term(core, bp.domains(), tail, true)?;
                assert_eq!(rebuilt, expected);
                exact(core, rebuilt, expected, Reason::RecursorRuleMismatch)?;
                Ok(())
            })();
            out = res;
        })
        .map_err(|e| format!("{e:?}"))?;
    out.map_err(|code| format!("{code:?}"))
}
