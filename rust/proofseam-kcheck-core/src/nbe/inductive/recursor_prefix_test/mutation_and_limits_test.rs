use alloc::format;
use alloc::vec;
use alloc::vec::Vec;

use super::super::super::fail::{Code, Fail, Res};
use super::super::super::model::script::{LIMITS, Made, Script, Session, Setup};
use super::super::super::state::Core;
use super::super::super::term::{Node, TermId};
use super::super::{BoundPrefix, Reason, exact, peel_prefix};
use super::{Fixture, Rng, base_script, mk_const, wrap_tail};

fn wrap_prefix_term(
    core: &mut Core<'_>,
    domains: &[TermId],
    tail: TermId,
    lambda: bool,
) -> Res<TermId> {
    let mut term = tail;
    for &dom in domains.iter().rev() {
        term = core.make(if lambda {
            Node::lam(dom, term)
        } else {
            Node::pi(dom, term)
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
                    Node::lam(dom, inner)
                } else {
                    Node::pi(dom, inner)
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
                Node::lam(extra_dom, expected_tail)
            } else {
                Node::pi(extra_dom, expected_tail)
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
