use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;
use core::fmt::Write as _;

use super::super::super::super::constant::{Fit, Place, fits_ready};
use super::super::super::super::fail::Res;
use super::super::super::super::model::script::{Made, Script};
use super::super::super::super::state::Core;
use super::super::super::super::term::{Node, TermId};
use super::super::super::super::value::Scope;
use super::{
    CONTEXT, HEADS, Seen, Walk, bodies, direct, general, inside, opened, root_scope, spines,
};

fn under(core: &mut Core<'_>, term: TermId, one: bool, run: Walk) -> Res<Option<Seen>> {
    let mut scope = root_scope(core, one)?;
    let mut body = term;
    let mut level = 0;
    while let Node::Lam(ty, inner, _) = core.node(body) {
        let ty = core.eval(ty, &scope)?;
        let local = core.heap.local(level, ty)?;
        scope = core.heap.deepen(&scope, local)?;
        (body, level) = (inner, level.saturating_add(1));
    }
    let Node::App(f, x, _) = core.node(body) else {
        return Ok(None);
    };
    let before = core.steps;
    let found = core.nested(|core, _| run(core, f, x, &scope, true));
    let found = found
        .map(|found| (found.ty, found.value))
        .map_err(|code| code.fail(core.fault));
    let left = [0, core.args.len(), core.spine.len(), core.heap.size()];
    Ok(Some((
        found,
        core.steps.wrapping_sub(before),
        core.depth,
        left,
    )))
}

#[test]
fn a_warm_core_keeps_universe_instantiations_apart() -> Made<()> {
    let (mut differ, mut accepted) = (0, 0);
    for seed in 120..=150 {
        inside(&spines(seed, 40)?, |core| {
            for term in bodies(core) {
                let mut transcript = |run: Walk| -> Made<Vec<Option<Seen>>> {
                    core.reset();
                    (core.steps, core.fault) = (0, 0);
                    [false, true, false, true]
                        .into_iter()
                        .map(|one| under(core, term, one, run).map_err(|e| format!("{e:?}")))
                        .collect()
                };
                let _ = transcript(general)?;
                let slow = transcript(general)?;
                assert_eq!(transcript(direct)?, slow, "seed {seed} {term:?}");
                if let [Some(plain), Some(one), ..] = slow.as_slice() {
                    differ += usize::from(plain.0.is_ok() != one.0.is_ok() || plain.0 != one.0);
                    accepted += usize::from(plain.0.is_ok() || one.0.is_ok());
                }
            }
            Ok(())
        })?;
    }
    assert!(differ > 200 && accepted > 200, "{differ} {accepted}");
    Ok(())
}

#[test]
fn universe_instances_get_their_own_verdicts_on_a_warm_core() -> Made<()> {
    let cases = [
        ("((@ poly u) t t0 t1)", [true, true]),
        ("((@ gen u) (@ poly u))", [true, true]),
        ("((@ rfl u) t ((@ poly u) t t1 t0))", [true, true]),
        ("((@ gen 1) (@ poly u))", [false, true]),
        ("((@ poly 1) t t0 t1)", [false, true]),
        ("((@ poly u) A a0 x0)", [false, true]),
        ("((@ rfl 2) t t0)", [false, false]),
        ("((@ poly u) t t0 x0)", [false, false]),
    ];
    let mut text = String::from(HEADS);
    for (at, (body, _)) in cases.iter().enumerate() {
        writeln!(text, "(def c{at} (u) A (\\ {CONTEXT} {body}))").map_err(|e| format!("{e}"))?;
    }
    inside(&Script::parse(&text)?, |core| {
        let terms = bodies(core);
        let (_, terms) = terms.split_first().ok_or("Dyn")?;
        let runs: [Walk; 2] = [direct, general];
        for run in runs {
            for order in [[0, 1, 0, 1], [1, 0, 1, 0]] {
                core.reset();
                for at in order {
                    for (&term, (body, verdicts)) in terms.iter().zip(&cases) {
                        let seen = under(core, term, at == 1, run)
                            .map_err(|e| format!("{e:?}"))?
                            .ok_or("application")?;
                        assert_eq!(Some(&seen.0.is_ok()), verdicts.get(at), "{body} {at}");
                    }
                }
            }
        }
        Ok(())
    })
}

#[test]
fn a_scope_from_before_a_reset_never_reads_what_replaced_it() -> Made<()> {
    let mut refused = 0;
    inside(&spines(9, 120)?, |core| {
        for term in bodies(core) {
            core.reset();
            let (body, stale) = opened(core, term).map_err(|e| format!("{e:?}"))?;
            let Node::App(f, x, _) = core.node(body) else {
                continue;
            };
            if core.heap.terms.get(body).closed() {
                continue;
            }
            core.reset();
            let (_, fresh) = opened(core, term).map_err(|e| format!("{e:?}"))?;
            let value = core.eval(body, &fresh).map_err(|e| format!("{e:?}"))?;
            let start = Place {
                term: body,
                actual: value,
                past: 0,
            };
            assert_eq!(fits_ready(core, body, &stale, value), Fit::Rest(start));
            let runs: [Walk; 2] = [direct, general];
            for run in runs {
                let found = core.nested(|core, _| run(core, f, x, &stale, true));
                assert!(found.is_err(), "{term:?}");
                refused += 1;
            }
        }
        Ok(())
    })?;
    assert!(refused > 100, "{refused}");
    Ok(())
}

#[test]
fn stale_scopes_and_loose_variables_are_refused_on_both_paths() -> Made<()> {
    let mut refused = 0;
    inside(&spines(7, 80)?, |core| {
        for term in bodies(core) {
            core.reset();
            let (body, scope) = opened(core, term).map_err(|e| format!("{e:?}"))?;
            let Node::App(f, x, _) = core.node(body) else {
                continue;
            };
            if core.heap.terms.get(body).closed() {
                continue;
            }
            core.reset();
            for scope in [scope, Scope::empty()] {
                let runs: [Walk; 2] = [direct, general];
                for run in runs {
                    let found = core.nested(|core, _| run(core, f, x, &scope, true));
                    assert!(found.is_err(), "{term:?} {scope:?}");
                    refused += 1;
                }
            }
        }
        Ok(())
    })?;
    assert!(refused > 100, "{refused}");
    Ok(())
}
