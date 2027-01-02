use alloc::format;

use super::super::super::fail::{Fail, Res};
use super::super::super::model::script::Made;
use super::super::super::state::{Core, Switches};
use super::super::super::term::{Node, TermId};
use super::{
    DEPTHS, Edit, LIMITS, WIDTHS, accepts_script, cases, chain, cliffs, declaration, expected_term,
    fresh, konst, leaf, library, locals, prefixes_cached, proof, reference_quote, with_script,
    within,
};
use crate::limits::Limits;

#[test]
fn quoting_shared_spines_matches_reference_at_every_depth() -> Made<()> {
    let script = library(&WIDTHS)?;
    with_script(&script, |base| {
        for width in WIDTHS {
            let last = width.saturating_sub(1);
            let edits = [(last, Edit::Equal)];
            for depth in DEPTHS {
                for on in [Switches::ALL, Switches::NONE] {
                    let label = format!("{width} depth={depth} {on:?}");
                    let work = |limits: Limits, reference: bool| -> Res<bool> {
                        let mut core = fresh(base, limits, on);
                        let open = locals(&mut core, depth)?;
                        let mut same = true;
                        let none: &[(usize, Edit)] = &[];
                        for edit in [none, &edits, none] {
                            let at = chain(&mut core, width, edit, &open)?;
                            let quoted = if reference {
                                reference_quote(&mut core, at)?
                            } else {
                                core.quote(at)?
                            };
                            same &= quoted == expected_term(&mut core, at)?;
                        }
                        Ok(same)
                    };
                    let steps = |reference| {
                        let mut core = fresh(base, LIMITS, on);
                        let open = locals(&mut core, depth);
                        let quoted = open.and_then(|open| {
                            let at = chain(&mut core, width, &[], &open)?;
                            let first = core.quote(at)?;
                            let warm = prefixes_cached(&core, at);
                            let other = chain(&mut core, width, &edits, &open)?;
                            let before = core.steps;
                            let second = if reference {
                                reference_quote(&mut core, other)?
                            } else {
                                core.quote(other)?
                            };
                            Ok((first, second, core.steps.saturating_sub(before), warm))
                        });
                        (quoted, core.caches.enabled(7))
                    };
                    assert_eq!(work(LIMITS, false), Ok(true), "{label}");
                    assert_eq!(work(LIMITS, true), Ok(true), "{label}");
                    let ((head, cached), (reference, _)) = (steps(false), steps(true));
                    assert!(
                        head.is_ok() && reference.is_ok(),
                        "{label} {head:?} {reference:?}"
                    );
                    if let (Ok(head), Ok(reference)) = (head, reference) {
                        let (h, r) = (
                            (head.0, head.1, head.2),
                            (reference.0, reference.1, reference.2),
                        );
                        assert_eq!(h, r, "{label}");
                        assert!(
                            head.2 >= u64::try_from(width).unwrap_or(u64::MAX),
                            "{label}"
                        );
                        assert!(!cached || head.3, "{label} prefixes not cached");
                    }
                    within(
                        &label,
                        cliffs(&label, &|limits| work(limits, false), true),
                        cliffs(&label, &|limits| work(limits, true), true),
                    );
                }
            }
        }
    })
}

fn binders(core: &mut Core<'_>, depth: u32, body: TermId) -> Res<TermId> {
    let ty = konst(core, "A")?;
    let ty = core.quote(ty)?;
    (0..depth).try_fold(body, |acc, _| core.make(Node::lam(ty, acc)))
}

fn open_body(
    core: &mut Core<'_>,
    width: usize,
    edits: &[(usize, Edit)],
    depth: u32,
    shift: u32,
) -> Res<TermId> {
    let head = konst(core, &format!("f{width}"))?;
    let mut term = core.quote(head)?;
    for at in 0..width {
        let arg = if depth > 0 && at.wrapping_rem(5) == 3 && !proof(at) {
            let idx = u32::try_from(at.wrapping_mul(7)).map_err(|_| Fail::Nodes)?;
            core.make(Node::BVar(
                idx.checked_rem(depth).unwrap_or(0).saturating_add(shift),
            ))?
        } else {
            let leaf = konst(core, leaf(at, edits))?;
            core.quote(leaf)?
        };
        term = core.make(Node::app(term, arg))?;
    }
    Ok(term)
}

#[test]
fn quoted_binder_spines_round_trip_at_every_depth() -> Made<()> {
    let script = library(&WIDTHS)?;
    with_script(&script, |base| {
        for width in WIDTHS {
            let edits = [(width.saturating_sub(1), Edit::Equal)];
            for depth in DEPTHS {
                for on in [Switches::ALL, Switches::NONE] {
                    let label = format!("{width} depth={depth} {on:?}");
                    let work = |limits: Limits| -> Res<bool> {
                        let mut core = fresh(base, limits, on);
                        let ty = konst(&mut core, "A")?;
                        let ty = core.quote(ty)?;
                        let plain = open_body(&mut core, width, &[], depth, 0)?;
                        let inner = open_body(&mut core, width, &edits, depth, 1)?;
                        let inner = core.make(Node::lam(ty, inner))?;
                        let nested = core.make(Node::app(plain, inner))?;
                        let mut same = true;
                        for body in [plain, nested, plain] {
                            let term = binders(&mut core, depth, body)?;
                            let at = core.open_term(term)?;
                            same &= core.quote(at)? == term;
                        }
                        Ok(same)
                    };
                    assert_eq!(work(LIMITS), Ok(true), "{label}");
                    let found = cliffs(&label, &work, true);
                    if on == Switches::NONE {
                        let all = cliffs(
                            &label,
                            &|limits| {
                                let mut core = fresh(base, limits, Switches::ALL);
                                let plain = open_body(&mut core, width, &[], depth, 0)?;
                                let term = binders(&mut core, depth, plain)?;
                                let at = core.open_term(term)?;
                                Ok(core.quote(at)? == term)
                            },
                            true,
                        );
                        let none = cliffs(
                            &label,
                            &|limits| {
                                let mut core = fresh(base, limits, Switches::NONE);
                                let plain = open_body(&mut core, width, &[], depth, 0)?;
                                let term = binders(&mut core, depth, plain)?;
                                let at = core.open_term(term)?;
                                Ok(core.quote(at)? == term)
                            },
                            true,
                        );
                        within(&label, all, none);
                        assert!(found.iter().all(|&n| n > 0), "{label} {found:?}");
                    }
                }
            }
        }
    })
}

#[test]
fn fresh_checker_accepts_equal_spines_and_rejects_changed_args() -> Made<()> {
    for width in WIDTHS {
        for (edits, equal) in cases(width) {
            let script = declaration(width, &edits)?;
            for on in [Switches::ALL, Switches::NONE] {
                let found = accepts_script(&script, LIMITS, on);
                assert_eq!(found, Ok(equal), "{width} {edits:?} {on:?}");
            }
        }
    }
    for width in [65_usize, 512] {
        let last = width.saturating_sub(1);
        let script = declaration(
            width,
            &[(63, Edit::Equal), (64, Edit::Equal), (last, Edit::Equal)],
        )?;
        let label = format!("checker {width}");
        let all = cliffs(
            &label,
            &|limits| accepts_script(&script, limits, Switches::ALL),
            true,
        );
        let none = cliffs(
            &label,
            &|limits| accepts_script(&script, limits, Switches::NONE),
            true,
        );
        within(&label, all, none);
    }
    Ok(())
}
