use alloc::format;
use alloc::vec::Vec;

use super::super::super::fail::{Fail, Res};
use super::super::super::model::script::Made;
use super::super::super::state::{Core, Switches};
use super::super::super::term::{Node, TermId};
use super::super::super::value::{Cell, FLAT_APP_LIMIT, Heap, Val};
use super::{
    LIMITS, PARAMS, SWITCHES, WIDTHS, fresh, konst, linear_arg, named, pick_at, positions,
    reference_picked, script, with_script,
};
use crate::level::NameId;

fn linear_prefix(heap: &mut Heap<'_>, at: Val, count: usize) -> Res<Val> {
    let own = heap.app_arity(at);
    if count == 0 || count >= own || count < FLAT_APP_LIMIT {
        return heap.prefix(at, count);
    }
    let (mut cur, mut drop) = (at, own.wrapping_sub(count));
    while drop > 0 {
        let Cell::AppStep { prev, .. } = heap.cell(cur) else {
            return Err(Fail::Invalid.into());
        };
        cur = prev;
        drop = drop.wrapping_sub(1);
    }
    Ok(cur)
}

fn chain(core: &mut Core<'_>, head: Val, from: u32, count: usize) -> Res<(Val, Vec<Val>)> {
    let ty = konst(core, "A")?;
    let (mut cur, mut args) = (head, Vec::new());
    for level in (from..).take(count) {
        let local = core.heap.local(level, ty)?;
        args.push(local);
        cur = core.heap.app(cur, local)?;
    }
    Ok((cur, args))
}

fn agrees(core: &mut Core<'_>, at: Val) -> bool {
    let count = core.heap.app_arity(at);
    let mut same = true;
    for past in 0..count.saturating_add(3) {
        same &= core.heap.app_arg(at, past) == linear_arg(&core.heap, at, past);
        let field = core.heap.app_field(at, count, past);
        same &= field == linear_arg(&core.heap, at, past);
        same &= core
            .heap
            .app_field(at, count.saturating_add(1), past)
            .is_none();
    }
    let cuts = [
        0,
        1,
        63,
        64,
        65,
        count.wrapping_shr(1),
        count.saturating_sub(1),
        count,
    ];
    for cut in cuts.into_iter().chain([count.saturating_add(1)]) {
        let reference = linear_prefix(&mut core.heap, at, cut);
        same &= core.heap.prefix(at, cut) == reference;
    }
    same
}

fn jumps_hold(heap: &Heap<'_>) -> bool {
    let sorted = heap
        .skips
        .windows(2)
        .all(|w| matches!(w, [a, b] if a.0 < b.0));
    sorted
        && heap.skips.iter().all(|&(id, jump)| {
            let (top, low) = (Val(id), Val(jump));
            let gap = heap.app_arity(top).saturating_sub(heap.app_arity(low));
            let mut cur = top;
            for _ in 0..gap {
                let Cell::AppStep { prev, .. } = heap.cell(cur) else {
                    return false;
                };
                cur = prev;
            }
            cur == low && gap > 0 && gap.saturating_add(1).is_power_of_two()
        })
}

fn forest(core: &mut Core<'_>, order: bool) -> Res<bool> {
    let head = konst(core, "R.mk")?;
    let mut same = true;
    for width in WIDTHS {
        for params in PARAMS {
            let total = width.saturating_add(params);
            let shift = u32::try_from(total).map_err(|_| Fail::Nodes)?;
            let (whole, args) = if order {
                chain(core, head, 0, total)?
            } else {
                let (stem, mut args) = chain(core, head, 0, total.saturating_sub(1))?;
                let (whole, more) = chain(core, stem, shift.saturating_sub(1), 1)?;
                args.extend(more);
                (whole, args)
            };
            let flipped: Vec<Val> = args.iter().rev().copied().collect();
            same &= core.heap.apply(head, &flipped)? == whole;
            let cut = total
                .saturating_sub(width.wrapping_shr(1))
                .max(FLAT_APP_LIMIT);
            let stem = core.heap.prefix(whole, cut)?;
            let (branch, _) = chain(core, stem, shift.saturating_add(7), width)?;
            let (twig, _) = chain(core, whole, shift.saturating_add(9), 3)?;
            for at in [whole, branch, twig, stem] {
                same &= agrees(core, at);
            }
        }
    }
    Ok(same && jumps_hold(&core.heap))
}

fn decoy(core: &mut Core<'_>, names: (&str, &str, &str), from: u32, count: usize) -> Res<Val> {
    let head = konst(core, names.0)?;
    let atom = konst(core, names.1)?;
    let ty = konst(core, names.2)?;
    let mut cur = core.heap.app(head, atom)?;
    for level in (from..).take(count) {
        let local = core.heap.local(level, ty)?;
        cur = core.heap.app(cur, local)?;
    }
    Ok(cur)
}

fn shifted_rebuild(
    core: &mut Core<'_>,
    names: (&str, &str, &str),
    from: u32,
    count: usize,
    order: bool,
) -> Res<Vec<(u32, u32)>> {
    let lure = decoy(core, names, from, count)?;
    assert!(agrees(core, lure));
    let offset = core.heap.skips.len();
    assert!(offset > 0);
    assert_eq!(forest(core, order), Ok(true));
    Ok(core.heap.skips.get(offset..).unwrap_or_default().to_vec())
}

fn strictly_shifted(rebuilt: &[(u32, u32)], original: &[(u32, u32)]) -> bool {
    rebuilt.len() == original.len()
        && rebuilt
            .iter()
            .zip(original)
            .all(|(new, old)| new.0 > old.0 && new.1 > old.1)
}

#[test]
fn indexed_app_args_match_the_linear_walk_across_clears() -> Made<()> {
    let script = script(1, 0, "")?;
    with_script(&script, |base| {
        for on in SWITCHES {
            let mut core = fresh(base, LIMITS, on);
            assert_eq!(forest(&mut core, true), Ok(true), "{on:?} first");
            let original_skips = core.heap.skips.clone();
            assert!(!original_skips.is_empty(), "{on:?} skips empty");

            core.heap.clear();
            assert!(core.heap.skips.is_empty(), "{on:?} skips survive clear");
            let after_clear = shifted_rebuild(&mut core, ("R", "x0", "P"), 10_000, 71, false);
            assert!(after_clear.is_ok(), "{on:?} after clear {after_clear:?}");
            let rebuilt_clear = after_clear.unwrap_or_default();
            assert_ne!(core.heap.skips, original_skips, "{on:?} clear skips static");
            assert_ne!(rebuilt_clear, original_skips, "{on:?} clear forest static");
            assert!(
                strictly_shifted(&rebuilt_clear, &original_skips),
                "{on:?} clear skip ids not shifted"
            );

            core.reset();
            assert!(core.heap.skips.is_empty(), "{on:?} skips survive reset");
            let after_reset = shifted_rebuild(&mut core, ("P", "h0", "R"), 20_000, 89, true);
            assert!(after_reset.is_ok(), "{on:?} after reset {after_reset:?}");
            let rebuilt_reset = after_reset.unwrap_or_default();
            assert_ne!(core.heap.skips, original_skips, "{on:?} reset skips static");
            assert_ne!(rebuilt_reset, original_skips, "{on:?} reset forest static");
            assert_ne!(rebuilt_reset, rebuilt_clear, "{on:?} reset matched clear");
            assert!(
                strictly_shifted(&rebuilt_reset, &original_skips),
                "{on:?} reset skip ids not shifted"
            );
        }
    })
}

fn scratch_spine(
    core: &mut Core<'_>,
    params: usize,
    width: usize,
    shift: usize,
) -> Res<(TermId, Vec<(TermId, NameId)>)> {
    let mk = |core: &mut Core<'_>, text: &str| -> Res<(TermId, NameId)> {
        let name = named(core, text)?;
        let id = core.make(Node::Const { name, levels: 0 })?;
        Ok((id, name))
    };
    let (mut term, _) = mk(core, "R.mk")?;
    let mut ys = Vec::with_capacity(params);
    for at in 0..params {
        ys.push(mk(core, &format!("y{at}"))?.0);
    }
    let mut xs = Vec::with_capacity(width);
    for at in 0..width {
        xs.push(mk(core, &format!("x{at}"))?);
    }
    for y in ys {
        term = core.make(Node::app(term, y))?;
    }
    let mut expected = Vec::with_capacity(width);
    for at in 0..width {
        let spot = at
            .wrapping_add(shift)
            .checked_rem(width)
            .ok_or(Fail::Invalid)?;
        let &(arg, name) = xs.get(spot).ok_or(Fail::Invalid)?;
        expected.push((arg, name));
        term = core.make(Node::app(term, arg))?;
    }
    Ok((term, expected))
}

fn check_recycled_spine(
    core: &mut Core<'_>,
    names: (NameId, NameId),
    term: TermId,
    expected: &[(TermId, NameId)],
    on: Switches,
    label: &str,
) -> Res<()> {
    let (induct, wrong) = names;
    let width = expected.len();
    let mut idxs = positions(width);
    idxs.push(width);
    for idx in idxs {
        let at = pick_at(induct, idx)?;
        let got = core.picked(term, at)?;
        let want = reference_picked(core, term, at)?;
        assert_eq!(got, want, "{label} idx={idx}");
        let goal = expected.get(idx).copied();
        assert_eq!(got, goal.map(|(id, _)| id), "{label} goal idx={idx}");
        if let (Some(found), Some((_, field_name))) = (got, goal) {
            assert_eq!(
                core.node(found),
                Node::Const {
                    name: field_name,
                    levels: 0,
                },
                "{label} node idx={idx}"
            );
        }
        let miss = pick_at(wrong, idx)?;
        assert_eq!(
            core.picked(term, miss)?,
            reference_picked(core, term, miss)?,
            "{label} wrong idx={idx}"
        );
    }
    assert_eq!(
        !core.heap.spines.is_empty(),
        on == Switches::ALL,
        "{label} spines population"
    );
    Ok(())
}

#[test]
fn cached_spines_follow_recycled_scratch_terms_across_clears() -> Made<()> {
    for (width, params) in [(65_usize, 0_usize), (64, 1), (128, 8)] {
        let script = script(width, params, "")?;
        with_script(&script, |base| {
            for on in SWITCHES {
                let mut core = fresh(base, LIMITS, on);
                let label = format!("{width} params={params} {on:?}");
                let pair = named(&core, "R").and_then(|r| Ok((r, named(&core, "A")?)));
                assert!(pair.is_ok(), "{label} names {pair:?}");
                let Ok(names) = pair else {
                    continue;
                };

                let first = scratch_spine(&mut core, params, width, 0);
                assert!(first.is_ok(), "{label} first {first:?}");
                let Ok((orig_term, orig_args)) = first else {
                    continue;
                };
                assert!(!orig_term.is_base(), "{label} orig not scratch");
                assert_eq!(
                    check_recycled_spine(&mut core, names, orig_term, &orig_args, on, &label),
                    Ok(()),
                    "{label} first check"
                );

                core.heap.clear();
                let cleared_after_clear = core.heap.spines.is_empty();
                let second = scratch_spine(&mut core, params, width, 1);
                assert!(second.is_ok(), "{label} second {second:?}");
                let Ok((clear_term, clear_args)) = second else {
                    continue;
                };
                assert!(!clear_term.is_base(), "{label} clear not scratch");
                assert_eq!(
                    clear_term, orig_term,
                    "{label} clear did not recycle TermId"
                );
                assert_ne!(clear_args, orig_args, "{label} clear args did not change");
                assert_eq!(
                    check_recycled_spine(
                        &mut core,
                        names,
                        clear_term,
                        &clear_args,
                        on,
                        &format!("{label} after clear"),
                    ),
                    Ok(()),
                    "{label} clear check"
                );
                assert!(cleared_after_clear, "{label} spines survive clear");

                core.reset();
                let cleared_after_reset = core.heap.spines.is_empty();
                let third = scratch_spine(&mut core, params, width, 2);
                assert!(third.is_ok(), "{label} third {third:?}");
                let Ok((reset_term, reset_args)) = third else {
                    continue;
                };
                assert!(!reset_term.is_base(), "{label} reset not scratch");
                assert_eq!(
                    reset_term, orig_term,
                    "{label} reset did not recycle TermId"
                );
                assert_ne!(reset_args, clear_args, "{label} reset args did not change");
                assert_ne!(reset_args, orig_args, "{label} reset args matched orig");
                assert_eq!(
                    check_recycled_spine(
                        &mut core,
                        names,
                        reset_term,
                        &reset_args,
                        on,
                        &format!("{label} after reset"),
                    ),
                    Ok(()),
                    "{label} reset check"
                );
                assert!(cleared_after_reset, "{label} spines survive reset");
            }
        })?;
    }
    Ok(())
}
