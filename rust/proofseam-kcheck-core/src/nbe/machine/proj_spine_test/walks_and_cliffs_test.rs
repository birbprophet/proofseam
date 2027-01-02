use alloc::format;
use alloc::vec::Vec;

use super::super::super::fail::{Fail, Res};
use super::super::super::model::script::Made;
use super::super::super::state::{Core, Mode, Switches};
use super::super::super::term::{Node, TermId};
use super::super::super::value::Val;
use super::super::Pick;
use super::{
    LIMITS, PARAMS, SWITCHES, WIDTHS, built, cliffs, defined, field, fresh, konst, named, pick,
    pick_at, positions, script, with_script, within,
};
use crate::limits::Limits;

type Seen = (Vec<Option<TermId>>, Vec<Option<Val>>, u64, usize);

fn spine(core: &mut Core<'_>, head: &str, params: usize, args: &[usize]) -> Res<TermId> {
    let head = konst(core, head)?;
    let mut term = core.quote(head)?;
    let names = (0..params).map(|at| format!("y{at}"));
    for text in names.chain(args.iter().map(|at| format!("x{at}"))) {
        let arg = konst(core, &text)?;
        let arg = core.quote(arg)?;
        term = core.make(Node::app(term, arg))?;
    }
    Ok(term)
}

fn tampered(core: &mut Core<'_>, width: usize, params: usize) -> Res<Vec<(TermId, Vec<usize>)>> {
    let mut out = Vec::new();
    let all: Vec<usize> = (0..width).collect();
    let last = width.saturating_sub(1);
    for j in 1..10_usize.min(width) {
        let mut swapped = all.clone();
        swapped.swap(last, last.saturating_sub(j));
        swapped.swap(0, j);
        out.push((spine(core, "R.mk", params, &swapped)?, swapped));
    }
    out.push((spine(core, "R", params, &all)?, Vec::new()));
    let short = all.get(1..).unwrap_or_default();
    out.push((spine(core, "R.mk", params, short)?, Vec::new()));
    let mut long = all;
    long.push(0);
    out.push((spine(core, "R.mk", params, &long)?, Vec::new()));
    Ok(out)
}

fn seen(base: &Core<'_>, width: usize, params: usize, on: Switches, reference: bool) -> Res<Seen> {
    let mut core = fresh(base, LIMITS, on);
    let (name, wrong) = (named(&core, "R")?, named(&core, "A")?);
    let value = defined(&core, "s")?;
    let subject = built(&mut core, width, params)?;
    let others = tampered(&mut core, width, params)?;
    let mut idxs = positions(width);
    idxs.extend([width, width.saturating_add(1)]);
    let (mut terms, mut vals) = (Vec::new(), Vec::new());
    for _ in 0..2 {
        for &idx in &idxs {
            for term in core::iter::once(value).chain(others.iter().map(|o| o.0)) {
                terms.push(pick(&mut core, term, pick_at(name, idx)?, reference)?);
            }
            terms.push(pick(&mut core, value, pick_at(wrong, idx)?, reference)?);
            vals.push(field(&mut core, pick_at(name, idx)?, subject, reference)?);
            vals.push(field(&mut core, pick_at(wrong, idx)?, subject, reference)?);
        }
    }
    let cached = !core.heap.spines.is_empty();
    assert_eq!(
        cached,
        !reference && on == Switches::ALL,
        "{width} {params} {on:?}"
    );
    Ok((terms, vals, core.steps, core.heap.size()))
}

fn opened(core: &mut Core<'_>, term: TermId, at: Pick) -> Res<Option<Val>> {
    core.picked(term, at)?
        .map(|t| core.open_term(t))
        .transpose()
}

fn expected(base: &Core<'_>, width: usize, params: usize, on: Switches) -> Res<bool> {
    let mut core = fresh(base, LIMITS, on);
    let name = named(&core, "R")?;
    let value = defined(&core, "s")?;
    let subject = built(&mut core, width, params)?;
    let alias = konst(&mut core, "s")?;
    let others = tampered(&mut core, width, params)?;
    let mut same = true;
    for idx in positions(width) {
        let goal = konst(&mut core, &format!("x{idx}"))?;
        let at = pick_at(name, idx)?;
        same &= opened(&mut core, value, at)? == Some(goal);
        same &= core.field(name, subject, at.idx)? == Some(goal);
        for inner in [alias, subject] {
            let proj = core.projection(name, at.idx, inner)?;
            same &= core.whnf(proj, Mode::Full)? == goal;
        }
        for (term, order) in &others {
            let want = match order.get(idx) {
                Some(spot) => Some(konst(&mut core, &format!("x{spot}"))?),
                None => None,
            };
            same &= opened(&mut core, *term, at)? == want;
        }
    }
    for idx in [width, width.saturating_add(1)] {
        let at = pick_at(name, idx)?;
        same &= core.picked(value, at)?.is_none();
        same &= core.field(name, subject, at.idx)?.is_none();
    }
    Ok(same)
}

#[test]
fn projections_match_the_reference_walk_under_every_switch() -> Made<()> {
    for width in WIDTHS {
        for params in PARAMS {
            let script = script(width, params, "")?;
            with_script(&script, |base| {
                for on in SWITCHES {
                    let label = format!("{width} params={params} {on:?}");
                    let head = seen(base, width, params, on, false);
                    assert_eq!(head, seen(base, width, params, on, true), "{label}");
                    assert_eq!(expected(base, width, params, on), Ok(true), "{label}");
                }
            })?;
        }
    }
    Ok(())
}

fn projected(
    base: &Core<'_>,
    limits: Limits,
    on: Switches,
    shape: (usize, usize),
    mode: u8,
) -> Res<bool> {
    let (width, params) = shape;
    let mut core = fresh(base, limits, on);
    let name = named(&core, "R")?;
    let value = defined(&core, "s")?;
    let subject = built(&mut core, width, params)?;
    let alias = konst(&mut core, "s")?;
    let mut same = true;
    for _ in 0..2 {
        for idx in positions(width) {
            let goal = konst(&mut core, &format!("x{idx}"))?;
            let at = pick_at(name, idx)?;
            if mode == 2 {
                for inner in [alias, subject] {
                    let proj = core.projection(name, at.idx, inner)?;
                    same &= core.whnf(proj, Mode::Full)? == goal;
                }
                continue;
            }
            let term = pick(&mut core, value, at, mode == 1)?.ok_or(Fail::Invalid)?;
            same &= core.open_term(term)? == goal;
            same &= field(&mut core, at, subject, mode == 1)? == Some(goal);
        }
    }
    Ok(same)
}

type Window = (Vec<Res<Option<TermId>>>, Vec<u64>);

fn twice(base: &Core<'_>, limits: Limits, on: Switches, width: usize, reference: bool) -> Window {
    let mut core = fresh(base, limits, on);
    let (mut found, mut spent) = (Vec::new(), Vec::new());
    let (Ok(name), Ok(value)) = (named(&core, "R"), defined(&core, "s")) else {
        return (found, spent);
    };
    for idx in positions(width).into_iter().chain(positions(width)) {
        found.push(pick_at(name, idx).and_then(|at| pick(&mut core, value, at, reference)));
        spent.push(core.steps);
    }
    (found, spent)
}

fn windows(base: &Core<'_>, width: usize) {
    let (_, marks) = twice(base, LIMITS, Switches::NONE, width, true);
    let mut caps = Vec::new();
    for mark in marks {
        caps.extend([mark.saturating_sub(1), mark, mark.saturating_add(1)]);
    }
    for max_steps in caps {
        let limits = Limits {
            max_steps,
            ..LIMITS
        };
        for on in SWITCHES {
            let head = twice(base, limits, on, width, false);
            assert_eq!(
                head,
                twice(base, limits, on, width, true),
                "{width} {max_steps} {on:?}"
            );
        }
    }
}

#[test]
fn projection_cliffs_stay_monotone() -> Made<()> {
    for width in WIDTHS {
        for params in PARAMS {
            let script = script(width, params, "")?;
            with_script(&script, |base| {
                let shape = (width, params);
                windows(base, width);
                let mut pipeline = Vec::new();
                for on in SWITCHES {
                    let label = format!("{width} params={params} {on:?}");
                    let head = cliffs(&label, &|l| projected(base, l, on, shape, 0));
                    let reference = cliffs(&label, &|l| projected(base, l, on, shape, 1));
                    within(&label, head, reference);
                    pipeline.push(cliffs(&label, &|l| projected(base, l, on, shape, 2)));
                }
                if let [all, none] = pipeline.as_slice() {
                    within(&format!("{width} params={params} ALL<=NONE"), *all, *none);
                }
            })?;
        }
    }
    Ok(())
}
