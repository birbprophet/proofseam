use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;
use core::fmt::Write;

use super::super::super::fail::{Code, Fail, Res};
use super::super::super::model::script::{Made, Script, Session, Setup};
use super::super::super::state::{Core, Mode, Switches};
use super::super::super::term::{Node, TermId};
use super::super::super::value::FLAT_APP_LIMIT;
use super::super::{SPINE_ARGS, SPINES};
use super::{
    LIMITS, PARAMS, SWITCHES, WIDTHS, binders, cliffs, defined, fields, fresh, konst, named,
    pick_at, positions, reference_picked, script, with_limits, with_script, within,
};
use crate::error::KernelError;
use crate::limits::Limits;

fn decls(width: usize, params: usize) -> String {
    let (_, ys) = binders("y", params);
    let xs = fields(width, None);
    let mut out = String::new();
    for idx in positions(width) {
        let _ = writeln!(out, "(def q{idx} () (P (. R {idx} s)) h{idx})");
        let _ = writeln!(out, "(def r{idx} () (P (. R {idx} (R.mk{ys}{xs}))) h{idx})");
    }
    out
}

fn tails(width: usize, params: usize) -> Vec<(String, bool)> {
    let (_, ys) = binders("y", params);
    let (xs, last) = (fields(width, None), width.saturating_sub(1));
    let mid = 64_usize.min(last.saturating_sub(1));
    let swapped = fields(width, Some((mid, 0)));
    let good = decls(width, params);
    Vec::from([
        (good.clone(), true),
        (format!("{good}(def bad () (P (. R {last} s)) h0)"), false),
        (
            format!("{good}(def bad () (P (. R {mid} s)) h{last})"),
            false,
        ),
        (
            format!(
                "{good}(def s2 () (R{ys}) (R.mk{ys}{swapped})) (def bad () (P (. R {mid} s2)) h{mid})"
            ),
            false,
        ),
        (format!("{good}(def bad () (P (. R {width} s)) h0)"), false),
        (
            format!("{good}(axiom w () (R{ys})) (def bad () (P (. R 0 w)) h0)"),
            false,
        ),
        (
            format!("{good}(def bad () (P (. R {last} (R.mk{ys}{xs}))) h{mid})"),
            false,
        ),
        (
            format!("{good}(def bad () (P (. R {mid} (R.mk{ys}{swapped}))) h{mid})"),
            false,
        ),
    ])
}

fn accepts(script: &Script, limits: Limits, switches: Switches) -> Res<bool> {
    let setup = Setup {
        switches,
        limits,
        ..Setup::PLAIN
    };
    match Session::open(script, setup).and_then(|mut session| session.run(script)) {
        Ok(()) => Ok(true),
        Err(KernelError::StepLimitExceeded) => Err(Code::STEPS),
        Err(KernelError::ArenaExhausted) => Err(Fail::Nodes.into()),
        Err(KernelError::DepthLimitExceeded) => Err(Code::DEPTH),
        Err(_) => Ok(false),
    }
}

#[test]
fn fresh_checker_accepts_projections_and_rejects_tampering() -> Made<()> {
    for width in WIDTHS {
        for params in PARAMS {
            for (tail, good) in tails(width, params) {
                let script = script(width, params, &tail)?;
                for on in SWITCHES {
                    let found = accepts(&script, LIMITS, on);
                    assert_eq!(found, Ok(good), "{width} params={params} {on:?} {good}");
                }
            }
        }
    }
    for (width, params) in [(65_usize, 1_usize), (512, 8)] {
        let script = script(width, params, &decls(width, params))?;
        let label = format!("checker {width} params={params}");
        let all = cliffs(&label, &|limits| accepts(&script, limits, Switches::ALL));
        let none = cliffs(&label, &|limits| accepts(&script, limits, Switches::NONE));
        within(&label, all, none);
    }
    Ok(())
}

const WIDE: usize = 4096;

fn wide_script() -> Made<Script> {
    let mut tail = String::new();
    for shift in 0..64 {
        let _ = write!(tail, "(def wide{shift} () R (R.mk");
        for idx in 0..WIDE {
            let spot = idx.wrapping_add(shift) & (WIDE - 1);
            let _ = write!(tail, " x{spot}");
        }
        tail.push_str("))\n");
    }
    script(WIDE, 0, &tail)
}

fn round_robin(base: &Core<'_>, limits: Limits, on: Switches, count: usize) -> Res<bool> {
    let mut core = fresh(base, limits, on);
    let name = named(&core, "R")?;
    for idx in [0_usize, 2048, 4095] {
        let at = pick_at(name, idx)?;
        for shift in 0..count {
            let alias = konst(&mut core, &format!("wide{shift}"))?;
            let proj = core.projection(name, at.idx, alias)?;
            let spot = idx.wrapping_add(shift) & (WIDE - 1);
            let goal = konst(&mut core, &format!("x{spot}"))?;
            if core.whnf(proj, Mode::Full)? != goal {
                return Ok(false);
            }
        }
    }
    Ok(true)
}

fn all_fields(base: &Core<'_>, count: usize) -> Res<()> {
    let ticks = u64::try_from(count)
        .map_err(|_| Fail::Nodes)?
        .saturating_mul(4098 * 512);
    let limits = Limits {
        max_steps: ticks,
        ..LIMITS
    };
    let mut core = fresh(base, limits, Switches::ALL);
    let name = named(&core, "R")?;
    let terms = (0..count)
        .map(|shift| defined(&core, &format!("wide{shift}")))
        .collect::<Res<Vec<_>>>()?;
    let fields = (0..WIDE)
        .map(|idx| named(&core, &format!("x{idx}")))
        .collect::<Res<Vec<_>>>()?;
    core.caches.begin_pending();
    for &term in &terms {
        let pick = pick_at(name, 0)?;
        assert_eq!(
            core.picked(term, pick)?,
            reference_picked(&mut core, term, pick)?
        );
    }
    core.caches.end_pending();
    assert_eq!(core.heap.spines.clock, terms);
    let size = core.heap.size();
    for idx in 0..WIDE {
        let pick = pick_at(name, idx)?;
        for (shift, &term) in terms.iter().enumerate() {
            let field = core.picked(term, pick)?.ok_or(Fail::Invalid)?;
            let spot = idx.wrapping_add(shift) & (WIDE - 1);
            let expected = *fields.get(spot).ok_or(Fail::Invalid)?;
            assert_eq!(
                core.node(field),
                Node::Const {
                    name: expected,
                    levels: 0
                }
            );
        }
    }
    assert_eq!(core.steps, ticks);
    assert_eq!(core.heap.size(), size);
    assert_eq!(core.heap.spines.clock, terms);
    assert_eq!(core.heap.spines.held, count.saturating_mul(WIDE));
    assert!(core.heap.spines.buckets.iter().flatten().all(|e| e.recent));
    core.reset();
    assert_eq!(core.heap.spines.buckets.capacity(), 0);
    assert_eq!(core.heap.spines.clock.capacity(), 0);
    assert_eq!(core.heap.spines.held, 0);
    Ok(())
}

#[test]
fn round_robin_projections_match_fields_and_fresh_core_cliffs() -> Made<()> {
    let setup = Limits {
        max_depth: 1 << 15,
        ..LIMITS
    };
    with_limits(&wide_script()?, setup, |base| {
        for (count, expected) in [
            (9, [13_932, 56, 2]),
            (16, [24_768, 98, 2]),
            (64, [99_072, 386, 2]),
        ] {
            let label = format!("round robin {count}");
            let [all, none] =
                SWITCHES.map(|on| cliffs(&label, &|limits| round_robin(base, limits, on, count)));
            assert_eq!(all, expected, "{label} ALL");
            assert_eq!(none, expected, "{label} NONE");
            assert_eq!(all_fields(base, count), Ok(()), "{label}");
        }
    })
}

fn check_cache(core: &Core<'_>, model: &[TermId]) {
    let cache = &core.heap.spines;
    assert_eq!(cache.clock, model);
    let entries = cache.buckets.iter().flatten();
    assert_eq!(entries.clone().count(), model.len());
    assert_eq!(
        entries.map(|e| e.args.capacity()).sum::<usize>(),
        cache.held
    );
    assert!(cache.held <= SPINE_ARGS);
}

fn prefix_model(core: &mut Core<'_>) -> Res<()> {
    let Node::App(head, arg, _) = core.node(defined(core, "s")?) else {
        return Err(Fail::Invalid.into());
    };
    let mut term = head;
    let mut model = Vec::new();
    let full = FLAT_APP_LIMIT.saturating_add(SPINES);
    for count in 1..=full {
        term = core.make(Node::app(term, arg))?;
        if count > FLAT_APP_LIMIT {
            model.push(term);
            let (found, len, slot) = core.spine(term)?;
            assert_eq!((found, len), (head, count));
            assert!(slot.is_some());
            check_cache(core, &model);
        }
    }
    let first = *model.first().ok_or(Fail::Invalid)?;
    assert!(core.spine(first)?.2.is_some());
    term = core.make(Node::app(term, arg))?;
    model.rotate_left(1);
    model.remove(0);
    model.push(term);
    assert!(core.spine(term)?.2.is_some());
    check_cache(core, &model);

    for _ in full.saturating_add(1)..SPINE_ARGS {
        term = core.make(Node::app(term, arg))?;
    }
    assert!(core.spine(term)?.2.is_some());
    check_cache(core, &[term]);
    assert_eq!(core.heap.spines.held, SPINE_ARGS);
    let oversized = core.make(Node::app(term, arg))?;
    assert_eq!(
        core.spine(oversized)?,
        (head, SPINE_ARGS.saturating_add(1), None)
    );
    check_cache(core, &[term]);
    core.heap.clear();
    assert_eq!(core.heap.spines.buckets.capacity(), 0);
    assert_eq!(core.heap.spines.clock.capacity(), 0);
    assert_eq!(core.heap.spines.held, 0);
    Ok(())
}

#[test]
fn prefix_spines_follow_second_chance_and_argument_bounds() -> Made<()> {
    with_script(&script(1, 0, "")?, |base| {
        let mut core = fresh(base, LIMITS, Switches::ALL);
        assert_eq!(prefix_model(&mut core), Ok(()));
    })
}
