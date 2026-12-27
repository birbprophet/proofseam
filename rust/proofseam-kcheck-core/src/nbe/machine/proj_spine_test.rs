use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;
use core::fmt::Write;

use super::super::constant::Kind;
use super::super::fail::{Code, Fail, Res};
use super::super::model::script::{LIMITS as PLAIN, Made, Script, Session, Setup};
use super::super::state::{Core, Mode, Switches};
use super::super::table::index;
use super::super::term::{Node, TermId};
use super::super::value::{Cell, FLAT_APP_LIMIT, Heap, Val};
use super::Pick;
use crate::error::KernelError;
use crate::level::NameId;
use crate::limits::Limits;

const LIMITS: Limits = Limits {
    max_depth: 1 << 13,
    max_steps: 1 << 24,
    ..PLAIN
};
const WIDTHS: [usize; 5] = [64, 65, 128, 512, 2048];
const PARAMS: [usize; 3] = [0, 1, 8];
const SWITCHES: [Switches; 2] = [Switches::ALL, Switches::NONE];

type Seen = (Vec<Option<TermId>>, Vec<Option<Val>>, u64, usize);

fn positions(width: usize) -> Vec<usize> {
    let mut out = Vec::from([
        0,
        1,
        62,
        63,
        64,
        65,
        width.wrapping_shr(1),
        width.saturating_sub(2),
        width.saturating_sub(1),
    ]);
    out.retain(|&at| at < width);
    out.sort_unstable();
    out.dedup();
    out
}

fn binders(prefix: &str, count: usize) -> (String, String) {
    let (mut binds, mut names) = (String::new(), String::new());
    for at in 0..count {
        let _ = write!(binds, " ({prefix}{at} A)");
        let _ = write!(names, " {prefix}{at}");
    }
    (binds, names)
}

fn fields(width: usize, swap: Option<(usize, usize)>) -> String {
    let mut out = String::new();
    for at in 0..width {
        let spot = match swap {
            Some((i, j)) if at == i => j,
            Some((i, j)) if at == j => i,
            _ => at,
        };
        let _ = write!(out, " x{spot}");
    }
    out
}

fn script(width: usize, params: usize, tail: &str) -> Made<Script> {
    let (pb, pa) = binders("p", params);
    let (fb, fa) = binders("f", width);
    let (_, ys) = binders("y", params);
    let xs = fields(width, None);
    let mut text = String::from("(axiom A () Type) (axiom P () (-> A Type))\n");
    for at in 0..params {
        let _ = writeln!(text, "(axiom y{at} () A)");
    }
    for at in 0..width {
        let _ = writeln!(text, "(axiom x{at} () A) (axiom h{at} () (P x{at}))");
    }
    let _ = writeln!(
        text,
        "(data R () {params} 0 0 - (!{pb} Type) ((R.mk {width} (!{pb}{fb} (R{pa}))))\n\
         ((R.rec (u) n 1 1 ({pb} (m (-> (R{pa}) (S u))) (i (!{fb} (m (R.mk{pa}{fa})))))\n\
         (! (t (R{pa})) (m t)) ((R.mk {width} (\\{fb} (i{fa})))))))"
    );
    let _ = writeln!(text, "(def s () (R{ys}) (R.mk{ys}{xs}))");
    text.push_str(tail);
    Script::parse(&text)
}

fn with_script(script: &Script, work: impl FnOnce(&Core<'_>)) -> Made<()> {
    let setup = Setup {
        limits: LIMITS,
        ..Setup::PLAIN
    };
    let mut session = Session::open(script, setup).map_err(|e| format!("{e:?}"))?;
    session.run(script).map_err(|e| format!("{e:?}"))?;
    session
        .checker
        .inside(&mut session.own.store, |core| work(core))
        .map_err(|e| format!("{e:?}"))
}

fn fresh<'a>(base: &Core<'a>, limits: Limits, on: Switches) -> Core<'a> {
    let mut core = Core::new(base.tables, base.library, limits, on, base.v320, None);
    core.look_back(base.visible);
    core
}

fn named(core: &Core<'_>, text: &str) -> Res<NameId> {
    core.names.lookup(text).ok_or_else(|| Fail::Invalid.into())
}

fn konst(core: &mut Core<'_>, text: &str) -> Res<Val> {
    let name = named(core, text)?;
    core.heap.make(Cell::Const { name, levels: 0 })
}

fn built(core: &mut Core<'_>, width: usize, params: usize) -> Res<Val> {
    let mut cur = konst(core, "R.mk")?;
    for at in 0..params {
        let y = konst(core, &format!("y{at}"))?;
        cur = core.heap.app(cur, y)?;
    }
    for at in 0..width {
        let x = konst(core, &format!("x{at}"))?;
        cur = core.heap.app(cur, x)?;
    }
    Ok(cur)
}

fn spine(core: &mut Core<'_>, head: &str, params: usize, args: &[usize]) -> Res<TermId> {
    let head = konst(core, head)?;
    let mut term = core.quote(head)?;
    let names = (0..params).map(|at| format!("y{at}"));
    for text in names.chain(args.iter().map(|at| format!("x{at}"))) {
        let arg = konst(core, &text)?;
        let arg = core.quote(arg)?;
        term = core.make(Node::App(term, arg))?;
    }
    Ok(term)
}

fn defined(core: &Core<'_>, text: &str) -> Res<TermId> {
    match core.constant(named(core, text)?).map(|c| c.kind) {
        Some(Kind::Definition { value, .. }) => Ok(value),
        _ => Err(Fail::Invalid.into()),
    }
}

fn linear_arg(heap: &Heap<'_>, mut at: Val, mut past: usize) -> Option<Val> {
    while let Cell::AppStep { prev, arg, .. } = heap.cell(at) {
        if past == 0 {
            return Some(arg);
        }
        past = past.wrapping_sub(1);
        at = prev;
    }
    heap.args(at).get(past).copied()
}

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

fn reference_field(core: &mut Core<'_>, name: NameId, subject: Val, idx: u32) -> Res<Option<Val>> {
    let subject = core.expose_literal(subject)?;
    let Some(ctor) = core.as_ctor(subject) else {
        return Ok(None);
    };
    if ctor.induct != name || index(idx) >= ctor.fields {
        return Ok(None);
    }
    let total = ctor.params.saturating_add(ctor.fields);
    let past = ctor.fields.saturating_sub(index(idx)).saturating_sub(1);
    let found = linear_arg(&core.heap, subject, past);
    Ok(found.filter(|_| core.heap.app_arity(subject) == total))
}

fn reference_picked(core: &mut Core<'_>, term: TermId, pick: Pick) -> Res<Option<TermId>> {
    let (mut head, mut count) = (term, 0_usize);
    while let Node::App(f, _) = core.node(head) {
        count = count.saturating_add(1);
        core.stride(count)?;
        head = f;
    }
    let Node::Const { name, .. } = core.node(head) else {
        return Ok(None);
    };
    let Some(Kind::Constructor(ctor)) = core.constant(name).map(|c| c.kind) else {
        return Ok(None);
    };
    let at = index(pick.idx);
    if ctor.induct != pick.name
        || at >= ctor.fields
        || count != ctor.params.saturating_add(ctor.fields)
    {
        return Ok(None);
    }
    let mut at = ctor.fields.saturating_sub(at).saturating_sub(1);
    let mut term = term;
    while let Node::App(f, x) = core.node(term) {
        if at == 0 {
            return Ok(Some(x));
        }
        at = at.saturating_sub(1);
        term = f;
    }
    Ok(None)
}

fn pick_at(name: NameId, idx: usize) -> Res<Pick> {
    let idx = u32::try_from(idx).map_err(|_| Fail::Nodes)?;
    Ok(Pick { name, idx })
}

fn pick(core: &mut Core<'_>, term: TermId, pick: Pick, reference: bool) -> Res<Option<TermId>> {
    if reference {
        reference_picked(core, term, pick)
    } else {
        core.picked(term, pick)
    }
}

fn field(core: &mut Core<'_>, pick: Pick, subject: Val, reference: bool) -> Res<Option<Val>> {
    if reference {
        reference_field(core, pick.name, subject, pick.idx)
    } else {
        core.field(pick.name, subject, pick.idx)
    }
}

fn cliffs(label: &str, run: &dyn Fn(Limits) -> Res<bool>) -> [u64; 3] {
    let cliff = |high: u64, error: Code, limit: &dyn Fn(u64) -> Limits| {
        let accepts = |cap| match run(limit(cap)) {
            Ok(found) => {
                assert!(found, "{label} {:?}", limit(cap));
                true
            }
            Err(code) => {
                assert_eq!(code, error, "{label} {:?}", limit(cap));
                false
            }
        };
        let (mut lo, mut hi) = (0_u64, high);
        while lo < hi {
            let mid = lo.midpoint(hi);
            if accepts(mid) {
                hi = mid;
            } else {
                lo = mid.saturating_add(1);
            }
        }
        assert!(accepts(lo), "{label} {error:?} never accepts");
        assert!(
            lo == 0 || !accepts(lo.saturating_sub(1)),
            "{label} {error:?} cliff {lo}"
        );
        lo
    };
    let cap = |n: u64| u32::try_from(n).unwrap_or(u32::MAX);
    [
        cliff(LIMITS.max_steps, Code::STEPS, &|max_steps| Limits {
            max_steps,
            ..LIMITS
        }),
        cliff(u64::from(LIMITS.max_nodes), Fail::Nodes.into(), &|n| {
            Limits {
                max_nodes: cap(n),
                ..LIMITS
            }
        }),
        cliff(u64::from(LIMITS.max_depth), Code::DEPTH, &|n| Limits {
            max_depth: cap(n),
            ..LIMITS
        }),
    ]
}

fn within(label: &str, small: [u64; 3], large: [u64; 3]) {
    assert!(
        small.iter().zip(large).all(|(s, l)| *s <= l),
        "{label} budget regression {small:?} > {large:?}"
    );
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

#[test]
fn indexed_app_args_match_the_linear_walk_across_clears() -> Made<()> {
    let script = script(1, 0, "")?;
    with_script(&script, |base| {
        for on in SWITCHES {
            let mut core = fresh(base, LIMITS, on);
            assert_eq!(forest(&mut core, true), Ok(true), "{on:?} first");
            core.heap.clear();
            assert!(core.heap.spines.is_empty(), "{on:?} spines survive clear");
            assert!(core.heap.skips.is_empty(), "{on:?} skips survive clear");
            assert_eq!(forest(&mut core, false), Ok(true), "{on:?} after clear");
            core.reset();
            assert_eq!(forest(&mut core, true), Ok(true), "{on:?} after reset");
        }
    })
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
