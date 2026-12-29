use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;

use super::super::fail::{Code, Fail, Res};
use super::super::model::script::{LIMITS as PLAIN, Made, Script, Session, Setup, Shape};
use super::super::state::{Core, Side, Switches};
use super::super::term::{Node, TermId};
use super::super::value::{Cell, Val};
use crate::env::{Declaration, DeclarationHeader, ReducibilityHint, Safety};
use crate::error::KernelError;
use crate::expr::ExprId;
use crate::level::NameId;
use crate::limits::Limits;

const LIMITS: Limits = Limits {
    max_depth: 1 << 13,
    ..PLAIN
};
const WIDTHS: [usize; 5] = [64, 65, 128, 512, 2048];
const DEPTHS: [u32; 3] = [0, 1, 8];
const PROOFS: u64 = 0xAAAA_AAAA_AAAA_AAAA;
const PRELUDE: &str = "(axiom A () Type) (axiom P () Prop) (axiom a () A) (axiom b () A) \
     (def c () A a) (axiom h1 () P) (axiom h2 () P) (axiom T () (-> A Type))";

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Edit {
    Equal,
    Wrong,
}

type Edits = Vec<(usize, Edit)>;

const fn proof(at: usize) -> bool {
    at & 1 == 1
}

fn leaf(at: usize, edits: &[(usize, Edit)]) -> &'static str {
    let edit = edits.iter().find(|(spot, _)| *spot == at).map(|(_, e)| *e);
    match (edit, proof(at)) {
        (None, false) => "a",
        (None, true) => "h1",
        (Some(Edit::Equal), false) => "c",
        (Some(Edit::Equal), true) => "h2",
        (Some(Edit::Wrong), _) => "b",
    }
}

fn cases(width: usize) -> Vec<(Edits, bool)> {
    let last = width.saturating_sub(1);
    let even = if proof(last) {
        last.saturating_sub(1)
    } else {
        last
    };
    let equal = |spots: &[usize]| spots.iter().map(|&at| (at, Edit::Equal)).collect::<Edits>();
    let mut out = Vec::from([
        (equal(&[last]), true),
        (equal(&[0, last]), true),
        (equal(&[63, 64, last]), true),
        (equal(&[1]), true),
        (equal(&[62, 65]), true),
        (Vec::from([(0, Edit::Wrong), (last, Edit::Equal)]), false),
        (Vec::from([(even, Edit::Wrong)]), false),
        (Vec::from([(64, Edit::Wrong)]), false),
        (
            Vec::from([(63, Edit::Equal), (65, Edit::Equal), (66, Edit::Wrong)]),
            false,
        ),
    ]);
    out.retain(|(edits, _)| edits.iter().all(|(at, _)| *at < width));
    out.dedup();
    out
}

fn named(core: &Core<'_>, text: &str) -> Res<NameId> {
    core.names.lookup(text).ok_or_else(|| Fail::Invalid.into())
}

fn konst(core: &mut Core<'_>, text: &str) -> Res<Val> {
    let name = named(core, text)?;
    core.heap.make(Cell::Const { name, levels: 0 })
}

fn chain(core: &mut Core<'_>, width: usize, edits: &[(usize, Edit)], locals: &[Val]) -> Res<Val> {
    let mut cur = konst(core, &format!("f{width}"))?;
    for at in 0..width {
        let spot = at.wrapping_mul(7).checked_rem(locals.len()).unwrap_or(0);
        let arg = match locals.get(spot) {
            Some(&local) if at.wrapping_rem(5) == 3 && !proof(at) => local,
            _ => konst(core, leaf(at, edits))?,
        };
        cur = core.heap.app(cur, arg)?;
    }
    Ok(cur)
}

fn reference_spines(core: &mut Core<'_>, a: Val, b: Val, name: NameId) -> Res<bool> {
    let count = core.arity(a);
    if count != core.arity(b) {
        return Ok(false);
    }
    core.walk(count)?;
    let mut skip = core.constant(name).map_or(0, |c| c.skip);
    let (mut la, mut ra) = (Vec::new(), Vec::new());
    core.heap.extend_args(a, &mut la)?;
    core.heap.extend_args(b, &mut ra)?;
    for at in (0..count).rev() {
        let pair = la.get(at).copied().zip(ra.get(at).copied());
        let (left, right) = pair.ok_or(Fail::Invalid)?;
        let skipped = skip & 1 != 0;
        skip = skip.wrapping_shr(1);
        if !skipped && left != right && !core.conv(left, right)? {
            return Ok(false);
        }
    }
    Ok(true)
}

fn reference_quote(core: &mut Core<'_>, at: Val) -> Res<TermId> {
    if !matches!(core.heap.cell(at), Cell::App { .. } | Cell::AppStep { .. }) {
        return core.quote(at);
    }
    let known = core.caches.get(Side::Quote, at);
    if known != Val::NONE {
        return Ok(TermId(known.0));
    }
    core.tick()?;
    core.enter()?;
    let vars = core.heap.vars_len();
    let result = reference_spine(core, at);
    core.heap.truncate_vars(vars);
    core.leave();
    let result = result?;
    core.caches.set(Side::Quote, at, Val(result.0));
    Ok(result)
}

fn reference_spine(core: &mut Core<'_>, at: Val) -> Res<TermId> {
    let count = core.heap.app_arity(at);
    let mut term = core.quote(core.heap.head(at))?;
    core.spend(u64::try_from(count.saturating_sub(1)).map_err(|_| Fail::Nodes)?)?;
    let mut args = Vec::new();
    core.heap.extend_args(at, &mut args)?;
    for past in (0..count).rev() {
        let arg = reference_quote(core, args.get(past).copied().ok_or(Fail::Invalid)?)?;
        term = core.heap.terms.app(term, arg)?;
    }
    Ok(term)
}

fn expected_term(core: &mut Core<'_>, at: Val) -> Res<TermId> {
    let mut args = Vec::new();
    core.heap.extend_args(at, &mut args)?;
    let mut term = core.quote(core.heap.head(at))?;
    for &arg in args.iter().rev() {
        let arg = core.quote(arg)?;
        term = core.make(Node::App(term, arg))?;
    }
    Ok(term)
}

fn prefixes_cached(core: &Core<'_>, mut at: Val) -> bool {
    while let Cell::AppStep { prev, .. } = core.heap.cell(at) {
        if core.caches.get(Side::Quote, prev) == Val::NONE {
            return false;
        }
        at = prev;
    }
    true
}

fn const_shape(script: &mut Script, text: &str) -> Made<u32> {
    script.shape(Shape::Const(text.into(), Vec::new()))
}

fn push(script: &mut Script, decl: Declaration) {
    script.items.push(Vec::from([decl]));
}

fn header(name: &str, ty: u32) -> DeclarationHeader {
    DeclarationHeader {
        name: name.into(),
        level_params: Vec::new(),
        ty: ExprId(ty),
    }
}

fn library(widths: &[usize]) -> Made<Script> {
    let mut script = Script::parse(PRELUDE)?;
    let (ty, proof_ty) = (
        const_shape(&mut script, "A")?,
        const_shape(&mut script, "P")?,
    );
    for &width in widths {
        let mut out = ty;
        for at in (0..width).rev() {
            out = script.shape(Shape::Pi(if proof(at) { proof_ty } else { ty }, out))?;
        }
        let name = format!("f{width}");
        push(
            &mut script,
            Declaration::Axiom {
                header: header(&name, out),
                is_unsafe: false,
            },
        );
    }
    Ok(script)
}

fn applied(script: &mut Script, width: usize, edits: &[(usize, Edit)]) -> Made<u32> {
    let target = const_shape(script, "T")?;
    let mut cur = const_shape(script, &format!("f{width}"))?;
    for at in 0..width {
        let arg = const_shape(script, leaf(at, edits))?;
        cur = script.shape(Shape::App(cur, arg))?;
    }
    script.shape(Shape::App(target, cur))
}

fn declaration(width: usize, edits: &[(usize, Edit)]) -> Made<Script> {
    let mut script = library(&[width])?;
    let given = applied(&mut script, width, &[])?;
    push(
        &mut script,
        Declaration::Axiom {
            header: header("k", given),
            is_unsafe: false,
        },
    );
    let goal = applied(&mut script, width, edits)?;
    let value = const_shape(&mut script, "k")?;
    push(
        &mut script,
        Declaration::Definition {
            header: header("t", goal),
            value: ExprId(value),
            hints: ReducibilityHint::Regular(1),
            safety: Safety::Safe,
            all: Vec::from([String::from("t")]),
        },
    );
    Ok(script)
}

fn accepts_script(script: &Script, limits: Limits, switches: Switches) -> Res<bool> {
    let setup = Setup {
        switches,
        limits,
        ..Setup::PLAIN
    };
    match Session::open(script, setup).and_then(|mut session| session.run(script)) {
        Ok(()) => Ok(true),
        Err(KernelError::TypeMismatch { .. }) => Ok(false),
        Err(KernelError::StepLimitExceeded) => Err(Code::STEPS),
        Err(KernelError::ArenaExhausted) => Err(Fail::Nodes.into()),
        Err(KernelError::DepthLimitExceeded) => Err(Code::DEPTH),
        Err(_) => Err(Fail::Invalid.into()),
    }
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

fn cliffs(label: &str, run: &dyn Fn(Limits) -> Res<bool>, expected: bool) -> [u64; 3] {
    let cliff = |high: u64, error: Code, limit: &dyn Fn(u64) -> Limits| {
        let accepts = |cap| match run(limit(cap)) {
            Ok(found) => {
                assert_eq!(found, expected, "{label} {:?}", limit(cap));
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

fn locals(core: &mut Core<'_>, depth: u32) -> Res<Vec<Val>> {
    let ty = konst(core, "A")?;
    (0..depth).map(|level| core.heap.local(level, ty)).collect()
}

#[test]
fn spines_match_reference_order_and_skip_mask() -> Made<()> {
    let script = library(&WIDTHS)?;
    with_script(&script, |base| {
        for width in WIDTHS {
            let fname = format!("f{width}");
            let name = named(base, &fname).ok();
            assert_eq!(
                name.and_then(|n| base.constant(n)).map(|c| c.skip),
                Some(PROOFS)
            );
            for (edits, equal) in cases(width) {
                for on in [Switches::ALL, Switches::NONE] {
                    let label = format!("{width} {edits:?} {on:?}");
                    let measure = |reference: bool, flip: bool| {
                        let mut core = fresh(base, LIMITS, on);
                        let run = |core: &mut Core<'_>| -> Res<bool> {
                            let name = named(core, &fname)?;
                            let (x, y) = (
                                chain(core, width, &[], &[])?,
                                chain(core, width, &edits, &[])?,
                            );
                            let (x, y) = if flip { (y, x) } else { (x, y) };
                            if width > 64 && edits == [(width.saturating_sub(1), Edit::Equal)] {
                                let prev = |v| match core.heap.cell(v) {
                                    Cell::AppStep { prev, .. } => prev,
                                    _ => Val::NONE,
                                };
                                assert!(prev(x) != Val::NONE && prev(x) == prev(y));
                            }
                            if reference {
                                reference_spines(core, x, y, name)
                            } else {
                                core.spines(x, y, name)
                            }
                        };
                        let found = run(&mut core);
                        (found, core.steps, core.heap.size())
                    };
                    for flip in [false, true] {
                        let head = measure(false, flip);
                        assert_eq!(head, measure(true, flip), "{label} flip={flip}");
                        assert_eq!(head.0, Ok(equal), "{label} flip={flip}");
                    }
                }
            }
        }
    })
}

#[test]
fn spines_and_conversion_cliffs_stay_monotone() -> Made<()> {
    let script = library(&WIDTHS)?;
    with_script(&script, |base| {
        for width in WIDTHS {
            let fname = format!("f{width}");
            for (edits, equal) in cases(width).into_iter().take(3) {
                let work = |limits: Limits, on: Switches, mode: u8| -> Res<bool> {
                    let mut core = fresh(base, limits, on);
                    let name = named(&core, &fname)?;
                    let x = chain(&mut core, width, &[], &[])?;
                    let y = chain(&mut core, width, &edits, &[])?;
                    match mode {
                        0 => core.conv(x, y),
                        1 => core.spines(x, y, name),
                        _ => reference_spines(&mut core, x, y, name),
                    }
                };
                let mut found = Vec::new();
                for on in [Switches::ALL, Switches::NONE] {
                    let label = format!("{width} {edits:?} {on:?}");
                    let head = cliffs(&label, &|limits| work(limits, on, 1), equal);
                    within(
                        &label,
                        head,
                        cliffs(&label, &|limits| work(limits, on, 2), equal),
                    );
                    found.push(cliffs(&label, &|limits| work(limits, on, 0), equal));
                }
                if let [all, none] = found.as_slice() {
                    within(&format!("{width} {edits:?} ALL<=NONE"), *all, *none);
                }
            }
            for (edits, _) in cases(width).into_iter().filter(|(_, equal)| !equal) {
                for on in [Switches::ALL, Switches::NONE] {
                    let mut core = fresh(base, LIMITS, on);
                    let x = chain(&mut core, width, &[], &[]);
                    let y = chain(&mut core, width, &edits, &[]);
                    let result = x.and_then(|x| y.and_then(|y| core.conv(x, y)));
                    assert_eq!(result, Ok(false), "{width} {edits:?} {on:?} control");
                }
            }
        }
    })
}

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
    (0..depth).try_fold(body, |acc, _| core.make(Node::Lam(ty, acc)))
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
        term = core.make(Node::App(term, arg))?;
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
                        let inner = core.make(Node::Lam(ty, inner))?;
                        let nested = core.make(Node::App(plain, inner))?;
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
