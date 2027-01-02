mod checker_and_prefix_test;
mod indexed_and_recycled_test;
mod walks_and_cliffs_test;

use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;
use core::fmt::Write;

use super::super::constant::Kind;
use super::super::fail::{Code, Fail, Res};
use super::super::model::script::{LIMITS as PLAIN, Made, Script, Session, Setup};
use super::super::state::{Core, Switches};
use super::super::table::index;
use super::super::term::{Node, TermId};
use super::super::value::{Cell, Heap, Val};
use super::Pick;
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
    with_limits(script, LIMITS, work)
}

fn with_limits(script: &Script, limits: Limits, work: impl FnOnce(&Core<'_>)) -> Made<()> {
    let setup = Setup {
        limits,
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
    while let Node::App(f, _, _) = core.node(head) {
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
    while let Node::App(f, x, _) = core.node(term) {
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
