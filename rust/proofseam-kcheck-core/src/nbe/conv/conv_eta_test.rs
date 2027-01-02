mod partial_and_limits_test;

use alloc::format;
use alloc::string::String;
use core::fmt::Write as _;

use super::super::fail::{Code, Fail, Res};
use super::super::model::script::{LIMITS, Made, Script, Session, Setup};
use super::super::state::{Core, Switches};
use super::super::value::{Cell, Val};
use crate::level::NameId;
use crate::limits::Limits;

fn eta_ref(core: &mut Core<'_>, a: Val, b: Val) -> Res<bool> {
    if !matches!(core.heap.cell(a), Cell::Lam { .. })
        || matches!(core.heap.cell(b), Cell::Lam { .. })
    {
        return Ok(false);
    }
    let mut a = a;
    let mut b = b;
    while matches!(core.heap.cell(a), Cell::Lam { .. }) {
        core.tick()?;
        let domain = core.domain(a)?;
        let other = core.infer(b)?;
        let Some(other) = core.as_pi(other)? else {
            return Ok(false);
        };
        let expected = core.domain(other)?;
        if !core.conv(domain, expected)? {
            return Ok(false);
        }
        let local = core.open_with(&[a, b], domain)?;
        a = core.codomain(a, local)?;
        b = core.applied(b, local)?;
    }
    core.conv(a, b)
}

fn without(bit: u32) -> Switches {
    Switches(Switches::ALL.0 & !(1_u32.wrapping_shl(bit)))
}

fn v320_setup(share: bool, limits: Limits) -> Setup {
    Setup {
        switches: if share { Switches::ALL } else { without(8) },
        limits,
        v320: true,
        resets: false,
    }
}

fn lookup_const(core: &mut Core<'_>, name: &str) -> Result<(NameId, Val), Code> {
    let id = core.names.lookup(name).ok_or(Fail::Invalid)?;
    let val = core.heap.make(Cell::Const {
        name: id,
        levels: 0,
    })?;
    Ok((id, val))
}

#[derive(Clone, Copy)]
enum Fault {
    None,
    ExtraLam,
    WrongHead,
    MismatchDom(usize),
    SwapArgs(usize, usize),
}

#[derive(Clone, Copy)]
enum Wrap {
    None,
    LetAt(usize),
    BetaAt(usize),
    OuterLocal,
}

#[derive(Clone, Copy)]
struct EtaShape {
    count: usize,
    dep: bool,
    fault: Fault,
    wrap: Wrap,
    prefix_args: usize,
}

impl EtaShape {
    const fn plain(count: usize, dep: bool) -> Self {
        Self {
            count,
            dep,
            fault: Fault::None,
            wrap: Wrap::None,
            prefix_args: 0,
        }
    }
}

fn dom_term(
    core: &mut Core<'_>,
    idx: usize,
    dep: bool,
    mismatch: Option<usize>,
    a_term: super::super::term::TermId,
    b_term: super::super::term::TermId,
    p_term: super::super::term::TermId,
) -> Result<super::super::term::TermId, Code> {
    if mismatch == Some(idx) {
        return Ok(b_term);
    }
    if dep && idx > 0 {
        let shift = u32::try_from(idx.saturating_sub(1)).map_err(|_| Fail::Nodes)?;
        let bv = core.make(super::super::term::Node::BVar(shift))?;
        return core.make(super::super::term::Node::app(p_term, bv));
    }
    Ok(a_term)
}

fn wrap_lambda(
    core: &mut Core<'_>,
    shape: EtaShape,
    mismatch: Option<usize>,
    body: super::super::term::TermId,
    atoms: [super::super::term::TermId; 3],
) -> Result<super::super::term::TermId, Code> {
    use super::super::term::Node;
    let [a_term, b_term, p_term] = atoms;
    let mut lam = if matches!(shape.fault, Fault::ExtraLam) {
        core.make(Node::lam(a_term, body))?
    } else {
        body
    };
    for idx in (0..shape.count).rev() {
        let dom = dom_term(core, idx, shape.dep, mismatch, a_term, b_term, p_term)?;
        match shape.wrap {
            Wrap::LetAt(at) if at == idx => {
                let bv0 = core.make(Node::BVar(0))?;
                lam = core.make(Node::Let(dom, bv0, lam))?;
            }
            Wrap::BetaAt(at) if at == idx => {
                let bv0 = core.make(Node::BVar(0))?;
                let inner = core.make(Node::lam(dom, lam))?;
                lam = core.make(Node::app(inner, bv0))?;
            }
            _ => {}
        }
        lam = core.make(Node::lam(dom, lam))?;
    }
    Ok(lam)
}

fn build_eta_pair(core: &mut Core<'_>, shape: EtaShape) -> Result<(Val, Val), Code> {
    use super::super::term::Node;
    let (a_name, _) = lookup_const(core, "A")?;
    let (b_name, _) = lookup_const(core, "B")?;
    let (p_name, _) = lookup_const(core, "P")?;
    let a_term = core.make(Node::Const {
        name: a_name,
        levels: 0,
    })?;
    let b_term = core.make(Node::Const {
        name: b_name,
        levels: 0,
    })?;
    let p_term = core.make(Node::Const {
        name: p_name,
        levels: 0,
    })?;
    let head_name = if matches!(shape.fault, Fault::WrongHead) {
        "g"
    } else {
        "f"
    };
    let (_, f_val) = lookup_const(core, "f")?;
    let (h_name, _) = lookup_const(core, head_name)?;
    let (x0_name, _) = lookup_const(core, "x0")?;
    let h_term = core.make(Node::Const {
        name: h_name,
        levels: 0,
    })?;
    let x0_term = core.make(Node::Const {
        name: x0_name,
        levels: 0,
    })?;
    let extra_lam = matches!(shape.fault, Fault::ExtraLam);
    let total = shape.count.saturating_add(usize::from(extra_lam));
    let mut neutral = f_val;
    if shape.prefix_args > 0 {
        let x0_val = core.heap.make(Cell::Const {
            name: x0_name,
            levels: 0,
        })?;
        let prefix = alloc::vec![x0_val; shape.prefix_args];
        neutral = core.heap.apply(neutral, &prefix)?;
    }
    let wrap_at = match shape.wrap {
        Wrap::LetAt(at) | Wrap::BetaAt(at) => Some(at),
        Wrap::None | Wrap::OuterLocal => None,
    };
    let mut body = h_term;
    for _ in 0..shape.prefix_args {
        body = core.make(Node::app(body, x0_term))?;
    }
    for idx in 0..shape.count {
        let mapped = match shape.fault {
            Fault::SwapArgs(left, right) if idx == left => right,
            Fault::SwapArgs(left, right) if idx == right => left,
            _ => idx,
        };
        let shift_adj = usize::from(wrap_at.is_some_and(|w| mapped <= w));
        let shift = u32::try_from(
            total
                .saturating_sub(1)
                .saturating_sub(mapped)
                .saturating_add(shift_adj),
        )
        .map_err(|_| Fail::Nodes)?;
        let bv = core.make(Node::BVar(shift))?;
        body = core.make(Node::app(body, bv))?;
    }
    let mismatch = match shape.fault {
        Fault::MismatchDom(at) => Some(at),
        _ => None,
    };
    let lam = wrap_lambda(core, shape, mismatch, body, [a_term, b_term, p_term])?;
    if matches!(shape.wrap, Wrap::OuterLocal) {
        let (_, a_val) = lookup_const(core, "A")?;
        let z = core.heap.local(250, a_val)?;
        let outer = core.heap.scope(0)?;
        let inner = core.heap.bind(&outer, z)?;
        return Ok((core.eval(lam, &inner)?, neutral));
    }
    let scope = core.heap.scope(0)?;
    Ok((core.eval(lam, &scope)?, neutral))
}

fn build_eta_script(count: usize, dep: bool, prefix_args: usize, unfold_ty: bool) -> Made<Script> {
    let mut text = String::from(
        "(axiom A () Type) (axiom B () Type) (axiom P () (-> A Type)) (axiom x0 () A)\n",
    );
    let mut ty = String::new();
    let total = count.saturating_add(prefix_args);
    if total == 0 {
        ty.push('A');
    } else {
        ty.push_str("(!");
        for idx in 0..total {
            if idx < prefix_args {
                let _ = write!(ty, " (p{idx} A)");
            } else {
                let rel = idx.saturating_sub(prefix_args);
                if dep && rel > 0 {
                    let _ = write!(ty, " (x{rel} (P x0))");
                } else {
                    let _ = write!(ty, " (x{rel} A)");
                }
            }
        }
        ty.push_str(" A)");
    }
    if unfold_ty {
        let _ = writeln!(text, "(def FTy () Type {ty})");
        let _ = writeln!(text, "(axiom f () FTy)");
        let _ = writeln!(text, "(axiom g () FTy)");
    } else {
        let _ = writeln!(text, "(axiom f () {ty})");
        let _ = writeln!(text, "(axiom g () {ty})");
    }
    Script::parse(&text)
}

fn run_eta_with_steps(
    script: &Script,
    setup: Setup,
    shape: EtaShape,
    use_ref: bool,
    reversed: bool,
    max_steps: u64,
) -> Made<(Result<bool, Code>, usize)> {
    let mut session = Session::open(script, setup).map_err(|err| format!("{err:?}"))?;
    session.run(script).map_err(|err| format!("{err:?}"))?;
    let mut out = (Err(Code::from(Fail::Invalid)), 0);
    session
        .checker
        .inside(&mut session.own.store, |core| {
            core.reset();
            let pair = build_eta_pair(core, shape);
            let (lam, neutral) = match pair {
                Ok(pair) => pair,
                Err(code) => {
                    out = (Err(code), core.heap.vars_len());
                    return;
                }
            };
            core.limits.max_steps = max_steps;
            core.ceiling = max_steps;
            core.steps = 0;
            let before_vars = core.heap.vars_len();
            let (lhs, rhs) = if reversed {
                (neutral, lam)
            } else {
                (lam, neutral)
            };
            let res = if use_ref {
                eta_ref(core, lhs, rhs)
            } else if reversed {
                core.conv(lhs, rhs)
            } else {
                core.eta(lhs, rhs)
            };
            let after_vars = core.heap.vars_len();
            assert_eq!(
                after_vars, before_vars,
                "vars leak count={} dep={} ref={use_ref} rev={reversed}",
                shape.count, shape.dep
            );
            out = (res, after_vars);
        })
        .map_err(|err| format!("{err:?}"))?;
    Ok(out)
}

fn run_eta(
    script: &Script,
    setup: Setup,
    shape: EtaShape,
    use_ref: bool,
    reversed: bool,
) -> Made<(Result<bool, Code>, usize)> {
    run_eta_with_steps(
        script,
        setup,
        shape,
        use_ref,
        reversed,
        setup.limits.max_steps,
    )
}

fn check_eta_negatives(script: &Script, setup: Setup, shape: EtaShape) -> Made<()> {
    let mut faults = [
        Fault::MismatchDom(shape.count.saturating_sub(1)),
        Fault::ExtraLam,
        Fault::WrongHead,
    ]
    .to_vec();
    if shape.count >= 2 {
        faults.push(Fault::SwapArgs(0, shape.count.saturating_sub(1)));
    }
    for fault in faults {
        let neg = EtaShape { fault, ..shape };
        let (fast, _) = run_eta(script, setup, neg, false, false)?;
        let (slow, _) = run_eta(script, setup, neg, true, false)?;
        assert_eq!(fast, Ok(false));
        assert_eq!(fast, slow);
    }
    Ok(())
}

fn check_eta_3200() -> Made<()> {
    for dep in [false, true] {
        let big = build_eta_script(3200, dep, 0, false)?;
        let setup = v320_setup(true, LIMITS);
        let shape = EtaShape::plain(3200, dep);
        assert_eq!(run_eta(&big, setup, shape, false, false)?.0, Ok(true));
        assert_eq!(run_eta(&big, setup, shape, false, true)?.0, Ok(true));
        for fault in [
            Fault::MismatchDom(0),
            Fault::MismatchDom(129),
            Fault::MismatchDom(1600),
            Fault::MismatchDom(3199),
            Fault::SwapArgs(0, 130),
            Fault::ExtraLam,
            Fault::WrongHead,
        ] {
            let neg = EtaShape { fault, ..shape };
            assert_eq!(run_eta(&big, setup, neg, false, false)?.0, Ok(false));
        }
    }
    Ok(())
}

#[test]
fn batched_eta_matches_reference_deep_and_3200() -> Made<()> {
    let cases = [
        (1_usize, false),
        (2, true),
        (16, true),
        (127, true),
        (128, true),
        (129, true),
        (130, true),
        (180, true),
    ];
    for (count, dep) in cases {
        let script = build_eta_script(count, dep, 0, false)?;
        for share in [true, false] {
            let setup = v320_setup(share, LIMITS);
            let shape = EtaShape::plain(count, dep);
            let (fast, _) = run_eta(&script, setup, shape, false, false)?;
            let (slow, _) = run_eta(&script, setup, shape, true, false)?;
            assert_eq!(fast, Ok(true), "count={count} dep={dep} share={share}");
            assert_eq!(fast, slow, "count={count} dep={dep} share={share}");
            assert_eq!(run_eta(&script, setup, shape, false, true)?.0, Ok(true));
            check_eta_negatives(&script, setup, shape)?;
        }
    }
    let unfold_script = build_eta_script(140, true, 0, true)?;
    let plain = EtaShape::plain(140, true);
    let setup = v320_setup(true, LIMITS);
    let (fu, _) = run_eta(&unfold_script, setup, plain, false, false)?;
    assert_eq!(fu, Ok(true));
    assert_eq!(fu, run_eta(&unfold_script, setup, plain, true, false)?.0);

    let pref_script = build_eta_script(140, true, 3, false)?;
    let pref = EtaShape {
        prefix_args: 3,
        ..plain
    };
    let (fp, _) = run_eta(&pref_script, setup, pref, false, false)?;
    assert_eq!(fp, Ok(true));
    assert_eq!(fp, run_eta(&pref_script, setup, pref, true, false)?.0);

    let redex_script = build_eta_script(16, false, 0, false)?;
    for wrap in [Wrap::LetAt(8), Wrap::BetaAt(8)] {
        let wrapped = EtaShape {
            wrap,
            ..EtaShape::plain(16, false)
        };
        let (fr, _) = run_eta(&redex_script, setup, wrapped, false, false)?;
        assert_eq!(fr, Ok(true));
        assert_eq!(fr, run_eta(&redex_script, setup, wrapped, true, false)?.0);
    }

    let outer_script = build_eta_script(140, true, 0, false)?;
    let outer = EtaShape {
        wrap: Wrap::OuterLocal,
        ..plain
    };
    for share in [true, false] {
        let cur = v320_setup(share, LIMITS);
        let (fo, _) = run_eta(&outer_script, cur, outer, false, false)?;
        assert_eq!(fo, Ok(true));
        assert_eq!(fo, run_eta(&outer_script, cur, outer, true, false)?.0);
    }
    check_eta_3200()
}
