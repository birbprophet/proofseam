extern crate std;

use alloc::format;
use alloc::string::{String, ToString};

use super::super::fail::{Code, Res};
use super::super::model::script::{Made, Random, Script, Session, Setup};
use super::super::state::{Core, Switches};
use super::super::value::{Cell, Val};
use super::super::words::Word;
use super::{Look, NAMELESS};
use crate::limits::Limits;
use crate::nat::Nat;

const FAMILIES: &str = include_str!("../model/families.tape");
const ARITHMETIC: &str = include_str!("../model/arithmetic.tape");

const TEST_LIMITS: Limits = Limits {
    max_steps: 50_000_000,
    max_nodes: 2_000_000,
    max_depth: 1 << 14,
};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct RunStats {
    outcome: Option<bool>,
    steps: u64,
    nodes: usize,
}

#[derive(Clone, Debug)]
enum Term {
    ZeroConst,
    Lit(Nat),
    Succ(usize, BoxTerm),
    Def(String),
    AddLit(BoxTerm, Nat),
    App(BoxTerm, BoxTerm),
}

#[derive(Clone, Debug)]
struct BoxTerm(alloc::boxed::Box<Term>);

impl Term {
    fn lit_u64(v: u64) -> Self {
        Self::Lit(Nat::from_u64(v))
    }

    fn succ(k: usize, inner: Self) -> Self {
        Self::Succ(k, BoxTerm(alloc::boxed::Box::new(inner)))
    }

    fn add_lit(lhs: Self, rhs: u64) -> Self {
        Self::AddLit(BoxTerm(alloc::boxed::Box::new(lhs)), Nat::from_u64(rhs))
    }

    fn app(fun: Self, arg: Self) -> Self {
        Self::App(
            BoxTerm(alloc::boxed::Box::new(fun)),
            BoxTerm(alloc::boxed::Box::new(arg)),
        )
    }

    fn eval_nat(&self) -> Option<Nat> {
        match self {
            Self::ZeroConst => Some(Nat::ZERO),
            Self::Lit(n) => Some(n.clone()),
            Self::Succ(k, inner) => {
                let base = inner.0.eval_nat()?;
                Some(base.add(&Nat::from_u64(u64::try_from(*k).ok()?)))
            }
            Self::AddLit(lhs, rhs) => Some(lhs.0.eval_nat()?.add(rhs)),
            Self::Def(_) | Self::App(_, _) => None,
        }
    }

    fn build(&self, core: &mut Core<'_>) -> Made<Val> {
        let base = match self {
            Self::ZeroConst => core.named(Word::Zero).map_err(|e| format!("{e:?}"))?,
            Self::Lit(n) => core.nat_value(n.clone()).map_err(|e| format!("{e:?}"))?,
            Self::Succ(k, inner) => {
                let mut cur = inner.0.build(core)?;
                let succ = core.named(Word::Succ).map_err(|e| format!("{e:?}"))?;
                for _ in 0..*k {
                    cur = core.heap.app(succ, cur).map_err(|e| format!("{e:?}"))?;
                }
                cur
            }
            Self::Def(name) => {
                let id = core
                    .names
                    .lookup(name)
                    .ok_or_else(|| format!("missing {name}"))?;
                core.heap
                    .make(Cell::Const {
                        name: id,
                        levels: 0,
                    })
                    .map_err(|e| format!("{e:?}"))?
            }
            Self::AddLit(lhs, rhs) => {
                let add = core.named(Word::Add).map_err(|e| format!("{e:?}"))?;
                let left = lhs.0.build(core)?;
                let right = core.nat_value(rhs.clone()).map_err(|e| format!("{e:?}"))?;
                let partial = core.heap.app(add, left).map_err(|e| format!("{e:?}"))?;
                core.heap
                    .app(partial, right)
                    .map_err(|e| format!("{e:?}"))?
            }
            Self::App(fun, arg) => {
                let f = fun.0.build(core)?;
                let a = arg.0.build(core)?;
                core.heap.app(f, a).map_err(|e| format!("{e:?}"))?
            }
        };
        Ok(base)
    }
}

fn setup_with(switches: Switches, limits: Limits) -> Setup {
    Setup {
        switches,
        limits,
        v320: false,
        resets: false,
    }
}

fn base_script() -> Made<Script> {
    let two64 = Nat::ONE.shl(64);
    let two128 = Nat::ONE.shl(128);
    let extra = format!(
        "\n(axiom x () Nat)\n\
         (axiom y () Nat)\n\
         (axiom f () (-> Nat Nat Nat))\n\
         (axiom g () (-> Nat Nat))\n\
         (def d0 () Nat Nat.zero)\n\
         (def dlit0 () Nat 0)\n\
         (def dlit5 () Nat 5)\n\
         (def dsucc2 () Nat (Nat.succ (Nat.succ x)))\n\
         (def dsucc_chain () Nat (Nat.succ (Nat.succ dsucc2)))\n\
         (def dsucc_zero () Nat (Nat.succ (Nat.succ d0)))\n\
         (def dsucc_lit () Nat (Nat.succ (Nat.succ 3)))\n\
         (def dbig_base () Nat {})\n\
         (def dbig_succ () Nat (Nat.succ (Nat.succ {})))\n\
         (def d128_base () Nat {})\n\
         (def dadd_x () Nat (Nat.add x 2))\n",
        two64.sub(&Nat::from_u64(3)),
        two64.sub(&Nat::from_u64(5)),
        two128.sub(&Nat::from_u64(4)),
    );
    Script::parse(&[FAMILIES, ARITHMETIC, &extra].concat())
}

fn open_session(script: &Script, setup: Setup) -> Made<Session> {
    let mut session = Session::open(script, setup).map_err(|e| format!("{e:?}"))?;
    session.run(script).map_err(|e| format!("{e:?}"))?;
    Ok(session)
}

fn inside_ok<T>(session: &mut Session, f: impl FnOnce(&mut Core<'_>) -> Made<T>) -> Made<T> {
    let mut out: Option<Made<T>> = None;
    let own = &mut session.own.store;
    session
        .checker
        .inside(own, |core| {
            out = Some(f(core));
        })
        .map_err(|e| format!("{e:?}"))?;
    out.ok_or_else(|| String::from("missing inside output"))?
}

fn ref_zero(core: &Core<'_>, at: Val) -> bool {
    core.nat_literal(at)
        .map_or_else(|| core.is_word(at, Word::Zero), Nat::is_zero)
}

fn ref_predecessor(core: &mut Core<'_>, at: Val, look: &Look) -> Res<Option<Val>> {
    if let Some(value) = core.nat_literal(at) {
        return value.pred().map(|pred| core.nat_value(pred)).transpose();
    }
    Ok(core
        .is(look.name, Word::Succ)
        .then(|| core.succ_arg(at))
        .flatten())
}

fn offset_ref(core: &mut Core<'_>, a: Val, left: &Look, b: Val, right: &Look) -> Res<Option<bool>> {
    let counts = |look: &Look| {
        look.name == NAMELESS || core.is(look.name, Word::Succ) || core.is(look.name, Word::Zero)
    };
    if !core.certified(Word::Nat) || !counts(left) || !counts(right) {
        return Ok(None);
    }
    if ref_zero(core, a) && ref_zero(core, b) {
        return Ok(Some(true));
    }
    let (mut a, mut b) = (a, b);
    let (mut left, mut right) = (*left, *right);
    let mut stripped = false;
    while !(core.nat_literal(a).is_some() && core.nat_literal(b).is_some()) {
        let Some(first) = ref_predecessor(core, a, &left)? else {
            break;
        };
        let Some(second) = ref_predecessor(core, b, &right)? else {
            break;
        };
        core.tick()?;
        a = first;
        b = second;
        stripped = true;
        if a == b {
            return Ok(Some(true));
        }
        left = core.look(a)?;
        right = core.look(b)?;
    }
    if stripped {
        return core.conv(a, b).map(Some);
    }
    Ok(None)
}

fn measure_pair(
    script: &Script,
    switches: Switches,
    tight: Limits,
    lhs: &Term,
    rhs: &Term,
    use_ref: bool,
    full_conv: bool,
) -> Made<Result<RunStats, Code>> {
    let mut session = open_session(script, setup_with(switches, TEST_LIMITS))?;
    inside_ok(&mut session, |outer| {
        let mut core = Core::new(outer.tables, outer.library, tight, switches, false, None);
        core.look_back(outer.visible);
        let lv = lhs.build(&mut core)?;
        let rv = rhs.build(&mut core)?;
        let start_nodes = core.heap.size();
        let res = if full_conv {
            core.conv(lv, rv).map(Some)
        } else {
            let left = core.look(lv).map_err(|e| format!("{e:?}"))?;
            let right = core.look(rv).map_err(|e| format!("{e:?}"))?;
            if use_ref {
                offset_ref(&mut core, lv, &left, rv, &right)
            } else {
                core.offset(lv, &left, rv, &right)
            }
        };
        Ok(res.map(|outcome| RunStats {
            outcome,
            steps: core.steps,
            nodes: core.heap.size().saturating_sub(start_nodes),
        }))
    })
}

fn assert_offset_parity(
    label: &str,
    script: &Script,
    lhs: &Term,
    rhs: &Term,
    expected: Option<bool>,
) -> Made<()> {
    for switches in [Switches::ALL, Switches::NONE] {
        let base = measure_pair(script, switches, TEST_LIMITS, lhs, rhs, true, false)?
            .map_err(|e| format!("{label} base {switches:?} err: {e:?}"))?;
        let head = measure_pair(script, switches, TEST_LIMITS, lhs, rhs, false, false)?
            .map_err(|e| format!("{label} head {switches:?} err: {e:?}"))?;
        let conv_out = measure_pair(script, switches, TEST_LIMITS, lhs, rhs, false, true)?
            .map_err(|e| format!("{label} conv {switches:?} err: {e:?}"))?;
        if let Some(exp) = expected {
            assert_eq!(conv_out.outcome, Some(exp), "{label} conv mismatch");
        }
        if let Some(got) = head.outcome {
            assert_eq!(
                Some(got),
                conv_out.outcome,
                "{label} head outcome mismatch vs conv"
            );
        }
        if let Some(got) = base.outcome {
            assert_eq!(
                head.outcome,
                Some(got),
                "{label} head missed decision made by base"
            );
        }
        assert!(
            head.steps <= base.steps,
            "{label} {switches:?} steps regression: head={} base={}",
            head.steps,
            base.steps
        );
        assert!(
            head.nodes <= base.nodes,
            "{label} {switches:?} nodes regression: head={} base={}",
            head.nodes,
            base.nodes
        );
    }
    Ok(())
}

fn find_min_nodes(
    script: &Script,
    switches: Switches,
    max_steps: u64,
    max_depth: u32,
    lhs: &Term,
    rhs: &Term,
) -> Made<u32> {
    let probe = |cap: u32| -> Made<bool> {
        let limits = Limits {
            max_steps,
            max_nodes: cap,
            max_depth,
        };
        let mut session = open_session(script, setup_with(switches, TEST_LIMITS))?;
        let res = inside_ok(&mut session, |outer| {
            let mut core = Core::new(outer.tables, outer.library, limits, switches, false, None);
            core.look_back(outer.visible);
            let (Ok(lv), Ok(rv)) = (lhs.build(&mut core), rhs.build(&mut core)) else {
                return Ok(false);
            };
            let (Ok(left), Ok(right)) = (core.look(lv), core.look(rv)) else {
                return Ok(false);
            };
            Ok(core.offset(lv, &left, rv, &right).is_ok())
        })?;
        Ok(res)
    };
    let mut hi = 64_u32;
    while !probe(hi)? {
        hi = hi
            .checked_mul(2)
            .ok_or_else(|| String::from("node cap overflow"))?;
    }
    let mut lo = 0_u32;
    while lo < hi {
        let mid = lo.saturating_add(hi.saturating_sub(lo).wrapping_shr(1));
        if probe(mid)? {
            hi = mid;
        } else {
            lo = mid.saturating_add(1);
        }
    }
    assert!(probe(lo)?, "expected min_nodes={lo} to accept");
    if lo > 0 {
        assert!(
            !probe(lo.saturating_sub(1))?,
            "expected min_nodes-1 to reject"
        );
    }
    Ok(lo)
}

fn find_min_steps(
    script: &Script,
    switches: Switches,
    max_nodes: u32,
    max_depth: u32,
    lhs: &Term,
    rhs: &Term,
) -> Made<u64> {
    let probe = |cap: u64| -> Made<Result<RunStats, Code>> {
        let limits = Limits {
            max_steps: cap,
            max_nodes,
            max_depth,
        };
        measure_pair(script, switches, limits, lhs, rhs, false, false)
    };
    let mut hi = 1_u64;
    while probe(hi)?.is_err() {
        hi = hi
            .checked_mul(2)
            .ok_or_else(|| String::from("step cap overflow"))?;
    }
    let mut lo = 0_u64;
    while lo < hi {
        let mid = lo.saturating_add(hi.saturating_sub(lo).wrapping_shr(1));
        if probe(mid)?.is_ok() {
            hi = mid;
        } else {
            lo = mid.saturating_add(1);
        }
    }
    assert!(probe(lo)?.is_ok(), "expected min_steps={lo} to accept");
    if lo > 0 {
        assert_eq!(
            probe(lo.saturating_sub(1))?,
            Err(Code::STEPS),
            "expected min_steps-1 to fail STEPS"
        );
    }
    Ok(lo)
}

fn find_min_depth(
    script: &Script,
    switches: Switches,
    max_nodes: u32,
    max_steps: u64,
    lhs: &Term,
    rhs: &Term,
    use_ref: bool,
) -> Made<u32> {
    let probe = |cap: u32| -> Made<Result<RunStats, Code>> {
        let limits = Limits {
            max_steps,
            max_nodes,
            max_depth: cap,
        };
        measure_pair(script, switches, limits, lhs, rhs, use_ref, false)
    };
    let mut cap = 0_u32;
    while probe(cap)?.is_err() {
        cap = cap
            .checked_add(1)
            .filter(|&d| d <= 64)
            .ok_or_else(|| String::from("depth cap overflow"))?;
    }
    if cap > 0 {
        assert_eq!(
            probe(cap.saturating_sub(1))?,
            Err(Code::DEPTH),
            "expected min_depth-1 to fail DEPTH"
        );
    }
    Ok(cap)
}

fn assert_tight_cliffs(label: &str, script: &Script, lhs: &Term, rhs: &Term) -> Made<()> {
    for switches in [Switches::ALL, Switches::NONE] {
        let base = measure_pair(script, switches, TEST_LIMITS, lhs, rhs, true, false)?
            .map_err(|e| format!("{label} base {switches:?} err: {e:?}"))?;
        let head = measure_pair(script, switches, TEST_LIMITS, lhs, rhs, false, false)?
            .map_err(|e| format!("{label} head {switches:?} err: {e:?}"))?;
        let min_steps = find_min_steps(
            script,
            switches,
            TEST_LIMITS.max_nodes,
            TEST_LIMITS.max_depth,
            lhs,
            rhs,
        )?;
        assert_eq!(
            min_steps, head.steps,
            "{label} {switches:?} min_steps cliff"
        );
        assert!(
            head.steps <= base.steps,
            "{label} {switches:?} head steps exceed base"
        );
        let at_base = Limits {
            max_steps: base.steps,
            max_nodes: TEST_LIMITS.max_nodes,
            max_depth: TEST_LIMITS.max_depth,
        };
        assert!(
            measure_pair(script, switches, at_base, lhs, rhs, false, false)?.is_ok(),
            "{label} {switches:?} head rejected at base step budget"
        );
        let min_nodes = find_min_nodes(
            script,
            switches,
            head.steps,
            TEST_LIMITS.max_depth,
            lhs,
            rhs,
        )?;
        let base_depth = find_min_depth(
            script,
            switches,
            TEST_LIMITS.max_nodes,
            base.steps,
            lhs,
            rhs,
            true,
        )?;
        let head_depth = find_min_depth(script, switches, min_nodes, head.steps, lhs, rhs, false)?;
        assert!(
            head_depth <= base_depth,
            "{label} {switches:?} depth regression: head={head_depth} base={base_depth}"
        );
        let at_exact = Limits {
            max_steps: head.steps,
            max_nodes: min_nodes,
            max_depth: head_depth,
        };
        assert!(
            measure_pair(script, switches, at_exact, lhs, rhs, false, false)?.is_ok(),
            "{label} {switches:?} head rejected at exact cliff"
        );
    }
    Ok(())
}

fn check_fresh_eq(script: &Script, lhs: &str, rhs: &str, expect_ok: bool) -> Made<()> {
    let mut full = script.clone();
    full.read(&format!(
        "(thm t () ((@ Eq 1) Nat {lhs} {rhs}) ((@ Eq.refl 1) Nat {rhs}))"
    ))?;
    for switches in [Switches::ALL, Switches::NONE] {
        let mut session = Session::open(&full, setup_with(switches, TEST_LIMITS))
            .map_err(|e| format!("{e:?}"))?;
        let res = session.run(&full);
        assert_eq!(
            res.is_ok(),
            expect_ok,
            "fresh checker mismatch for {lhs} == {rhs} ({switches:?}): {res:?}"
        );
    }
    Ok(())
}

fn succ_str(k: usize, base: &str) -> String {
    let mut out = String::new();
    for _ in 0..k {
        out.push_str("(Nat.succ ");
    }
    out.push_str(base);
    for _ in 0..k {
        out.push(')');
    }
    out
}

#[test]
fn nat_offset_exhaustive_small_and_symmetry() -> Made<()> {
    let script = base_script()?;
    for k in 0..=8_usize {
        for lit in 0..=10_u64 {
            let k_u64 = u64::try_from(k).map_err(|e| format!("{e}"))?;
            let lhs = Term::succ(k, Term::ZeroConst);
            let rhs = Term::lit_u64(lit);
            let expected = Some(k_u64 == lit);
            assert_offset_parity(&format!("z_{k}_{lit}"), &script, &lhs, &rhs, expected)?;
            assert_offset_parity(&format!("z_sym_{k}_{lit}"), &script, &rhs, &lhs, expected)?;

            let x = Term::Def(String::from("x"));
            let sx = Term::succ(k, x);
            assert_offset_parity(&format!("x_{k}_{lit}"), &script, &sx, &rhs, Some(false))?;
            assert_offset_parity(&format!("x_sym_{k}_{lit}"), &script, &rhs, &sx, Some(false))?;
        }
    }
    for m in 0..=5_usize {
        for n in 0..=5_usize {
            let a = Term::succ(m, Term::lit_u64(3));
            let b = Term::succ(n, Term::lit_u64(5));
            let exp = Some(m.saturating_add(3) == n.saturating_add(5));
            assert_offset_parity(&format!("mm_{m}_{n}"), &script, &a, &b, exp)?;
            assert_offset_parity(&format!("mm_sym_{m}_{n}"), &script, &b, &a, exp)?;
        }
    }
    Ok(())
}

#[test]
fn nat_offset_limb_boundaries() -> Made<()> {
    let script = base_script()?;
    let two64 = Nat::ONE.shl(64);
    let two128 = Nat::ONE.shl(128);
    let cases = [
        (
            "b64_eq",
            Term::succ(3, Term::Def(String::from("dbig_base"))),
            Term::Lit(two64.clone()),
            Some(true),
        ),
        (
            "b64_sym",
            Term::Lit(two64.clone()),
            Term::succ(3, Term::Def(String::from("dbig_base"))),
            Some(true),
        ),
        (
            "b64_lit_eq",
            Term::succ(5, Term::Lit(two64.sub(&Nat::from_u64(5)))),
            Term::Lit(two64.clone()),
            Some(true),
        ),
        (
            "b64_lit_ne",
            Term::succ(4, Term::Lit(two64.sub(&Nat::from_u64(5)))),
            Term::Lit(two64.clone()),
            Some(false),
        ),
        (
            "b64_multi_round",
            Term::succ(3, Term::Def(String::from("dbig_succ"))),
            Term::Lit(two64.clone()),
            Some(true),
        ),
        (
            "b64_zero_ne",
            Term::succ(5, Term::ZeroConst),
            Term::Lit(two64),
            Some(false),
        ),
        (
            "b128_eq",
            Term::succ(4, Term::Def(String::from("d128_base"))),
            Term::Lit(two128.clone()),
            Some(true),
        ),
        (
            "b128_lit_borrow",
            Term::succ(7, Term::Lit(two128.sub(&Nat::from_u64(7)))),
            Term::Lit(two128.clone()),
            Some(true),
        ),
        (
            "b128_lit_off1",
            Term::succ(7, Term::Lit(two128.sub(&Nat::from_u64(8)))),
            Term::Lit(two128),
            Some(false),
        ),
    ];
    for (label, lhs, rhs, expected) in cases {
        assert_offset_parity(label, &script, &lhs, &rhs, expected)?;
    }
    Ok(())
}

#[test]
fn nat_offset_multi_round_defs() -> Made<()> {
    let script = base_script()?;
    let cases = [
        (
            "def_zero_eq",
            Term::succ(5, Term::Def(String::from("d0"))),
            Term::lit_u64(5),
            Some(true),
        ),
        (
            "def_lit0_eq",
            Term::succ(5, Term::Def(String::from("dlit0"))),
            Term::lit_u64(5),
            Some(true),
        ),
        (
            "def_lit5_eq",
            Term::succ(4, Term::Def(String::from("dlit5"))),
            Term::lit_u64(9),
            Some(true),
        ),
        (
            "def_lit5_ne",
            Term::succ(4, Term::Def(String::from("dlit5"))),
            Term::lit_u64(8),
            Some(false),
        ),
        (
            "multi_round_zero",
            Term::succ(3, Term::Def(String::from("dsucc_zero"))),
            Term::lit_u64(5),
            Some(true),
        ),
        (
            "multi_round_lit",
            Term::succ(3, Term::Def(String::from("dsucc_lit"))),
            Term::lit_u64(8),
            Some(true),
        ),
        (
            "multi_round_lit_ne",
            Term::succ(3, Term::Def(String::from("dsucc_lit"))),
            Term::lit_u64(7),
            Some(false),
        ),
        (
            "multi_round_x_lt",
            Term::succ(3, Term::Def(String::from("dsucc_chain"))),
            Term::lit_u64(5),
            Some(false),
        ),
        (
            "multi_round_x_eq",
            Term::succ(3, Term::Def(String::from("dsucc_chain"))),
            Term::lit_u64(7),
            Some(false),
        ),
        (
            "add_rhs",
            Term::succ(2, Term::Def(String::from("dadd_x"))),
            Term::lit_u64(4),
            Some(false),
        ),
        (
            "add_lit_eq",
            Term::succ(3, Term::add_lit(Term::lit_u64(4), 2)),
            Term::lit_u64(9),
            Some(true),
        ),
    ];
    for (label, lhs, rhs, expected) in cases {
        assert_offset_parity(label, &script, &lhs, &rhs, expected)?;
    }
    Ok(())
}

#[test]
fn nat_offset_randomized_differential_and_cliffs() -> Made<()> {
    let script = base_script()?;
    let mut rng = Random::new(0x5eed_c0de_1234_5678);
    let defs = ["d0", "dlit0", "dlit5", "dsucc_zero", "dsucc_lit", "x"];
    for idx in 0..160_usize {
        let m = rng.below(10);
        let n = rng.below(10);
        let pick_base = |r: &mut Random| -> Term {
            match r.below(5) {
                0 => Term::ZeroConst,
                1 => Term::lit_u64(u64::try_from(r.below(18)).unwrap_or(0)),
                2 => Term::Lit(
                    Nat::ONE
                        .shl(64)
                        .add(&Nat::from_u64(u64::try_from(r.below(12)).unwrap_or(0))),
                ),
                3 => {
                    let d = defs.get(r.below(defs.len())).copied().unwrap_or("x");
                    Term::Def(String::from(d))
                }
                _ => Term::lit_u64(u64::MAX.saturating_sub(u64::try_from(r.below(8)).unwrap_or(0))),
            }
        };
        let (a, b) = (
            Term::succ(m, pick_base(&mut rng)),
            Term::succ(n, pick_base(&mut rng)),
        );
        let (lhs, rhs) = if rng.below(2) == 0 { (a, b) } else { (b, a) };
        let exp = lhs.eval_nat().zip(rhs.eval_nat()).map(|(x, y)| x == y);
        assert_offset_parity(&format!("rand_{idx}"), &script, &lhs, &rhs, exp)?;
    }
    let cliff_cases = [
        (
            "cliff_small_eq",
            Term::succ(8, Term::ZeroConst),
            Term::lit_u64(8),
        ),
        (
            "cliff_small_gt",
            Term::succ(5, Term::Def(String::from("dlit5"))),
            Term::lit_u64(10),
        ),
        (
            "cliff_small_lt",
            Term::succ(9, Term::Def(String::from("x"))),
            Term::lit_u64(4),
        ),
        (
            "cliff_big64",
            Term::succ(6, Term::Def(String::from("dbig_base"))),
            Term::Lit(Nat::ONE.shl(64).add(&Nat::from_u64(3))),
        ),
        (
            "cliff_big128",
            Term::succ(4, Term::Def(String::from("d128_base"))),
            Term::Lit(Nat::ONE.shl(128)),
        ),
    ];
    for (label, lhs, rhs) in cliff_cases {
        assert_tight_cliffs(label, &script, &lhs, &rhs)?;
    }
    Ok(())
}

#[test]
fn nat_offset_scale_2000_limbs_is_o1_interning() -> Made<()> {
    let handle = std::thread::Builder::new()
        .stack_size(32 << 20)
        .spawn(|| -> Made<()> {
            let big = Nat::ONE.shl(64 * 1999).add(&Nat::from_u64(12_345));
            let base_val = big.sub(&Nat::from_u64(8000));
            let extra = format!("\n(def big_base () Nat {base_val})\n(axiom x () Nat)\n");
            let script = Script::parse(&[FAMILIES, ARITHMETIC, &extra].concat())?;
            let cases = [
                (
                    "lit_eq",
                    Term::succ(8000, Term::Lit(base_val.clone())),
                    Term::Lit(big.clone()),
                    true,
                    0,
                ),
                (
                    "lit_ne",
                    Term::succ(8000, Term::Lit(base_val.sub(&Nat::from_u64(1)))),
                    Term::Lit(big.clone()),
                    false,
                    0,
                ),
                (
                    "zero_ne",
                    Term::succ(8000, Term::ZeroConst),
                    Term::Lit(big.clone()),
                    false,
                    0,
                ),
                (
                    "def_eq",
                    Term::succ(8000, Term::Def(String::from("big_base"))),
                    Term::Lit(big),
                    true,
                    32,
                ),
            ];
            for (label, lhs, rhs, expected, max_nodes) in cases {
                for switches in [Switches::ALL, Switches::NONE] {
                    let stats =
                        measure_pair(&script, switches, TEST_LIMITS, &lhs, &rhs, false, false)?
                            .map_err(|e| format!("{label} {switches:?} err: {e:?}"))?;
                    assert_eq!(stats.outcome, Some(expected), "{label} outcome mismatch");
                    assert!(
                        stats.nodes <= max_nodes,
                        "{label} {switches:?} interned too many nodes: {} > {max_nodes}",
                        stats.nodes
                    );
                }
            }
            Ok(())
        })
        .map_err(|e| format!("{e}"))?;
    handle
        .join()
        .map_err(|_| String::from("scale thread panicked"))?
}

#[test]
fn nat_offset_fresh_checker_soundness_controls() -> Made<()> {
    let script = base_script()?;
    let two64 = Nat::ONE.shl(64);
    let two128 = Nat::ONE.shl(128);
    let cases = [
        (succ_str(5, "Nat.zero"), String::from("5"), true),
        (String::from("5"), succ_str(5, "Nat.zero"), true),
        (succ_str(5, "Nat.zero"), String::from("4"), false),
        (succ_str(5, "Nat.zero"), String::from("6"), false),
        (succ_str(1, "Nat.zero"), String::from("0"), false),
        (String::from("0"), succ_str(1, "Nat.zero"), false),
        (succ_str(4, "x"), String::from("3"), false),
        (String::from("3"), succ_str(4, "x"), false),
        (succ_str(3, "x"), String::from("3"), false),
        (succ_str(3, "x"), String::from("7"), false),
        (succ_str(3, "5"), String::from("8"), true),
        (succ_str(3, "5"), String::from("7"), false),
        (succ_str(3, "5"), String::from("9"), false),
        (succ_str(3, "dbig_base"), two64.to_string(), true),
        (
            succ_str(3, "dbig_base"),
            two64.sub(&Nat::from_u64(1)).to_string(),
            false,
        ),
        (
            succ_str(3, "dbig_base"),
            two64.add(&Nat::from_u64(1)).to_string(),
            false,
        ),
        (succ_str(4, "d128_base"), two128.to_string(), true),
        (two128.to_string(), succ_str(4, "d128_base"), true),
        (
            succ_str(4, "d128_base"),
            two128.sub(&Nat::from_u64(1)).to_string(),
            false,
        ),
    ];
    for (lhs, rhs, expect_ok) in cases {
        check_fresh_eq(&script, &lhs, &rhs, expect_ok)?;
    }
    Ok(())
}

#[test]
fn nat_offset_cache_parity_depth_cliff() -> Made<()> {
    let script = base_script()?;
    let f = || Term::Def(String::from("f"));
    let g = |a| Term::app(Term::Def(String::from("g")), a);
    let pair = |a, b| Term::app(Term::app(f(), a), b);
    let cases = [
        (
            "succ_zero_vs_lit",
            pair(Term::succ(1, Term::ZeroConst), g(g(Term::ZeroConst))),
            pair(Term::lit_u64(1), g(g(Term::lit_u64(0)))),
        ),
        (
            "lit_vs_succ_zero",
            pair(Term::lit_u64(1), g(g(Term::lit_u64(0)))),
            pair(Term::succ(1, Term::ZeroConst), g(g(Term::ZeroConst))),
        ),
        (
            "phase1_succ_zero_vs_succ_lit",
            pair(Term::succ(1, Term::ZeroConst), g(g(Term::ZeroConst))),
            pair(Term::succ(1, Term::lit_u64(0)), g(g(Term::lit_u64(0)))),
        ),
    ];
    for (label, lhs, rhs) in cases {
        let d2 = Limits {
            max_depth: 2,
            ..TEST_LIMITS
        };
        let d3 = Limits {
            max_depth: 3,
            ..TEST_LIMITS
        };
        let d4 = Limits {
            max_depth: 4,
            ..TEST_LIMITS
        };
        assert_eq!(
            measure_pair(&script, Switches::ALL, d2, &lhs, &rhs, false, true)?,
            Err(Code::DEPTH),
            "{label} Switches::ALL d2 must fail DEPTH"
        );
        let all_d3 = measure_pair(&script, Switches::ALL, d3, &lhs, &rhs, false, true)?
            .map_err(|e| format!("{label} Switches::ALL d3 err: {e:?}"))?;
        assert_eq!(all_d3.outcome, Some(true), "{label} Switches::ALL d3");
        assert!(
            all_d3.steps <= 10,
            "{label} Switches::ALL d3 steps={} > 10",
            all_d3.steps
        );
        let all_d4 = measure_pair(&script, Switches::ALL, d4, &lhs, &rhs, false, true)?
            .map_err(|e| format!("{label} Switches::ALL d4 err: {e:?}"))?;
        assert_eq!(all_d4.outcome, Some(true), "{label} Switches::ALL d4");
        assert_eq!(
            measure_pair(&script, Switches::NONE, d3, &lhs, &rhs, false, true)?,
            Err(Code::DEPTH),
            "{label} Switches::NONE d3 must fail DEPTH"
        );
        let none_d4 = measure_pair(&script, Switches::NONE, d4, &lhs, &rhs, false, true)?
            .map_err(|e| format!("{label} Switches::NONE d4 err: {e:?}"))?;
        assert_eq!(none_d4.outcome, Some(true), "{label} Switches::NONE d4");
    }
    check_fresh_eq(
        &script,
        "(f (Nat.succ Nat.zero) (g (g Nat.zero)))",
        "(f 1 (g (g 0)))",
        true,
    )?;
    check_fresh_eq(
        &script,
        "(f (Nat.succ Nat.zero) (g (g Nat.zero)))",
        "(f 1 (g (g 1)))",
        false,
    )?;
    Ok(())
}

#[test]
fn nat_offset_mixed_zero_symmetry_and_stripped_controls() -> Made<()> {
    let mut script = base_script()?;
    script.read("\n(def sz () Nat (Nat.succ Nat.zero))\n")?;
    let zeros = [Term::lit_u64(0), Term::ZeroConst];
    for k in [0_usize, 1, 2, 16] {
        for lhs_z in &zeros {
            for rhs_z in &zeros {
                let lhs = Term::succ(k, lhs_z.clone());
                let rhs = Term::succ(k, rhs_z.clone());
                assert_offset_parity(&format!("mz_{k}"), &script, &lhs, &rhs, Some(true))?;
                assert_offset_parity(&format!("mz_sym_{k}"), &script, &rhs, &lhs, Some(true))?;
            }
        }
    }
    let sz_cases = [
        (
            "sz_vs_succ0",
            Term::Def(String::from("sz")),
            Term::succ(1, Term::lit_u64(0)),
        ),
        (
            "succ0_vs_sz",
            Term::succ(1, Term::lit_u64(0)),
            Term::Def(String::from("sz")),
        ),
    ];
    for (label, lhs, rhs) in sz_cases {
        for switches in [Switches::ALL, Switches::NONE] {
            let out = measure_pair(&script, switches, TEST_LIMITS, &lhs, &rhs, false, true)?
                .map_err(|e| format!("{label} {switches:?} err: {e:?}"))?;
            assert_eq!(out.outcome, Some(true), "{label} {switches:?}");
        }
    }
    let fresh = [
        ("sz", "(Nat.succ 0)", true),
        ("(Nat.succ 0)", "sz", true),
        ("(Nat.succ Nat.zero)", "(Nat.succ 0)", true),
        ("(Nat.succ 0)", "(Nat.succ Nat.zero)", true),
        (
            "(Nat.succ (Nat.succ Nat.zero))",
            "(Nat.succ (Nat.succ 0))",
            true,
        ),
        (
            "(Nat.succ (Nat.succ 0))",
            "(Nat.succ (Nat.succ Nat.zero))",
            true,
        ),
        (&succ_str(16, "Nat.zero"), &succ_str(16, "0"), true),
        (&succ_str(16, "0"), &succ_str(16, "Nat.zero"), true),
        ("(Nat.succ Nat.zero)", "(Nat.succ 1)", false),
        ("(Nat.succ 1)", "(Nat.succ Nat.zero)", false),
        ("(Nat.succ 5)", "(Nat.succ Nat.zero)", false),
        ("(Nat.succ Nat.zero)", "(Nat.succ 5)", false),
    ];
    for (lhs, rhs, expect_ok) in fresh {
        check_fresh_eq(&script, lhs, rhs, expect_ok)?;
    }
    Ok(())
}
