mod parity_and_boundaries_test;
mod randomized_and_cliffs_test;
mod soundness_and_cache_test;

use alloc::format;
use alloc::string::String;

use super::super::fail::{Code, Res};
use super::super::model::script::{Made, Script, Session, Setup};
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
