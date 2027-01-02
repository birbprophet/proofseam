use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;

use super::super::super::fail::{Code, Fail, Res};
use super::super::super::model::script::{Made, Random, Script, Session, Setup};
use super::super::super::state::Core;
use super::super::super::term::Node;
use super::super::super::value::{Cell, Val};
use super::{PiCase, format_val, lookup_const};

fn infer_pi_ref(core: &mut Core<'_>, at: Val) -> Res<Val> {
    let mut at = at;
    let mut domains = Vec::new();
    while matches!(core.heap.cell(at), Cell::Pi { .. } | Cell::PiOf(_)) {
        let domain = core.domain(at)?;
        domains.push(core.sort_of(domain)?);
        let local = if core.uses_bound(at) {
            core.open_with(&[at], domain)?
        } else {
            Val::NONE
        };
        at = core.codomain(at, local)?;
    }
    let mut level = core.sort_of(at)?;
    for &domain in domains.iter().rev() {
        level = core.levels.mk_imax(domain, level).ok_or(Fail::Nodes)?;
    }
    core.sort(level)
}

fn build_pi_chain(
    core: &mut Core<'_>,
    count: usize,
    seed: u64,
    bad_at: Option<usize>,
) -> Result<Val, Code> {
    let mut random = Random::new(seed);
    let sort0 = core.levels.zero();
    let sort1 = core.levels.succ(sort0).ok_or(Fail::Nodes)?;
    let sort2 = core.levels.succ(sort1).ok_or(Fail::Nodes)?;
    let (a_name, _) = lookup_const(core, "A")?;
    let (p_name, _) = lookup_const(core, "P")?;
    let (q_name, _) = lookup_const(core, "Q")?;
    let (x_name, _) = lookup_const(core, "x0")?;
    let a_term = core.make(Node::Const {
        name: a_name,
        levels: 0,
    })?;
    let p_term = core.make(Node::Const {
        name: p_name,
        levels: 0,
    })?;
    let q_term = core.make(Node::Const {
        name: q_name,
        levels: 0,
    })?;
    let x_term = core.make(Node::Const {
        name: x_name,
        levels: 0,
    })?;
    let s0_term = core.make(Node::Sort(sort0))?;
    let s1_term = core.make(Node::Sort(sort1))?;
    let s2_term = core.make(Node::Sort(sort2))?;
    let mut a_positions = Vec::new();
    let mut doms = Vec::with_capacity(count);
    for idx in 0..count {
        if bad_at == Some(idx) {
            doms.push(x_term);
            continue;
        }
        let dom = match random.below(5) {
            0 => {
                a_positions.push(idx);
                a_term
            }
            1 if !a_positions.is_empty() => {
                let target_idx = a_positions
                    .get(random.below(a_positions.len()))
                    .copied()
                    .unwrap_or(0);
                let shift = u32::try_from(idx.saturating_sub(target_idx).saturating_sub(1))
                    .map_err(|_| Fail::Nodes)?;
                let bv = core.make(Node::BVar(shift))?;
                core.make(Node::app(p_term, bv))?
            }
            2 if !a_positions.is_empty() => {
                let target_idx = a_positions
                    .get(random.below(a_positions.len()))
                    .copied()
                    .unwrap_or(0);
                let shift = u32::try_from(idx.saturating_sub(target_idx).saturating_sub(1))
                    .map_err(|_| Fail::Nodes)?;
                let bv = core.make(Node::BVar(shift))?;
                core.make(Node::app(q_term, bv))?
            }
            3 => s0_term,
            _ if random.below(4) == 0 => s2_term,
            _ => s1_term,
        };
        doms.push(dom);
    }
    let mut body = match random.below(3) {
        0 => s0_term,
        1 if !a_positions.is_empty() => {
            let target_idx = a_positions
                .get(random.below(a_positions.len()))
                .copied()
                .unwrap_or(0);
            let shift = u32::try_from(count.saturating_sub(target_idx).saturating_sub(1))
                .map_err(|_| Fail::Nodes)?;
            let bv = core.make(Node::BVar(shift))?;
            core.make(Node::app(q_term, bv))?
        }
        _ => a_term,
    };
    for &dom in doms.iter().rev() {
        body = core.make(Node::pi(dom, body))?;
    }
    let scope = core.heap.scope(0)?;
    core.eval(body, &scope)
}

fn build_pi_of(core: &mut Core<'_>, count: usize) -> Result<Val, Code> {
    let (a_name, _) = lookup_const(core, "A")?;
    let (p_name, _) = lookup_const(core, "P")?;
    let a_term = core.make(Node::Const {
        name: a_name,
        levels: 0,
    })?;
    let p_term = core.make(Node::Const {
        name: p_name,
        levels: 0,
    })?;
    let mut body = core.make(Node::BVar(0))?;
    for idx in (1..count).rev() {
        let shift = u32::try_from(idx.saturating_sub(1)).unwrap_or(0);
        let bv = core.make(Node::BVar(shift))?;
        let dom = core.make(Node::app(p_term, bv))?;
        body = core.make(Node::lam(dom, body))?;
    }
    let lam_term = core.make(Node::lam(a_term, body))?;
    let scope = core.heap.scope(0)?;
    let lam = core.eval(lam_term, &scope)?;
    core.heap.make(Cell::PiOf(lam))
}

pub(super) fn check_pi_parity(script: &Script, case: PiCase) -> Made<()> {
    let mut fast = Session::open(script, case.setup).map_err(|err| format!("{err:?}"))?;
    let mut slow = Session::open(script, case.setup).map_err(|err| format!("{err:?}"))?;
    fast.run(script).map_err(|err| format!("{err:?}"))?;
    slow.run(script).map_err(|err| format!("{err:?}"))?;
    let run = |session: &mut Session, use_frame: bool| -> Made<(Result<String, Code>, u64)> {
        let mut out = (Err(Code::from(Fail::Invalid)), 0);
        session
            .checker
            .inside(&mut session.own.store, |core| {
                core.reset();
                core.limits.max_steps = case.max_steps;
                core.ceiling = case.max_steps;
                core.steps = 0;
                let term = if case.pi_of {
                    build_pi_of(core, case.count)
                } else {
                    build_pi_chain(core, case.count, case.seed, case.bad_at)
                };
                let term = match term {
                    Ok(v) => v,
                    Err(code) => {
                        out = (Err(code), 0);
                        return;
                    }
                };
                core.steps = 0;
                let before_vars = core.heap.vars_len();
                let res = if use_frame {
                    core.infer_pi(term)
                } else {
                    infer_pi_ref(core, term)
                };
                assert_eq!(
                    core.heap.vars_len(),
                    before_vars,
                    "count={} seed={} frame={use_frame}",
                    case.count,
                    case.seed
                );
                let formatted = res.map(|v| {
                    let mut buf = String::new();
                    format_val(core, v, &mut buf);
                    buf
                });
                out = (formatted, core.steps);
            })
            .map_err(|err| format!("{err:?}"))?;
        Ok(out)
    };
    let (f_res, f_steps) = run(&mut fast, true)?;
    let (s_res, s_steps) = run(&mut slow, false)?;
    assert_eq!(
        f_res.is_ok(),
        s_res.is_ok(),
        "pi count={} seed={} bad={:?} exact={}: {f_res:?} vs {s_res:?}",
        case.count,
        case.seed,
        case.bad_at,
        case.exact_steps
    );
    if case.bad_at.is_some() {
        let err = f_res.as_ref().err().copied().ok_or("expected rejection")?;
        assert!(
            matches!(err.fail(0), Fail::NotSort(_)),
            "pi count={} seed={} bad={:?}: unexpected error {:?}",
            case.count,
            case.seed,
            case.bad_at,
            err.fail(0)
        );
    }
    assert_eq!(
        f_res, s_res,
        "pi count={} seed={} bad={:?} exact={} verdict mismatch",
        case.count, case.seed, case.bad_at, case.exact_steps
    );
    if case.pi_of && case.max_steps == 3 {
        assert_eq!(
            f_res,
            Err(Code::STEPS),
            "pi_of count={} max_steps=3 expected STEPS",
            case.count
        );
    }
    if case.exact_steps {
        assert_eq!(
            f_steps, s_steps,
            "pi count={} seed={} bad={:?} step mismatch",
            case.count, case.seed, case.bad_at
        );
    }
    Ok(())
}

pub(super) fn check_deep_pi_cases(pi_script: &Script, no_share: Setup, unlimited: u64) -> Made<()> {
    let mut exact = 0_u64;
    let mut probe = Session::open(pi_script, Setup::PLAIN).map_err(|err| format!("{err:?}"))?;
    probe.run(pi_script).map_err(|err| format!("{err:?}"))?;
    probe
        .checker
        .inside(&mut probe.own.store, |core| {
            core.reset();
            core.limits.max_steps = unlimited;
            core.ceiling = unlimited;
            core.steps = 0;
            if let Ok(term) = build_pi_chain(core, 150, 419, None) {
                core.steps = 0;
                if core.infer_pi(term).is_ok() {
                    exact = core.steps;
                }
            }
        })
        .map_err(|err| format!("{err:?}"))?;
    assert!(
        exact > 1 && exact <= 256,
        "expected step cost in (1, 256] for count=150 seed=419, got {exact}"
    );
    for (max_steps, expect_steps) in [
        (exact.saturating_sub(1), true),
        (exact, false),
        (unlimited, false),
    ] {
        let case = PiCase {
            count: 150,
            seed: 419,
            bad_at: None,
            max_steps,
            pi_of: false,
            setup: Setup::PLAIN,
            exact_steps: true,
        };
        check_pi_parity(pi_script, case)?;
        if expect_steps {
            let mut fast =
                Session::open(pi_script, Setup::PLAIN).map_err(|err| format!("{err:?}"))?;
            fast.run(pi_script).map_err(|err| format!("{err:?}"))?;
            let mut got = Ok(Val::NONE);
            fast.checker
                .inside(&mut fast.own.store, |core| {
                    core.reset();
                    core.limits.max_steps = max_steps;
                    core.ceiling = max_steps;
                    core.steps = 0;
                    if let Ok(term) = build_pi_chain(core, 150, 419, None) {
                        core.steps = 0;
                        got = core.infer_pi(term);
                    }
                })
                .map_err(|err| format!("{err:?}"))?;
            assert_eq!(
                got,
                Err(Code::STEPS),
                "count=150 seed=419 max_steps={max_steps}"
            );
        }
    }
    for count in [130_usize, 150, 180] {
        for seed in 0..16_u64 {
            let base = PiCase {
                count,
                seed,
                bad_at: None,
                max_steps: unlimited,
                pi_of: false,
                setup: Setup::PLAIN,
                exact_steps: true,
            };
            check_pi_parity(pi_script, base)?;
            check_pi_parity(
                pi_script,
                PiCase {
                    setup: no_share,
                    ..base
                },
            )?;
        }
    }
    Ok(())
}
