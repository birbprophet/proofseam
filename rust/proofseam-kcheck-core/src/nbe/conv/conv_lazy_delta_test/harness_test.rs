use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;

use super::super::super::fail::{Code, Fail, Res};
use super::super::super::model::script::{Made, Script};
use super::super::super::state::{Core, Switches};
use super::super::super::value::Val;
use super::super::super::words::Word;
use super::super::{NATIVE_BUDGET, Step};
use super::{
    RunStats, TEST_LIMITS, app_chain, const_term, eval_top, inside_ok, open_session, setup_with,
};
use crate::limits::Limits;

fn lazy_delta_ref(core: &mut Core<'_>, a: Val, b: Val) -> Res<Step> {
    let (mut a, mut b) = (a, b);
    let mut left = core.look(a)?;
    let mut right = core.look(b)?;
    let mut heavy = (false, false);
    loop {
        core.tick()?;
        if let Some(result) = core.offset(a, &left, b, &right)? {
            return Ok(Step::Decided(result));
        }
        for (at, look, other, heavy) in [(a, &left, b, &mut heavy.0), (b, &right, a, &mut heavy.1)]
        {
            if *heavy {
                continue;
            }
            match core.attempt(NATIVE_BUDGET, |c| c.native_try(at, look.kind))? {
                Some(Some(value)) => return core.conv(value, other).map(Step::Decided),
                Some(None) => {
                    if core.outgrows(at, look.kind, other)? {
                        return Ok(Step::Decided(false));
                    }
                }
                None => *heavy = true,
            }
        }
        if core.text_equal(a, b, &right)? || core.text_equal(b, a, &left)? {
            return Ok(Step::Decided(true));
        }
        let (first, second) = (core.rank(&left), core.rank(&right));
        if first.is_none() && second.is_none() {
            return Ok(Step::Stuck(a, b));
        }
        if first.is_none()
            && let Some(next) = core.projected(a)?
        {
            (a, left) = next;
        } else if second.is_none()
            && let Some(next) = core.projected(b)?
        {
            (b, right) = next;
        } else {
            if core.is(left.name, Word::Add)
                && left.name == right.name
                && let Some(result) = core.same_sum(a, b)?
            {
                return Ok(Step::Decided(result));
            }
            if first == second
                && left.name == right.name
                && (first != Some(u64::MAX) || Core::compares_first(&left))
                && core.same_head(a, b, &left, &right)?
            {
                return Ok(Step::Decided(true));
            }
            let (old, other) = (a, b);
            let lone = first.is_none() || second.is_none();
            if !lone
                && ((first < second && core.returns(a, &left, b)?)
                    || (second < first && core.returns(b, &right, a)?))
            {
                return Ok(Step::Decided(true));
            }
            let turns = if heavy.0 != heavy.1 && !lone {
                (heavy.1, heavy.0)
            } else {
                (first >= second, second >= first)
            };
            if turns.0 {
                if heavy.0
                    && let Some(value) = core.native_try(a, left.kind)?
                {
                    return core.conv(value, b).map(Step::Decided);
                }
                (a, left) = if lone {
                    core.unfold_all(a, &left, b, &right)?
                } else {
                    core.unfold(a, &left)?
                };
                heavy.0 = false;
            }
            if turns.1 {
                if heavy.1
                    && let Some(value) = core.native_try(other, right.kind)?
                {
                    return core.conv(a, value).map(Step::Decided);
                }
                (b, right) = if lone {
                    core.unfold_all(other, &right, old, &left)?
                } else {
                    core.unfold(other, &right)?
                };
                heavy.1 = false;
            }
        }
        if let Some(result) = core.decide(a, b)? {
            return Ok(result);
        }
    }
}

pub(super) fn measure_delta(
    script: &Script,
    switches: Switches,
    limits: Limits,
    tight: Option<Limits>,
    left: &str,
    right: &str,
    use_ref: bool,
) -> Made<Result<RunStats, Code>> {
    let mut session = open_session(script, setup_with(switches, limits))?;
    inside_ok(&mut session, |outer| {
        let active = tight.unwrap_or(limits);
        let setup_limits = Limits {
            max_steps: TEST_LIMITS.max_steps,
            max_nodes: active.max_nodes,
            max_depth: TEST_LIMITS.max_depth,
        };
        let mut core = Core::new(
            outer.tables,
            outer.library,
            setup_limits,
            switches,
            true,
            None,
        );
        core.look_back(outer.visible);
        let lv = eval_named_expr(&mut core, left)?;
        let rv = eval_named_expr(&mut core, right)?;
        let start_nodes = core.heap.size();
        (
            core.limits,
            core.steps,
            core.ceiling,
            core.wasted,
            core.depth,
        ) = (active, 0, active.max_steps, 0, 0);
        let outcome = if use_ref {
            lazy_delta_ref(&mut core, lv, rv)
        } else {
            core.look(lv)
                .and_then(|first| Ok((first, core.look(rv)?)))
                .and_then(|(first, second)| core.lazy_delta((lv, first), (rv, second)))
        };
        let res = match outcome {
            Ok(step @ (Step::Decided(_) | Step::Binders(..))) => core.resolve(step),
            Ok(Step::Stuck(a, b)) => Ok(a == b),
            Err(err) => Err(err),
        };
        Ok(res.map(|ok| RunStats {
            ok,
            steps: core.steps,
            nodes: core.heap.size().saturating_sub(start_nodes),
            depth: core.depth,
        }))
    })
}

fn eval_named_expr(core: &mut Core<'_>, spec: &str) -> Made<Val> {
    if let Some((head_name, rest)) = spec.split_once(':') {
        let head = const_term(core, head_name)?;
        let mut parts = rest.split(',');
        let arity: usize = parts
            .next()
            .ok_or_else(|| String::from("missing arity"))?
            .parse()
            .map_err(|err| format!("{err}"))?;
        let distinct = parts.next() == Some("distinct");
        let mut args = Vec::with_capacity(arity);
        let x0 = const_term(core, "x0")?;
        for idx in 0..arity {
            let arg = if distinct {
                const_term(core, &format!("x{idx}"))?
            } else {
                x0
            };
            args.push(arg);
        }
        let mut overrides: Vec<(usize, &str)> = Vec::new();
        for item in parts {
            if let Some((pos, name)) = item.split_once('=') {
                let idx: usize = pos.parse().map_err(|err| format!("{err}"))?;
                overrides.push((idx, name));
            }
        }
        for (idx, name) in overrides {
            if let Some(slot) = args.get_mut(idx) {
                *slot = const_term(core, name)?;
            }
        }
        let term = app_chain(core, head, &args)?;
        eval_top(core, term)
    } else {
        let term = const_term(core, spec)?;
        eval_top(core, term)
    }
}

pub(super) fn assert_parity_and_monotone(
    label: &str,
    script: &Script,
    left_name: &str,
    right_name: &str,
    expected: bool,
) -> Made<(RunStats, RunStats)> {
    let mut pair = None;
    for switches in [Switches::ALL, Switches::NONE] {
        let base = measure_delta(
            script,
            switches,
            TEST_LIMITS,
            None,
            left_name,
            right_name,
            true,
        )?
        .map_err(|err| format!("{label} base {switches:?} failed: {err:?}"))?;
        let head = measure_delta(
            script,
            switches,
            TEST_LIMITS,
            None,
            left_name,
            right_name,
            false,
        )?
        .map_err(|err| format!("{label} head {switches:?} failed: {err:?}"))?;
        assert_eq!(base.ok, expected, "{label} base expected mismatch");
        assert_eq!(head.ok, base.ok, "{label} {switches:?} semantic mismatch");
        assert_eq!(
            head.steps, base.steps,
            "{label} {switches:?} step accounting mismatch: head={} base={}",
            head.steps, base.steps
        );
        assert_eq!(
            head.nodes, base.nodes,
            "{label} {switches:?} nodes mismatch: head={} base={}",
            head.nodes, base.nodes
        );
        assert_eq!(
            head.depth, base.depth,
            "{label} {switches:?} depth mismatch: head={} base={}",
            head.depth, base.depth
        );
        if expected {
            let max_nodes = find_min_nodes(
                script,
                switches,
                base.steps,
                TEST_LIMITS.max_depth,
                left_name,
                right_name,
            )?;
            let min_depth = find_min_depth(
                script, switches, max_nodes, base.steps, left_name, right_name,
            )?;
            let tight = Limits {
                max_steps: base.steps,
                max_nodes,
                max_depth: min_depth,
            };
            let tight_head = measure_delta(
                script,
                switches,
                TEST_LIMITS,
                Some(tight),
                left_name,
                right_name,
                false,
            )?
            .map_err(|err| format!("{label} tight {switches:?} rejected: {err:?}"))?;
            assert!(
                tight_head.ok,
                "{label} tight {switches:?} returned false on valid input"
            );
            assert_eq!(tight_head.steps, base.steps);
            assert_eq!(tight_head.nodes, base.nodes);
        }
        if switches == Switches::ALL {
            pair = Some((base, head));
        }
    }
    pair.ok_or_else(|| String::from("missing pair"))
}

pub(super) fn find_min_nodes(
    script: &Script,
    switches: Switches,
    max_steps: u64,
    max_depth: u32,
    left: &str,
    right: &str,
) -> Made<u32> {
    let nodes_code = Code::from(Fail::Nodes);
    let mut lo = 1_u32;
    let mut hi = 64_u32;
    while hi < TEST_LIMITS.max_nodes {
        let tight = Limits {
            max_steps,
            max_nodes: hi,
            max_depth,
        };
        match measure_with_core_limits(script, switches, tight, left, right, true) {
            Ok(Ok(stats)) if stats.ok => break,
            Ok(Err(err)) if err == nodes_code => {}
            Err(msg) if msg == format!("{nodes_code:?}") => {}
            other => return Err(format!("unexpected result probing nodes {hi}: {other:?}")),
        }
        lo = hi.saturating_add(1);
        hi = hi.saturating_mul(2).min(TEST_LIMITS.max_nodes);
    }
    while lo < hi {
        let mid = lo.saturating_add(hi.saturating_sub(lo).wrapping_shr(1));
        let tight = Limits {
            max_steps,
            max_nodes: mid,
            max_depth,
        };
        match measure_with_core_limits(script, switches, tight, left, right, true) {
            Ok(Ok(stats)) if stats.ok => hi = mid,
            Ok(Err(err)) if err == nodes_code => lo = mid.saturating_add(1),
            Err(msg) if msg == format!("{nodes_code:?}") => lo = mid.saturating_add(1),
            other => return Err(format!("unexpected result at nodes {mid}: {other:?}")),
        }
    }
    Ok(lo)
}

pub(super) fn find_min_depth(
    script: &Script,
    switches: Switches,
    max_nodes: u32,
    max_steps: u64,
    left: &str,
    right: &str,
) -> Made<u32> {
    for depth in 1_u32..=16 {
        let tight = Limits {
            max_steps,
            max_nodes,
            max_depth: depth,
        };
        match measure_with_core_limits(script, switches, tight, left, right, true)? {
            Ok(stats) if stats.ok => return Ok(depth),
            Err(Code::DEPTH) => {}
            other => return Err(format!("unexpected result at depth {depth}: {other:?}")),
        }
    }
    Err(String::from("depth did not converge within 16"))
}

pub(super) fn measure_with_core_limits(
    script: &Script,
    switches: Switches,
    tight: Limits,
    left: &str,
    right: &str,
    use_ref: bool,
) -> Made<Result<RunStats, Code>> {
    measure_delta(
        script,
        switches,
        TEST_LIMITS,
        Some(tight),
        left,
        right,
        use_ref,
    )
}
