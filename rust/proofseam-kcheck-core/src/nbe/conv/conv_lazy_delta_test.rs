extern crate std;

use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;
use core::fmt::Write as _;

use super::super::fail::{Code, Fail, Res};
use super::super::model::script::{Made, Random, Script, Session, Setup};
use super::super::state::{Core, Switches};
use super::super::term::{Node, TermId};
use super::super::value::{Cell, Val};
use super::super::words::Word;
use super::{ALIGN_BUDGET, NATIVE_BUDGET, Step};
use crate::limits::Limits;

const TEST_LIMITS: Limits = Limits {
    max_steps: 50_000_000,
    max_nodes: 2_000_000,
    max_depth: 1 << 14,
};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct RunStats {
    ok: bool,
    steps: u64,
    nodes: usize,
    depth: u32,
}

fn setup_with(switches: Switches, limits: Limits) -> Setup {
    Setup {
        switches,
        limits,
        v320: true,
        resets: false,
    }
}

fn open_session(script: &Script, setup: Setup) -> Made<Session> {
    let mut session = Session::open(script, setup).map_err(|err| format!("{err:?}"))?;
    session.run(script).map_err(|err| format!("{err:?}"))?;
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
        .map_err(|err| format!("{err:?}"))?;
    out.ok_or_else(|| String::from("missing inside output"))?
}

fn const_term(core: &mut Core<'_>, name: &str) -> Made<TermId> {
    let id = core
        .names
        .lookup(name)
        .ok_or_else(|| format!("missing name {name}"))?;
    core.make(Node::Const {
        name: id,
        levels: 0,
    })
    .map_err(|err| format!("{err:?}"))
}

fn app_chain(core: &mut Core<'_>, head: TermId, args: &[TermId]) -> Made<TermId> {
    let mut cur = head;
    for &arg in args {
        cur = core
            .make(Node::App(cur, arg))
            .map_err(|err| format!("{err:?}"))?;
    }
    Ok(cur)
}

fn eval_top(core: &mut Core<'_>, term: TermId) -> Made<Val> {
    let scope = core.heap.scope(0).map_err(|err| format!("{err:?}"))?;
    core.eval(term, &scope).map_err(|err| format!("{err:?}"))
}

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

fn lam_const(arity: usize, leaf: &str) -> String {
    if arity == 0 {
        return String::from(leaf);
    }
    let mut body = String::from("(\\ ");
    for _ in 0..arity {
        body.push_str("(_ T) ");
    }
    body.push_str(leaf);
    body.push(')');
    body
}

fn measure_delta(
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
            core.lazy_delta(lv, rv)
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

fn assert_parity_and_monotone(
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

fn spine_type(arity: usize) -> String {
    let mut out = String::from("(-> ");
    for _ in 0..arity {
        out.push_str("T ");
    }
    out.push_str("T)");
    out
}

fn spine_app(
    head: &str,
    arity: usize,
    override_at: &[(usize, &str)],
    fill_distinct: bool,
) -> String {
    if arity == 0 {
        return String::from(head);
    }
    let mut out = format!("({head}");
    for idx in 0..arity {
        let mut arg = None;
        for &(at, name) in override_at {
            if at == idx {
                arg = Some(name);
            }
        }
        let chosen = match arg {
            Some(name) => String::from(name),
            None if fill_distinct => format!("x{idx}"),
            None => String::from("x0"),
        };
        let _ = write!(out, " {chosen}");
    }
    out.push(')');
    out
}

fn build_rescan_script(
    arity: usize,
    chain_len: usize,
    num_distinct: usize,
    unfold_steps: usize,
    target_is_goal: bool,
    hit_indices: &[usize],
    hit_name: &str,
) -> Made<Script> {
    let mut src = String::from("(axiom T () Type)\n(axiom g () T)\n(axiom alt () T)\n");
    let count = num_distinct.max(1);
    for idx in 0..count {
        let _ = writeln!(src, "(axiom x{idx} () T)");
    }
    let _ = writeln!(
        src,
        "(def f0 () {} {})",
        spine_type(arity),
        lam_const(arity, if target_is_goal { "g" } else { "alt" })
    );
    let mut prev = String::from("f0");
    let f_steps = unfold_steps.max(1);
    for step in 1..f_steps {
        let name = format!("f{step}");
        let _ = writeln!(src, "(def {name} () {} {prev})", spine_type(arity));
        prev = name;
    }
    let mut chain_prev = String::from("g");
    for step in 0..chain_len {
        let name = format!("c{step}");
        let _ = writeln!(src, "(def {name} () T {chain_prev})");
        chain_prev = name;
    }
    let mut overrides: Vec<(usize, &str)> = Vec::new();
    for &idx in hit_indices {
        if idx < arity {
            overrides.push((idx, hit_name));
        }
    }
    let _ = writeln!(
        src,
        "(def spine () T {})",
        spine_app(&prev, arity, &overrides, num_distinct >= arity)
    );
    Script::parse(&src)
}

fn spine_spec(
    head: &str,
    arity: usize,
    distinct: bool,
    hit_indices: &[usize],
    hit_name: &str,
) -> String {
    let mut spec = format!(
        "{head}:{arity},{}",
        if distinct { "distinct" } else { "same" }
    );
    for &idx in hit_indices {
        if idx < arity {
            let _ = write!(spec, ",{idx}={hit_name}");
        }
    }
    spec
}

#[test]
fn lazy_delta_rescan_preserves_exact_steps_and_parity() -> Made<()> {
    let script_4000 = build_rescan_script(200, 400, 200, 1, true, &[], "g")?;
    let spec_200 = spine_spec("f0", 200, true, &[], "g");
    let _ = assert_parity_and_monotone("small_200x400", &script_4000, &spec_200, "c399", true)?;
    let _ = assert_parity_and_monotone("small_200x400_rev", &script_4000, "c399", &spec_200, true)?;
    for chain in [200_usize, 400, 800] {
        let script = build_rescan_script(1000, chain, 0, 1, true, &[], "g")?;
        let spec_1000 = spine_spec("f0", 1000, false, &[], "g");
        let _ = assert_parity_and_monotone(
            &format!("scale_1000x{chain}"),
            &script,
            &spec_1000,
            &format!("c{}", chain.saturating_sub(1)),
            true,
        )?;
    }
    Ok(())
}

fn on_big_stack(work: impl FnOnce() -> Made<()> + Send + 'static) -> Made<()> {
    let handle = std::thread::Builder::new()
        .stack_size(32 << 20)
        .spawn(work)
        .map_err(|err| format!("{err}"))?;
    handle
        .join()
        .map_err(|_| String::from("worker thread panicked"))?
}

#[test]
fn lazy_delta_preserves_late_alignment_and_boundaries() -> Made<()> {
    on_big_stack(|| {
        let over_4096 = build_rescan_script(4200, 20, 0, 2, true, &[4199], "c5")?;
        let spec_4200 = spine_spec("f1", 4200, false, &[4199], "c5");
        let _ =
            assert_parity_and_monotone("late_arg_at_index_0", &over_4096, &spec_4200, "c19", true)?;

        let script_4095 = build_rescan_script(4096, 15, 0, 2, true, &[1], "c5")?;
        let spec_4096_1 = spine_spec("f1", 4096, false, &[1], "c5");
        let _ =
            assert_parity_and_monotone("late_arg_4094", &script_4095, &spec_4096_1, "c14", true)?;

        let script_dup = build_rescan_script(4096, 12, 0, 1, true, &[10, 4085], "c5")?;
        let spec_dup = spine_spec("f0", 4096, false, &[10, 4085], "c5");
        let (_, dup_head) =
            assert_parity_and_monotone("dup_keeps_smallest", &script_dup, &spec_dup, "c11", true)?;
        let spec_small_only = spine_spec("f0", 4096, false, &[4085], "c5");
        let (_, small_head) = assert_parity_and_monotone(
            "dup_small_only",
            &script_dup,
            &spec_small_only,
            "c11",
            true,
        )?;
        let spec_large_only = spine_spec("f0", 4096, false, &[10], "c5");
        let (_, large_head) = assert_parity_and_monotone(
            "dup_large_only",
            &script_dup,
            &spec_large_only,
            "c11",
            true,
        )?;
        assert_eq!(dup_head.steps, small_head.steps);
        assert!(
            small_head.steps < large_head.steps,
            "expected smallest duplicate index to cost fewer steps: small={} large={}",
            small_head.steps,
            large_head.steps
        );

        let script_boundary_miss = build_rescan_script(4100, 12, 0, 1, true, &[0], "c5")?;
        let spec_miss = spine_spec("f0", 4100, false, &[0], "c5");
        let _ = assert_parity_and_monotone(
            "boundary_over_align",
            &script_boundary_miss,
            &spec_miss,
            "c11",
            true,
        )?;

        let script_miss_inside_4096 = build_rescan_script(3000, 25, 0, 1, true, &[500], "c5")?;
        let spec_3000 = spine_spec("f0", 3000, false, &[500], "c5");
        let _ = assert_parity_and_monotone(
            "late_align_3000x25",
            &script_miss_inside_4096,
            &spec_3000,
            "c24",
            true,
        )?;
        Ok(())
    })
}

fn find_min_nodes(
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

fn find_min_depth(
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

fn measure_with_core_limits(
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

#[test]
fn lazy_delta_enforces_constrained_heap_and_depth_cliffs() -> Made<()> {
    let script = build_rescan_script(120, 16, 0, 2, true, &[10, 110], "c5")?;
    let spec = spine_spec("f1", 120, false, &[10, 110], "c5");
    for switches in [Switches::ALL, Switches::NONE] {
        let base = measure_delta(&script, switches, TEST_LIMITS, None, &spec, "c15", true)?
            .map_err(|err| format!("cliff base {switches:?} failed: {err:?}"))?;
        let head = measure_delta(&script, switches, TEST_LIMITS, None, &spec, "c15", false)?
            .map_err(|err| format!("cliff head {switches:?} failed: {err:?}"))?;
        assert_eq!(base, head);
        let exact_nodes = find_min_nodes(
            &script,
            switches,
            base.steps,
            TEST_LIMITS.max_depth,
            &spec,
            "c15",
        )?;
        let ok_nodes = Limits {
            max_steps: base.steps,
            max_nodes: exact_nodes,
            max_depth: 16,
        };
        assert_eq!(
            measure_with_core_limits(&script, switches, ok_nodes, &spec, "c15", false)?
                .map(|s| s.ok),
            Ok(true)
        );
        let fail_nodes = Limits {
            max_nodes: exact_nodes.saturating_sub(1),
            ..ok_nodes
        };
        let node_ref = measure_with_core_limits(&script, switches, fail_nodes, &spec, "c15", true)?;
        let node_head =
            measure_with_core_limits(&script, switches, fail_nodes, &spec, "c15", false)?;
        let nodes_code = Code::from(Fail::Nodes);
        assert_eq!(node_ref, Err(nodes_code));
        assert_eq!(node_head, Err(nodes_code));
        let fail_steps = Limits {
            max_steps: base.steps.saturating_sub(1),
            ..ok_nodes
        };
        let step_ref = measure_with_core_limits(&script, switches, fail_steps, &spec, "c15", true)?;
        let step_head =
            measure_with_core_limits(&script, switches, fail_steps, &spec, "c15", false)?;
        assert_eq!(step_ref, Err(Code::STEPS));
        assert_eq!(step_head, Err(Code::STEPS));
        let min_depth = find_min_depth(&script, switches, exact_nodes, base.steps, &spec, "c15")?;
        let fail_depth = Limits {
            max_depth: min_depth.saturating_sub(1),
            ..ok_nodes
        };
        let depth_ref =
            measure_with_core_limits(&script, switches, fail_depth, &spec, "c15", true)?;
        let depth_head =
            measure_with_core_limits(&script, switches, fail_depth, &spec, "c15", false)?;
        assert_eq!(depth_ref, Err(Code::DEPTH));
        assert_eq!(depth_head, Err(Code::DEPTH));
        let ok_depth = Limits {
            max_depth: min_depth,
            ..ok_nodes
        };
        assert_eq!(
            measure_with_core_limits(&script, switches, ok_depth, &spec, "c15", true)?
                .map(|s| s.ok),
            Ok(true)
        );
        assert_eq!(
            measure_with_core_limits(&script, switches, ok_depth, &spec, "c15", false)?
                .map(|s| s.ok),
            Ok(true)
        );
    }
    Ok(())
}

fn build_deep_hit_miss_script() -> Made<Script> {
    let mut src =
        String::from("(axiom T () Type)\n(axiom g () T)\n(axiom alt () T)\n(axiom x0 () T)\n");
    let _ = writeln!(src, "(axiom dec () T)");
    let _ = writeln!(
        src,
        "(def f0 () {} {})",
        spine_type(200),
        lam_const(200, "alt")
    );
    let _ = writeln!(src, "(def f1 () {} f0)", spine_type(200));
    let _ = writeln!(src, "(def f2 () {} f1)", spine_type(200));
    let _ = writeln!(src, "(def f3 () {} f2)", spine_type(200));
    let _ = writeln!(src, "(def f4 () {} f3)", spine_type(200));
    let _ = writeln!(
        src,
        "(def spine () T {})",
        spine_app("f4", 200, &[(150, "dec"), (180, "g")], false)
    );
    let _ = writeln!(src, "(def c0 () T g)");
    let _ = writeln!(src, "(def c1 () T dec)");
    let _ = writeln!(src, "(def c2 () T c1)");
    Script::parse(&src)
}

#[test]
fn lazy_delta_negative_soundness_controls_fresh_checkers() -> Made<()> {
    on_big_stack(|| {
        let decoy = build_rescan_script(256, 20, 0, 1, false, &[10, 200], "g")?;
        let decoy_spec = spine_spec("f0", 256, false, &[10, 200], "g");
        let _ = assert_parity_and_monotone("neg_decoy_arg_hit", &decoy, &decoy_spec, "c19", false)?;

        let over_align = build_rescan_script(4100, 10, 0, 1, false, &[0], "g")?;
        let over_spec = spine_spec("f0", 4100, false, &[0], "g");
        let _ =
            assert_parity_and_monotone("neg_over_align_arg", &over_align, &over_spec, "c9", false)?;

        let deep_hit_miss = build_deep_hit_miss_script()?;
        let deep_spec = "f4:200,same,150=dec,180=g";
        let _ = assert_parity_and_monotone(
            "neg_probe2_hit_then_miss",
            &deep_hit_miss,
            deep_spec,
            "c2",
            false,
        )?;

        let mut swap_src = String::from(
            "(axiom T () Type)\n(axiom x0 () T)\n(axiom x () T)\n(axiom y () T)\n(axiom alt () T)\n(axiom z () T)\n",
        );
        let _ = writeln!(
            swap_src,
            "(def a0 () {} {})",
            spine_type(80),
            lam_const(80, "alt")
        );
        let _ = writeln!(
            swap_src,
            "(def a1 () T {})",
            spine_app("a0", 80, &[(20, "x")], false)
        );
        let _ = writeln!(swap_src, "(def a2 () T a1)");
        let _ = writeln!(swap_src, "(def b0 () T x)");
        let _ = writeln!(swap_src, "(def b1 () T b0)");
        let _ = writeln!(swap_src, "(def b2 () T b1)");
        let swap_script = Script::parse(&swap_src)?;
        let _ =
            assert_parity_and_monotone("neg_stale_after_unfold", &swap_script, "a2", "b2", false)?;

        let mut empty_src = String::from(
            "(axiom T () Type)\n(axiom u () T)\n(axiom v () T)\n(def e0 () T u)\n(def e1 () T e0)\n(def d0 () T v)\n(def d1 () T d0)\n(def d2 () T d1)\n",
        );
        let _ = writeln!(empty_src, "(def e2 () T e1)");
        let empty_script = Script::parse(&empty_src)?;
        let _ = assert_parity_and_monotone("neg_non_app_empty", &empty_script, "e2", "d2", false)?;
        Ok(())
    })
}

#[test]
fn lazy_delta_randomized_differential_property() -> Made<()> {
    let mut rng = Random::new(0x98bf_d302_cafe_babe);
    let arities = [0_usize, 1, 2, 16, 64, 65, 130, 300];
    for trial in 0_usize..32 {
        let arity = arities.get(rng.below(arities.len())).copied().unwrap_or(0);
        let chain_len = rng.below(18).saturating_add(1);
        let unfold_steps = rng.below(6).saturating_add(1);
        let target_is_goal = rng.below(2) == 0;
        let reverse = rng.below(2) == 0;
        let mut hits = Vec::new();
        if arity > 0 && rng.below(2) == 0 {
            hits.push(rng.below(arity));
            if arity > 2 && rng.below(3) == 0 {
                hits.push(rng.below(arity));
            }
        }
        let script = build_rescan_script(
            arity,
            chain_len,
            0,
            unfold_steps,
            target_is_goal,
            &hits,
            "g",
        )?;
        let right = format!("c{}", chain_len.saturating_sub(1));
        let head_name = format!("f{}", unfold_steps.saturating_sub(1));
        let left = spine_spec(&head_name, arity, false, &hits, "g");
        let (l_name, r_name) = if reverse {
            (right.as_str(), left.as_str())
        } else {
            (left.as_str(), right.as_str())
        };
        let label = format!("rand_{trial}_m{arity}_n{chain_len}_u{unfold_steps}");
        let _ = assert_parity_and_monotone(&label, &script, l_name, r_name, target_is_goal)?;
    }
    Ok(())
}

#[test]
fn lazy_delta_probe2_hit_then_later_unfold_stays_complete() -> Made<()> {
    let mut src = String::from("(axiom T () Type)\n(axiom g () T)\n(axiom x0 () T)\n");
    let _ = writeln!(
        src,
        "(def f0 () {} {})",
        spine_type(120),
        lam_const(120, "g")
    );
    let _ = writeln!(src, "(def f1 () {} f0)", spine_type(120));
    let _ = writeln!(src, "(def f2 () {} f1)", spine_type(120));
    let _ = writeln!(src, "(def h0 () T g)");
    let _ = writeln!(src, "(def h1 () T h0)");
    let _ = writeln!(src, "(def h2 () T h1)");
    let _ = writeln!(src, "(def h3 () T h2)");
    let _ = writeln!(src, "(def h4 () T h3)");
    let _ = writeln!(src, "(def d () T h4)");
    let _ = writeln!(src, "(def c0 () T d)");
    let _ = writeln!(src, "(def c1 () T c0)");
    let _ = writeln!(src, "(def c2 () T c1)");
    let script = Script::parse(&src)?;
    let _ = assert_parity_and_monotone(
        "probe2_hit_then_late_hit",
        &script,
        "f2:120,same,29=d,14=g",
        "c2",
        true,
    )?;
    Ok(())
}

#[test]
fn lazy_delta_returns_direct_and_app_cell_checks() -> Made<()> {
    let script = build_rescan_script(10, 4, 10, 1, true, &[0], "g")?;
    let mut session = open_session(&script, setup_with(Switches::ALL, TEST_LIMITS))?;
    inside_ok(&mut session, |core| {
        core.reset();
        let sp = const_term(core, "spine")?;
        let gt = const_term(core, "g")?;
        let sv = eval_top(core, sp)?;
        let gv = eval_top(core, gt)?;
        let look = core.look(sv).map_err(|err| format!("{err:?}"))?;
        assert!(matches!(core.heap.cell(sv), Cell::Const { .. }));
        let _ = (look, gv);
        let f0 = const_term(core, "f0")?;
        let xs: Vec<TermId> = (0..10_usize).map(|_| gt).collect();
        let app_t = app_chain(core, f0, &xs)?;
        let app_v = eval_top(core, app_t)?;
        let app_look = core.look(app_v).map_err(|err| format!("{err:?}"))?;
        core.steps = 0;
        core.ceiling = ALIGN_BUDGET;
        let found = core
            .returns(app_v, &app_look, gv)
            .map_err(|err| format!("{err:?}"))?;
        assert!(matches!(core.heap.cell(app_v), Cell::App { .. }));
        assert!(found);
        Ok(())
    })
}
