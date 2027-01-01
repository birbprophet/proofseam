extern crate std;

use alloc::format;
use alloc::string::String;

use super::super::super::fail::Code;
use super::super::super::model::script::{Made, Random, Script};
use super::super::super::state::{Core, Switches};
use super::{
    ARITHMETIC, FAMILIES, RunStats, TEST_LIMITS, Term, assert_offset_parity, base_script,
    inside_ok, measure_pair, open_session, setup_with,
};
use crate::limits::Limits;
use crate::nat::Nat;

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
