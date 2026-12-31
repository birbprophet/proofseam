use std::cmp::Ordering;

use proofseam_kcheck_core::nat::{Nat, NatError};

use super::model::{assert_nat_canonical, hash_nat, trim_u64_limbs};
use super::{
    META_310, META_320, Result, SEED_COUNT, Xorshift64, assert_never_stalls, run_kcheck, seed_count,
};

pub(crate) struct Rng(pub(crate) Xorshift64);

impl Rng {
    pub(crate) fn from_seed(seed: u32) -> Self {
        Self(Xorshift64::new(
            u64::from(seed).wrapping_mul(0x9e37_79b9_7f4a_7c15),
        ))
    }

    pub(crate) const fn next_u64(&mut self) -> u64 {
        self.0.next()
    }

    pub(crate) fn below(&mut self, bound: usize) -> usize {
        if bound == 0 {
            return 0;
        }
        let b = u64::try_from(bound).unwrap_or(u64::MAX);
        usize::try_from(self.next_u64().checked_rem(b).unwrap_or(0)).unwrap_or(0)
    }

    pub(crate) fn limbs(&mut self, max_len: usize) -> Vec<u64> {
        let len = self.below(max_len.saturating_add(1));
        let mut out = Vec::with_capacity(len);
        for _ in 0..len {
            let limb = match self.below(5) {
                0 => 0,
                1 => u64::MAX,
                2 => 1,
                _ => self.next_u64(),
            };
            out.push(limb);
        }
        out
    }
}

pub(crate) fn no_seed_stalls_the_arena_generator() {
    for seed in (0..4_096).chain([u32::MAX]) {
        let mut rng = Rng::from_seed(seed);
        assert_never_stalls(&format!("seed {seed}"), || rng.next_u64());
    }
}

pub(crate) fn push_random_expr(
    rng: &mut Rng,
    lines: &mut Vec<String>,
    id: usize,
    names_len: usize,
    levels_len: usize,
    fast_path: bool,
) {
    if id == 0 || rng.below(5) == 0 {
        let line = match rng.below(3) {
            0 => format!(r#"{{"ie":{id},"bvar":{}}}"#, rng.below(16)),
            1 => format!(r#"{{"ie":{id},"sort":{}}}"#, rng.below(levels_len)),
            _ => format!(r#"{{"ie":{id},"natVal":"{}"}}"#, rng.next_u64()),
        };
        lines.push(line);
        return;
    }
    let lhs = rng.below(id);
    let rhs = rng.below(id);
    let name_prefix = rng.below(names_len);
    let strict_name = rng.below(names_len.saturating_sub(1)).saturating_add(1);
    let line = match rng.below(6) {
        0 if fast_path => format!(r#"{{"app":{{"arg":{rhs},"fn":{lhs}}},"ie":{id}}}"#),
        0 => format!(r#"{{"ie":{id},"app":{{"fn":{lhs},"arg":{rhs}}}}}"#),
        1 if fast_path => format!(
            r#"{{"ie":{id},"lam":{{"binderInfo":"default","body":{rhs},"name":{name_prefix},"type":{lhs}}}}}"#
        ),
        1 => format!(
            r#"{{"ie":{id},"lam":{{"name":{name_prefix},"type":{lhs},"body":{rhs},"binderInfo":"default"}}}}"#
        ),
        2 if fast_path => format!(
            r#"{{"forallE":{{"binderInfo":"default","body":{rhs},"name":{name_prefix},"type":{lhs}}},"ie":{id}}}"#
        ),
        2 => format!(
            r#"{{"ie":{id},"forallE":{{"name":{name_prefix},"type":{lhs},"body":{rhs},"binderInfo":"default"}}}}"#
        ),
        3 => {
            let body = rng.below(id);
            format!(
                r#"{{"ie":{id},"letE":{{"name":{name_prefix},"type":{lhs},"value":{rhs},"body":{body},"nondep":false}}}}"#
            )
        }
        4 => {
            let lvl = rng.below(levels_len);
            format!(r#"{{"ie":{id},"const":{{"name":{strict_name},"us":[{lvl}]}}}}"#)
        }
        _ => format!(r#"{{"ie":{id},"proj":{{"typeName":{strict_name},"idx":0,"struct":{lhs}}}}}"#),
    };
    lines.push(line);
}

pub(crate) fn build_valid_dag_stream(
    rng: &mut Rng,
    fast_path: bool) -> (String, usize, usize, usize,
) {
    let mut lines = vec![if fast_path { META_320 } else { META_310 }.to_string()];
    let mut names_len = 1_usize;
    let mut levels_len = 1_usize;
    let name_count = rng.below(4).saturating_add(2);
    for _ in 0..name_count {
        let pre = rng.below(names_len);
        let id = names_len;
        if rng.below(2) == 0 {
            lines.push(format!(
                r#"{{"in":{id},"str":{{"pre":{pre},"str":"s{id}"}}}}"#
            ));
        } else {
            lines.push(format!(
                r#"{{"in":{id},"num":{{"pre":{pre},"i":{}}}}}"#,
                rng.below(99)
            ));
        }
        names_len = names_len.saturating_add(1);
    }
    let level_count = rng.below(4).saturating_add(2);
    for _ in 0..level_count {
        let id = levels_len;
        let line = match rng.below(4) {
            0 => format!(r#"{{"il":{id},"succ":{}}}"#, rng.below(levels_len)),
            1 => format!(
                r#"{{"il":{id},"param":{}}}"#,
                rng.below(names_len.saturating_sub(1)).saturating_add(1)
            ),
            2 => format!(
                r#"{{"il":{id},"max":[{},{}]}}"#,
                rng.below(levels_len),
                rng.below(levels_len)
            ),
            _ => format!(
                r#"{{"il":{id},"imax":[{},{}]}}"#,
                rng.below(levels_len),
                rng.below(levels_len)
            ),
        };
        lines.push(line);
        levels_len = levels_len.saturating_add(1);
    }
    let expr_count = rng.below(8).saturating_add(4);
    for id in 0..expr_count {
        push_random_expr(rng, &mut lines, id, names_len, levels_len, fast_path);
    }
    let mut text = lines.join("\n");
    text.push('\n');
    (
        text,
        names_len.saturating_sub(1),
        levels_len.saturating_sub(1),
        expr_count,
    )
}

#[derive(Default)]
pub(crate) struct DagCoverage {
    pub(crate) valid_dags: usize,
    pub(crate) fast_path_streams: usize,
    pub(crate) id_limit_rejections: usize,
    pub(crate) anon_name_rejections: usize,
    pub(crate) by_kind: [usize; 8],
}

pub(crate) fn mutated_dag_line(
    seed: u32,
    rng: &mut Rng,
    names: usize,
    levels: usize,
    exprs: usize,
) -> (usize, bool, String, &'static str) {
    let next_n = names.saturating_add(1);
    let next_l = levels.saturating_add(1);
    let kind = usize::try_from(seed.checked_rem(8).unwrap_or(0)).unwrap_or(0);
    let mut is_anon_name = false;
    let (line, expected) = match kind {
        0 => (
            format!(r#"{{"app":{{"arg":{exprs},"fn":0}},"ie":{exprs}}}"#),
            "out of bounds",
        ),
        1 => {
            let fwd = exprs.saturating_add(2);
            (
                format!(r#"{{"ie":{exprs},"app":{{"fn":0,"arg":{fwd}}}}}"#),
                "out of bounds",
            )
        }
        2 => {
            let use_anon = seed.wrapping_div(8).is_multiple_of(2);
            is_anon_name = use_anon;
            let bad_n = if use_anon { 0 } else { next_n };
            (
                format!(r#"{{"ie":{exprs},"const":{{"name":{bad_n},"us":[]}}}}"#),
                "out of valid range",
            )
        }
        3 => (
            format!(r#"{{"il":{next_l},"succ":{next_l}}}"#),
            "level id out of bounds",
        ),
        4 => (
            format!(
                r#"{{"forallE":{{"binderInfo":"default","body":{exprs},"name":0,"type":0}},"ie":{exprs}}}"#
            ),
            "expr id out of bounds",
        ),
        5 => {
            let prev = exprs.saturating_sub(1);
            (format!(r#"{{"ie":{prev},"bvar":0}}"#), "expected expr id")
        }
        6 => {
            let skip = exprs.saturating_add(1);
            (format!(r#"{{"ie":{skip},"bvar":0}}"#), "expected expr id")
        }
        _ => {
            let tail = rng.below(999);
            (
                format!(r#"{{"ie":{exprs},"natVal":"0{tail}"}}"#),
                "leading zero",
            )
        }
    };
    (kind, is_anon_name, line, expected)
}

pub(crate) fn multi_seed_differential_dag_and_ndjson_reader() -> Result<()> {
    let seeds = seed_count(SEED_COUNT)?;
    let seeds_usize = usize::try_from(seeds)?;
    let mut executed_seeds = 0_u32;
    let mut cov = DagCoverage::default();
    for seed in 1..=seeds {
        let mut rng = Rng::from_seed(seed);
        let fast_path = seed.is_multiple_of(2);
        let (stream, names, levels, exprs) = build_valid_dag_stream(&mut rng, fast_path);
        let total = names.saturating_add(levels).saturating_add(exprs);
        let exact_cap = total.to_string();
        let ok_out = run_kcheck(&["--parse-only", "--max-nodes", &exact_cap, "-"], &stream)?;
        let stdout = String::from_utf8_lossy(&ok_out.stdout);
        let stderr = String::from_utf8_lossy(&ok_out.stderr);
        assert!(ok_out.status.success(), "seed={seed} stderr={stderr}");
        assert!(
            stdout.contains(&format!("names={names} levels={levels} exprs={exprs}")),
            "seed={seed} stdout={stdout}"
        );
        cov.valid_dags = cov.valid_dags.saturating_add(1);
        if fast_path {
            cov.fast_path_streams = cov.fast_path_streams.saturating_add(1);
        }

        let tight_cap = total.saturating_sub(1).max(1).to_string();
        let cap_out = run_kcheck(&["--parse-only", "--max-nodes", &tight_cap, "-"], &stream)?;
        let cap_err = String::from_utf8_lossy(&cap_out.stderr);
        assert_eq!(cap_out.status.code(), Some(1), "seed={seed}");
        assert!(
            cap_err.contains("limit exceeded"),
            "seed={seed} err={cap_err}"
        );
        cov.id_limit_rejections = cov.id_limit_rejections.saturating_add(1);

        let (kind, is_anon_name, mutated, expected_substr) =
            mutated_dag_line(seed, &mut rng, names, levels, exprs);
        let bad_stream = format!("{stream}{mutated}\n");
        let bad_out = run_kcheck(&["--parse-only", "-"], &bad_stream)?;
        let bad_err = String::from_utf8_lossy(&bad_out.stderr);
        assert_eq!(bad_out.status.code(), Some(1), "seed={seed} bad={mutated}");
        assert!(
            bad_err.contains(expected_substr),
            "seed={seed} expected '{expected_substr}' got '{bad_err}'"
        );
        if is_anon_name {
            cov.anon_name_rejections = cov.anon_name_rejections.saturating_add(1);
        }
        if let Some(slot) = cov.by_kind.get_mut(kind) {
            *slot = slot.saturating_add(1);
        }
        executed_seeds = executed_seeds.saturating_add(1);
    }

    assert!(executed_seeds > 0 && executed_seeds == seeds);
    assert!(cov.valid_dags >= seeds_usize);
    assert!(cov.fast_path_streams >= seeds_usize.wrapping_shr(1));
    assert!(cov.id_limit_rejections >= seeds_usize);
    assert!(cov.anon_name_rejections >= seeds_usize.wrapping_shr(4));
    for count in cov.by_kind {
        assert!(count >= seeds_usize.wrapping_shr(3));
    }
    Ok(())
}

pub(crate) fn multi_seed_differential_canonical_nat_limbs() -> Result<()> {
    let seeds = seed_count(SEED_COUNT)?;
    let seeds_usize = usize::try_from(seeds)?;
    let mut executed_seeds = 0_u32;
    let mut zero_cases = 0_usize;
    let mut multi_limb_cases = 0_usize;
    let mut padded_cases = 0_usize;
    let mut carry_u64_max_cases = 0_usize;
    let mut leading_zero_rejections = 0_usize;

    for seed in 1..=seeds {
        let mut rng = Rng::from_seed(seed.wrapping_add(10_000));
        for _ in 0..16 {
            let raw_lhs = rng.limbs(5);
            let raw_rhs = rng.limbs(5);
            let raw_third = rng.limbs(4);
            let trimmed_lhs = trim_u64_limbs(raw_lhs.clone());
            let trimmed_rhs = trim_u64_limbs(raw_rhs.clone());
            let lhs = Nat::from_limbs(raw_lhs);
            let rhs = Nat::from_limbs(raw_rhs);
            let third = Nat::from_limbs(raw_third);

            assert_nat_canonical(&lhs, &trimmed_lhs);
            assert_nat_canonical(&rhs, &trimmed_rhs);
            if lhs.is_zero() || rhs.is_zero() {
                zero_cases = zero_cases.saturating_add(1);
            }
            if lhs.as_limbs().len() >= 2 || rhs.as_limbs().len() >= 2 {
                multi_limb_cases = multi_limb_cases.saturating_add(1);
            }

            let mut padded = trimmed_lhs;
            let extra_zeros = rng.below(4).saturating_add(1);
            padded.resize(padded.len().saturating_add(extra_zeros), 0);
            let nat_padded = Nat::from_limbs(padded);
            assert_eq!(nat_padded, lhs);
            assert_eq!(nat_padded.cmp(&lhs), Ordering::Equal);
            assert_eq!(hash_nat(&nat_padded), hash_nat(&lhs));
            padded_cases = padded_cases.saturating_add(1);

            let sum = lhs.add(&rhs);
            assert_eq!(sum, rhs.add(&lhs));
            assert_eq!(sum.add(&third), lhs.add(&rhs.add(&third)));
            assert_eq!(sum.sub(&lhs), rhs);
            assert_eq!(sum.sub(&rhs), lhs);
            if lhs.as_limbs().first() == Some(&u64::MAX) && !rhs.is_zero() {
                carry_u64_max_cases = carry_u64_max_cases.saturating_add(1);
            }
            if lhs < rhs {
                assert_eq!(lhs.sub(&rhs), Nat::ZERO);
            }
            assert_eq!(lhs.mul(&rhs), rhs.mul(&lhs));
            assert_eq!(
                lhs.add(&rhs).mul(&third),
                lhs.mul(&third).add(&rhs.mul(&third))
            );

            let (quot, rem) = lhs.div_rem(&rhs);
            assert_eq!(quot.mul(&rhs).add(&rem), lhs);
            if rhs.is_zero() {
                assert_eq!(quot, Nat::ZERO);
                assert_eq!(rem, lhs);
            } else {
                assert!(rem < rhs);
            }

            let shift = rng.below(130);
            assert_eq!(lhs.shl(shift).shr(shift), lhs);

            assert_eq!(lhs.cmp(&lhs), Ordering::Equal);
            assert_eq!(lhs.cmp(&rhs), rhs.cmp(&lhs).reverse());
            assert_eq!(lhs.add(&third).cmp(&rhs.add(&third)), lhs.cmp(&rhs));
            if lhs <= rhs && rhs <= third {
                assert!(lhs <= third);
            }

            let dec = lhs.to_string();
            assert_eq!(Nat::parse_decimal_canonical(&dec), Ok(lhs.clone()));
            let with_leading_zero = format!("0{dec}");
            assert_eq!(
                Nat::parse_decimal_canonical(&with_leading_zero),
                Err(NatError::LeadingZero)
            );
            assert_eq!(Nat::parse_decimal(&with_leading_zero), Ok(lhs));
            leading_zero_rejections = leading_zero_rejections.saturating_add(1);
        }
        let max_plus_one = Nat::from_u64(u64::MAX).add(&Nat::ONE);
        assert_nat_canonical(&max_plus_one, &[0, 1]);
        assert_eq!(max_plus_one.pred(), Some(Nat::from_u64(u64::MAX)));
        assert_eq!(Nat::ZERO.pred(), None);
        assert_eq!(Nat::parse_decimal_canonical(""), Err(NatError::EmptyInput));
        assert_eq!(
            Nat::parse_decimal_canonical("12x"),
            Err(NatError::InvalidDigit { byte: b'x' })
        );
        executed_seeds = executed_seeds.saturating_add(1);
    }

    assert!(executed_seeds > 0 && executed_seeds == seeds);
    assert!(zero_cases >= seeds_usize);
    assert!(multi_limb_cases >= seeds_usize.saturating_mul(8));
    assert!(padded_cases >= seeds_usize.saturating_mul(16));
    assert!(carry_u64_max_cases >= seeds_usize.wrapping_shr(1));
    assert!(leading_zero_rejections >= seeds_usize.saturating_mul(16));
    Ok(())
}
