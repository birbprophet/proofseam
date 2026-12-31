use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet};

use proofseam_kcheck_core::nat::{Nat, NatError};

use super::model::{Tokens, assert_nat_canonical, hash_nat};
use super::replay::replay_arena_vector;
use super::{BOUNDARY_VECTORS, META_310, META_320, Result, run_kcheck};

pub(crate) fn replay_dag_vector(tokens: &mut Tokens<'_>, expected: bool) -> Result<()> {
    let max_ids = tokens.u32_val()?;
    let exp_names = tokens.usize_val()?;
    let exp_levels = tokens.usize_val()?;
    let exp_exprs = tokens.usize_val()?;
    let count = tokens.usize_val()?;
    let mut recs = Vec::with_capacity(count);
    for _ in 0..count {
        recs.push(tokens.export_rec()?);
    }
    let max_nodes_arg = max_ids.to_string();
    for (meta, fast_path) in [(META_310, false), (META_320, true)] {
        let mut lines = Vec::with_capacity(recs.len().saturating_add(1));
        lines.push(meta.to_string());
        for (idx, rec) in recs.iter().enumerate() {
            lines.push(rec.to_ndjson(fast_path, idx));
        }
        let mut payload = lines.join("\n");
        payload.push('\n');
        let out = run_kcheck(
            &["--parse-only", "--max-nodes", &max_nodes_arg, "-"],
            &payload,
        )?;
        let stdout = String::from_utf8_lossy(&out.stdout);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert_eq!(
            out.status.success(),
            expected,
            "fast_path={fast_path} stdout={stdout} stderr={stderr} payload={payload}"
        );
        if expected {
            assert!(
                stdout.contains(&format!(
                    "names={exp_names} levels={exp_levels} exprs={exp_exprs}"
                )),
                "unexpected summary: {stdout}"
            );
        } else {
            assert_eq!(
                (exp_names, exp_levels, exp_exprs),
                (0, 0, 0),
                "rejected DAG vector must emit zero sentinel counts"
            );
            assert_eq!(out.status.code(), Some(1), "stderr={stderr}");
            assert!(!stderr.trim().is_empty(), "empty stderr on rejected stream");
        }
    }
    Ok(())
}

pub(crate) fn replay_nat_limb_vector(
    tokens: &mut Tokens<'_>,
    expected_canonical: bool) -> Result<(,
)> {
    let raw = tokens.u64_list()?;
    let expected_trimmed = tokens.u64_list()?;
    let raw_is_canonical = raw.last() != Some(&0);
    assert_eq!(raw_is_canonical, expected_canonical);
    let nat = Nat::from_limbs(raw);
    let canonical = Nat::from_limbs(expected_trimmed.clone());
    assert_nat_canonical(&nat, &expected_trimmed);
    assert_eq!(nat, canonical);
    assert_eq!(nat.cmp(&canonical), Ordering::Equal);
    assert_eq!(hash_nat(&nat), hash_nat(&canonical));
    Ok(())
}

pub(crate) fn replay_nat_cmp_vector(tokens: &mut Tokens<'_>, expected_verdict: bool) -> Result<()> {
    assert!(expected_verdict);
    let ord = match tokens.word()? {
        "lt" => Ordering::Less,
        "eq" => Ordering::Equal,
        "gt" => Ordering::Greater,
        other => return Err(format!("unknown ordering {other}").into()),
    };
    let lhs = Nat::from_limbs(tokens.u64_list()?);
    let rhs = Nat::from_limbs(tokens.u64_list()?);
    assert_eq!(lhs.cmp(&rhs), ord);
    assert_eq!(rhs.cmp(&lhs), ord.reverse());
    assert_eq!(lhs == rhs, ord == Ordering::Equal);
    if ord == Ordering::Equal {
        assert_eq!(hash_nat(&lhs), hash_nat(&rhs));
    }
    Ok(())
}

pub(crate) fn replay_nat_add_vector(tokens: &mut Tokens<'_>, expected_verdict: bool) -> Result<()> {
    assert!(expected_verdict);
    let lhs = Nat::from_limbs(tokens.u64_list()?);
    let rhs = Nat::from_limbs(tokens.u64_list()?);
    let sum_limbs = tokens.u64_list()?;
    let sum = lhs.add(&rhs);
    assert_eq!(sum, rhs.add(&lhs));
    assert_nat_canonical(&sum, &sum_limbs);
    assert_eq!(sum.sub(&lhs), rhs);
    assert_eq!(sum.sub(&rhs), lhs);
    Ok(())
}

pub(crate) fn replay_nat_dec_vector(tokens: &mut Tokens<'_>, expected_verdict: bool) -> Result<()> {
    let digits = tokens.u64_list()?;
    let mut text = String::with_capacity(digits.len());
    for d in &digits {
        if *d > 9 {
            return Err(format!("decimal digit out of range: {d}").into());
        }
        let ch = char::from(u8::try_from(*d)?.saturating_add(b'0'));
        text.push(ch);
    }
    let parsed = Nat::parse_decimal_canonical(&text);
    assert_eq!(parsed.is_ok(), expected_verdict, "text={text}");
    match parsed {
        Ok(nat) => {
            assert_eq!(nat.to_string(), text);
            if !nat.is_zero() {
                assert_ne!(nat.as_limbs().last(), Some(&0));
            }
        }
        Err(err) => {
            if digits.is_empty() {
                assert_eq!(err, NatError::EmptyInput);
            } else if digits.len() > 1 && digits.first() == Some(&0) {
                assert_eq!(err, NatError::LeadingZero);
            } else {
                return Err(
                    format!("unexpected nat decimal error {err:?} for digits {digits:?}").into(),
                );
            }
        }
    }
    Ok(())
}

pub(crate) fn parse_row(row: &str) -> Result<(&str, bool, &str)> {
    let fields = row
        .strip_prefix("[\"")
        .and_then(|s| s.strip_suffix("\"]"))
        .ok_or(row)?;
    let (domain, rest) = fields.split_once("\",").ok_or(row)?;
    let (verdict, input) = rest.split_once(",\"").ok_or(row)?;
    for (label, field) in [("domain", domain), ("verdict", verdict), ("input", input)] {
        if field.is_empty() || field.contains('"') || field.contains('\\') {
            return Err(format!("invalid {label} field in row: {row}").into());
        }
    }
    let expected = match verdict {
        "true" => true,
        "false" => false,
        other => return Err(format!("invalid verdict {other:?} in row: {row}").into()),
    };
    Ok((domain, expected, input))
}

pub(crate) fn lean_arena_boundary_vectors() -> Result<()> {
    assert!(!BOUNDARY_VECTORS.is_empty(), "empty boundary fixture");
    let mut counts = BTreeMap::<&str, (usize, usize)>::new();
    let mut seen = BTreeSet::new();
    for row in BOUNDARY_VECTORS.lines() {
        let (domain, expected, input) = parse_row(row)?;
        assert!(seen.insert((domain, input)), "duplicate vector row: {row}");
        let mut tokens = Tokens(input.split_ascii_whitespace());
        match domain {
            "dag" => replay_dag_vector(&mut tokens, expected)?,
            "nat_limb" => replay_nat_limb_vector(&mut tokens, expected)?,
            "nat_cmp" => replay_nat_cmp_vector(&mut tokens, expected)?,
            "nat_add" => replay_nat_add_vector(&mut tokens, expected)?,
            "nat_dec" => replay_nat_dec_vector(&mut tokens, expected)?,
            "arena" => replay_arena_vector(&mut tokens, expected)?,
            _ => return Err(format!("unknown domain {domain}").into()),
        }
        assert_eq!(tokens.0.next(), None, "trailing tokens in row: {row}");
        let (yes, no) = counts.entry(domain).or_default();
        let slot = if expected { yes } else { no };
        *slot = slot.saturating_add(1);
    }
    assert_eq!(
        counts,
        BTreeMap::from([
            ("arena", (8, 0)),
            ("dag", (10, 47)),
            ("nat_add", (13, 0)),
            ("nat_cmp", (14, 0)),
            ("nat_dec", (3, 3)),
            ("nat_limb", (5, 14)),
        ])
    );
    Ok(())
}
