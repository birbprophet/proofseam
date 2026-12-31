use std::collections::{BTreeMap, BTreeSet};
use std::str::SplitAsciiWhitespace;

use proofseam_kcheck_core::check::{KernelError, TypeChecker};
use proofseam_kcheck_core::env::{
    Declaration, DeclarationHeader, Environment, ReducibilityHint, Safety,
};
use proofseam_kcheck_core::expr::ExprArena;
use proofseam_kcheck_core::level::{LevelArena, NameTable};
use proofseam_kcheck_core::limits::Limits;
use proofseam_kcheck_core::policy::AxiomPolicy;

use super::raw::{
    RawBinding, RawExpr, RawHint, RawLevel, RawTable, ref_is_def_eq_fuel, ref_is_whnf,
    ref_whnf_fuel,
};
use super::session::{Session, eval_whnf_with_steps};
use super::{HINT_PROBE_BUDGET, HINT_TRAP_LEN, Result};

pub(crate) struct Tokens<'a>(pub(crate) SplitAsciiWhitespace<'a>);

impl<'a> Tokens<'a> {
    pub(crate) fn word(&mut self) -> Result<&'a str> {
        self.0.next().ok_or_else(|| "truncated vector".into())
    }

    pub(crate) fn number(&mut self) -> Result<u32> {
        Ok(self.word()?.parse()?)
    }

    pub(crate) fn level(&mut self) -> Result<RawLevel> {
        match self.word()? {
            "zero" => Ok(RawLevel::Zero),
            "param" => Ok(RawLevel::Param(self.number()?)),
            "succ" => Ok(RawLevel::Succ(Box::new(self.level()?))),
            "max" => Ok(RawLevel::Max(
                Box::new(self.level()?),
                Box::new(self.level()?),
            )),
            "imax" => Ok(RawLevel::IMax(
                Box::new(self.level()?),
                Box::new(self.level()?),
            )),
            tag => Err(format!("unknown level {tag}").into()),
        }
    }

    pub(crate) fn hint(&mut self) -> Result<RawHint> {
        match self.word()? {
            "irred" => Ok(RawHint::Irreducible),
            "reg" => Ok(RawHint::Regular(self.number()?)),
            "abbrev" => Ok(RawHint::Abbrev),
            tag => Err(format!("unknown hint {tag}").into()),
        }
    }

    pub(crate) fn expr(&mut self) -> Result<RawExpr> {
        match self.word()? {
            "b" => Ok(RawExpr::BVar(self.number()?)),
            "f" => Ok(RawExpr::FVar(self.number()?)),
            "sort" => Ok(RawExpr::Sort(self.level()?)),
            "meta" => Ok(RawExpr::MData(Box::new(self.expr()?))),
            "app" => Ok(RawExpr::App(Box::new(self.expr()?), Box::new(self.expr()?))),
            "lam" => Ok(RawExpr::Lam(Box::new(self.expr()?), Box::new(self.expr()?))),
            "pi" => Ok(RawExpr::Forall(
                Box::new(self.expr()?),
                Box::new(self.expr()?),
            )),
            "let" => Ok(RawExpr::Let(
                Box::new(self.expr()?),
                Box::new(self.expr()?),
                Box::new(self.expr()?),
            )),
            tag => Err(format!("unknown expr {tag}").into()),
        }
    }

    pub(crate) fn table(&mut self) -> Result<RawTable> {
        let threshold = self.hint()?;
        let count = self.number()?;
        let mut bindings = Vec::with_capacity(usize::try_from(count)?);
        for _ in 0..count {
            let id = self.number()?;
            let hint = self.hint()?;
            let value = self.expr()?;
            bindings.push(RawBinding { id, hint, value });
        }
        Ok(RawTable {
            threshold,
            bindings,
        })
    }
}

pub(crate) fn run_hint_probe(
    lhs: RawHint,
    rhs: RawHint,
    max_steps: u64,
) -> Result<std::result::Result<bool, KernelError>> {
    let limits = Limits {
        max_steps,
        ..Limits::DEFAULT
    };
    let mut names = NameTable::new();
    let mut levels = LevelArena::new();
    let mut exprs = ExprArena::new();
    let mut env = Environment::with_limits(AxiomPolicy::strict(), limits);
    let zero = levels.zero();
    let one = levels.succ(zero).ok_or(KernelError::ArenaExhausted)?;
    let sort0 = exprs.sort(zero).ok_or(KernelError::ArenaExhausted)?;
    let sort1 = exprs.sort(one).ok_or(KernelError::ArenaExhausted)?;
    let mut prev = sort0;
    for i in 0..=HINT_TRAP_LEN {
        let name = format!("trap_{i}");
        let header = DeclarationHeader {
            name: name.clone(),
            level_params: Vec::new(),
            ty: sort1,
        };
        env.insert(Declaration::Definition {
            header,
            value: prev,
            hints: ReducibilityHint::Abbrev,
            safety: Safety::Safe,
            all: vec![name.clone()],
        })?;
        let id = names.intern(&name).ok_or(KernelError::ArenaExhausted)?;
        prev = exprs
            .const_expr(id, &[])
            .ok_or(KernelError::ArenaExhausted)?;
    }
    let rhs_name = "probe_rhs";
    env.insert(Declaration::Definition {
        header: DeclarationHeader {
            name: rhs_name.into(),
            level_params: Vec::new(),
            ty: sort1,
        },
        value: prev,
        hints: rhs.to_kernel(),
        safety: Safety::Safe,
        all: vec![rhs_name.into()],
    })?;
    let rhs_id = names.intern(rhs_name).ok_or(KernelError::ArenaExhausted)?;
    let rhs_const = exprs
        .const_expr(rhs_id, &[])
        .ok_or(KernelError::ArenaExhausted)?;
    let lhs_name = "probe_lhs";
    env.insert(Declaration::Definition {
        header: DeclarationHeader {
            name: lhs_name.into(),
            level_params: Vec::new(),
            ty: sort1,
        },
        value: rhs_const,
        hints: lhs.to_kernel(),
        safety: Safety::Safe,
        all: vec![lhs_name.into()],
    })?;
    let lhs_id = names.intern(lhs_name).ok_or(KernelError::ArenaExhausted)?;
    let lhs_const = exprs
        .const_expr(lhs_id, &[])
        .ok_or(KernelError::ArenaExhausted)?;
    let mut tc = TypeChecker::new(&env, &mut names, &mut levels, &mut exprs);
    Ok(tc.is_def_eq(lhs_const, rhs_const))
}

pub(crate) fn check_hint_pair(lhs: RawHint, rhs: RawHint, expected: bool) -> Result<()> {
    assert_eq!(lhs.gt(rhs), expected);
    let tight = run_hint_probe(lhs, rhs, HINT_PROBE_BUDGET)?;
    if expected {
        assert_eq!(tight, Ok(true), "expected {lhs:?} > {rhs:?} within budget");
    } else {
        assert_eq!(
            tight,
            Err(KernelError::StepLimitExceeded),
            "expected {lhs:?} <= {rhs:?} to exceed tight budget"
        );
    }
    let full = run_hint_probe(lhs, rhs, Limits::DEFAULT.max_steps)?;
    assert_eq!(full, Ok(true), "hint probe terms must always be defeq");
    Ok(())
}

pub(crate) fn replay_whnf_row(
    verdict: &str,
    tag: &str,
    tokens: &mut Tokens<'_>,
) -> Result<Option<bool>> {
    let table = tokens.table()?;
    let fuel = tokens.number()?;
    let expr = tokens.expr()?;
    let mut mirrored = None;
    match verdict {
        "ok" => {
            let expected = tokens.expr()?;
            assert_eq!(ref_whnf_fuel(&table, fuel, &expr), Some(expected.clone()));
            assert!(ref_is_whnf(&table, &expected));
            let mut session = Session::new(&table, &[&expr, &expected], Limits::DEFAULT)?;
            let e_id = session.lower_expr(&expr)?;
            let exp_id = session.lower_expr(&expected)?;
            let actual = session.checker()?.whnf(e_id)?;
            if tag == "mdata-spine" {
                let stripped = session.strip_spine_mdata(actual)?;
                assert_eq!(stripped, exp_id);
                assert!(session.checker()?.is_def_eq(actual, exp_id)?);
            } else {
                assert_eq!(actual, exp_id, "whnf mismatch for {tag}");
            }
            assert_eq!(session.checker()?.whnf(actual)?, actual);
            if !expr.has_loose_bvar_ge(0) && !expected.has_loose_bvar_ge(0) {
                assert!(session.checker()?.is_def_eq(e_id, exp_id)?);
                assert!(session.checker()?.is_def_eq(exp_id, e_id)?);
                mirrored = session.mirrored_equal(e_id, exp_id)?;
                assert_ne!(mirrored, Some(false), "{tag}");
            }
        }
        "exhausted" => {
            assert_eq!(ref_whnf_fuel(&table, fuel, &expr), None);
            let (res, _) = eval_whnf_with_steps(&table, &expr, None, u64::from(fuel))?;
            assert_eq!(
                res,
                Err(KernelError::StepLimitExceeded),
                "expected step exhaustion at fuel={fuel} for {tag}"
            );
            let (unrestricted, _) =
                eval_whnf_with_steps(&table, &expr, None, Limits::DEFAULT.max_steps)?;
            assert!(
                unrestricted.is_ok(),
                "exhausted case should reduce with default limits"
            );
        }
        other => return Err(format!("unknown whnf verdict {other}").into()),
    }
    Ok(mirrored)
}

pub(crate) fn replay_defeq_row(
    verdict: &str,
    tag: &str,
    tokens: &mut Tokens<'_>,
) -> Result<Option<bool>> {
    let expected = verdict.parse::<bool>()?;
    let table = tokens.table()?;
    let fuel = tokens.number()?;
    let lhs = tokens.expr()?;
    let rhs = tokens.expr()?;
    assert_eq!(ref_is_def_eq_fuel(&table, fuel, &lhs, &rhs), expected);
    let mut session = Session::new(&table, &[&lhs, &rhs], Limits::DEFAULT)?;
    let l_id = session.lower_expr(&lhs)?;
    let r_id = session.lower_expr(&rhs)?;
    let forward = session.checker()?.is_def_eq(l_id, r_id)?;
    let backward = session.checker()?.is_def_eq(r_id, l_id)?;
    assert_eq!(forward, expected, "defeq mismatch for {tag}");
    assert_eq!(backward, expected, "defeq asymmetry for {tag}");
    let mirrored = session.mirrored_equal(l_id, r_id)?;
    if let Some(mirrored) = mirrored {
        assert_eq!(mirrored, expected, "mirrored defeq mismatch for {tag}");
    }
    assert!(session.checker()?.is_def_eq(l_id, l_id)?);
    assert!(session.checker()?.is_def_eq(r_id, r_id)?);
    if lhs.strip_mdata() == rhs.strip_mdata() {
        let zero_limits = Limits {
            max_steps: 0,
            ..Limits::DEFAULT
        };
        let mut zero_session = Session::new(&table, &[&lhs, &rhs], zero_limits)?;
        let zl = zero_session.lower_expr(&lhs)?;
        let zr = zero_session.lower_expr(&rhs)?;
        assert_eq!(zero_session.checker()?.is_def_eq(zl, zr), Ok(true));
        assert_eq!(zero_session.checker()?.is_def_eq(zr, zl), Ok(true));
    }
    Ok(mirrored)
}

pub(crate) fn replay_exhaust_row(verdict: &str, tag: &str, tokens: &mut Tokens<'_>) -> Result<()> {
    assert_eq!(verdict, "boundary", "unexpected exhaust verdict {verdict}");
    let table = tokens.table()?;
    let low_fuel = tokens.number()?;
    let high_fuel = tokens.number()?;
    let expr = tokens.expr()?;
    let expected = tokens.expr()?;
    assert_eq!(ref_whnf_fuel(&table, low_fuel, &expr), None);
    assert_eq!(
        ref_whnf_fuel(&table, high_fuel, &expr),
        Some(expected.clone())
    );
    let (full, full_exp) =
        eval_whnf_with_steps(&table, &expr, Some(&expected), Limits::DEFAULT.max_steps)?;
    assert_eq!(full?, full_exp.ok_or("missing expected id")?);
    let (zero, _) = eval_whnf_with_steps(&table, &expr, None, 0)?;
    assert_eq!(zero, Err(KernelError::StepLimitExceeded));
    let cap = u64::from(high_fuel).saturating_mul(16).saturating_add(32);
    let mut exact_min = None;
    for budget in 1..=cap {
        let (res, exp_id) = eval_whnf_with_steps(&table, &expr, Some(&expected), budget)?;
        match res {
            Ok(id) => {
                assert_eq!(id, exp_id.ok_or("missing expected id")?);
                exact_min = Some(budget);
                break;
            }
            Err(KernelError::StepLimitExceeded) => {}
            Err(other) => return Err(format!("unexpected error for {tag}: {other}").into()),
        }
    }
    let min_steps = exact_min.ok_or("failed to find step boundary")?;
    assert!(
        min_steps >= 2,
        "non-normal term {tag} must consume >=2 steps"
    );
    let (below, _) = eval_whnf_with_steps(&table, &expr, None, min_steps.saturating_sub(1))?;
    assert_eq!(below, Err(KernelError::StepLimitExceeded));
    if matches!(tag, "delta-chain" | "delta-beta" | "seeded-delta") {
        assert!(
            min_steps > u64::from(low_fuel),
            "unbatched chain {tag} min_steps={min_steps} should exceed low_fuel={low_fuel}"
        );
    }
    Ok(())
}

pub(crate) fn parse_row(row: &str) -> Result<(&str, &str, &str, &str)> {
    let body = row
        .strip_prefix("[\"")
        .and_then(|s| s.strip_suffix("\"]"))
        .ok_or_else(|| format!("malformed row: {row}"))?;
    let (domain, rest) = body
        .split_once("\",\"")
        .ok_or_else(|| format!("missing domain: {row}"))?;
    let (verdict, rest) = rest
        .split_once("\",\"")
        .ok_or_else(|| format!("missing verdict: {row}"))?;
    let (tag, payload) = rest
        .split_once("\",\"")
        .ok_or_else(|| format!("missing tag: {row}"))?;
    for (label, field) in [
        ("domain", domain),
        ("verdict", verdict),
        ("tag", tag),
        ("payload", payload),
    ] {
        if field.is_empty() || field.contains('"') || field.contains('\\') {
            return Err(format!("invalid {label} field in row: {row}").into());
        }
    }
    Ok((domain, verdict, tag, payload))
}

pub(crate) fn validate_tag(domain: &str, verdict: &str, tag: &str) -> Result<()> {
    let valid = match (domain, verdict) {
        ("whnf", "ok") => matches!(
            tag,
            "beta" | "combined" | "delta" | "mdata" | "mdata-spine" | "neutral" | "redex" | "zeta"
        ),
        ("whnf", "exhausted") => tag == "exhaust",
        ("defeq", "true") => matches!(
            tag,
            "beta" | "beta-zeta" | "delta" | "mdata" | "refl" | "zeta"
        ),
        ("defeq", "false") => matches!(tag, "delta" | "neq"),
        ("hint", "true" | "false") => matches!(tag, "grid" | "seeded"),
        ("exhaust", "boundary") => matches!(
            tag,
            "beta-chain" | "delta-beta" | "delta-chain" | "seeded-delta" | "spine" | "zeta-chain"
        ),
        _ => false,
    };
    if !valid {
        return Err(format!("unexpected tag {tag:?} for ({domain}, {verdict})").into());
    }
    Ok(())
}

pub(crate) fn check_vectors(rows: &str) -> Result<()> {
    assert!(!rows.is_empty(), "empty vector fixture");
    let mut seen = BTreeSet::new();
    let mut counts: BTreeMap<(&str, &str), u32> = BTreeMap::new();
    let mut mirrored = BTreeMap::new();
    for line in rows.lines() {
        let (domain, verdict, tag, payload) = parse_row(line)?;
        validate_tag(domain, verdict, tag)?;
        assert!(
            seen.insert((domain, verdict, tag, payload)),
            "duplicate vector: {line}"
        );
        let mut tokens = Tokens(payload.split_ascii_whitespace());
        match domain {
            "whnf" | "defeq" => {
                let found = if domain == "whnf" {
                    replay_whnf_row(verdict, tag, &mut tokens)?
                } else {
                    replay_defeq_row(verdict, tag, &mut tokens)?
                };
                let entry = mirrored.entry((domain, found)).or_insert(0_u32);
                *entry = entry.saturating_add(1);
            }
            "hint" => {
                let expected = verdict.parse::<bool>()?;
                let lhs = tokens.hint()?;
                let rhs = tokens.hint()?;
                check_hint_pair(lhs, rhs, expected)?;
            }
            "exhaust" => replay_exhaust_row(verdict, tag, &mut tokens)?,
            other => return Err(format!("unknown domain {other}").into()),
        }
        assert_eq!(tokens.0.next(), None, "trailing tokens: {line}");
        let entry = counts.entry((domain, verdict)).or_insert(0);
        *entry = entry.saturating_add(1);
    }
    assert_eq!(
        counts,
        BTreeMap::from([
            (("defeq", "false"), 36),
            (("defeq", "true"), 44),
            (("exhaust", "boundary"), 12),
            (("hint", "false"), 30),
            (("hint", "true"), 18),
            (("whnf", "exhausted"), 6),
            (("whnf", "ok"), 173),
        ])
    );
    assert_eq!(
        mirrored,
        BTreeMap::from([
            (("defeq", None), 1),
            (("defeq", Some(false)), 35),
            (("defeq", Some(true)), 44),
            (("whnf", None), 10),
            (("whnf", Some(true)), 169),
        ])
    );
    Ok(())
}
