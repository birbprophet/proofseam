use std::collections::{BTreeMap, BTreeSet};
use std::str::SplitAsciiWhitespace;

use proofseam_kcheck_core::check::{KernelError, KernelError::ArenaExhausted, TypeChecker};
use proofseam_kcheck_core::expr::{BinderInfo, ExprId, FVarId};
use proofseam_kcheck_core::level::{LevelArena, LevelId, NameId};
use proofseam_kcheck_core::nat::Nat;
use proofseam_kcheck_core::policy::AxiomPolicy;
use proofseam_kcheck_core::subst::{abstract1, instantiate};

use super::{Field, Kernel, Result};

pub(crate) struct Tokens<'a>(pub(crate) SplitAsciiWhitespace<'a>);

impl<'a> Tokens<'a> {
    pub(crate) fn word(&mut self) -> Result<&'a str> {
        self.0.next().ok_or_else(|| "truncated vector".into())
    }

    pub(crate) fn number(&mut self) -> Result<u32> {
        Ok(self.word()?.parse()?)
    }

    pub(crate) fn policy(&mut self) -> Result<bool> {
        let policy = match self.word()? {
            "standard" => AxiomPolicy::standard(),
            "strict" => AxiomPolicy::strict(),
            "custom" => AxiomPolicy::custom(
                (0..self.number()?)
                    .map(|_| self.word())
                    .collect::<Result<Vec<_>>>()?,
            ),
            tag => return Err(format!("unknown policy {tag}").into()),
        };
        let mut allowed = true;
        for name in std::iter::once(self.word()?).chain(&mut self.0) {
            let accepted = policy.check_axiom(name).is_ok();
            assert_eq!(accepted, policy.is_allowed(name));
            allowed &= accepted;
        }
        Ok(allowed)
    }

    pub(crate) fn level(&mut self, levels: &mut LevelArena) -> Result<LevelId> {
        let node = match self.word()? {
            "zero" => return Ok(levels.zero()),
            "param" => levels.param(NameId(self.number()?)),
            "succ" => {
                let a = self.level(levels)?;
                levels.succ(a)
            }
            op @ ("max" | "imax") => {
                let a = self.level(levels)?;
                let b = self.level(levels)?;
                if op == "max" {
                    levels.max(a, b)
                } else {
                    levels.imax(a, b)
                }
            }
            op => return Err(format!("unknown level {op}").into()),
        };
        Ok(node.ok_or(ArenaExhausted)?)
    }

    pub(crate) fn expr(&mut self, k: &mut Kernel) -> Result<ExprId> {
        let node = match self.word()? {
            "b" => k.exprs.bvar(self.number()?),
            "f" => k.exprs.fvar(FVarId(self.number()?)),
            "sort" => k.exprs.sort(self.level(&mut k.levels)?),
            "meta" => {
                let x = self.expr(k)?;
                k.exprs.mdata(x)
            }
            op @ ("app" | "lam" | "pi" | "let") => {
                let a = self.expr(k)?;
                let b = self.expr(k)?;
                match op {
                    "app" => k.exprs.app(a, b),
                    "lam" => k.exprs.lam(NameId(0), a, b, BinderInfo::Default),
                    "pi" => k.exprs.forall(NameId(0), a, b, BinderInfo::Default),
                    _ => {
                        let c = self.expr(k)?;
                        k.exprs.let_expr(NameId(0), a, b, c, false)
                    }
                }
            }
            op => return Err(format!("unknown expression {op}").into()),
        };
        Ok(node.ok_or(ArenaExhausted)?)
    }

    pub(crate) fn substitution(&mut self, k: &mut Kernel) -> Result<bool> {
        let fv = FVarId(self.number()?);
        let e = self.expr(k)?;
        let v = self.expr(k)?;
        let expected_inst = self.expr(k)?;
        let expected_abs = self.expr(k)?;
        assert_eq!(instantiate(&mut k.exprs, e, &[v])?, expected_inst);
        assert_eq!(abstract1(&mut k.exprs, e, fv)?, expected_abs);
        Ok(!k.exprs.has_loose_bvar_ge(e, 0))
    }

    pub(crate) fn arithmetic(&mut self, k: &mut Kernel) -> Result<ExprId> {
        let op = self.word()?;
        let a = k
            .exprs
            .nat_lit(Nat::from_u64(self.word()?.parse()?))
            .ok_or(ArenaExhausted)?;
        let name = match op {
            "lit" => return Ok(a),
            "div" => "Nat.div",
            "mod" => "Nat.mod",
            _ => return Err(format!("unknown arithmetic {op}").into()),
        };
        let b = k
            .exprs
            .nat_lit(Nat::from_u64(self.word()?.parse()?))
            .ok_or(ArenaExhausted)?;
        let head = k.constant(name, &[])?;
        k.apps(head, [a, b])
    }

    pub(crate) fn defeq(&mut self, k: &mut Kernel) -> Result<bool> {
        let a = self.arithmetic(k)?;
        let b = self.arithmetic(k)?;
        let c = self.arithmetic(k)?;
        let mut eq = |x, y| {
            TypeChecker::new(&k.env, &mut k.names, &mut k.levels, &mut k.exprs).is_def_eq(x, y)
        };
        let equal = eq(a, c)?;
        assert_eq!(equal, eq(c, a)?);
        assert!(eq(a, a)? && eq(b, b)? && eq(c, c)?);
        assert!(eq(a, b)?);
        assert_eq!(equal, eq(b, c)?);
        Ok(equal)
    }
}

impl Tokens<'_> {
    pub(crate) fn shape(&mut self, k: &mut Kernel, atom: ExprId, family: ExprId) -> Result<Field> {
        let (ty, recursive) = match self.word()? {
            "atom" => (atom, None),
            "family" => {
                assert_eq!(self.number()?, 0);
                assert_eq!(self.word()?, "atom");
                (family, Some(vec![]))
            }
            "pi" => {
                let domain = self.shape(k, atom, family)?;
                let body = self.shape(k, atom, family)?;
                let mut recursive = body.recursive;
                if let Some(args) = &mut recursive {
                    args.insert(0, domain.ty);
                }
                (k.pi(domain.ty, body.ty)?, recursive)
            }
            tag => return Err(format!("unknown shape {tag}").into()),
        };
        Ok(Field {
            ty,
            index: false,
            recursive,
        })
    }

    pub(crate) fn gates(&mut self, prop: bool) -> Result<bool> {
        let mut k = Kernel::default();
        let atom = k.exprs.sort(k.levels.zero()).ok_or(ArenaExhausted)?;
        let family = k.constant("T", &[])?;
        let mut ctors = Vec::new();
        let count = if prop { self.number()? } else { 1 };
        for idx in 0..count {
            let mut fields = Vec::new();
            for _ in 0..self.number()? {
                if !prop {
                    fields.push(self.shape(&mut k, atom, family)?);
                    continue;
                }
                let (ty, index) = match self.word()? {
                    "proof" => {
                        let p = k.var(atom)?;
                        let identity = k.pi(p.term, p.term)?;
                        (k.bind(&[p], identity, false)?, false)
                    }
                    "index" => {
                        assert_eq!(self.number()?, 0);
                        (atom, true)
                    }
                    "hidden" => (atom, false),
                    tag => return Err(format!("unknown field {tag}").into()),
                };
                fields.push(Field {
                    ty,
                    index,
                    recursive: None,
                });
            }
            ctors.push((format!("T.mk{idx}"), fields));
        }
        let block = k.block("T", prop, ctors)?;
        match k.check(block) {
            Ok(()) => {
                assert!(k.env.contains("T.rec"));
                Ok(true)
            }
            Err(KernelError::InvalidInductive("non-positive occurrence in domain or index"))
                if !prop =>
            {
                Ok(false)
            }
            Err(KernelError::InvalidInductive(
                "forbidden large elimination or wrong elimination level",
            )) if prop => Ok(false),
            Err(e) => Err(e.into()),
        }
    }

    pub(crate) fn verdict(&mut self, domain: &str, k: &mut Kernel) -> Result<bool> {
        match domain {
            "level" => {
                let a = self.level(&mut k.levels)?;
                let b = self.level(&mut k.levels)?;
                Ok(k.levels.is_equiv(a, b))
            }
            "policy" => self.policy(),
            "subst" => self.substitution(k),
            "defeq" => self.defeq(k),
            "positive" => self.gates(false),
            "elim" => self.gates(true),
            _ => Err(format!("unknown domain {domain}").into()),
        }
    }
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

pub(crate) fn check_vectors(rows: &str, k: &mut Kernel) -> Result<()> {
    assert!(!rows.is_empty(), "empty conformance fixture");
    let mut counts = BTreeMap::<&str, (usize, usize)>::new();
    let mut seen = BTreeSet::new();
    for row in rows.lines() {
        let (domain, expected, input) = parse_row(row)?;
        assert!(seen.insert((domain, input)), "duplicate input: {row}");
        let mut tokens = Tokens(input.split_ascii_whitespace());
        let actual = tokens
            .verdict(domain, k)
            .map_err(|e| format!("{row}: {e}"))?;
        assert_eq!(tokens.0.next(), None, "trailing input: {row}");
        assert_eq!(actual, expected, "{row}");
        let (yes, no) = counts.entry(domain).or_default();
        let count = if expected { yes } else { no };
        *count = count.saturating_add(1);
    }
    assert_eq!(
        counts,
        BTreeMap::from([
            ("level", (144, 128)),
            ("policy", (33, 35)),
            ("subst", (64, 112)),
            ("defeq", (48, 32)),
            ("positive", (5, 5)),
            ("elim", (6, 5)),
        ])
    );
    Ok(())
}
