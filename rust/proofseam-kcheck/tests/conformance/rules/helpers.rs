use proofseam_kcheck_core::check::KernelError::{self, ArenaExhausted};
use proofseam_kcheck_core::check::{TypeChecker, check_and_insert_decl};
use proofseam_kcheck_core::env::{
    Declaration, DeclarationHeader, EnvError, InductiveFlags, QuotKind, RecursorRule,
    ReducibilityHint, Safety,
};
use proofseam_kcheck_core::expr::{BinderInfo, Expr, ExprId};
use proofseam_kcheck_core::level::{LevelId, NameId};
use proofseam_kcheck_core::nat::Nat;
use proofseam_kcheck_core::policy::PolicyError;

use crate::{DEFAULT_SEEDS, Field, Generator, Kernel, Result, Var, header};

pub(crate) const ROUNDS_PER_SEED: u32 = 64;
pub(crate) const ABBREV: Option<ReducibilityHint> = Some(ReducibilityHint::Abbrev);

impl Generator {
    pub(crate) fn below(&mut self, bound: u32) -> u32 {
        (self.next() >> 8).checked_rem(bound).unwrap_or(0)
    }

    pub(crate) fn pick<T: Copy>(&mut self, items: &[T]) -> Result<T> {
        let at = self.below(items.len().try_into()?);
        Ok(*items.get(usize::try_from(at)?).ok_or("nothing to pick")?)
    }
}

impl Kernel {
    pub(crate) const fn tc(&mut self) -> TypeChecker<'_> {
        TypeChecker::new(
            &self.env,
            &mut self.names,
            &mut self.levels,
            &mut self.exprs,
        )
    }

    pub(crate) fn insert(&mut self, decl: Declaration) -> std::result::Result<(), KernelError> {
        let before = self.snapshot();
        let label = String::from(decl.name());
        let verdict = check_and_insert_decl(
            &mut self.env,
            &mut self.names,
            &mut self.levels,
            &mut self.exprs,
            decl,
        );
        if verdict.is_err() {
            self.assert_unchanged(&before, &label);
        }
        verdict
    }

    pub(crate) fn assert_redeclaration_refused(
        &mut self,
        name: &str,
        ty: ExprId,
        value: ExprId,
        hints: Option<ReducibilityHint>,
    ) {
        let conflicting = if hints.is_none() { ABBREV } else { None };
        let decl = value_decl(header(name, ty), value, conflicting);
        assert_ne!(self.env.get(name), Some(&decl), "{name} does not conflict");
        let name = name.into();
        let duplicate = EnvError::DuplicateDeclaration { name };
        self.assert_env_refuses(&decl, &duplicate);
        assert_eq!(self.insert(decl), Err(KernelError::Env(duplicate)));
    }

    pub(crate) fn assert_env_refuses(&mut self, decl: &Declaration, expected: &EnvError) {
        let before = self.snapshot();
        assert_eq!(self.env.insert(decl.clone()).as_ref(), Err(expected));
        self.assert_unchanged(&before, &format!("environment refusal: {expected}"));
    }

    pub(crate) fn assert_axiom_refused(&mut self, prop: ExprId) {
        let name = "sorryAx".into();
        let denied = PolicyError::DisallowedAxiom { name };
        let sorry = Declaration::Axiom {
            header: header("sorryAx", prop),
            is_unsafe: false,
        };
        self.assert_env_refuses(&sorry, &EnvError::PolicyViolation(denied.clone()));
        assert_eq!(self.insert(sorry), Err(KernelError::Policy(denied)));
    }

    pub(crate) fn assert_headers_refused(&mut self, ty: ExprId, value: ExprId) {
        let decl = || String::from("bad_header");
        let param = || String::from("u");
        for (name, level_params, expected) in [
            (String::new(), vec![], EnvError::EmptyName),
            (
                decl(),
                vec![param(), String::new()],
                EnvError::EmptyLevelParam { decl: decl() },
            ),
            (
                decl(),
                vec![param(), param()],
                EnvError::DuplicateLevelParam {
                    decl: decl(),
                    param: param(),
                },
            ),
        ] {
            let header = DeclarationHeader {
                level_params,
                ..header(&name, ty)
            };
            let refused = value_decl(header, value, ABBREV);
            self.assert_env_refuses(&refused, &expected);
            assert_eq!(self.insert(refused), Err(KernelError::Env(expected)));
        }
    }

    pub(crate) fn equal(&mut self, a: ExprId, b: ExprId) -> Result<bool> {
        let forward = self.tc().is_def_eq(a, b)?;
        assert_eq!(forward, self.tc().is_def_eq(b, a)?, "asymmetric");
        Ok(forward)
    }

    pub(crate) fn sort(&mut self, height: u32) -> Result<ExprId> {
        let mut level = self.levels.zero();
        for _ in 0..height {
            level = self.levels.succ(level).ok_or(ArenaExhausted)?;
        }
        Ok(self.exprs.sort(level).ok_or(ArenaExhausted)?)
    }

    pub(crate) fn lam(&mut self, ty: ExprId, body: ExprId) -> Result<ExprId> {
        let lam = self.exprs.lam(NameId(0), ty, body, BinderInfo::Default);
        Ok(lam.ok_or(ArenaExhausted)?)
    }

    pub(crate) fn lit(&mut self, value: u32) -> Result<ExprId> {
        let nat = Nat::from_u64(value.into());
        Ok(self.exprs.nat_lit(nat).ok_or(ArenaExhausted)?)
    }

    pub(crate) fn mdata(&mut self, expr: ExprId) -> Result<ExprId> {
        Ok(self.exprs.mdata(expr).ok_or(ArenaExhausted)?)
    }

    pub(crate) fn axiom(&mut self, name: &str, ty: ExprId) -> Result<ExprId> {
        self.insert(Declaration::Axiom {
            header: header(name, ty),
            is_unsafe: false,
        })?;
        self.constant(name, &[])
    }

    pub(crate) fn define(
        &mut self,
        name: &str,
        ty: ExprId,
        value: ExprId,
        hints: Option<ReducibilityHint>,
    ) -> Result<ExprId> {
        self.insert(value_decl(header(name, ty), value, hints))?;
        self.constant(name, &[])
    }

    pub(crate) fn data(&mut self) -> Result<[ExprId; 2]> {
        self.add_nat()?;
        let ctors = vec![("Bool.false".into(), vec![]), ("Bool.true".into(), vec![])];
        let block = self.block("Bool", false, ctors)?;
        self.check(block)?;
        Ok([self.constant("Nat", &[])?, self.constant("Bool", &[])?])
    }

    pub(crate) fn structure(
        &mut self,
        name: &str,
        prop: bool,
        tys: &[(ExprId, bool)],
    ) -> Result<ExprId> {
        self.small_elim = prop && tys.iter().any(|&(_, data)| data);
        let fields = tys.iter().map(|&(ty, _)| Field {
            ty,
            index: false,
            recursive: None,
        });
        let ctor = format!("{name}.mk");
        let block = self.block(name, prop, vec![(ctor.clone(), fields.collect())])?;
        self.check(block)?;
        self.constant(&ctor, &[])
    }
}

impl Kernel {
    pub(crate) fn level(&mut self, name: &str) -> Result<(LevelId, ExprId)> {
        let id = self.names.intern(name).ok_or(ArenaExhausted)?;
        let level = self.levels.param(id).ok_or(ArenaExhausted)?;
        Ok((level, self.exprs.sort(level).ok_or(ArenaExhausted)?))
    }

    pub(crate) fn add_eq(&mut self) -> Result<()> {
        let ((u, sort_u), (motive_level, target)) = (self.level("u")?, self.level("v")?);
        let prop = self.sort(0)?;
        let alpha = self.var(sort_u)?;
        let (left, right) = (self.var(alpha.term)?, self.var(alpha.term)?);
        let params = [alpha.term, left.term];
        let family = self.constant("Eq", &[u])?;
        let family = self.apps(family, params)?;
        let related = self.apps(family, [right.term])?;
        let reflexive = self.apps(family, [left.term])?;
        let refl = self.constant("Eq.refl", &[u])?;
        let refl = self.apps(refl, params)?;
        let major = self.var(related)?;
        let motive = self.bind(&[right, major], target, false)?;
        let motive = self.var(motive)?;
        let minor = self.apps(motive.term, [left.term, refl])?;
        let minor = self.var(minor)?;
        let goal = self.apps(motive.term, [right.term, major.term])?;
        let telescope = [alpha, left, motive, minor, right, major];
        let ty = self.bind(&[alpha, left, right], prop, false)?;
        let ctor = self.bind(&[alpha, left], reflexive, false)?;
        let rec = self.bind(&telescope, goal, false)?;
        let rhs = self.bind(&[alpha, left, motive, minor], minor.term, true)?;
        assert_ne!(u, motive_level);
        let header = |name, params: &[&str], ty| DeclarationHeader {
            level_params: params.iter().map(|&name| name.into()).collect(),
            ..header(name, ty)
        };
        self.check(vec![
            Declaration::Inductive {
                header: header("Eq", &["u"], ty),
                is_unsafe: false,
                num_params: 2,
                num_indices: 1,
                num_nested: 0,
                all: vec!["Eq".into()],
                ctors: vec!["Eq.refl".into()],
                is_rec: false,
                is_reflexive: false,
                flags: InductiveFlags::V310,
            },
            Declaration::Constructor {
                header: header("Eq.refl", &["u"], ctor),
                is_unsafe: false,
                induct: "Eq".into(),
                cidx: 0,
                num_params: 2,
                num_fields: 0,
            },
            Declaration::Recursor {
                header: header("Eq.rec", &["v", "u"], rec),
                is_unsafe: false,
                all: vec!["Eq".into()],
                num_params: 2,
                num_indices: 1,
                num_motives: 1,
                num_minors: 1,
                rules: vec![RecursorRule {
                    ctor: "Eq.refl".into(),
                    nfields: 0,
                    rhs,
                }],
                k: true,
            },
        ])?;
        Ok(())
    }

    pub(crate) fn quotients(&mut self, newer: bool) -> Result<[Quotient; 4]> {
        let ((u, sort_u), (v, sort_v)) = (self.level("u")?, self.level("v")?);
        let one = self.levels.succ(self.levels.zero()).ok_or(ArenaExhausted)?;
        let raised = self.levels.max(one, u).ok_or(ArenaExhausted)?;
        let raised = self.exprs.sort(raised).ok_or(ArenaExhausted)?;
        let (prop, type0) = (self.sort(0)?, self.sort(1)?);
        let alpha = self.var(sort_u)?;
        let (a, b) = (self.var(alpha.term)?, self.var(alpha.term)?);
        let relation = self.bind(&[a, b], prop, false)?;
        let rel = self.var(relation)?;
        let class = self.constant("Quot", &[u])?;
        let class = self.apps(class, [alpha.term, rel.term])?;
        let major = self.var(class)?;
        let made = self.constant("Quot.mk", &[u])?;
        let made = self.apps(made, [alpha.term, rel.term, a.term])?;

        let canonical = self.bind(&[alpha, rel], sort_u, false)?;
        let Some(Expr::Forall { name, ty, body, .. }) = self.exprs.get(canonical) else {
            return Err("canonical type".into());
        };
        let implicit = self.exprs.forall(name, ty, body, BinderInfo::Implicit);
        let lifted = self.bind(&[alpha, rel], raised, false)?;
        let constant = self.bind(&[alpha, rel], type0, false)?;
        let mut kinds = Quotient {
            name: "Quot",
            kind: QuotKind::Type,
            params: &["u"],
            telescope: vec![alpha, rel],
            goal: sort_u,
            valid: vec![implicit.ok_or(ArenaExhausted)?, canonical],
            forged: vec![prop, constant],
        };
        let raised_types = if newer {
            &mut kinds.valid
        } else {
            &mut kinds.forged
        };
        raised_types.push(lifted);

        let escaped = self.bind(&[alpha, rel, a], alpha.term, false)?;
        let mk = Quotient {
            name: "Quot.mk",
            kind: QuotKind::Ctor,
            telescope: vec![alpha, rel, a],
            goal: class,
            valid: vec![],
            forged: vec![prop, canonical, escaped],
            ..kinds
        };

        let beta = self.var(sort_v)?;
        let function = self.pi(alpha.term, beta.term)?;
        let function = self.var(function)?;
        let images = [a, b].map(|var| self.apps(function.term, [var.term]));
        let [on_a, on_b] = images;
        let (on_a, on_b) = (on_a?, on_b?);
        let related = self.apps(rel.term, [a.term, b.term])?;
        let related = self.var(related)?;
        let equality = self.constant("Eq", &[v])?;
        let mut respects = |sides| -> Result<Var> {
            let equal = self.apps(equality, sides)?;
            let ty = self.bind(&[a, b, related], equal, false)?;
            self.var(ty)
        };
        let respected = respects([beta.term, on_a, on_b])?;
        let trivial = respects([beta.term, on_a, on_a])?;
        let swapped = respects([beta.term, on_b, on_a])?;
        let mut forged = vec![prop, canonical];
        for premises in [&[][..], &[trivial], &[swapped], &[respected, respected]] {
            let telescope = [&[alpha, rel, beta, function], premises, &[major]].concat();
            forged.push(self.bind(&telescope, beta.term, false)?);
        }
        let lift = Quotient {
            name: "Quot.lift",
            kind: QuotKind::Lift,
            params: &["u", "v"],
            telescope: vec![alpha, rel, beta, function, respected, major],
            goal: beta.term,
            valid: vec![],
            forged,
        };

        let motive = self.pi(class, prop)?;
        let motive = self.var(motive)?;
        let on_made = self.apps(motive.term, [made])?;
        let step = self.bind(&[a], on_made, false)?;
        let step = self.var(step)?;
        let goal = self.apps(motive.term, [major.term])?;
        let unproved = self.bind(&[alpha, rel, motive, major], goal, false)?;
        let one_element = self.bind(&[alpha, rel, motive, a, major], goal, false)?;
        let ind = Quotient {
            name: "Quot.ind",
            kind: QuotKind::Ind,
            params: &["u"],
            telescope: vec![alpha, rel, motive, step, major],
            goal,
            valid: vec![],
            forged: vec![prop, canonical, unproved, one_element],
        };
        let mut quotients = [kinds, mk, lift, ind];
        for quotient in &mut quotients {
            let ty = self.bind(&quotient.telescope, quotient.goal, false)?;
            quotient.valid.push(ty);
        }
        Ok(quotients)
    }
}

pub(crate) struct Quotient {
    pub(crate) name: &'static str,
    pub(crate) kind: QuotKind,
    pub(crate) params: &'static [&'static str],
    pub(crate) telescope: Vec<Var>,
    pub(crate) goal: ExprId,
    pub(crate) valid: Vec<ExprId>,
    pub(crate) forged: Vec<ExprId>,
}

impl Quotient {
    pub(crate) fn declare(
        &self,
        k: &mut Kernel,
        ty: ExprId) -> std::result::Result<(,
    ), KernelError> {
        let mut header = header(self.name, ty);
        header.level_params = self.params.iter().map(|&name| name.into()).collect();
        k.insert(Declaration::Quot {
            header,
            kind: self.kind,
        })
    }
}

pub(crate) fn value_decl(
    header: DeclarationHeader,
    value: ExprId,
    hints: Option<ReducibilityHint>,
) -> Declaration {
    let all = vec![header.name.clone()];
    match hints {
        Some(hints) => Declaration::Definition {
            header,
            value,
            hints,
            safety: Safety::Safe,
            all,
        },
        None => Declaration::Opaque {
            header,
            value,
            is_unsafe: false,
            all,
        },
    }
}

pub(crate) fn count(reached: &mut [u32], at: usize) {
    if let Some(n) = reached.get_mut(at) {
        *n = n.saturating_add(1);
    }
}

pub(crate) fn assert_reached(reached: &[u32], total: u32, seeds: u32) {
    let floor = seeds.saturating_mul(20).div_ceil(DEFAULT_SEEDS);
    assert!(
        reached.iter().all(|&n| n >= floor),
        "rarely reached (floor={floor}): {reached:?}"
    );
    assert_eq!(reached.iter().sum::<u32>(), total);
}
