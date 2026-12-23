use proofseam_kcheck_core::check::KernelError::{
    self, ArenaExhausted, DepthLimitExceeded, InvalidProjection, InvalidQuot, LooseBVar,
    StepLimitExceeded, TheoremNotProp, TypeMismatch, UndeclaredLevelParam, UnknownConst,
    UnknownFVar,
};
use proofseam_kcheck_core::check::{TypeChecker, check_and_insert_decl};
use proofseam_kcheck_core::env::{
    Declaration, DeclarationHeader, EnvError, Environment, InductiveFlags, QuotKind, RecursorRule,
    ReducibilityHint, Safety,
};
use proofseam_kcheck_core::expr::{BinderInfo, Expr, ExprId, FVarId, Proof};
use proofseam_kcheck_core::level::{LevelId, NameId};
use proofseam_kcheck_core::limits::Limits;
use proofseam_kcheck_core::nat::Nat;
use proofseam_kcheck_core::policy::{AxiomPolicy, PolicyError};
use proofseam_kcheck_core::subst::LocalContext;

use super::{
    DEFAULT_SEEDS, Field, Generator, Kernel, Result, Var, derive_seed, header, seed_count,
};

const ROUNDS_PER_SEED: u32 = 64;
const ABBREV: Option<ReducibilityHint> = Some(ReducibilityHint::Abbrev);

impl Generator {
    fn below(&mut self, bound: u32) -> u32 {
        (self.next() >> 8).checked_rem(bound).unwrap_or(0)
    }

    fn pick<T: Copy>(&mut self, items: &[T]) -> Result<T> {
        let at = self.below(items.len().try_into()?);
        Ok(*items.get(usize::try_from(at)?).ok_or("nothing to pick")?)
    }
}

impl Kernel {
    const fn tc(&mut self) -> TypeChecker<'_> {
        TypeChecker::new(
            &self.env,
            &mut self.names,
            &mut self.levels,
            &mut self.exprs,
        )
    }

    fn insert(&mut self, decl: Declaration) -> std::result::Result<(), KernelError> {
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

    fn assert_redeclaration_refused(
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

    fn assert_env_refuses(&mut self, decl: &Declaration, expected: &EnvError) {
        let before = self.snapshot();
        assert_eq!(self.env.insert(decl.clone()).as_ref(), Err(expected));
        self.assert_unchanged(&before, &format!("environment refusal: {expected}"));
    }

    fn assert_axiom_refused(&mut self, prop: ExprId) {
        let name = "sorryAx".into();
        let denied = PolicyError::DisallowedAxiom { name };
        let sorry = Declaration::Axiom {
            header: header("sorryAx", prop),
            is_unsafe: false,
        };
        self.assert_env_refuses(&sorry, &EnvError::PolicyViolation(denied.clone()));
        assert_eq!(self.insert(sorry), Err(KernelError::Policy(denied)));
    }

    fn assert_headers_refused(&mut self, ty: ExprId, value: ExprId) {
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

    fn equal(&mut self, a: ExprId, b: ExprId) -> Result<bool> {
        let forward = self.tc().is_def_eq(a, b)?;
        assert_eq!(forward, self.tc().is_def_eq(b, a)?, "asymmetric");
        Ok(forward)
    }

    fn sort(&mut self, height: u32) -> Result<ExprId> {
        let mut level = self.levels.zero();
        for _ in 0..height {
            level = self.levels.succ(level).ok_or(ArenaExhausted)?;
        }
        Ok(self.exprs.sort(level).ok_or(ArenaExhausted)?)
    }

    fn lam(&mut self, ty: ExprId, body: ExprId) -> Result<ExprId> {
        let lam = self.exprs.lam(NameId(0), ty, body, BinderInfo::Default);
        Ok(lam.ok_or(ArenaExhausted)?)
    }

    fn lit(&mut self, value: u32) -> Result<ExprId> {
        let nat = Nat::from_u64(value.into());
        Ok(self.exprs.nat_lit(nat).ok_or(ArenaExhausted)?)
    }

    fn mdata(&mut self, expr: ExprId) -> Result<ExprId> {
        Ok(self.exprs.mdata(expr).ok_or(ArenaExhausted)?)
    }

    fn axiom(&mut self, name: &str, ty: ExprId) -> Result<ExprId> {
        self.insert(Declaration::Axiom {
            header: header(name, ty),
            is_unsafe: false,
        })?;
        self.constant(name, &[])
    }

    fn define(
        &mut self,
        name: &str,
        ty: ExprId,
        value: ExprId,
        hints: Option<ReducibilityHint>,
    ) -> Result<ExprId> {
        self.insert(value_decl(header(name, ty), value, hints))?;
        self.constant(name, &[])
    }

    fn data(&mut self) -> Result<[ExprId; 2]> {
        self.add_nat()?;
        let ctors = vec![("Bool.false".into(), vec![]), ("Bool.true".into(), vec![])];
        let block = self.block("Bool", false, ctors)?;
        self.check(block)?;
        Ok([self.constant("Nat", &[])?, self.constant("Bool", &[])?])
    }

    fn structure(&mut self, name: &str, prop: bool, tys: &[(ExprId, bool)]) -> Result<ExprId> {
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
    fn level(&mut self, name: &str) -> Result<(LevelId, ExprId)> {
        let id = self.names.intern(name).ok_or(ArenaExhausted)?;
        let level = self.levels.param(id).ok_or(ArenaExhausted)?;
        Ok((level, self.exprs.sort(level).ok_or(ArenaExhausted)?))
    }

    fn add_eq(&mut self) -> Result<()> {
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

    fn quotients(&mut self, newer: bool) -> Result<[Quotient; 4]> {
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

struct Quotient {
    name: &'static str,
    kind: QuotKind,
    params: &'static [&'static str],
    telescope: Vec<Var>,
    goal: ExprId,
    valid: Vec<ExprId>,
    forged: Vec<ExprId>,
}

impl Quotient {
    fn declare(&self, k: &mut Kernel, ty: ExprId) -> std::result::Result<(), KernelError> {
        let mut header = header(self.name, ty);
        header.level_params = self.params.iter().map(|&name| name.into()).collect();
        k.insert(Declaration::Quot {
            header,
            kind: self.kind,
        })
    }
}

fn value_decl(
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

fn count(reached: &mut [u32], at: usize) {
    if let Some(n) = reached.get_mut(at) {
        *n = n.saturating_add(1);
    }
}

fn assert_reached(reached: &[u32], total: u32, seeds: u32) {
    let floor = seeds.saturating_mul(20).div_ceil(DEFAULT_SEEDS);
    assert!(
        reached.iter().all(|&n| n >= floor),
        "rarely reached (floor={floor}): {reached:?}"
    );
    assert_eq!(reached.iter().sum::<u32>(), total);
}

#[test]
fn values_use_declared_levels_and_honest_annotations() -> Result<()> {
    let seeds = seed_count(DEFAULT_SEEDS)?;
    let mut executed_seeds = 0_u32;
    let mut reached = [0; 5];
    for seed_idx in 0..seeds {
        let mut k = Kernel::default();
        let mut generator = Generator::new(derive_seed(0x6c65_7631, seed_idx));
        let (prop, type0) = (k.sort(0)?, k.sort(1)?);
        let mut param = |name| -> Result<LevelId> {
            let id = k.names.intern(name).ok_or(ArenaExhausted)?;
            Ok(k.levels.param(id).ok_or(ArenaExhausted)?)
        };
        let (u, v) = (param("u")?, param("v")?);
        let undeclared = |decl: &str| Err(UndeclaredLevelParam { decl: decl.into() });
        for round in 0..ROUNDS_PER_SEED {
            let (mut level, mut uses_v) = (k.levels.zero(), false);
            for _ in 0..generator.below(4) {
                let step = generator.below(4);
                uses_v |= step > 1;
                level = match step {
                    0 => k.levels.succ(level),
                    1 => k.levels.max(level, u),
                    2 => k.levels.max(v, level),
                    _ => k.levels.imax(level, v),
                }
                .ok_or(ArenaExhausted)?;
            }
            let honest = generator.below(3) > 0;
            let above = k.levels.succ(level).ok_or(ArenaExhausted)?;
            let annotation = k.exprs.sort(if honest { above } else { level });
            let annotation = annotation.ok_or(ArenaExhausted)?;
            let bound = k.exprs.sort(level).ok_or(ArenaExhausted)?;
            let binds = generator.below(2);
            let value = if binds == 0 {
                let value = k.exprs.let_expr(NameId(0), annotation, bound, prop, false);
                value.ok_or(ArenaExhausted)?
            } else {
                let function = k.lam(annotation, prop)?;
                k.apps(function, [bound])?
            };
            let declares_v = generator.below(2) == 0;
            let mut header = header(&format!("d{round}"), type0);
            header.level_params = vec!["u".into()];
            header
                .level_params
                .extend(declares_v.then(|| String::from("v")));
            let name = header.name.clone();
            let hints = generator.pick(&[None, ABBREV])?;
            let actual = k.insert(value_decl(header, value, hints));
            if uses_v && !declares_v {
                assert_eq!(actual, undeclared(&name));
                count(&mut reached, 0);
            } else if honest {
                assert_eq!(actual, Ok(()));
                count(&mut reached, if binds == 0 { 1 } else { 2 });
            } else {
                assert!(matches!(actual, Err(TypeMismatch { .. })), "{actual:?}");
                count(&mut reached, if binds == 0 { 3 } else { 4 });
            }
        }
        executed_seeds = executed_seeds.saturating_add(1);
    }
    assert!(executed_seeds > 0 && executed_seeds == seeds);
    assert_reached(&reached, ROUNDS_PER_SEED.saturating_mul(seeds), seeds);
    Ok(())
}

#[test]
fn values_have_their_stated_types() -> Result<()> {
    let seeds = seed_count(DEFAULT_SEEDS)?;
    let mut executed_seeds = 0_u32;
    let mut reached = [0; 8];
    for seed_idx in 0..seeds {
        let mut k = Kernel::default();
        let mut generator = Generator::new(derive_seed(0x7374_6174, seed_idx));
        let id = k.names.intern("u").ok_or(ArenaExhausted)?;
        let u = k.levels.param(id).ok_or(ArenaExhausted)?;
        let sort_u = k.exprs.sort(u).ok_or(ArenaExhausted)?;
        let sorts = [k.sort(0)?, k.sort(1)?, k.sort(2)?];
        let [prop, type0, type1] = sorts;
        let var = k.exprs.bvar(0).ok_or(ArenaExhausted)?;
        let under = k.exprs.bvar(1).ok_or(ArenaExhausted)?;
        let arrow = k.pi(var, under)?;
        let inner = k.lam(var, var)?;
        let id_ty = k.exprs.forall(id, sort_u, arrow, BinderInfo::Implicit);
        let id_ty = id_ty.ok_or(ArenaExhausted)?;
        let id_value = k.exprs.lam(id, sort_u, inner, BinderInfo::Implicit);
        let id_value = id_value.ok_or(ArenaExhausted)?;
        let polymorphic = |name| DeclarationHeader {
            level_params: vec!["u".into()],
            ..header(name, id_ty)
        };
        let theorem = |header: DeclarationHeader, value| Declaration::Theorem {
            all: vec![header.name.clone()],
            header,
            value: Proof::Term(value),
        };
        k.insert(value_decl(polymorphic("id"), id_value, ABBREV))?;
        let prop_id = k.pi(prop, arrow)?;
        let at_prop = k.constant("id", &[k.levels.zero()])?;
        let proof = k.exprs.let_expr(NameId(0), prop_id, at_prop, var, false);
        let proof = proof.ok_or(ArenaExhausted)?;
        k.insert(theorem(header("prop_id", prop_id), proof))?;
        let refused = k.insert(theorem(polymorphic("bad_thm"), id_value));
        let decl = "bad_thm".into();
        assert_eq!(refused, Err(TheoremNotProp { decl }));
        let false_ty = k.pi(prop, var)?;
        let bogus = k.lam(prop, prop)?;
        let forged = k.insert(theorem(header("forged_false", false_ty), bogus));
        assert!(matches!(forged, Err(TypeMismatch { .. })), "{forged:?}");
        let undeclared = k.insert(value_decl(header("undeclared_u", type0), sort_u, ABBREV));
        let decl = "undeclared_u".into();
        assert_eq!(undeclared, Err(UndeclaredLevelParam { decl }));
        let wrong = k.insert(value_decl(header("wrong_level", prop), type0, ABBREV));
        assert!(matches!(wrong, Err(TypeMismatch { .. })), "{wrong:?}");
        k.assert_axiom_refused(prop);
        k.assert_headers_refused(type0, prop);

        k.add_nat()?;
        let nat = k.constant("Nat", &[])?;
        let zero = k.constant("Nat.zero", &[])?;
        let succ = k.constant("Nat.succ", &[])?;
        let (unary, endo) = (k.pi(nat, nat)?, k.pi(prop, prop)?);
        let (on_nat, on_prop) = (k.lam(nat, var)?, k.lam(prop, var)?);
        let one = k.apps(succ, [zero])?;
        let choices = [prop, type0, type1, nat, unary, endo];
        let values = [
            [(prop, type0), (type0, type1)],
            [(on_nat, unary), (on_prop, endo)],
            [(zero, nat), (succ, unary)],
            [(one, nat), (unary, type0)],
        ];
        for round in 0..ROUNDS_PER_SEED {
            let kind = generator.below(4).try_into()?;
            let (value, ty) = generator.pick(values.get::<usize>(kind).ok_or("kind")?)?;
            assert_eq!(k.tc().infer_type(value)?, ty);
            let other = generator.pick(&choices)?;
            let stated = generator.pick(&[ty, other])?;
            let hints = generator.pick(&[None, ABBREV])?;
            let decl = value_decl(header(&format!("v{round}"), stated), value, hints);
            let direct = k.tc().check_decl(&decl);
            let actual = k.insert(decl);
            assert_eq!(direct, actual);
            if stated == ty {
                assert_eq!(actual, Ok(()));
                k.assert_redeclaration_refused(&format!("v{round}"), other, value, hints);
                count(&mut reached, kind);
            } else {
                let expected = stated;
                assert_eq!(
                    actual,
                    Err(TypeMismatch {
                        expected,
                        actual: ty
                    })
                );
                count(&mut reached, kind.saturating_add(4));
            }
        }
        executed_seeds = executed_seeds.saturating_add(1);
    }
    assert!(executed_seeds > 0 && executed_seeds == seeds);
    assert_reached(&reached, ROUNDS_PER_SEED.saturating_mul(seeds), seeds);
    Ok(())
}

#[test]
fn native_arithmetic_matches_machine_integers() -> Result<()> {
    let seeds = seed_count(DEFAULT_SEEDS)?;
    let mut executed_seeds = 0_u32;
    let originals = [
        ("add", 2, 3),
        ("sub", 2, 5),
        ("mul", 2, 3),
        ("div", 7, 3),
        ("mod", 7, 3),
        ("div", 7, 0),
        ("mod", 7, 0),
        ("beq", 3, 3),
        ("ble", 5, 3),
    ];
    let mut reached = [0; 12];
    let per_seed = ROUNDS_PER_SEED.saturating_mul(3);
    for seed_idx in 0..seeds {
        let mut k = Kernel::default();
        let mut generator = Generator::new(derive_seed(0x6e61_7469, seed_idx));
        k.data()?;
        let no = k.constant("Bool.false", &[])?;
        let yes = k.constant("Bool.true", &[])?;
        let (two, three) = (k.lit(2)?, k.lit(3)?);
        assert!(!k.equal(two, three)?);
        for round in 0..per_seed {
            let original = if seed_idx == 0 {
                originals.get(usize::try_from(round)?)
            } else {
                None
            };
            let (op, lhs, rhs) = if let Some(&original) = original {
                original
            } else {
                let mut operand = || {
                    let high = u64::from(generator.next()) << 32;
                    (high | u64::from(generator.next())) >> generator.below(64)
                };
                let (lhs, rhs) = (operand(), operand());
                let rhs = generator.pick(&[rhs, rhs, lhs, 0])?;
                let ops = ["add", "sub", "mul", "div", "mod", "beq", "ble"];
                (generator.pick(&ops)?, lhs, rhs)
            };
            let (x, y) = (u128::from(lhs), u128::from(rhs));
            let (case, value) = match op {
                "add" => (0, Ok(x.wrapping_add(y))),
                "sub" => (if x < y { 1 } else { 2 }, Ok(x.saturating_sub(y))),
                "mul" => (3, Ok(x.wrapping_mul(y))),
                "div" => (
                    if y == 0 { 4 } else { 5 },
                    Ok(x.checked_div(y).unwrap_or(0)),
                ),
                "mod" => (
                    if y == 0 { 6 } else { 7 },
                    Ok(x.checked_rem(y).unwrap_or(x)),
                ),
                "beq" => (if x == y { 8 } else { 9 }, Err(x == y)),
                _ => (if x <= y { 10 } else { 11 }, Err(x <= y)),
            };
            let mut literal = |value: u128| -> Result<ExprId> {
                let low = u64::try_from(value & u128::from(u64::MAX))?;
                let nat = Nat::from_limbs(vec![low, u64::try_from(value >> 64)?]);
                Ok(k.exprs.nat_lit(nat).ok_or(ArenaExhausted)?)
            };
            let args = [literal(x)?, literal(y)?];
            let (right, wrong) = match value {
                Ok(value) => (literal(value)?, literal(value ^ 1)?),
                Err(true) => (yes, no),
                Err(false) => (no, yes),
            };
            let head = k.constant(&format!("Nat.{op}"), &[])?;
            let call = k.apps(head, args)?;
            assert!(k.equal(call, right)?, "{op} {lhs} {rhs}");
            assert!(!k.equal(call, wrong)?, "{op} {lhs} {rhs}");
            count(&mut reached, case);
        }
        executed_seeds = executed_seeds.saturating_add(1);
    }
    assert!(executed_seeds > 0 && executed_seeds == seeds);
    assert_reached(&reached, per_seed.saturating_mul(seeds), seeds);
    Ok(())
}

#[test]
fn eta_and_proof_irrelevance_compare_types() -> Result<()> {
    let seeds = seed_count(DEFAULT_SEEDS)?;
    let mut executed_seeds = 0_u32;
    let mut reached = [0; 6];
    for seed_idx in 0..seeds {
        let mut k = Kernel {
            env: Environment::new(AxiomPolicy::custom([
                "P", "p1", "p2", "Q", "q1", "q2", "f", "g",
            ])),
            ..Kernel::default()
        };
        let mut generator = Generator::new(derive_seed(0x6574_6131, seed_idx));
        let [nat, bool_ty] = k.data()?;
        let prop = k.sort(0)?;
        let (first, second) = (k.axiom("P", prop)?, k.axiom("Q", prop)?);
        let proofs = [
            (k.axiom("p1", first)?, first),
            (k.axiom("p2", first)?, first),
            (k.axiom("q1", second)?, second),
            (k.axiom("q2", second)?, second),
        ];
        let unary = k.pi(nat, nat)?;
        let succ = k.constant("Nat.succ", &[])?;
        let heads = [succ, k.axiom("f", unary)?, k.axiom("g", unary)?];
        let var = k.exprs.bvar(0).ok_or(ArenaExhausted)?;
        let expand = |k: &mut Kernel, function, domain| -> Result<ExprId> {
            let body = k.apps(function, [var])?;
            k.lam(domain, body)
        };
        let eta_succ = expand(&mut k, succ, nat)?;
        let [(p1, _), (p2, _), ..] = proofs;
        assert!(k.equal(p1, p2)? && k.equal(eta_succ, succ)?);
        for _ in 0..ROUNDS_PER_SEED {
            let (left, right) = (generator.pick(&heads)?, generator.pick(&heads)?);
            let mut expanded = left;
            for _ in 0..generator.below(3) {
                expanded = expand(&mut k, expanded, nat)?;
            }
            let honest = generator.below(3) > 0;
            expanded = expand(&mut k, expanded, if honest { nat } else { bool_ty })?;
            let case = match (left == right, honest) {
                (true, true) => 0,
                (false, true) => 1,
                (true, false) => 2,
                (false, false) => 3,
            };
            assert_eq!(k.equal(expanded, right)?, case == 0);
            count(&mut reached, case);
            let (one, other) = (generator.pick(&proofs)?, generator.pick(&proofs)?);
            assert_eq!(k.equal(one.0, other.0)?, one.1 == other.1);
            count(&mut reached, if one.1 == other.1 { 4 } else { 5 });
        }
        executed_seeds = executed_seeds.saturating_add(1);
    }
    assert!(executed_seeds > 0 && executed_seeds == seeds);
    assert_reached(
        &reached,
        ROUNDS_PER_SEED.saturating_mul(2).saturating_mul(seeds),
        seeds,
    );
    Ok(())
}

#[test]
fn definitions_unfold_and_opaques_do_not() -> Result<()> {
    let seeds = seed_count(DEFAULT_SEEDS)?;
    let mut executed_seeds = 0_u32;
    let mut reached = [0; 2];
    for seed_idx in 0..seeds {
        let mut k = Kernel::default();
        let mut generator = Generator::new(derive_seed(0x6465_6c74, seed_idx));
        k.add_nat()?;
        let nat = k.constant("Nat", &[])?;
        let unary = k.pi(nat, nat)?;
        let var = k.exprs.bvar(0).ok_or(ArenaExhausted)?;
        let identity = k.lam(nat, var)?;
        let (two, three, five) = (k.lit(2)?, k.lit(3)?, k.lit(5)?);
        let regular = |height| Some(ReducibilityHint::Regular(height));
        let base = k.define("base", nat, five, regular(1))?;
        let wrapper = k.define("wrapper", nat, base, regular(2))?;
        let opaque = Some(ReducibilityHint::Opaque);
        let same = k.define("f_opaque_hint", unary, identity, opaque)?;
        let sealed = k.define("sealed", nat, five, None)?;
        let (left, right) = (k.apps(same, [wrapper])?, k.apps(same, [base])?);
        assert!(k.equal(wrapper, five)? && k.equal(left, right)?);
        assert!(!k.equal(sealed, five)?);
        let add = k.constant("Nat.add", &[])?;
        let sum = k.apps(add, [two, three])?;
        let marked = k.mdata(sum)?;
        assert_eq!(k.tc().whnf(marked)?, sum);
        let unknown = k.tc().infer_type(sum);
        assert!(matches!(unknown, Err(UnknownConst { .. })), "{unknown:?}");
        assert!(k.equal(marked, five)?);

        let succ = k.constant("Nat.succ", &[])?;
        let mut terms = vec![
            (five, (0_u32, 5_u32)),
            (base, (0, 5)),
            (wrapper, (0, 5)),
            (sealed, (1, 0)),
        ];
        for round in 0..ROUNDS_PER_SEED {
            let recent = terms.len().saturating_sub(6);
            let (term, (root, offset)) = generator.pick(terms.get(recent..).unwrap_or(&[]))?;
            let (value, meaning) = match generator.below(5) {
                0 => (k.apps(succ, [term])?, (root, offset.saturating_add(1))),
                1 => (k.mdata(term)?, (root, offset)),
                2 => {
                    let value = generator.below(4);
                    (k.lit(value)?, (0, value))
                }
                _ => (k.apps(same, [term])?, (root, offset)),
            };
            let height = generator.below(9);
            let hint = [opaque, regular(height), Some(ReducibilityHint::Abbrev)];
            let hint = if generator.below(6) == 0 {
                None
            } else {
                generator.pick(&hint)?
            };
            let name = k.define(&format!("d{round}"), nat, value, hint)?;
            let sealed = (round.saturating_add(2), 0);
            terms.push((name, if hint.is_none() { sealed } else { meaning }));
            let recent = terms.len().saturating_sub(8);
            let (other, expected) = generator.pick(terms.get(recent..).unwrap_or(&[]))?;
            for (side, side_meaning) in [(value, meaning), (name, terms.last().ok_or("term")?.1)] {
                let equal = side_meaning == expected;
                assert_eq!(k.equal(side, other)?, equal, "round {round}");
                count(&mut reached, usize::from(equal));
            }
            let marked = k.mdata(value)?;
            assert_eq!(k.tc().whnf(marked)?, k.tc().whnf(value)?);
        }
        executed_seeds = executed_seeds.saturating_add(1);
    }
    assert!(executed_seeds > 0 && executed_seeds == seeds);
    assert_reached(
        &reached,
        ROUNDS_PER_SEED.saturating_mul(2).saturating_mul(seeds),
        seeds,
    );
    Ok(())
}

#[test]
fn projections_reach_their_field_unless_it_leaks_from_a_proof() -> Result<()> {
    let seeds = seed_count(DEFAULT_SEEDS)?;
    let mut executed_seeds = 0_u32;
    let mut reached = [0; 4];
    let mut total = 0_u32;
    for seed_idx in 0..seeds {
        let mut k = Kernel::default();
        let mut generator = Generator::new(derive_seed(0x7072_6f6a, seed_idx));
        let [nat, bool_ty] = k.data()?;
        let prop = k.sort(0)?;
        let var = k.exprs.bvar(0).ok_or(ArenaExhausted)?;
        let under = k.exprs.bvar(1).ok_or(ArenaExhausted)?;
        let implies = k.pi(var, under)?;
        let truth = k.pi(prop, implies)?;
        let inner = k.lam(var, var)?;
        let proof = k.lam(prop, inner)?;
        let yes = k.constant("Bool.true", &[])?;
        let seven = k.lit(7)?;
        let data = [(nat, seven), (bool_ty, yes)];
        let originals = [
            ("Pair", false, data.to_vec()),
            ("Squash", true, vec![(nat, seven)]),
        ];
        for round in 0..ROUNDS_PER_SEED {
            let original = usize::try_from(round).ok().and_then(|n| originals.get(n));
            let (name, is_prop, fields) = if let Some((name, is_prop, fields)) = original {
                (String::from(*name), *is_prop, fields.clone())
            } else {
                let fields = (0..=generator.below(4))
                    .map(|_| {
                        let value = k.lit(generator.below(9))?;
                        generator.pick(&[(nat, value), (bool_ty, yes), (truth, proof)])
                    })
                    .collect::<Result<Vec<_>>>()?;
                (format!("S{round}"), generator.below(2) == 0, fields)
            };
            let tys: Vec<_> = fields.iter().map(|&(ty, _)| (ty, ty != truth)).collect();
            let ctor = k.structure(&name, is_prop, &tys)?;
            let mut value = k.apps(ctor, fields.iter().map(|&(_, value)| value))?;
            if original.is_none() && generator.below(2) == 0 {
                let ty = k.constant(&name, &[])?;
                let hints = Some(ReducibilityHint::Regular(1));
                value = k.define(&format!("{name}.value"), ty, value, hints)?;
            }
            let id = k.names.intern(&name).ok_or(ArenaExhausted)?;
            let mut expected = fields.iter().zip(&tys);
            for idx in 0..=u32::try_from(fields.len())? {
                let field_of = k.exprs.proj(id, idx, value).ok_or(ArenaExhausted)?;
                let (ty, reduced) = (k.tc().infer_type(field_of), k.tc().whnf(field_of));
                let refused = Err(InvalidProjection {
                    type_name: name.clone(),
                    idx,
                });
                let case = match expected.next() {
                    Some((_, &(_, true))) if is_prop => {
                        assert_eq!((ty, &reduced), (refused.clone(), &refused), "{name} {idx}");
                        0
                    }
                    Some((&(field_ty, field), _)) => {
                        assert_eq!((ty, reduced), (Ok(field_ty), Ok(field)), "{name} {idx}");
                        1
                    }
                    None => {
                        let stuck = if is_prop {
                            refused.clone()
                        } else {
                            Ok(field_of)
                        };
                        assert_eq!((ty, reduced), (refused, stuck), "{name} {idx}");
                        2
                    }
                };
                count(&mut reached, case);
                total = total.saturating_add(1);
            }
            if name != "Pair" {
                let pair = k.names.intern("Pair").ok_or(ArenaExhausted)?;
                let field_of = k.exprs.proj(pair, 0, value).ok_or(ArenaExhausted)?;
                let foreign = k.tc().infer_type(field_of);
                assert!(matches!(foreign, Err(InvalidProjection { idx: 0, .. })));
                assert_eq!(k.tc().whnf(field_of)?, field_of);
                count(&mut reached, 3);
                total = total.saturating_add(1);
            }
        }
        executed_seeds = executed_seeds.saturating_add(1);
    }
    assert!(executed_seeds > 0 && executed_seeds == seeds);
    assert_reached(&reached, total, seeds);
    Ok(())
}

#[test]
fn refusals_leave_the_checker_usable() -> Result<()> {
    let seeds = seed_count(DEFAULT_SEEDS)?;
    let mut executed_seeds = 0_u32;
    let limited = |max_steps, max_depth| Kernel {
        env: Environment::with_limits(
            AxiomPolicy::strict(),
            Limits {
                max_steps,
                max_depth,
                max_nodes: 64,
            },
        ),
        ..Kernel::default()
    };
    let redex = |k: &mut Kernel| -> Result<(ExprId, ExprId)> {
        let sort = k.sort(0)?;
        let var = k.exprs.bvar(0).ok_or(ArenaExhausted)?;
        let identity = k.lam(sort, var)?;
        Ok((k.apps(identity, [sort])?, sort))
    };
    for (steps, depth, tries, expected) in [
        (12, 1, 1, Some(DepthLimitExceeded)),
        (1, 10, 20, Some(StepLimitExceeded)),
        (0, 1, 20, Some(StepLimitExceeded)),
        (12, 10, 1, None),
    ] {
        let mut k = limited(steps, depth);
        let (app, sort) = redex(&mut k)?;
        let mut tc = k.tc();
        for _ in 0..tries {
            assert_eq!(tc.whnf(app), expected.clone().map_or(Ok(sort), Err));
            if steps == 0 {
                assert_eq!(tc.whnf_core(app, false), Err(StepLimitExceeded));
                assert_eq!(tc.infer_type(sort), Err(StepLimitExceeded));
                assert_eq!(tc.is_def_eq(app, sort), Err(StepLimitExceeded));
            }
        }
        if steps == 12 {
            assert!(tc.infer_type(sort).is_ok());
        }
    }

    let mut k = Kernel::default();
    k.add_nat()?;
    let nat = k.constant("Nat", &[])?;
    let squash = k.structure("Squash", true, &[(nat, true)])?;
    let seven = k.lit(7)?;
    let value = k.apps(squash, [seven])?;
    let id = k.names.intern("Squash").ok_or(ArenaExhausted)?;
    let leak = k.exprs.proj(id, 0, value).ok_or(ArenaExhausted)?;
    let (app, sort) = redex(&mut k)?;
    let vars = [0, 1].map(|idx| k.exprs.bvar(idx));
    let [Some(var), Some(other)] = vars else {
        return Err(ArenaExhausted.into());
    };
    let mut reached = [0; 5];
    for seed_idx in 0..seeds {
        let mut generator = Generator::new(derive_seed(0x6c65_616b, seed_idx));
        for _ in 0..ROUNDS_PER_SEED {
            let mut tc = k.tc();
            let query = generator.below(5);
            for _ in 0..600 {
                let refused = match query {
                    0 => tc.whnf(leak),
                    1 => tc.whnf_core(leak, generator.below(2) == 0),
                    2 => tc.infer_type(var),
                    3 => tc.is_def_eq(var, other).map(|_| var),
                    _ => tc.infer_type(app),
                };
                let expected = match query {
                    0 | 1 => matches!(refused, Err(InvalidProjection { idx: 0, .. })),
                    2 | 3 => matches!(refused, Err(LooseBVar { .. })),
                    _ => matches!(refused, Err(TypeMismatch { .. })),
                };
                assert!(expected, "{query}: {refused:?}");
            }
            assert_eq!(tc.whnf(app)?, sort);
            assert!(tc.is_def_eq(app, sort)?);
            count(&mut reached, query.try_into()?);
        }
        executed_seeds = executed_seeds.saturating_add(1);
    }
    assert!(executed_seeds > 0 && executed_seeds == seeds);
    assert_reached(&reached, ROUNDS_PER_SEED.saturating_mul(seeds), seeds);
    Ok(())
}

#[test]
fn quotients_need_their_canonical_types() -> Result<()> {
    let seeds = seed_count(DEFAULT_SEEDS)?;
    let mut executed_seeds = 0_u32;
    let (mut reached, mut refused) = ([0; 8], 0_u32);
    for seed_idx in 0..seeds {
        let mut generator = Generator::new(derive_seed(0x7175_6f74, seed_idx));
        for round in 0..ROUNDS_PER_SEED {
            let newer = round & 1 == 1;
            let mut k = Kernel::default();
            k.add_eq()?;
            k.env.set_v320(newer);
            let choices = [k.sort(0)?, k.sort(1)?, k.level("u")?.1];
            for (at, quotient) in k.quotients(newer)?.iter().enumerate() {
                let mut telescope = quotient.telescope.clone();
                let extra = k.var(generator.pick(&choices)?)?;
                let position = generator.below(u32::try_from(telescope.len())?.saturating_add(1));
                telescope.insert(position.try_into()?, extra);
                let padded = k.bind(&telescope, quotient.goal, false)?;
                let before = k.env.counts();
                for &ty in quotient.forged.iter().chain([&padded]) {
                    let decl = quotient.name.into();
                    assert_eq!(quotient.declare(&mut k, ty), Err(InvalidQuot { decl }));
                    assert!(!k.env.contains(quotient.name));
                    refused = refused.saturating_add(1);
                }
                assert_eq!(k.env.counts(), before);
                let first = quotient.valid.first().copied().ok_or("valid type")?;
                let ty = if round < 2 {
                    first
                } else {
                    generator.pick(&quotient.valid)?
                };
                assert_eq!(quotient.declare(&mut k, ty), Ok(()), "{}", quotient.name);
                assert!(k.env.contains(quotient.name));
                count(&mut reached, at.saturating_add(if newer { 4 } else { 0 }));
            }
            assert_eq!(k.env.counts().quots, 4);
        }
        executed_seeds = executed_seeds.saturating_add(1);
    }
    assert!(executed_seeds > 0 && executed_seeds == seeds);
    assert_reached(
        &reached,
        ROUNDS_PER_SEED.saturating_mul(4).saturating_mul(seeds),
        seeds,
    );
    assert_eq!(refused, seeds.saturating_mul(1_248));
    Ok(())
}

#[test]
fn answers_follow_replaced_local_bindings() -> Result<()> {
    let seeds = seed_count(DEFAULT_SEEDS)?;
    let mut executed_seeds = 0_u32;
    let mut k = Kernel::default();
    let sorts = (0..5).map(|n| k.sort(n)).collect::<Result<Vec<_>>>()?;
    let [prop, small, large, ..] = *sorts.as_slice() else {
        return Err("sorts".into());
    };
    let first = FVarId(0);
    let x = k.exprs.fvar(first).ok_or(ArenaExhausted)?;
    let mut tc = k.tc();
    let bind = |tc: &mut TypeChecker<'_>, ty, value: Option<ExprId>| {
        *tc.lctx_mut() = LocalContext::new();
        let lctx = tc.lctx_mut();
        let bound = match value {
            Some(value) => lctx.push_ldecl(NameId(0), ty, value, false),
            None => lctx.push_cdecl(NameId(0), ty, BinderInfo::Default),
        };
        assert_eq!(bound, Some(first));
    };
    bind(&mut tc, small, Some(prop));
    assert_eq!(tc.infer_type(x)?, small);
    assert_eq!(tc.whnf(x)?, prop);
    assert!(tc.is_def_eq(prop, x)?);
    bind(&mut tc, large, Some(small));
    assert!(!tc.is_def_eq(x, prop)?);
    assert_eq!(tc.whnf(x)?, small);
    assert_eq!(tc.infer_type(x)?, large);
    tc.lctx_mut().truncate(0);
    assert_eq!(tc.infer_type(x), Err(UnknownFVar { fvar: first }));

    let ask = |tc: &mut TypeChecker<'_>, query, (ty, value): (ExprId, Option<ExprId>)| {
        let reduced = value.unwrap_or(x);
        match query {
            0 => assert_eq!(tc.infer_type(x), Ok(ty)),
            1 => assert_eq!(tc.whnf(x), Ok(reduced)),
            2 => assert_eq!(tc.whnf_core(x, true), Ok(reduced)),
            3 => assert_eq!(tc.whnf_core(x, false), Ok(reduced)),
            4 => assert_eq!(tc.is_prop(x), Ok(ty == prop)),
            _ => {
                for &sort in &sorts {
                    assert_eq!(tc.is_def_eq(x, sort), Ok(reduced == sort));
                }
            }
        }
    };
    let mut bindings = Vec::new();
    for pair in sorts.windows(2) {
        let &[value, ty] = pair else {
            return Err("pair of sorts".into());
        };
        bindings.extend([(ty, Some(value)), (value, None)]);
    }
    for query in 0..6 {
        for &(ty, value) in &bindings {
            for &(next_ty, next) in &bindings {
                bind(&mut tc, ty, value);
                ask(&mut tc, query, (ty, value));
                bind(&mut tc, next_ty, next);
                ask(&mut tc, query, (next_ty, next));
            }
        }
    }
    let mut reached = [0; 6];
    for seed_idx in 0..seeds {
        let mut generator = Generator::new(derive_seed(0x6361_6368, seed_idx));
        for _ in 0..ROUNDS_PER_SEED {
            let (ty, value) = generator.pick(&bindings)?;
            bind(&mut tc, ty, value);
            for _ in 0..4 {
                let query = generator.below(6);
                ask(&mut tc, query, (ty, value));
                count(&mut reached, query.try_into()?);
            }
        }
        executed_seeds = executed_seeds.saturating_add(1);
    }
    assert!(executed_seeds > 0 && executed_seeds == seeds);
    assert_reached(
        &reached,
        ROUNDS_PER_SEED.saturating_mul(4).saturating_mul(seeds),
        seeds,
    );
    Ok(())
}

#[derive(Clone, Copy, Eq, PartialEq)]
enum Members {
    Proof,
    One,
    Many,
}

impl Kernel {
    fn record(
        &mut self,
        name: &str,
        prop: bool,
        ctors: Vec<Vec<ExprId>>,
        eta: bool,
    ) -> Result<ExprId> {
        let nullary = matches!(ctors.as_slice(), [fields] if fields.is_empty());
        let single = ctors.len() == 1;
        let ctors = ctors.into_iter().enumerate().map(|(at, tys)| {
            let fields = tys.into_iter().map(|ty| Field {
                ty,
                index: false,
                recursive: None,
            });
            (format!("{name}.mk{at}"), fields.collect())
        });
        let ctors = ctors.collect();
        let mut block = self.block(name, prop, ctors)?;
        if self.env.is_v320()
            && let Some(Declaration::Inductive { flags, .. }) = block.first_mut()
        {
            *flags = InductiveFlags::V320 {
                is_impredicative: false,
                is_k: prop && nullary,
                has_projections: single,
                has_eta: eta,
                has_large_elim: true,
            };
        }
        self.check(block)?;
        self.constant(name, &[])
    }

    fn truth(&mut self) -> Result<(ExprId, ExprId)> {
        let prop = self.sort(0)?;
        let proposition = self.var(prop)?;
        let proof = self.var(proposition.term)?;
        let ty = self.bind(&[proposition, proof], proposition.term, false)?;
        Ok((ty, self.bind(&[proposition, proof], proof.term, true)?))
    }

    fn projection(&mut self, name: &str, idx: u32, value: ExprId) -> Result<ExprId> {
        let id = self.names.intern(name).ok_or(ArenaExhausted)?;
        Ok(self.exprs.proj(id, idx, value).ok_or(ArenaExhausted)?)
    }
}

#[test]
fn members_are_equal_exactly_in_types_with_one_value() -> Result<()> {
    let seeds = seed_count(DEFAULT_SEEDS)?;
    let mut executed_seeds = 0_u32;
    let rounds = ROUNDS_PER_SEED.saturating_mul(2);
    let mut reached = [0; 6];
    for (seed_idx, newer) in (0..seeds).flat_map(|seed| [(seed, true), (seed, false)]) {
        let mut k = Kernel::default();
        let mut generator = Generator::new(derive_seed(0x756e_6974, seed_idx));

        k.env.set_v320(newer);
        let (truth, _) = k.truth()?;
        let two = k.record("Two", false, vec![vec![], vec![]], false)?;
        let mut pool = vec![(truth, Members::Proof), (two, Members::Many)];
        for round in 0..rounds {
            let recent = pool.len().saturating_sub(5);
            let recent = [pool.get(..2), pool.get(recent..)].map(Option::unwrap_or_default);
            let near = recent.concat();
            let entry = if generator.below(3) == 0 {
                let ((domain, _), (target, members)) =
                    (generator.pick(&near)?, generator.pick(&near)?);
                let members = match members {
                    Members::One if !newer => Members::Many,
                    members => members,
                };
                (k.pi(domain, target)?, members)
            } else {
                let count = generator.below(4);
                let fields = (0..count).map(|_| generator.pick(&near));
                let fields = fields.collect::<Result<Vec<_>>>()?;
                let eta = newer && generator.below(4) > 0;
                let single = fields.iter().all(|&(_, members)| members != Members::Many);
                let one = if newer {
                    eta && single
                } else {
                    fields.is_empty()
                };
                let tys = fields.iter().map(|&(ty, _)| ty).collect();
                let ty = k.record(&format!("R{round}"), false, vec![tys], eta)?;
                (ty, if one { Members::One } else { Members::Many })
            };
            pool.push(entry);
            let (ty, members) = entry;
            let vars = [k.var(ty)?, k.var(ty)?];
            let [first, second] = vars;
            let first = k.bind(&vars, first.term, true)?;
            let second = k.bind(&vars, second.term, true)?;
            assert_eq!(k.equal(first, second)?, members != Members::Many, "{round}");
            let (foreign, _) = generator.pick(&near)?;
            let vars = [k.var(ty)?, k.var(foreign)?];
            let [first, second] = vars;
            let first = k.bind(&vars, first.term, true)?;
            let second = k.bind(&vars, second.term, true)?;
            let same = foreign == ty && members != Members::Many;
            assert_eq!(k.equal(first, second)?, same, "{round}");
            let case = match members {
                Members::Proof => 0,
                Members::One => 1,
                Members::Many => 2,
            };
            count(
                &mut reached,
                if newer {
                    case
                } else {
                    3_usize.saturating_add(case)
                },
            );
        }
        executed_seeds = executed_seeds.saturating_add(u32::from(newer));
    }
    assert!(executed_seeds > 0 && executed_seeds == seeds);
    assert_reached(
        &reached,
        rounds.saturating_mul(2).saturating_mul(seeds),
        seeds,
    );
    Ok(())
}

#[test]
fn partial_constructors_and_recursors_expand_only_with_eta() -> Result<()> {
    let seeds = seed_count(DEFAULT_SEEDS)?;
    let mut executed_seeds = 0_u32;
    let mut reached = [0; 6];
    for (seed_idx, newer) in (0..seeds).flat_map(|seed| [(seed, true), (seed, false)]) {
        let mut k = Kernel::default();
        let mut generator = Generator::new(derive_seed(0x7061_7274, seed_idx));

        k.env.set_v320(newer);
        let (truth, proof) = k.truth()?;
        let two = k.record("Two", false, vec![vec![], vec![]], false)?;
        let one = k.levels.succ(k.levels.zero()).ok_or(ArenaExhausted)?;
        for round in 0..ROUNDS_PER_SEED {
            let eta = newer && generator.below(3) > 0;
            let honest = generator.below(3) > 0;
            let (name, wide) = (
                format!("S{round}"),
                1_u32.saturating_add(generator.below(3)),
            );
            let prop = generator.below(4) == 0;
            let mut fields = vec![two; if prop { 0 } else { usize::try_from(wide)? }];
            if !prop {
                fields.push(truth);
            }
            let ty = k.record(&name, prop, vec![fields.clone()], eta && !prop)?;
            let ctor = k.constant(&format!("{name}.mk0"), &[])?;
            let expands = if prop { newer } else { eta };
            let (left, right, case) = if !prop && generator.below(2) == 0 {
                let function_ty = k.pi(truth, ty)?;
                let vars = [k.var(function_ty)?, k.var(function_ty)?];
                let [function, stranger] = vars;
                let source = if honest { function } else { stranger };
                let source = k.apps(source.term, [proof])?;
                let mut partial = ctor;
                for idx in 0..wide {
                    let field = k.projection(&name, idx, source)?;
                    partial = k.apps(partial, [field])?;
                }
                let partial = k.bind(&vars, partial, true)?;
                (partial, k.bind(&vars, function.term, true)?, 0)
            } else {
                let function_ty = k.pi(ty, two)?;
                let vars = [k.var(function_ty)?, k.var(function_ty)?];
                let [function, stranger] = vars;
                let source = if honest { function } else { stranger };
                let members = fields.iter().map(|&field| k.var(field));
                let members = members.collect::<Result<Vec<_>>>()?;
                let value = k.apps(ctor, members.iter().map(|member| member.term))?;
                let value = k.apps(source.term, [value])?;
                let minor = k.bind(&members, value, true)?;
                let motive = k.lam(ty, two)?;
                let recursor = k.constant(&format!("{name}.rec"), &[one])?;
                let partial = k.apps(recursor, [motive, minor])?;
                let partial = k.bind(&vars, partial, true)?;
                (partial, k.bind(&vars, function.term, true)?, 3)
            };
            let expected = expands && honest;
            assert_eq!(k.equal(left, right)?, expected, "round {round}");
            let reason = match (expected, honest) {
                (true, _) => 0,
                (false, true) => 1,
                (false, false) => 2,
            };
            count(&mut reached, usize::saturating_add(case, reason));
        }
        executed_seeds = executed_seeds.saturating_add(u32::from(newer));
    }
    assert!(executed_seeds > 0 && executed_seeds == seeds);
    assert_reached(
        &reached,
        ROUNDS_PER_SEED.saturating_mul(2).saturating_mul(seeds),
        seeds,
    );
    Ok(())
}

#[test]
fn cheap_orders_answer_within_a_tight_budget() -> Result<()> {
    const DEPTH: u32 = 200;
    let seeds = seed_count(DEFAULT_SEEDS)?;
    let mut executed_seeds = 0_u32;
    let mut reached = [0; 8];
    let per_seed = ROUNDS_PER_SEED >> 1;
    for seed_idx in 0..seeds {
        let limits = Limits {
            max_steps: 1_200,
            ..Limits::DEFAULT
        };
        let mut k = Kernel {
            env: Environment::with_limits(AxiomPolicy::strict(), limits),
            ..Kernel::default()
        };
        let mut generator = Generator::new(derive_seed(0x6c61_7a79, seed_idx));
        let two = k.record("Two", false, vec![vec![], vec![]], false)?;
        let unary = k.pi(two, two)?;
        k.record("Pair", false, vec![vec![two, two]], false)?;
        k.record("Holder", false, vec![vec![unary]], false)?;
        let regular = |height| Some(ReducibilityHint::Regular(height));
        let mut traps = Vec::new();
        for at in 0..2 {
            let mut trap = k.constant(&format!("Two.mk{at}"), &[])?;
            for height in 0..DEPTH {
                let name = format!("trap{at}_{height}");
                trap = k.define(&name, two, trap, regular(height.saturating_add(20)))?;
            }
            traps.push(trap);
        }
        let zero = k.constant("Two.mk0", &[])?;
        let bound = k.exprs.bvar(0).ok_or(ArenaExhausted)?;
        let (drop, keep) = (k.lam(two, zero)?, k.lam(two, bound)?);
        let drop = k.define("drop", unary, drop, regular(1))?;
        let keep = k.define("keep", unary, keep, regular(1))?;
        let pair = k.constant("Pair", &[])?;
        let packed = k.pi(two, pair)?;
        let maker = k.constant("Pair.mk0", &[])?;
        let body = k.apps(maker, [zero, bound])?;
        let body = k.lam(two, body)?;
        let makers = [
            k.define("left", packed, body, regular(1))?,
            k.define("right", packed, body, regular(1))?,
        ];
        let holder = k.constant("Holder", &[])?;
        let hold = k.constant("Holder.mk0", &[])?;
        let stuck = k.apps(hold, [keep])?;
        let stuck = k.define("stuck", holder, stuck, None)?;
        let alias = k.define("alias", holder, stuck, regular(1))?;
        for round in 0..per_seed {
            let ((0, &[a, b]) | (_, &[b, a])) = (generator.below(2), traps.as_slice()) else {
                return Err("two traps".into());
            };
            let honest = round & 4 == 0;
            let kind = round & 3;
            let (left, right) = match kind {
                0 => {
                    let head = if honest { drop } else { keep };
                    (k.apps(head, [a])?, k.apps(head, [b])?)
                }
                1 => {
                    let idx = u32::from(!honest);
                    let left = k.apps(makers[0], [a])?;
                    let right = k.apps(makers[1], [b])?;
                    (
                        k.projection("Pair", idx, left)?,
                        k.projection("Pair", idx, right)?,
                    )
                }
                2 => {
                    let left = k.projection("Holder", 0, stuck)?;
                    let right = k.projection("Holder", 0, alias)?;
                    let other = if honest { a } else { b };
                    (k.apps(left, [a])?, k.apps(right, [other])?)
                }
                _ => (k.apps(keep, [a])?, if honest { a } else { b }),
            };
            for (left, right) in [(left, right), (right, left)] {
                let answer = k.tc().is_def_eq(left, right);
                if honest {
                    assert_eq!(answer, Ok(true), "kind {kind}");
                } else {
                    assert_ne!(answer, Ok(true), "kind {kind}");
                }
            }
            let case = kind.saturating_mul(2).saturating_add(u32::from(honest));
            count(&mut reached, usize::try_from(case)?);
        }
        executed_seeds = executed_seeds.saturating_add(1);
    }
    assert!(executed_seeds > 0 && executed_seeds == seeds);
    assert_reached(&reached, per_seed.saturating_mul(seeds), seeds);
    Ok(())
}

#[test]
fn nested_redexes_substitute_once_and_in_order() -> Result<()> {
    let seeds = seed_count(DEFAULT_SEEDS)?;
    let mut executed_seeds = 0_u32;
    for seed_idx in 0..seeds {
        let mut k = Kernel::default();
        let mut generator = Generator::new(derive_seed(0x6265_7461, seed_idx));
        let ty = k.sort(1)?;
        let head = k.var(ty)?.term;
        for _ in 0..4 {
            let size = 32_u32.saturating_add(generator.below(96));
            let mut values = Vec::new();
            let mut args = Vec::new();
            for bound in 0..size {
                if bound == 0 || generator.below(2) == 0 {
                    let value = k.var(ty)?.term;
                    values.push(value);
                    args.push(value);
                } else {
                    let back = generator.below(bound);
                    let at = bound.saturating_sub(1).saturating_sub(back);
                    let known = *values.get(usize::try_from(at)?).ok_or("value")?;
                    let local = k.exprs.bvar(back).ok_or(ArenaExhausted)?;
                    values.push(k.apps(head, [known])?);
                    args.push(k.apps(head, [local])?);
                }
            }
            let mut term = head;
            for idx in (0..size).rev() {
                let local = k.exprs.bvar(idx).ok_or(ArenaExhausted)?;
                term = k.apps(term, [local])?;
            }
            for &arg in args.iter().rev() {
                let lambda = k.lam(ty, term)?;
                term = k.apps(lambda, [arg])?;
            }
            let expected = k.apps(head, values)?;
            let before = k.exprs.len();
            assert_eq!(k.tc().whnf(term)?, expected);
            let made = k.exprs.len().saturating_sub(before);
            assert!(
                made <= usize::try_from(size)?.saturating_mul(4),
                "{made}/{size}"
            );
        }
        executed_seeds = executed_seeds.saturating_add(1);
    }
    assert!(executed_seeds > 0 && executed_seeds == seeds);
    Ok(())
}

#[test]
fn successors_by_name_alone_keep_their_universes_apart() -> Result<()> {
    let seeds = seed_count(DEFAULT_SEEDS)?;
    let mut executed_seeds = 0_u32;
    let mut reached = [0; 3];
    for seed_idx in 0..seeds {
        let mut k = Kernel {
            env: Environment::new(AxiomPolicy::custom(["A", "a", "b", "Nat.succ"])),
            ..Kernel::default()
        };
        let mut generator = Generator::new(derive_seed(0x7375_6363, seed_idx));
        let sort = k.sort(1)?;
        let carrier = k.axiom("A", sort)?;
        let args = [k.axiom("a", carrier)?, k.axiom("b", carrier)?];
        let unary = k.pi(carrier, carrier)?;
        k.insert(Declaration::Axiom {
            header: DeclarationHeader {
                level_params: vec!["u".into()],
                ..header("Nat.succ", unary)
            },
            is_unsafe: false,
        })?;
        let mut levels = vec![(k.levels.zero(), 0_u32)];
        for height in 1..4 {
            let (below, _) = *levels.last().ok_or("level")?;
            levels.push((k.levels.succ(below).ok_or(ArenaExhausted)?, height));
        }
        for _ in 0..ROUNDS_PER_SEED {
            let mut side = || -> Result<_> {
                let ((level, height), (other, floor)) =
                    (generator.pick(&levels)?, generator.pick(&levels)?);
                let level = k.levels.max(level, other).ok_or(ArenaExhausted)?;
                let arg = generator.pick(&args)?;
                let head = k.constant("Nat.succ", &[level])?;
                Ok((k.apps(head, [arg])?, height.max(floor), arg))
            };
            let (left, right) = (side()?, side()?);
            let case = match (left.1 == right.1, left.2 == right.2) {
                (true, true) => 0,
                (false, true) => 1,
                (_, false) => 2,
            };
            assert_eq!(k.equal(left.0, right.0)?, case == 0);
            count(&mut reached, case);
        }
        executed_seeds = executed_seeds.saturating_add(1);
    }
    assert!(executed_seeds > 0 && executed_seeds == seeds);
    assert_reached(&reached, ROUNDS_PER_SEED.saturating_mul(seeds), seeds);
    Ok(())
}
