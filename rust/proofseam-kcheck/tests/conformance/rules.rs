use proofseam_kcheck_core::check::KernelError::{
    self, ArenaExhausted, DepthLimitExceeded, InvalidProjection, LooseBVar, StepLimitExceeded,
    TypeMismatch, UndeclaredLevelParam, UnknownConst,
};
use proofseam_kcheck_core::check::{TypeChecker, check_and_insert_decl};
use proofseam_kcheck_core::env::{
    Declaration, DeclarationHeader, Environment, ReducibilityHint, Safety,
};
use proofseam_kcheck_core::expr::{BinderInfo, ExprId};
use proofseam_kcheck_core::level::{LevelId, NameId};
use proofseam_kcheck_core::limits::Limits;
use proofseam_kcheck_core::nat::Nat;
use proofseam_kcheck_core::policy::AxiomPolicy;

use super::{Field, Generator, Kernel, Result, header};

const ROUNDS: u32 = 400;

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
        check_and_insert_decl(
            &mut self.env,
            &mut self.names,
            &mut self.levels,
            &mut self.exprs,
            decl,
        )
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

fn assert_reached(reached: &[u32], total: u32) {
    assert!(
        reached.iter().all(|&n| n >= 20),
        "rarely reached: {reached:?}"
    );
    assert_eq!(reached.iter().sum::<u32>(), total);
}

#[test]
fn values_use_declared_levels_and_honest_annotations() -> Result<()> {
    let mut k = Kernel::default();
    let mut generator = Generator(0x6c65_7631);
    let (prop, type0) = (k.sort(0)?, k.sort(1)?);
    let mut param = |name| -> Result<LevelId> {
        let id = k.names.intern(name).ok_or(ArenaExhausted)?;
        Ok(k.levels.param(id).ok_or(ArenaExhausted)?)
    };
    let (u, v) = (param("u")?, param("v")?);
    let undeclared = |decl: &str| Err(UndeclaredLevelParam { decl: decl.into() });
    let sort_u = k.exprs.sort(u).ok_or(ArenaExhausted)?;
    let original = value_decl(
        header("undeclared_u", type0),
        sort_u,
        Some(ReducibilityHint::Abbrev),
    );
    assert_eq!(k.insert(original), undeclared("undeclared_u"));
    let mut reached = [0; 3];
    for round in 0..ROUNDS {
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
        let value = if generator.below(2) == 0 {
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
        let hints = generator.pick(&[None, Some(ReducibilityHint::Abbrev)])?;
        let actual = k.insert(value_decl(header, value, hints));
        if uses_v && !declares_v {
            assert_eq!(actual, undeclared(&name));
            count(&mut reached, 0);
        } else if honest {
            assert_eq!(actual, Ok(()));
            count(&mut reached, 1);
        } else {
            assert!(matches!(actual, Err(TypeMismatch { .. })), "{actual:?}");
            count(&mut reached, 2);
        }
    }
    assert_reached(&reached, ROUNDS);
    Ok(())
}

#[test]
fn eta_and_proof_irrelevance_compare_types() -> Result<()> {
    let mut k = Kernel {
        env: Environment::new(AxiomPolicy::custom([
            "P", "p1", "p2", "Q", "q1", "q2", "f", "g",
        ])),
        ..Kernel::default()
    };
    let mut generator = Generator(0x6574_6131);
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
    let mut reached = [0; 4];
    for _ in 0..ROUNDS {
        let (left, right) = (generator.pick(&heads)?, generator.pick(&heads)?);
        let mut expanded = left;
        for _ in 0..generator.below(3) {
            expanded = expand(&mut k, expanded, nat)?;
        }
        let honest = generator.below(3) > 0;
        expanded = expand(&mut k, expanded, if honest { nat } else { bool_ty })?;
        let same = left == right && honest;
        assert_eq!(k.equal(expanded, right)?, same);
        count(&mut reached, usize::from(same));
        let (one, other) = (generator.pick(&proofs)?, generator.pick(&proofs)?);
        assert_eq!(k.equal(one.0, other.0)?, one.1 == other.1);
        count(&mut reached, if one.1 == other.1 { 2 } else { 3 });
    }
    assert_reached(&reached, ROUNDS.saturating_mul(2));
    Ok(())
}

#[test]
fn definitions_unfold_and_opaques_do_not() -> Result<()> {
    let mut k = Kernel::default();
    let mut generator = Generator(0x6465_6c74);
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
    let mut reached = [0; 2];
    for round in 0..ROUNDS {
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
    assert_reached(&reached, ROUNDS.saturating_mul(2));
    Ok(())
}

#[test]
fn projections_reach_their_field_unless_it_leaks_from_a_proof() -> Result<()> {
    let mut k = Kernel::default();
    let mut generator = Generator(0x7072_6f6a);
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
    let mut reached = [0; 4];
    let mut total = 0_u32;
    for round in 0..ROUNDS {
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
        if generator.below(2) == 0 {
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
    assert_reached(&reached, total);
    Ok(())
}

#[test]
fn refusals_leave_the_checker_usable() -> Result<()> {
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
        (12, 10, 1, None),
    ] {
        let mut k = limited(steps, depth);
        let (app, sort) = redex(&mut k)?;
        let mut tc = k.tc();
        for _ in 0..tries {
            assert_eq!(tc.whnf(app), expected.clone().map_or(Ok(sort), Err));
        }
        if steps == 12 {
            assert!(tc.infer_type(sort).is_ok());
        }
    }

    let mut generator = Generator(0x6c65_616b);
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
    for _ in 0..ROUNDS {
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
    assert_reached(&reached, ROUNDS);
    Ok(())
}
