use proofseam_kcheck_core::check::KernelError::{
    ArenaExhausted, DepthLimitExceeded, InvalidProjection, LooseBVar, StepLimitExceeded,
    TypeMismatch, UnknownConst,
};
use proofseam_kcheck_core::env::{Environment, ReducibilityHint};
use proofseam_kcheck_core::expr::ExprId;
use proofseam_kcheck_core::limits::Limits;
use proofseam_kcheck_core::policy::AxiomPolicy;

use crate::{DEFAULT_SEEDS, Generator, Kernel, Result, derive_seed, seed_count};

use super::helpers::{ROUNDS_PER_SEED, assert_reached, count};

pub(crate) fn eta_and_proof_irrelevance_compare_types() -> Result<()> {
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

pub(crate) fn definitions_unfold_and_opaques_do_not() -> Result<()> {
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

pub(crate) fn projections_reach_their_field_unless_it_leaks_from_a_proof() -> Result<()> {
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

pub(crate) fn refusals_leave_the_checker_usable() -> Result<()> {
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
