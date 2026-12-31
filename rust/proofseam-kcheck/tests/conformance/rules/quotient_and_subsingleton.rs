use proofseam_kcheck_core::check::KernelError::{ArenaExhausted, InvalidQuot, UnknownFVar};
use proofseam_kcheck_core::check::TypeChecker;
use proofseam_kcheck_core::env::{Declaration, InductiveFlags};
use proofseam_kcheck_core::expr::{BinderInfo, ExprId, FVarId, Proof};
use proofseam_kcheck_core::level::NameId;
use proofseam_kcheck_core::subst::LocalContext;

use crate::{DEFAULT_SEEDS, Field, Generator, Kernel, Result, derive_seed, seed_count};

use super::helpers::{ROUNDS_PER_SEED, assert_reached, count};

pub(crate) fn quotients_need_their_canonical_types() -> Result<()> {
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

pub(crate) fn answers_follow_replaced_local_bindings() -> Result<()> {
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
pub(crate) enum Members {
    Proof,
    One,
    Many,
}

impl Kernel {
    pub(crate) fn record(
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

    pub(crate) fn truth(&mut self) -> Result<(ExprId, ExprId)> {
        let prop = self.sort(0)?;
        let proposition = self.var(prop)?;
        let proof = self.var(proposition.term)?;
        let ty = self.bind(&[proposition, proof], proposition.term, false)?;
        Ok((ty, self.bind(&[proposition, proof], proof.term, true)?))
    }

    pub(crate) fn projection(&mut self, name: &str, idx: u32, value: ExprId) -> Result<ExprId> {
        let id = self.names.intern(name).ok_or(ArenaExhausted)?;
        Ok(self.exprs.proj(id, idx, value).ok_or(ArenaExhausted)?)
    }
}

pub(crate) fn members_are_equal_exactly_in_types_with_one_value() -> Result<()> {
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
