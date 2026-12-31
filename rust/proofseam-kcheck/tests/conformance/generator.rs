use std::cmp::Ordering;
use std::hash::{BuildHasher, BuildHasherDefault, DefaultHasher};

use proofseam_kcheck_core::check::{KernelError, KernelError::ArenaExhausted, TypeChecker};
use proofseam_kcheck_core::env::Environment;
use proofseam_kcheck_core::expr::{BinderInfo, ExprArena, FVarId};
use proofseam_kcheck_core::level::{LevelArena, LevelId, NameId};
use proofseam_kcheck_core::limits::Limits;
use proofseam_kcheck_core::nat::{Nat, NatOp};
use proofseam_kcheck_core::policy::AxiomPolicy;
use proofseam_kcheck_core::subst::{abstract1, instantiate};

use super::{
    DEFAULT_SEEDS, Kernel, Result, Xorshift32, assert_never_stalls, derive_seed, seed_count,
};

pub(crate) struct Generator(pub(crate) Xorshift32);

impl Generator {
    pub(crate) const fn new(seed: u32) -> Self {
        Self(Xorshift32::new(seed))
    }

    pub(crate) const fn next(&mut self) -> u32 {
        self.0.next()
    }

    pub(crate) fn param_guarded_level(
        &mut self,
        l: &mut LevelArena,
        depth: u32,
    ) -> Result<LevelId> {
        let choice = self.next();
        if depth == 0 {
            return Ok(l
                .param(NameId(1_u32.wrapping_add(choice & 3)))
                .ok_or(ArenaExhausted)?);
        }
        let d = depth.saturating_sub(1);
        let x = self.param_guarded_level(l, d)?;
        let node = match choice & 3 {
            0 => l.succ(x),
            1 => {
                let y = self.param_guarded_level(l, d)?;
                l.max(x, y)
            }
            2 => {
                let guard = l
                    .param(NameId(5_u32.wrapping_add(self.next() & 3)))
                    .ok_or(ArenaExhausted)?;
                l.imax(x, guard)
            }
            _ => l.imax(x, l.zero()),
        };
        Ok(node.ok_or(ArenaExhausted)?)
    }

    pub(crate) fn equivalence(&mut self) -> Result<()> {
        let mut levels = LevelArena::new();
        let param = NameId(1);
        let variable = levels.param(param).ok_or(ArenaExhausted)?;
        let term = self.param_guarded_level(&mut levels, 4)?;
        let replacement = self.param_guarded_level(&mut levels, 3)?;
        let a = levels.max(variable, term).ok_or(ArenaExhausted)?;
        let b = levels.max(term, variable).ok_or(ArenaExhausted)?;
        let c = levels.max(b, variable).ok_or(ArenaExhausted)?;
        let higher = levels.succ(a).ok_or(ArenaExhausted)?;
        assert!(levels.is_equiv(a, a));
        assert!(levels.is_equiv(a, b) && levels.is_equiv(b, a));
        assert!(levels.is_equiv(b, c) && levels.is_equiv(a, c));
        assert!(!levels.is_equiv(a, higher) && !levels.is_equiv(higher, a));
        assert_eq!(
            levels.is_equiv(term, replacement),
            levels.is_equiv(replacement, term)
        );
        let mut substitute = |id| {
            levels
                .subst_params(id, &[param], &[replacement])
                .ok_or(ArenaExhausted)
        };
        let left = substitute(a)?;
        let right = substitute(c)?;
        let inner = substitute(term)?;
        let rebuilt = levels.max(replacement, inner).ok_or(ArenaExhausted)?;
        assert!(levels.is_equiv(left, right));
        assert!(levels.is_equiv(left, rebuilt));

        let guard = levels.max(term, replacement).ok_or(ArenaExhausted)?;
        let compound = levels.imax(variable, guard).ok_or(ArenaExhausted)?;
        let succ_term = levels.succ(term).ok_or(ArenaExhausted)?;
        let succ_var = levels.succ(variable).ok_or(ArenaExhausted)?;
        let distributed = levels.max(succ_term, succ_var).ok_or(ArenaExhausted)?;
        assert!(levels.is_equiv(higher, distributed));
        let args = [compound, replacement];
        let params = [param, NameId(2)];
        let lhs = levels
            .subst_params(higher, &params, &args)
            .ok_or(ArenaExhausted)?;
        let rhs = levels
            .subst_params(distributed, &params, &args)
            .ok_or(ArenaExhausted)?;
        assert!(levels.is_equiv(lhs, rhs));
        Ok(())
    }

    pub(crate) fn round_trip(&mut self) -> Result<()> {
        let mut e = ExprArena::new();
        let id = FVarId(self.next());
        let fv = e.fvar(id).ok_or(ArenaExhausted)?;
        let other = e.fvar(FVarId(id.0.wrapping_add(1))).ok_or(ArenaExhausted)?;
        let mut term = e.app(fv, other).ok_or(ArenaExhausted)?;
        for _ in 0..6 {
            let b = e.bvar(self.next() & 63).ok_or(ArenaExhausted)?;
            term = match self.next() & 3 {
                0 => e.app(term, b),
                1 => e.lam(NameId(0), b, term, BinderInfo::Default),
                2 => e.forall(NameId(0), b, term, BinderInfo::Default),
                _ => e.let_expr(NameId(0), b, fv, term, false),
            }
            .ok_or(ArenaExhausted)?;
        }
        let closed = abstract1(&mut e, term, id)?;
        assert_ne!(term, closed);
        assert_eq!(instantiate(&mut e, closed, &[fv])?, term);
        Ok(())
    }

    pub(crate) fn scaling(&mut self, k: &mut Kernel) -> Result<()> {
        let limbs = (0..self.next() & 3)
            .map(|_| u64::from(self.next()) << 32 | u64::from(self.next()))
            .collect();
        let a = Nat::from_limbs(limbs);
        let count = u64::from(self.next() & 255);
        let mut power = Nat::ONE;
        for _ in 0..count {
            power = power.add(&power);
        }
        let exponent = count & 7;
        let mut raised = Nat::ONE;
        for _ in 0..exponent {
            raised = raised.mul(&a);
        }
        for (name, right, expected) in [
            ("Nat.shiftLeft", count, a.mul(&power)),
            ("Nat.shiftRight", count, a.div_rem(&power).0),
            ("Nat.pow", exponent, raised),
        ] {
            let head = k.constant(name, &[])?;
            let mut literal = |n| k.exprs.nat_lit(n).ok_or(ArenaExhausted);
            let wrong = literal(expected.succ())?;
            let expected = literal(expected)?;
            let args = [literal(a.clone())?, literal(Nat::from_u64(right))?];
            let call = k.apps(head, args)?;
            for (value, verdict) in [(expected, true), (wrong, false)] {
                let mut tc = TypeChecker::new(&k.env, &mut k.names, &mut k.levels, &mut k.exprs);
                assert_eq!(tc.is_def_eq(call, value)?, verdict, "{name} {a:?} {right}");
            }
        }
        Ok(())
    }

    pub(crate) fn wide(&mut self, limbs: u32) -> Nat {
        let count = self.next().checked_rem(limbs).unwrap_or(0);
        let limbs = (0..count).map(|_| match self.next() & 3 {
            0 => 0,
            1 => u64::MAX,
            _ => u64::from(self.next()) << 32 | u64::from(self.next()),
        });
        Nat::from_limbs(limbs.collect())
    }

    pub(crate) fn division(&mut self) {
        for (a, b) in [
            (self.wide(9), self.wide(6)),
            (Nat::from_u64(10), Nat::from_limbs(vec![2, 0])),
        ] {
            let (quotient, remainder) = a.div_rem(&b);
            assert_eq!(quotient.mul(&b).add(&remainder), a);
            if b.is_zero() {
                assert_eq!(quotient, Nat::ZERO);
            } else {
                assert!(remainder < b);
            }
            for nat in [a, b] {
                let zeros = usize::try_from(self.next() & 3);
                let mut limbs = nat.as_limbs().to_vec();
                limbs.resize(limbs.len().saturating_add(zeros.unwrap_or(1)), 0);
                let padded = Nat::from_limbs(limbs);
                let hash = |nat: &Nat| BuildHasherDefault::<DefaultHasher>::default().hash_one(nat);
                assert_eq!(padded, nat);
                assert_eq!(padded.cmp(&nat), Ordering::Equal);
                assert_eq!(hash(&padded), hash(&nat));
            }
        }
    }

    pub(crate) fn logarithm(&mut self) {
        let bits = usize::try_from(self.next() % 400).unwrap_or(0);
        let power = Nat::ONE.shl(bits);
        assert_eq!(power.exact_log2(), Some(bits));
        let other = self.wide(6);
        let ones: u32 = other.as_limbs().iter().map(|limb| limb.count_ones()).sum();
        assert_eq!(other.exact_log2().is_some(), ones == 1);
        assert_eq!(power.add(&Nat::ONE).exact_log2().is_some(), bits == 0);
    }

    pub(crate) fn monotonicity(&mut self) {
        let base = match self.next() & 3 {
            0 => AxiomPolicy::strict(),
            1 => AxiomPolicy::standard(),
            _ => AxiomPolicy::custom(["propext", "Local"]),
        };
        let x = format!("A{}", self.next());
        let y = format!("B{}", self.next());
        let middle = base.with_allowed(&x);
        let broad = middle.with_allowed(&y);
        assert!(base.allows_subset_of(&middle) && middle.allows_subset_of(&broad));
        assert!(base.allows_subset_of(&broad) && !broad.allows_subset_of(&middle));
        assert!(!middle.allows_subset_of(&base));
        assert!(!AxiomPolicy::standard().allows_subset_of(&AxiomPolicy::strict()));
        assert!(!AxiomPolicy::standard().allows_subset_of(&AxiomPolicy::custom(["propext"])));
        assert!(broad.is_allowed(&x) && broad.is_allowed(&y));
        for name in ["propext", "Quot.sound", "Classical.choice", "Local"] {
            assert_eq!(base.is_allowed(name), broad.is_allowed(name));
        }
    }
}

pub(crate) fn no_seed_stalls_the_conformance_generator() {
    for base in (0..64).chain([0x614b_4348, u32::MAX]) {
        for idx in 0..=MAX_SEED_COUNT {
            let seed = derive_seed(base, idx);
            let mut generator = Generator::new(seed);
            assert_never_stalls(&format!("base {base} index {idx}"), || {
                u64::from(generator.next())
            });
        }
    }
}

pub(crate) fn seeded_invariants() -> Result<()> {
    let seeds = seed_count(DEFAULT_SEEDS)?;
    let mut executed_seeds = 0_u32;
    let mut k = Kernel::default();
    k.add_nat()?;
    for seed_idx in 0..seeds {
        let mut generator = Generator::new(derive_seed(0x614b_4348, seed_idx));
        for _ in 0..160 {
            generator.scaling(&mut k)?;
            generator.division();
            generator.logarithm();
            generator.equivalence()?;
            generator.round_trip()?;
            generator.monotonicity();
        }
        executed_seeds = executed_seeds.saturating_add(1);
    }
    assert!(executed_seeds > 0 && executed_seeds == seeds);
    Ok(())
}

pub(crate) fn big_number_costs_are_exact_or_out_of_steps() -> Result<()> {
    let seeds = seed_count(DEFAULT_SEEDS)?;
    let mut executed_seeds = 0_u32;
    let mut refused = 0_usize;
    for seed_idx in 0..seeds {
        let mut generator = Generator::new(derive_seed(0x636f_7374, seed_idx));
        let mut size = || {
            let wide = u64::from(generator.next()) << 32 | u64::from(generator.next());
            wide >> (generator.next() & 63)
        };
        for round in 0..512 {
            let (dividend, divisor) = match (seed_idx, round) {
                (0, 0) => (20_000, 10_000),
                _ => (size(), size()),
            };
            let (lhs, rhs) = (u128::from(dividend), u128::from(divisor));
            let long = match rhs {
                _ if lhs < rhs => lhs,
                0 | 1 => lhs.saturating_mul(8),
                _ => lhs
                    .saturating_sub(rhs)
                    .saturating_add(1)
                    .saturating_mul(64)
                    .saturating_mul(rhs.saturating_add(8)),
            };
            for (op, exact) in [
                (NatOp::Add, lhs.saturating_add(rhs)),
                (NatOp::Sub, lhs.saturating_add(rhs)),
                (NatOp::Beq, lhs.saturating_add(rhs)),
                (NatOp::Ble, lhs.saturating_add(rhs)),
                (NatOp::Mul, lhs.saturating_mul(rhs)),
                (NatOp::Div, long),
                (NatOp::Mod, long),
            ] {
                let cost = op.cost(dividend, divisor);
                assert_eq!(cost, u64::try_from(exact).ok(), "{op:?} {lhs} {rhs}");
                refused = refused.saturating_add(usize::from(cost.is_none()));
            }
            if seed_idx == 0 && round == 0 {
                assert_eq!(NatOp::Div.cost(dividend, divisor), Some(6_405_760_512));
            }
        }
        executed_seeds = executed_seeds.saturating_add(1);
    }
    assert!(executed_seeds > 0 && executed_seeds == seeds);
    assert!(refused > 0);
    Ok(())
}

pub(crate) fn big_number_steps_follow_the_work_done() -> Result<()> {
    let seeds = seed_count(DEFAULT_SEEDS)?;
    let mut executed_seeds = 0_u32;
    for seed_idx in 0..seeds {
        let mut generator = Generator::new(derive_seed(0x6e61_7473, seed_idx));
        let mut size = || usize::try_from(256_u32.saturating_add(generator.next() & 127));
        let (extra, limbs) = (size()?, size()?);
        let total_limbs = extra.saturating_add(limbs);
        let (big, small) = (
            Nat::from_limbs(vec![5; total_limbs]),
            Nat::from_limbs(vec![3; limbs]),
        );
        let within = |limbs: usize| limbs.saturating_sub(1)..limbs.saturating_mul(2);
        let linear = within(extra.saturating_add(limbs.saturating_mul(2)));
        let product = total_limbs.saturating_mul(limbs);
        let (quotient, remainder) = big.div_rem(&small);
        let long = extra
            .saturating_add(1)
            .saturating_mul(64)
            .saturating_mul(limbs)
            ..extra
                .saturating_add(1)
                .saturating_mul(128)
                .saturating_mul(limbs.saturating_add(8));
        for (name, lhs, rhs, expected, budget) in [
            (
                "Nat.add",
                &big,
                &small,
                Some(big.add(&small)),
                linear.clone(),
            ),
            (
                "Nat.sub",
                &big,
                &small,
                Some(big.sub(&small)),
                linear.clone(),
            ),
            (
                "Nat.beq",
                &big,
                &big,
                None,
                within(total_limbs.saturating_mul(2)),
            ),
            ("Nat.ble", &small, &big, None, linear),
            ("Nat.div", &small, &big, Some(Nat::ZERO), within(limbs)),
            ("Nat.mod", &small, &big, Some(small.clone()), within(limbs)),
            (
                "Nat.mul",
                &big,
                &small,
                Some(big.mul(&small)),
                product..product.saturating_mul(2),
            ),
            ("Nat.div", &big, &small, Some(quotient), long.clone()),
            ("Nat.mod", &big, &small, Some(remainder), long),
        ] {
            let evaluate = |max_steps| -> Result<_> {
                let limits = Limits {
                    max_steps: u64::try_from(max_steps)?,
                    ..Limits::DEFAULT
                };
                let mut k = Kernel {
                    env: Environment::with_limits(AxiomPolicy::strict(), limits),
                    ..Kernel::default()
                };
                k.add_nat()?;
                let bools = ["Bool.false", "Bool.true"].map(|c| (c.into(), vec![]));
                let block = k.block("Bool", false, bools.into())?;
                k.check(block)?;
                let head = k.constant(name, &[])?;
                let mut literal =
                    |value: &Nat| k.exprs.nat_lit(value.clone()).ok_or(ArenaExhausted);
                let args = [literal(lhs)?, literal(rhs)?];
                let value = expected.as_ref().map(literal).transpose()?;
                let value = value.map_or_else(|| k.constant("Bool.true", &[]), Ok)?;
                let call = k.apps(head, args)?;
                let mut tc = TypeChecker::new(&k.env, &mut k.names, &mut k.levels, &mut k.exprs);
                Ok(tc.is_def_eq(call, value))
            };
            assert_eq!(evaluate(budget.end)?, Ok(true), "{name} {extra} {limbs}");
            assert_eq!(
                evaluate(budget.start)?,
                Err(KernelError::StepLimitExceeded),
                "{name} {extra} {limbs}"
            );
        }
        executed_seeds = executed_seeds.saturating_add(1);
    }
    assert!(executed_seeds > 0 && executed_seeds == seeds);
    Ok(())
}
