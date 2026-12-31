use proofseam_kcheck_core::check::KernelError::ArenaExhausted;
use proofseam_kcheck_core::env::{Declaration, DeclarationHeader, Environment, ReducibilityHint};
use proofseam_kcheck_core::limits::Limits;
use proofseam_kcheck_core::policy::AxiomPolicy;

use crate::{DEFAULT_SEEDS, Generator, Kernel, Result, derive_seed, header, seed_count};

use super::helpers::{ROUNDS_PER_SEED, assert_reached, count};

pub(crate) fn partial_constructors_and_recursors_expand_only_with_eta() -> Result<()> {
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

pub(crate) fn cheap_orders_answer_within_a_tight_budget() -> Result<()> {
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

pub(crate) fn nested_redexes_substitute_once_and_in_order() -> Result<()> {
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

pub(crate) fn successors_by_name_alone_keep_their_universes_apart() -> Result<()> {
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
