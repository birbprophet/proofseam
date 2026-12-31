use proofseam_kcheck_core::check::KernelError::{
    ArenaExhausted, TheoremNotProp, TypeMismatch, UndeclaredLevelParam,
};
use proofseam_kcheck_core::env::{Declaration, DeclarationHeader};
use proofseam_kcheck_core::expr::{BinderInfo, ExprId, Proof};
use proofseam_kcheck_core::level::{LevelId, NameId};
use proofseam_kcheck_core::nat::Nat;

use crate::{DEFAULT_SEEDS, Generator, Kernel, Result, derive_seed, header, seed_count};

use super::helpers::{ABBREV, ROUNDS_PER_SEED, assert_reached, count, value_decl};

pub(crate) fn values_use_declared_levels_and_honest_annotations() -> Result<()> {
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

pub(crate) fn values_have_their_stated_types() -> Result<()> {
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

pub(crate) fn native_arithmetic_matches_machine_integers() -> Result<()> {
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
