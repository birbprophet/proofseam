use proofseam_kcheck_core::check::{KernelError, TypeChecker};
use proofseam_kcheck_core::env::Environment;
use proofseam_kcheck_core::expr::{BinderInfo, ExprArena, FVarId};
use proofseam_kcheck_core::level::{LevelArena, NameId, NameTable};
use proofseam_kcheck_core::limits::Limits;
use proofseam_kcheck_core::policy::AxiomPolicy;

use super::raw::{RawBinding, RawExpr, RawHint, RawLevel, RawTable, ref_is_whnf, ref_whnf_fuel};
use super::session::{Session, eval_whnf_with_steps};
use super::vectors::check_hint_pair;
use super::{Result, SEED_COUNT, Xorshift32, assert_never_stalls, seed_count};

pub(crate) struct Rng(pub(crate) Xorshift32);

impl Rng {
    pub(crate) const fn new(seed: u32) -> Self {
        let mut s = seed.wrapping_add(0x9e37_79b9);
        s ^= s >> 16;
        s = s.wrapping_mul(0x85eb_ca6b);
        s ^= s >> 13;
        s = s.wrapping_mul(0xc2b2_ae35);
        s ^= s >> 16;
        Self(Xorshift32::new(s | 1))
    }

    pub(crate) const fn next(&mut self) -> u32 {
        self.0.next()
    }

    pub(crate) fn below(&mut self, bound: u32) -> u32 {
        self.next().checked_rem(bound).unwrap_or(0)
    }

    pub(crate) fn hint(&mut self) -> RawHint {
        match self.below(5) {
            0 => RawHint::Irreducible,
            1 => RawHint::Abbrev,
            _ => RawHint::Regular(self.below(12)),
        }
    }
}

pub(crate) fn no_seed_stalls_the_whnf_generator() {
    let unmixed = 0_u32.wrapping_sub(0x9e37_79b9);
    for seed in (0..4_096).chain([unmixed, u32::MAX]) {
        let mut rng = Rng::new(seed);
        assert_never_stalls(&format!("seed {seed}"), || u64::from(rng.next()));
    }
}

#[derive(Default)]
pub(crate) struct Coverage {
    pub(crate) beta: u32,
    pub(crate) zeta_expr: u32,
    pub(crate) zeta_ldecl: u32,
    pub(crate) delta_unfolded: u32,
    pub(crate) delta_blocked: u32,
    pub(crate) hint_true: u32,
    pub(crate) hint_false: u32,
    pub(crate) mdata: u32,
    pub(crate) stuck_neutral: u32,
    pub(crate) step_exhaustion: u32,
    pub(crate) defeq_true: u32,
    pub(crate) defeq_false: u32,
    pub(crate) defeq_refl: u32,
    pub(crate) defeq_symm: u32,
    pub(crate) defeq_trans: u32,
    pub(crate) defeq_congr: u32,
    pub(crate) whnf_idempotent: u32,
}

pub(crate) fn raw_ty0() -> RawExpr {
    RawExpr::Sort(RawLevel::Succ(Box::new(RawLevel::Zero)))
}

pub(crate) fn raw_id_lam() -> RawExpr {
    RawExpr::Lam(Box::new(raw_ty0()), Box::new(RawExpr::BVar(0)))
}

pub(crate) fn raw_k_lam() -> RawExpr {
    RawExpr::Lam(
        Box::new(raw_ty0()),
        Box::new(RawExpr::Lam(
            Box::new(raw_ty0()),
            Box::new(RawExpr::BVar(1)),
        )),
    )
}

pub(crate) fn raw_ki_lam() -> RawExpr {
    RawExpr::Lam(
        Box::new(raw_ty0()),
        Box::new(RawExpr::Lam(
            Box::new(raw_ty0()),
            Box::new(RawExpr::BVar(0)),
        )),
    )
}

pub(crate) fn wrap_raw_mdata(depth: u32, mut expr: RawExpr) -> RawExpr {
    for _ in 0..depth {
        expr = RawExpr::MData(Box::new(expr));
    }
    expr
}

pub(crate) fn check_differential_whnf(
    table: &RawTable,
    expr: &RawExpr,
    cov: &mut Coverage,
) -> Result<RawExpr> {
    let expected = ref_whnf_fuel(table, 32, expr).ok_or("reference whnf exhausted")?;
    assert!(ref_is_whnf(table, &expected));
    let mut session = Session::new(table, &[expr, &expected], Limits::DEFAULT)?;
    let e_id = session.lower_expr(expr)?;
    let exp_id = session.lower_expr(&expected)?;
    let actual = session.checker()?.whnf(e_id)?;
    assert_eq!(actual, exp_id);
    assert_eq!(session.checker()?.whnf(actual)?, actual);
    cov.whnf_idempotent = cov.whnf_idempotent.saturating_add(1);
    if !expr.has_loose_bvar_ge(0) && !expected.has_loose_bvar_ge(0) {
        assert!(session.checker()?.is_def_eq(e_id, exp_id)?);
        assert!(session.checker()?.is_def_eq(exp_id, e_id)?);
        assert_ne!(session.mirrored_equal(e_id, exp_id)?, Some(false));
        cov.defeq_true = cov.defeq_true.saturating_add(1);
        cov.defeq_symm = cov.defeq_symm.saturating_add(1);
    }
    Ok(expected)
}

pub(crate) fn run_beta_zeta_mdata_neutral(rng: &mut Rng, cov: &mut Coverage) -> Result<()> {
    let empty = RawTable {
        threshold: RawHint::Irreducible,
        bindings: Vec::new(),
    };
    let lhs_arg = RawExpr::FVar(1_u32.saturating_add(rng.below(3)));
    let rhs_arg = RawExpr::FVar(1_u32.saturating_add(rng.below(3)));
    let unary_fn = RawExpr::FVar(4_u32.saturating_add(rng.below(2)));
    let binary_fn = RawExpr::FVar(8);
    let mdata_depth = 1_u32.saturating_add(rng.below(3));

    let beta_term = if rng.below(2) == 0 {
        RawExpr::App(
            Box::new(RawExpr::App(
                Box::new(raw_k_lam()),
                Box::new(lhs_arg.clone()),
            )),
            Box::new(rhs_arg),
        )
    } else {
        RawExpr::App(
            Box::new(RawExpr::App(
                Box::new(raw_ki_lam()),
                Box::new(lhs_arg.clone()),
            )),
            Box::new(rhs_arg),
        )
    };
    check_differential_whnf(&empty, &beta_term, cov)?;
    cov.beta = cov.beta.saturating_add(1);

    let zeta_term = RawExpr::Let(
        Box::new(raw_ty0()),
        Box::new(lhs_arg.clone()),
        Box::new(RawExpr::Let(
            Box::new(raw_ty0()),
            Box::new(RawExpr::App(
                Box::new(unary_fn.clone()),
                Box::new(RawExpr::BVar(0)),
            )),
            Box::new(RawExpr::App(
                Box::new(RawExpr::App(
                    Box::new(binary_fn),
                    Box::new(RawExpr::BVar(1)),
                )),
                Box::new(RawExpr::BVar(0)),
            )),
        )),
    );
    check_differential_whnf(&empty, &zeta_term, cov)?;
    cov.zeta_expr = cov.zeta_expr.saturating_add(1);

    let mdata_term = wrap_raw_mdata(
        mdata_depth,
        RawExpr::App(
            Box::new(wrap_raw_mdata(1, raw_id_lam())),
            Box::new(wrap_raw_mdata(1, lhs_arg.clone())),
        ),
    );
    check_differential_whnf(&empty, &mdata_term, cov)?;
    let wrapped_atom = wrap_raw_mdata(mdata_depth, lhs_arg.clone());
    let zero_limits = Limits {
        max_steps: 0,
        ..Limits::DEFAULT
    };
    let mut zero_session = Session::new(&empty, &[&wrapped_atom, &lhs_arg], zero_limits)?;
    let wrapped_id = zero_session.lower_expr(&wrapped_atom)?;
    let atom_id = zero_session.lower_expr(&lhs_arg)?;
    assert_eq!(
        zero_session.checker()?.is_def_eq(wrapped_id, atom_id),
        Ok(true)
    );
    cov.mdata = cov.mdata.saturating_add(1);

    let neutral_term = RawExpr::App(
        Box::new(unary_fn),
        Box::new(RawExpr::App(Box::new(raw_id_lam()), Box::new(lhs_arg))),
    );
    let neutral_res = check_differential_whnf(&empty, &neutral_term, cov)?;
    assert_eq!(neutral_res, neutral_term);
    cov.stuck_neutral = cov.stuck_neutral.saturating_add(1);
    Ok(())
}

pub(crate) fn run_ldecl_zeta_check(rng: &mut Rng, cov: &mut Coverage) -> Result<()> {
    let mut names = NameTable::new();
    let mut levels = LevelArena::new();
    let mut exprs = ExprArena::new();
    let env = Environment::new(AxiomPolicy::strict());
    let zero = levels.zero();
    let one = levels.succ(zero).ok_or(KernelError::ArenaExhausted)?;
    let sort1 = exprs.sort(one).ok_or(KernelError::ArenaExhausted)?;
    let fn_ty = exprs
        .forall(NameId(0), sort1, sort1, BinderInfo::Default)
        .ok_or(KernelError::ArenaExhausted)?;
    let base = exprs.fvar(FVarId(0)).ok_or(KernelError::ArenaExhausted)?;
    let func = exprs.fvar(FVarId(1)).ok_or(KernelError::ArenaExhausted)?;
    let ldecl_expr = exprs.fvar(FVarId(2)).ok_or(KernelError::ArenaExhausted)?;
    let chain_expr = exprs.fvar(FVarId(3)).ok_or(KernelError::ArenaExhausted)?;
    let applied = exprs.app(func, base).ok_or(KernelError::ArenaExhausted)?;
    let target = if rng.below(2) == 0 { base } else { applied };
    let wrapped = exprs.mdata(target).ok_or(KernelError::ArenaExhausted)?;
    let mut tc = TypeChecker::new(&env, &mut names, &mut levels, &mut exprs);
    assert_eq!(
        tc.lctx_mut()
            .push_cdecl(NameId(0), sort1, BinderInfo::Default),
        Some(FVarId(0))
    );
    assert_eq!(
        tc.lctx_mut()
            .push_cdecl(NameId(0), fn_ty, BinderInfo::Default),
        Some(FVarId(1))
    );
    assert_eq!(
        tc.lctx_mut().push_ldecl(NameId(0), sort1, wrapped, false),
        Some(FVarId(2))
    );
    assert_eq!(
        tc.lctx_mut()
            .push_ldecl(NameId(0), sort1, ldecl_expr, false),
        Some(FVarId(3))
    );
    assert_eq!(tc.whnf(ldecl_expr)?, target);
    assert_eq!(tc.whnf(chain_expr)?, target);
    assert!(tc.is_def_eq(chain_expr, target)?);
    assert!(tc.is_def_eq(target, chain_expr)?);
    cov.zeta_ldecl = cov.zeta_ldecl.saturating_add(1);
    Ok(())
}

pub(crate) fn run_delta_and_hint_checks(rng: &mut Rng, cov: &mut Coverage) -> Result<()> {
    let thresh_h = rng.below(6);
    let thresh = RawHint::Regular(thresh_h);
    let hi_hint = if rng.below(2) == 0 {
        RawHint::Abbrev
    } else {
        RawHint::Regular(thresh_h.saturating_add(1).saturating_add(rng.below(4)))
    };
    let lo_hint = if rng.below(2) == 0 {
        RawHint::Irreducible
    } else {
        RawHint::Regular(rng.below(thresh_h.saturating_add(1)))
    };
    let atom_arg = RawExpr::FVar(1_u32.saturating_add(rng.below(3)));
    let unary_fn = RawExpr::FVar(4_u32.saturating_add(rng.below(2)));
    let body = RawExpr::App(Box::new(unary_fn), Box::new(atom_arg));
    let table = RawTable {
        threshold: thresh,
        bindings: vec![
            RawBinding {
                id: 20,
                hint: hi_hint,
                value: body.clone(),
            },
            RawBinding {
                id: 21,
                hint: lo_hint,
                value: body.clone(),
            },
        ],
    };
    let res_hi = check_differential_whnf(&table, &RawExpr::FVar(20), cov)?;
    assert_eq!(res_hi, body);
    cov.delta_unfolded = cov.delta_unfolded.saturating_add(1);

    let res_lo = check_differential_whnf(&table, &RawExpr::FVar(21), cov)?;
    assert_eq!(res_lo, RawExpr::FVar(21));
    cov.delta_blocked = cov.delta_blocked.saturating_add(1);

    let hint_a = rng.hint();
    let hint_b = rng.hint();
    let hint_c = rng.hint();
    let ab = hint_a.gt(hint_b);
    let ba = hint_b.gt(hint_a);
    let bc = hint_b.gt(hint_c);
    let ac = hint_a.gt(hint_c);
    check_hint_pair(hint_a, hint_b, ab)?;
    check_hint_pair(hint_b, hint_a, ba)?;
    check_hint_pair(hint_a, hint_a, false)?;
    assert!(!(ab && ba));
    if ab && bc {
        assert!(ac);
        check_hint_pair(hint_a, hint_c, true)?;
    }
    for verdict in [ab, ba] {
        if verdict {
            cov.hint_true = cov.hint_true.saturating_add(1);
        } else {
            cov.hint_false = cov.hint_false.saturating_add(1);
        }
    }
    Ok(())
}

pub(crate) fn run_defeq_laws_and_exhaustion(rng: &mut Rng, cov: &mut Coverage) -> Result<()> {
    let x_id = 1_u32.saturating_add(rng.below(3));
    let y_id = 1_u32.saturating_add(x_id.checked_rem(3).unwrap_or(0));
    let x = RawExpr::FVar(x_id);
    let y = RawExpr::FVar(y_id);
    let f = RawExpr::FVar(4_u32.saturating_add(rng.below(2)));
    let table = RawTable {
        threshold: RawHint::Irreducible,
        bindings: vec![
            RawBinding {
                id: 30,
                hint: RawHint::Regular(3),
                value: RawExpr::App(Box::new(raw_id_lam()), Box::new(x.clone())),
            },
            RawBinding {
                id: 31,
                hint: RawHint::Regular(2),
                value: RawExpr::Let(
                    Box::new(raw_ty0()),
                    Box::new(x.clone()),
                    Box::new(RawExpr::BVar(0)),
                ),
            },
        ],
    };
    let e_a = RawExpr::MData(Box::new(RawExpr::FVar(30)));
    let e_b = RawExpr::FVar(31);
    let e_c = x.clone();
    let app_a = RawExpr::App(Box::new(f.clone()), Box::new(e_a.clone()));
    let app_c = RawExpr::App(Box::new(f.clone()), Box::new(e_c.clone()));
    let app_y = RawExpr::App(Box::new(f), Box::new(y.clone()));
    let lam_a = RawExpr::Lam(Box::new(raw_ty0()), Box::new(e_a.clone()));
    let lam_c = RawExpr::Lam(Box::new(raw_ty0()), Box::new(e_c.clone()));
    let pi_a = RawExpr::Forall(Box::new(raw_ty0()), Box::new(e_a.clone()));
    let pi_c = RawExpr::Forall(Box::new(raw_ty0()), Box::new(e_c.clone()));

    let all = [
        &e_a, &e_b, &e_c, &y, &app_a, &app_c, &app_y, &lam_a, &lam_c, &pi_a, &pi_c,
    ];
    let mut session = Session::new(&table, &all, Limits::DEFAULT)?;
    let id_a = session.lower_expr(&e_a)?;
    let id_b = session.lower_expr(&e_b)?;
    let id_c = session.lower_expr(&e_c)?;
    let id_y = session.lower_expr(&y)?;
    let id_app_a = session.lower_expr(&app_a)?;
    let id_app_c = session.lower_expr(&app_c)?;
    let id_app_y = session.lower_expr(&app_y)?;
    let id_lam_a = session.lower_expr(&lam_a)?;
    let id_lam_c = session.lower_expr(&lam_c)?;
    let id_pi_a = session.lower_expr(&pi_a)?;
    let id_pi_c = session.lower_expr(&pi_c)?;

    assert!(session.checker()?.is_def_eq(id_a, id_a)?);
    assert!(session.checker()?.is_def_eq(id_c, id_c)?);
    cov.defeq_refl = cov.defeq_refl.saturating_add(2);

    assert!(session.checker()?.is_def_eq(id_a, id_b)?);
    assert!(session.checker()?.is_def_eq(id_b, id_c)?);
    assert!(session.checker()?.is_def_eq(id_a, id_c)?);
    assert!(session.checker()?.is_def_eq(id_c, id_a)?);
    cov.defeq_trans = cov.defeq_trans.saturating_add(1);
    cov.defeq_symm = cov.defeq_symm.saturating_add(1);
    cov.defeq_true = cov.defeq_true.saturating_add(3);

    assert!(session.checker()?.is_def_eq(id_app_a, id_app_c)?);
    assert!(session.checker()?.is_def_eq(id_lam_a, id_lam_c)?);
    assert!(session.checker()?.is_def_eq(id_pi_a, id_pi_c)?);
    assert!(!session.checker()?.is_def_eq(id_c, id_y)?);
    assert!(!session.checker()?.is_def_eq(id_y, id_c)?);
    assert!(!session.checker()?.is_def_eq(id_app_a, id_app_y)?);
    cov.defeq_congr = cov.defeq_congr.saturating_add(4);
    cov.defeq_false = cov.defeq_false.saturating_add(3);

    let chain_len = 3_u32.saturating_add(rng.below(4));
    let mut bindings = Vec::new();
    for i in 0..chain_len {
        let next = if i.saturating_add(1) == chain_len {
            x.clone()
        } else {
            RawExpr::FVar(100_u32.saturating_add(i).saturating_add(1))
        };
        bindings.push(RawBinding {
            id: 100_u32.saturating_add(i),
            hint: RawHint::Regular(2),
            value: next,
        });
    }
    let chain_table = RawTable {
        threshold: RawHint::Irreducible,
        bindings,
    };
    let head = RawExpr::FVar(100);
    assert_eq!(ref_whnf_fuel(&chain_table, chain_len, &head), None);
    assert_eq!(
        ref_whnf_fuel(&chain_table, chain_len.saturating_add(1), &head),
        Some(x.clone())
    );
    let (tight, _) = eval_whnf_with_steps(&chain_table, &head, None, u64::from(chain_len))?;
    assert_eq!(tight, Err(KernelError::StepLimitExceeded));
    let (full, exp_id) =
        eval_whnf_with_steps(&chain_table, &head, Some(&x), Limits::DEFAULT.max_steps)?;
    assert_eq!(full?, exp_id.ok_or("missing expected id")?);
    cov.step_exhaustion = cov.step_exhaustion.saturating_add(1);
    Ok(())
}

pub(crate) fn whnf_defeq_differential_multi_seed() -> Result<()> {
    let seeds = seed_count(SEED_COUNT)?;
    let mut executed_seeds = 0_u32;
    let mut cov = Coverage::default();
    for seed_idx in 0..seeds {
        let seed = 0x5748_4e46_u32.wrapping_add(seed_idx.wrapping_mul(0x9e37_79b9));
        let mut rng = Rng::new(seed);
        for _ in 0..4 {
            run_beta_zeta_mdata_neutral(&mut rng, &mut cov)?;
            run_delta_and_hint_checks(&mut rng, &mut cov)?;
            run_defeq_laws_and_exhaustion(&mut rng, &mut cov)?;
        }
        for _ in 0..2 {
            run_ldecl_zeta_check(&mut rng, &mut cov)?;
        }
        executed_seeds = executed_seeds.saturating_add(1);
    }
    assert!(executed_seeds > 0 && executed_seeds == seeds);
    assert!(cov.beta >= seeds.saturating_mul(4));
    assert!(cov.zeta_expr >= seeds.saturating_mul(4));
    assert!(cov.zeta_ldecl >= seeds.saturating_mul(2));
    assert!(cov.delta_unfolded >= seeds.saturating_mul(4));
    assert!(cov.delta_blocked >= seeds.saturating_mul(4));
    assert!(cov.hint_true >= seeds.saturating_mul(2));
    assert!(cov.hint_false >= seeds.saturating_mul(2));
    assert!(cov.mdata >= seeds.saturating_mul(4));
    assert!(cov.stuck_neutral >= seeds.saturating_mul(4));
    assert!(cov.step_exhaustion >= seeds.saturating_mul(4));
    assert!(cov.defeq_true >= seeds.saturating_mul(8));
    assert!(cov.defeq_false >= seeds.saturating_mul(8));
    assert!(cov.defeq_refl >= seeds.saturating_mul(8));
    assert!(cov.defeq_symm >= seeds.saturating_mul(8));
    assert!(cov.defeq_trans >= seeds.saturating_mul(4));
    assert!(cov.defeq_congr >= seeds.saturating_mul(8));
    assert!(cov.whnf_idempotent >= seeds.saturating_mul(16));
    Ok(())
}
