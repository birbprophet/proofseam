mod fixture_test;
mod inductives_test;

use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;

use crate::check::{KernelError, TypeChecker, check_and_insert_decl};
use crate::env::{Declaration, DeclarationHeader, Environment, ReducibilityHint, Safety};
use crate::expr::{BinderInfo, ExprArena, ExprId, Proof};
use crate::inductive::check_and_insert_inductive;
use crate::level::{LevelArena, LevelId, NameId, NameTable};
use crate::policy::AxiomPolicy;

type Res<T> = core::result::Result<T, KernelError>;

struct Kit {
    env: Environment,
    names: NameTable,
    levels: LevelArena,
    exprs: ExprArena,
}

impl Kit {
    fn new() -> Self {
        Self {
            env: Environment::new(AxiomPolicy::custom([
                "stuckVal",
                "stuckPropVal",
                "typeBoxVal",
                "propBoxVal",
            ])),
            names: NameTable::new(),
            levels: LevelArena::new(),
            exprs: ExprArena::new(),
        }
    }

    fn name(&mut self, text: &str) -> Res<NameId> {
        self.names.intern(text).ok_or(KernelError::ArenaExhausted)
    }

    fn param(&mut self, text: &str) -> Res<LevelId> {
        let id = self.name(text)?;
        self.levels.param(id).ok_or(KernelError::ArenaExhausted)
    }

    const fn prop_level(&self) -> LevelId {
        self.levels.zero()
    }

    fn type_level(&mut self) -> Res<LevelId> {
        let z = self.levels.zero();
        self.levels.succ(z).ok_or(KernelError::ArenaExhausted)
    }

    fn type1_level(&mut self) -> Res<LevelId> {
        let t = self.type_level()?;
        self.levels.succ(t).ok_or(KernelError::ArenaExhausted)
    }

    fn sort(&mut self, level: LevelId) -> Res<ExprId> {
        self.exprs.sort(level).ok_or(KernelError::ArenaExhausted)
    }

    fn prop(&mut self) -> Res<ExprId> {
        self.sort(self.prop_level())
    }

    fn type0(&mut self) -> Res<ExprId> {
        let l = self.type_level()?;
        self.sort(l)
    }

    fn bvar(&mut self, idx: u32) -> Res<ExprId> {
        self.exprs.bvar(idx).ok_or(KernelError::ArenaExhausted)
    }

    fn c(&mut self, text: &str, levels: &[LevelId]) -> Res<ExprId> {
        let id = self.name(text)?;
        self.exprs
            .const_expr(id, levels)
            .ok_or(KernelError::ArenaExhausted)
    }

    fn app(&mut self, f: ExprId, a: ExprId) -> Res<ExprId> {
        self.exprs.app(f, a).ok_or(KernelError::ArenaExhausted)
    }

    fn apps(&mut self, mut head: ExprId, args: &[ExprId]) -> Res<ExprId> {
        for &arg in args {
            head = self.app(head, arg)?;
        }
        Ok(head)
    }

    fn pi(&mut self, binder: &str, dom: ExprId, body: ExprId) -> Res<ExprId> {
        let id = self.name(binder)?;
        self.exprs
            .forall(id, dom, body, BinderInfo::Default)
            .ok_or(KernelError::ArenaExhausted)
    }

    fn arrow(&mut self, dom: ExprId, cod: ExprId) -> Res<ExprId> {
        self.pi("_", dom, cod)
    }

    fn lam(&mut self, binder: &str, dom: ExprId, body: ExprId) -> Res<ExprId> {
        let id = self.name(binder)?;
        self.exprs
            .lam(id, dom, body, BinderInfo::Default)
            .ok_or(KernelError::ArenaExhausted)
    }

    fn proj(&mut self, type_name: &str, idx: u32, expr: ExprId) -> Res<ExprId> {
        let id = self.name(type_name)?;
        self.exprs
            .proj(id, idx, expr)
            .ok_or(KernelError::ArenaExhausted)
    }

    fn hdr(name: &str, level_params: &[&str], ty: ExprId) -> DeclarationHeader {
        DeclarationHeader {
            name: String::from(name),
            level_params: level_params.iter().map(|s| String::from(*s)).collect(),
            ty,
        }
    }

    fn add_def(&mut self, name: &str, ty: ExprId, value: ExprId) -> Res<()> {
        let decl = Declaration::Definition {
            header: Self::hdr(name, &[], ty),
            value,
            hints: ReducibilityHint::Regular(1),
            safety: Safety::Safe,
            all: vec![String::from(name)],
        };
        check_and_insert_decl(
            &mut self.env,
            &mut self.names,
            &mut self.levels,
            &mut self.exprs,
            decl,
        )
    }

    fn add_opaque(&mut self, name: &str, ty: ExprId, value: ExprId) -> Res<()> {
        let decl = Declaration::Opaque {
            header: Self::hdr(name, &[], ty),
            value,
            is_unsafe: false,
            all: vec![String::from(name)],
        };
        check_and_insert_decl(
            &mut self.env,
            &mut self.names,
            &mut self.levels,
            &mut self.exprs,
            decl,
        )
    }

    fn add_thm(&mut self, name: &str, ty: ExprId, value: ExprId) -> Res<()> {
        let decl = Declaration::Theorem {
            header: Self::hdr(name, &[], ty),
            value: Proof::Term(value),
            all: vec![String::from(name)],
        };
        check_and_insert_decl(
            &mut self.env,
            &mut self.names,
            &mut self.levels,
            &mut self.exprs,
            decl,
        )
    }

    fn add_axiom(&mut self, name: &str, ty: ExprId) -> Res<()> {
        let decl = Declaration::Axiom {
            header: Self::hdr(name, &[], ty),
            is_unsafe: false,
        };
        check_and_insert_decl(
            &mut self.env,
            &mut self.names,
            &mut self.levels,
            &mut self.exprs,
            decl,
        )
    }

    fn add_inductive(&mut self, decls: Vec<Declaration>) -> Res<()> {
        check_and_insert_inductive(
            &mut self.env,
            &mut self.names,
            &mut self.levels,
            &mut self.exprs,
            decls,
        )
    }

    fn tc(&mut self) -> TypeChecker<'_> {
        TypeChecker::new(
            &self.env,
            &mut self.names,
            &mut self.levels,
            &mut self.exprs,
        )
    }
}

#[test]
fn legacy_is_prop_rejects_stuck_sorts_and_preserves_valid_projections() -> Res<()> {
    let mut k = fixture_test::build_fixture()?;
    let owner_name = k.name("Owner")?;
    let prop_owner_name = k.name("PropOwner")?;
    let type_box_name = k.name("GoodTypeBox")?;
    let prop_box_name = k.name("GoodPropBox")?;
    let stuck_owner_c = k.c("stuckOwner", &[])?;
    let stuck_val_c = k.c("stuckVal", &[])?;
    let stuck_prop_val_c = k.c("stuckPropVal", &[])?;
    let a_c = k.c("a", &[])?;
    let bool_c = k.c("Bool", &[])?;
    let p_c = k.c("P", &[])?;
    let type_box_c = k.c("GoodTypeBox", &[])?;
    let type_box_val_c = k.c("typeBoxVal", &[])?;
    let prop_box_c = k.c("GoodPropBox", &[])?;
    let prop_box_val_c = k.c("propBoxVal", &[])?;

    {
        let mut tc = k.tc();
        let stuck_owner_whnf = tc.whnf(stuck_owner_c)?;
        assert!(matches!(
            tc.is_prop(stuck_owner_whnf),
            Err(KernelError::ExpectedSort { expr }) if expr == stuck_owner_whnf
        ));
        assert!(matches!(
            tc.infer_proj(owner_name, 0, stuck_val_c, super::Mode::Check),
            Err(KernelError::ExpectedSort { .. })
        ));
        assert!(matches!(
            tc.guard_projection(owner_name, 0, stuck_val_c),
            Err(KernelError::ExpectedSort { .. })
        ));
        assert!(matches!(
            tc.infer_proj(prop_owner_name, 0, stuck_prop_val_c, super::Mode::Check),
            Err(KernelError::ExpectedSort { .. })
        ));
        assert!(matches!(
            tc.is_prop(a_c),
            Err(KernelError::ExpectedSort { expr }) if expr == a_c
        ));

        assert!(!tc.is_prop(type_box_c)?);
        let type_field = tc.infer_proj(type_box_name, 0, type_box_val_c, super::Mode::Check)?;
        assert!(tc.is_def_eq(type_field, bool_c)?);
        tc.guard_projection(type_box_name, 0, type_box_val_c)?;

        assert!(tc.is_prop(prop_box_c)?);
        let prop_field = tc.infer_proj(prop_box_name, 0, prop_box_val_c, super::Mode::Check)?;
        assert!(tc.is_def_eq(prop_field, p_c)?);
        tc.guard_projection(prop_box_name, 0, prop_box_val_c)?;
    }

    let b0 = k.bvar(0)?;
    let observe_ty = k.arrow(stuck_owner_c, bool_c)?;
    let observe_body = k.proj("Owner", 0, b0)?;
    let observe_val = k.lam("proof", stuck_owner_c, observe_body)?;
    assert!(matches!(
        k.add_def("observe", observe_ty, observe_val),
        Err(KernelError::ExpectedSort { .. })
    ));

    let proj_type_ty = k.arrow(type_box_c, bool_c)?;
    let proj_type_body = k.proj("GoodTypeBox", 0, b0)?;
    let proj_type_val = k.lam("x", type_box_c, proj_type_body)?;
    k.add_def("projType", proj_type_ty, proj_type_val)?;

    let proj_prop_ty = k.arrow(prop_box_c, p_c)?;
    let proj_prop_body = k.proj("GoodPropBox", 0, b0)?;
    let proj_prop_val = k.lam("x", prop_box_c, proj_prop_body)?;
    k.add_def("projProp", proj_prop_ty, proj_prop_val)?;

    Ok(())
}
