use alloc::format;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;

use crate::check::{KernelError, TypeChecker, check_and_insert_decl};
use crate::env::{
    Declaration, DeclarationHeader, Environment, InductiveFlags, RecursorRule, ReducibilityHint,
    Safety,
};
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

fn add_false(k: &mut Kit) -> Res<()> {
    let prop = k.prop()?;
    let false_c = k.c("False", &[])?;
    let u = k.param("u")?;
    let su = k.sort(u)?;
    let motive_ty = k.arrow(false_c, su)?;
    let b0 = k.bvar(0)?;
    let b1 = k.bvar(1)?;
    let app_m_t = k.app(b1, b0)?;
    let rec_body = k.pi("t", false_c, app_m_t)?;
    let rec_ty = k.pi("m", motive_ty, rec_body)?;
    k.add_inductive(vec![
        Declaration::Inductive {
            header: Kit::hdr("False", &[], prop),
            is_unsafe: false,
            num_params: 0,
            num_indices: 0,
            num_nested: 0,
            all: vec![String::from("False")],
            ctors: vec![],
            is_rec: false,
            is_reflexive: false,
            flags: InductiveFlags::V310,
        },
        Declaration::Recursor {
            header: Kit::hdr("False.rec", &["u"], rec_ty),
            is_unsafe: false,
            all: vec![String::from("False")],
            num_params: 0,
            num_indices: 0,
            num_motives: 1,
            num_minors: 0,
            rules: vec![],
            k: false,
        },
    ])
}

fn add_bool(k: &mut Kit) -> Res<()> {
    let type0 = k.type0()?;
    let bool_c = k.c("Bool", &[])?;
    let bfalse = k.c("Bool.false", &[])?;
    let btrue = k.c("Bool.true", &[])?;
    let u = k.param("u")?;
    let su = k.sort(u)?;
    let motive_ty = k.arrow(bool_c, su)?;
    let b0 = k.bvar(0)?;
    let b1 = k.bvar(1)?;
    let b3 = k.bvar(3)?;
    let m_false = k.app(b0, bfalse)?;
    let m_true = k.app(b1, btrue)?;
    let m_t = k.app(b3, b0)?;
    let rec_ty = k.pi("t", bool_c, m_t)?;
    let rec_ty = k.pi("i1", m_true, rec_ty)?;
    let rec_ty = k.pi("i0", m_false, rec_ty)?;
    let rec_ty = k.pi("m", motive_ty, rec_ty)?;
    let r0 = k.lam("i1", m_true, b1)?;
    let r0 = k.lam("i0", m_false, r0)?;
    let r0 = k.lam("m", motive_ty, r0)?;
    let r1 = k.lam("i1", m_true, b0)?;
    let r1 = k.lam("i0", m_false, r1)?;
    let r1 = k.lam("m", motive_ty, r1)?;
    k.add_inductive(vec![
        Declaration::Inductive {
            header: Kit::hdr("Bool", &[], type0),
            is_unsafe: false,
            num_params: 0,
            num_indices: 0,
            num_nested: 0,
            all: vec![String::from("Bool")],
            ctors: vec![String::from("Bool.false"), String::from("Bool.true")],
            is_rec: false,
            is_reflexive: false,
            flags: InductiveFlags::V310,
        },
        Declaration::Constructor {
            header: Kit::hdr("Bool.false", &[], bool_c),
            is_unsafe: false,
            induct: String::from("Bool"),
            cidx: 0,
            num_params: 0,
            num_fields: 0,
        },
        Declaration::Constructor {
            header: Kit::hdr("Bool.true", &[], bool_c),
            is_unsafe: false,
            induct: String::from("Bool"),
            cidx: 1,
            num_params: 0,
            num_fields: 0,
        },
        Declaration::Recursor {
            header: Kit::hdr("Bool.rec", &["u"], rec_ty),
            is_unsafe: false,
            all: vec![String::from("Bool")],
            num_params: 0,
            num_indices: 0,
            num_motives: 1,
            num_minors: 2,
            rules: vec![
                RecursorRule {
                    ctor: String::from("Bool.false"),
                    nfields: 0,
                    rhs: r0,
                },
                RecursorRule {
                    ctor: String::from("Bool.true"),
                    nfields: 0,
                    rhs: r1,
                },
            ],
            k: false,
        },
    ])
}

fn add_eq(k: &mut Kit) -> Res<()> {
    let prop = k.prop()?;
    let u = k.param("u")?;
    let v = k.param("v")?;
    let su = k.sort(u)?;
    let sv = k.sort(v)?;
    let eq_u = k.c("Eq", &[u])?;
    let refl_u = k.c("Eq.refl", &[u])?;
    let b0 = k.bvar(0)?;
    let b1 = k.bvar(1)?;
    let b2 = k.bvar(2)?;
    let b3 = k.bvar(3)?;
    let b4 = k.bvar(4)?;

    let eq_ty = k.arrow(b1, prop)?;
    let eq_ty = k.arrow(b0, eq_ty)?;
    let eq_ty = k.pi("A", su, eq_ty)?;

    let refl_app = k.apps(eq_u, &[b1, b0, b0])?;
    let refl_ty = k.pi("x", b0, refl_app)?;
    let refl_ty = k.pi("A", su, refl_ty)?;

    let eq_a_x_y = k.apps(eq_u, &[b2, b1, b0])?;
    let motive_body = k.arrow(eq_a_x_y, sv)?;
    let motive_ty = k.pi("y", b1, motive_body)?;

    let refl_a_x = k.apps(refl_u, &[b2, b1])?;
    let minor_ty = k.apps(b0, &[b1, refl_a_x])?;

    let eq_a_x_y2 = k.apps(eq_u, &[b4, b3, b0])?;
    let m_y_e = k.apps(b3, &[b1, b0])?;
    let rec_ty = k.pi("e", eq_a_x_y2, m_y_e)?;
    let rec_ty = k.pi("y", b3, rec_ty)?;
    let rec_ty = k.pi("i", minor_ty, rec_ty)?;
    let rec_ty = k.pi("m", motive_ty, rec_ty)?;
    let rec_ty = k.pi("x", b0, rec_ty)?;
    let rec_ty = k.pi("A", su, rec_ty)?;

    let rhs = k.lam("i", minor_ty, b0)?;
    let rhs = k.lam("m", motive_ty, rhs)?;
    let rhs = k.lam("x", b0, rhs)?;
    let rhs = k.lam("A", su, rhs)?;

    k.add_inductive(vec![
        Declaration::Inductive {
            header: Kit::hdr("Eq", &["u"], eq_ty),
            is_unsafe: false,
            num_params: 2,
            num_indices: 1,
            num_nested: 0,
            all: vec![String::from("Eq")],
            ctors: vec![String::from("Eq.refl")],
            is_rec: false,
            is_reflexive: false,
            flags: InductiveFlags::V310,
        },
        Declaration::Constructor {
            header: Kit::hdr("Eq.refl", &["u"], refl_ty),
            is_unsafe: false,
            induct: String::from("Eq"),
            cidx: 0,
            num_params: 2,
            num_fields: 0,
        },
        Declaration::Recursor {
            header: Kit::hdr("Eq.rec", &["v", "u"], rec_ty),
            is_unsafe: false,
            all: vec![String::from("Eq")],
            num_params: 2,
            num_indices: 1,
            num_motives: 1,
            num_minors: 1,
            rules: vec![RecursorRule {
                ctor: String::from("Eq.refl"),
                nfields: 0,
                rhs,
            }],
            k: true,
        },
    ])
}

fn add_gate(k: &mut Kit) -> Res<()> {
    let prop = k.prop()?;
    let false_c = k.c("False", &[])?;
    let gate_c = k.c("Gate", &[])?;
    let gate_mk = k.c("Gate.mk", &[])?;
    let u = k.param("u")?;
    let su = k.sort(u)?;
    let gate_rec_u = k.c("Gate.rec", &[u])?;

    let fn_fg = k.arrow(false_c, gate_c)?;
    let mk_ty = k.arrow(fn_fg, gate_c)?;

    let motive_ty = k.arrow(gate_c, su)?;
    let b0 = k.bvar(0)?;
    let b1 = k.bvar(1)?;
    let b2 = k.bvar(2)?;
    let b3 = k.bvar(3)?;

    let f_x = k.app(b1, b0)?;
    let m_fx = k.app(b2, f_x)?;
    let ih_ty = k.pi("x", false_c, m_fx)?;
    let g_mk_f = k.app(gate_mk, b1)?;
    let m_mk_f = k.app(b2, g_mk_f)?;
    let minor_body = k.pi("ih", ih_ty, m_mk_f)?;
    let minor_ty = k.pi("f", fn_fg, minor_body)?;

    let m_t = k.app(b2, b0)?;
    let rec_ty = k.pi("t", gate_c, m_t)?;
    let rec_ty = k.pi("i", minor_ty, rec_ty)?;
    let rec_ty = k.pi("m", motive_ty, rec_ty)?;

    let f_x2 = k.app(b1, b0)?;
    let ih_body = k.apps(gate_rec_u, &[b3, b2, f_x2])?;
    let ih_lam = k.lam("x", false_c, ih_body)?;
    let rhs = k.apps(b1, &[b0, ih_lam])?;
    let rhs = k.lam("f", fn_fg, rhs)?;
    let rhs = k.lam("i", minor_ty, rhs)?;
    let rhs = k.lam("m", motive_ty, rhs)?;

    k.add_inductive(vec![
        Declaration::Inductive {
            header: Kit::hdr("Gate", &[], prop),
            is_unsafe: false,
            num_params: 0,
            num_indices: 0,
            num_nested: 0,
            all: vec![String::from("Gate")],
            ctors: vec![String::from("Gate.mk")],
            is_rec: true,
            is_reflexive: true,
            flags: InductiveFlags::V310,
        },
        Declaration::Constructor {
            header: Kit::hdr("Gate.mk", &[], mk_ty),
            is_unsafe: false,
            induct: String::from("Gate"),
            cidx: 0,
            num_params: 0,
            num_fields: 1,
        },
        Declaration::Recursor {
            header: Kit::hdr("Gate.rec", &["u"], rec_ty),
            is_unsafe: false,
            all: vec![String::from("Gate")],
            num_params: 0,
            num_indices: 0,
            num_motives: 1,
            num_minors: 1,
            rules: vec![RecursorRule {
                ctor: String::from("Gate.mk"),
                nfields: 1,
                rhs,
            }],
            k: false,
        },
    ])
}

fn add_box_inductive(
    k: &mut Kit,
    name: &str,
    ctor_name: &str,
    rec_name: &str,
    sort: ExprId,
    field_name: &str,
    field_ty: ExprId,
) -> Res<()> {
    let type_c = k.c(name, &[])?;
    let ctor_c = k.c(ctor_name, &[])?;
    let u = k.param("u")?;
    let su = k.sort(u)?;
    let mk_ty = k.arrow(field_ty, type_c)?;
    let motive_ty = k.arrow(type_c, su)?;
    let b0 = k.bvar(0)?;
    let b1 = k.bvar(1)?;
    let b2 = k.bvar(2)?;

    let mk_field = k.app(ctor_c, b0)?;
    let m_mk = k.app(b1, mk_field)?;
    let minor_ty = k.pi(field_name, field_ty, m_mk)?;

    let m_t = k.app(b2, b0)?;
    let rec_ty = k.pi("t", type_c, m_t)?;
    let rec_ty = k.pi("i", minor_ty, rec_ty)?;
    let rec_ty = k.pi("m", motive_ty, rec_ty)?;

    let rhs = k.app(b1, b0)?;
    let rhs = k.lam(field_name, field_ty, rhs)?;
    let rhs = k.lam("i", minor_ty, rhs)?;
    let rhs = k.lam("m", motive_ty, rhs)?;

    k.add_inductive(vec![
        Declaration::Inductive {
            header: Kit::hdr(name, &[], sort),
            is_unsafe: false,
            num_params: 0,
            num_indices: 0,
            num_nested: 0,
            all: vec![String::from(name)],
            ctors: vec![String::from(ctor_name)],
            is_rec: false,
            is_reflexive: false,
            flags: InductiveFlags::V310,
        },
        Declaration::Constructor {
            header: Kit::hdr(ctor_name, &[], mk_ty),
            is_unsafe: false,
            induct: String::from(name),
            cidx: 0,
            num_params: 0,
            num_fields: 1,
        },
        Declaration::Recursor {
            header: Kit::hdr(rec_name, &["u"], rec_ty),
            is_unsafe: false,
            all: vec![String::from(name)],
            num_params: 0,
            num_indices: 0,
            num_motives: 1,
            num_minors: 1,
            rules: vec![RecursorRule {
                ctor: String::from(ctor_name),
                nfields: 1,
                rhs,
            }],
            k: false,
        },
    ])
}

fn add_owner(
    k: &mut Kit,
    name: &str,
    p_c: ExprId,
    gate_c: ExprId,
    field_name: &str,
    field_ty: ExprId,
    prop_only: bool,
) -> Res<()> {
    let ctor_name = format!("{name}.mk");
    let rec_name = format!("{name}.rec");
    let prop = k.prop()?;
    let owner_c = k.c(name, &[])?;
    let ctor_c = k.c(&ctor_name, &[])?;
    let b0 = k.bvar(0)?;
    let b1 = k.bvar(1)?;
    let b2 = k.bvar(2)?;

    let gate_h = k.app(gate_c, b0)?;
    let ind_ty = k.pi("h", p_c, gate_h)?;

    let owner_h = k.app(owner_c, b1)?;
    let mk_ty = k.pi(field_name, field_ty, owner_h)?;
    let mk_ty = k.pi("h", p_c, mk_ty)?;

    let (level_params, target_sort) = if prop_only {
        (vec![], prop)
    } else {
        let u = k.param("u")?;
        (vec!["u"], k.sort(u)?)
    };

    let owner_h_m = k.app(owner_c, b0)?;
    let motive_ty = k.arrow(owner_h_m, target_sort)?;

    let mk_h_field = k.apps(ctor_c, &[b2, b0])?;
    let m_mk = k.app(b1, mk_h_field)?;
    let minor_ty = k.pi(field_name, field_ty, m_mk)?;

    let owner_h_t = k.app(owner_c, b2)?;
    let m_t = k.app(b2, b0)?;
    let rec_ty = k.pi("t", owner_h_t, m_t)?;
    let rec_ty = k.pi("i", minor_ty, rec_ty)?;
    let rec_ty = k.pi("m", motive_ty, rec_ty)?;
    let rec_ty = k.pi("h", p_c, rec_ty)?;

    let rhs = k.app(b1, b0)?;
    let rhs = k.lam(field_name, field_ty, rhs)?;
    let rhs = k.lam("i", minor_ty, rhs)?;
    let rhs = k.lam("m", motive_ty, rhs)?;
    let rhs = k.lam("h", p_c, rhs)?;

    k.add_inductive(vec![
        Declaration::Inductive {
            header: Kit::hdr(name, &[], ind_ty),
            is_unsafe: false,
            num_params: 1,
            num_indices: 0,
            num_nested: 0,
            all: vec![String::from(name)],
            ctors: vec![ctor_name.clone()],
            is_rec: false,
            is_reflexive: false,
            flags: InductiveFlags::V310,
        },
        Declaration::Constructor {
            header: Kit::hdr(&ctor_name, &[], mk_ty),
            is_unsafe: false,
            induct: String::from(name),
            cidx: 0,
            num_params: 1,
            num_fields: 1,
        },
        Declaration::Recursor {
            header: Kit::hdr(&rec_name, &level_params, rec_ty),
            is_unsafe: false,
            all: vec![String::from(name)],
            num_params: 1,
            num_indices: 0,
            num_motives: 1,
            num_minors: 1,
            rules: vec![RecursorRule {
                ctor: ctor_name,
                nfields: 1,
                rhs,
            }],
            k: false,
        },
    ])
}

fn build_fixture() -> Res<Kit> {
    let mut k = Kit::new();
    add_false(&mut k)?;
    add_bool(&mut k)?;
    add_eq(&mut k)?;
    add_gate(&mut k)?;

    let prop = k.prop()?;
    let type0 = k.type0()?;
    let l0 = k.prop_level();
    let l1 = k.type_level()?;
    let l2 = k.type1_level()?;
    let false_c = k.c("False", &[])?;
    let bool_c = k.c("Bool", &[])?;
    let bfalse = k.c("Bool.false", &[])?;
    let gate_c = k.c("Gate", &[])?;
    let gate_mk = k.c("Gate.mk", &[])?;
    let gate_rec1 = k.c("Gate.rec", &[l1])?;
    let false_rec0 = k.c("False.rec", &[l0])?;
    let eq1 = k.c("Eq", &[l1])?;
    let eq_rec_2_1 = k.c("Eq.rec", &[l2, l1])?;
    let b0 = k.bvar(0)?;

    let eval_ty = k.arrow(gate_c, bool_c)?;
    let false_to_gate = k.arrow(false_c, gate_c)?;
    let false_to_bool = k.arrow(false_c, bool_c)?;
    let eval_motive = k.lam("t", gate_c, bool_c)?;
    let eval_minor_inner = k.lam("ih", false_to_bool, bfalse)?;
    let eval_minor = k.lam("f", false_to_gate, eval_minor_inner)?;
    let eval_body = k.apps(gate_rec1, &[eval_motive, eval_minor, b0])?;
    let eval_val = k.lam("g", gate_c, eval_body)?;
    k.add_def("eval", eval_ty, eval_val)?;

    let open_motive = k.lam("x", false_c, gate_c)?;
    let open_body = k.apps(false_rec0, &[open_motive, b0])?;
    let open_fn = k.lam("f", false_c, open_body)?;
    let open_val = k.app(gate_mk, open_fn)?;
    k.add_def("open", gate_c, open_val)?;

    let open_c = k.c("open", &[])?;
    k.add_opaque("seed", gate_c, open_c)?;

    let eval_c = k.c("eval", &[])?;
    let seed_c = k.c("seed", &[])?;
    let a_val = k.app(eval_c, seed_c)?;
    let b_val = k.app(eval_c, open_c)?;
    k.add_def("a", bool_c, a_val)?;
    k.add_def("b", bool_c, b_val)?;
    k.add_def("c", bool_c, bfalse)?;

    let a_c = k.c("a", &[])?;
    let b_c = k.c("b", &[])?;
    let c_c = k.c("c", &[])?;
    let p_val = k.apps(eq1, &[bool_c, a_c, b_c])?;
    let q_val = k.apps(eq1, &[bool_c, a_c, c_c])?;
    k.add_def("P", prop, p_val)?;
    k.add_def("Q", prop, q_val)?;

    let p_c = k.c("P", &[])?;
    let gate_ty = k.arrow(p_c, type0)?;
    let eq_bool_a_x = k.apps(eq1, &[bool_c, a_c, b0])?;
    let gate_m_inner = k.lam("e", eq_bool_a_x, type0)?;
    let gate_m = k.lam("x", bool_c, gate_m_inner)?;
    let gate_body = k.apps(eq_rec_2_1, &[bool_c, a_c, gate_m, prop, b_c, b0])?;
    let gate_val = k.lam("h", p_c, gate_body)?;
    k.add_def("gate", gate_ty, gate_val)?;

    let gate_fn = k.c("gate", &[])?;
    add_owner(&mut k, "Owner", p_c, gate_fn, "bit", bool_c, true)?;
    add_owner(&mut k, "PropOwner", p_c, gate_fn, "ev", p_c, false)?;
    add_box_inductive(
        &mut k,
        "GoodTypeBox",
        "GoodTypeBox.mk",
        "GoodTypeBox.rec",
        type0,
        "bit",
        bool_c,
    )?;
    add_box_inductive(
        &mut k,
        "GoodPropBox",
        "GoodPropBox.mk",
        "GoodPropBox.rec",
        prop,
        "ev",
        p_c,
    )?;
    add_witnesses(&mut k)?;
    Ok(k)
}

fn add_witnesses(k: &mut Kit) -> Res<()> {
    let prop = k.prop()?;
    let l0 = k.prop_level();
    let l1 = k.type_level()?;
    let false_c = k.c("False", &[])?;
    let bool_c = k.c("Bool", &[])?;
    let bfalse = k.c("Bool.false", &[])?;
    let gate_c = k.c("Gate", &[])?;
    let gate_rec0 = k.c("Gate.rec", &[l0])?;
    let eq1 = k.c("Eq", &[l1])?;
    let refl1 = k.c("Eq.refl", &[l1])?;
    let eval_c = k.c("eval", &[])?;
    let seed_c = k.c("seed", &[])?;
    let a_c = k.c("a", &[])?;
    let p_c = k.c("P", &[])?;
    let q_c = k.c("Q", &[])?;
    let false_to_gate = k.arrow(false_c, gate_c)?;
    let b0 = k.bvar(0)?;

    let eval_g = k.app(eval_c, b0)?;
    let aeq_ty = k.apps(eq1, &[bool_c, a_c, bfalse])?;
    let aeq_motive_body = k.apps(eq1, &[bool_c, eval_g, bfalse])?;
    let aeq_motive = k.lam("g", gate_c, aeq_motive_body)?;
    let b1 = k.bvar(1)?;
    let f_x = k.app(b1, b0)?;
    let eval_fx = k.app(eval_c, f_x)?;
    let ih_body = k.apps(eq1, &[bool_c, eval_fx, bfalse])?;
    let ih_ty = k.pi("x", false_c, ih_body)?;
    let refl_bool_false = k.apps(refl1, &[bool_c, bfalse])?;
    let aeq_minor_inner = k.lam("ih", ih_ty, refl_bool_false)?;
    let aeq_minor = k.lam("f", false_to_gate, aeq_minor_inner)?;
    let aeq_val = k.apps(gate_rec0, &[aeq_motive, aeq_minor, seed_c])?;
    k.add_thm("aEq", aeq_ty, aeq_val)?;

    let aeq_c = k.c("aEq", &[])?;
    k.add_opaque("w", q_c, aeq_c)?;

    let owner_c = k.c("Owner", &[])?;
    let prop_owner_c = k.c("PropOwner", &[])?;
    let as_prop_ty = k.arrow(p_c, prop)?;
    let owner_b0 = k.app(owner_c, b0)?;
    let as_prop_val = k.lam("h", p_c, owner_b0)?;
    let prop_owner_b0 = k.app(prop_owner_c, b0)?;
    let as_prop_p_val = k.lam("h", p_c, prop_owner_b0)?;
    k.add_def("asProp", as_prop_ty, as_prop_val)?;
    k.add_def("asPropP", as_prop_ty, as_prop_p_val)?;

    let w_c = k.c("w", &[])?;
    let as_prop_c = k.c("asProp", &[])?;
    let as_prop_p_c = k.c("asPropP", &[])?;
    let stuck_owner_val = k.app(as_prop_c, w_c)?;
    let stuck_prop_owner_val = k.app(as_prop_p_c, w_c)?;
    k.add_def("stuckOwner", prop, stuck_owner_val)?;
    k.add_def("stuckPropOwner", prop, stuck_prop_owner_val)?;

    let stuck_owner_c = k.c("stuckOwner", &[])?;
    let stuck_prop_owner_c = k.c("stuckPropOwner", &[])?;
    let type_box_c = k.c("GoodTypeBox", &[])?;
    let prop_box_c = k.c("GoodPropBox", &[])?;
    k.add_axiom("stuckVal", stuck_owner_c)?;
    k.add_axiom("stuckPropVal", stuck_prop_owner_c)?;
    k.add_axiom("typeBoxVal", type_box_c)?;
    k.add_axiom("propBoxVal", prop_box_c)?;
    Ok(())
}

#[test]
fn legacy_is_prop_rejects_stuck_sorts_and_preserves_valid_projections() -> Res<()> {
    let mut k = build_fixture()?;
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
