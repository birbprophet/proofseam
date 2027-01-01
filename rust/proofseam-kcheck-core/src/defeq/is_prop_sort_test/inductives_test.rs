use alloc::string::String;
use alloc::vec;

use super::{Kit, Res};
use crate::env::{Declaration, InductiveFlags, RecursorRule};

pub(super) fn add_false(k: &mut Kit) -> Res<()> {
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

pub(super) fn add_bool(k: &mut Kit) -> Res<()> {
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

pub(super) fn add_eq(k: &mut Kit) -> Res<()> {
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

pub(super) fn add_gate(k: &mut Kit) -> Res<()> {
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
