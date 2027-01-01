use alloc::format;
use alloc::string::String;
use alloc::vec;

use super::inductives_test::{add_bool, add_eq, add_false, add_gate};
use super::{Kit, Res};
use crate::env::{Declaration, InductiveFlags, RecursorRule};
use crate::expr::ExprId;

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

pub(super) fn build_fixture() -> Res<Kit> {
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
