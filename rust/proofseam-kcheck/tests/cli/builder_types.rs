use super::builder::{CoreIds, NdjsonBuilder};

pub(crate) fn emit_list(b: &mut NdjsonBuilder, ids: &CoreIds) -> (u64, u64, u64, u64) {
    let list = b.name(0, "List");
    let list_nil = b.name(list, "nil");
    let list_cons = b.name(list, "cons");
    let list_rec = b.name(list, "rec");
    let list_ty = b.forall(0, ids.type_u, ids.type_u, "default");
    let list_u = b.c(list, &[ids.lu]);
    let list_b0 = b.app(list_u, ids.b0);
    let list_nil_ty = b.forall(0, ids.type_u, list_b0, "implicit");
    let list_b1 = b.app(list_u, ids.b1);
    let list_b2 = b.app(list_u, ids.b2);
    let list_cons_body = b.forall(0, list_b1, list_b2, "default");
    let list_cons_body = b.forall(0, ids.b0, list_cons_body, "default");
    let list_cons_ty = b.forall(0, ids.type_u, list_cons_body, "implicit");
    let list_motive_ty = b.forall(0, list_b0, ids.sort_u1, "default");
    let list_nil_u = b.c(list_nil, &[ids.lu]);
    let list_cons_u = b.c(list_cons, &[ids.lu]);
    let list_nil_b1 = b.app(list_nil_u, ids.b1);
    let list_m_nil = b.app(ids.b0, list_nil_b1);
    let list_cons_app = b.app3(list_cons_u, ids.b5, ids.b2, ids.b1);
    let list_m_cons_tail = b.app(ids.b3, ids.b0);
    let list_m_cons_res = b.app(ids.b4, list_cons_app);
    let list_minor_cons_body = b.forall(0, list_m_cons_tail, list_m_cons_res, "default");
    let list_b3 = b.app(list_u, ids.b3);
    let list_minor_cons_body = b.forall(0, list_b3, list_minor_cons_body, "default");
    let list_minor_cons_ty = b.forall(0, ids.b2, list_minor_cons_body, "default");
    let list_b3_major = b.app(list_u, ids.b3);
    let list_m_major = b.app(ids.b3, ids.b0);
    let list_rec_body = b.forall(0, list_b3_major, list_m_major, "default");
    let list_rec_body = b.forall(0, list_minor_cons_ty, list_rec_body, "default");
    let list_rec_body = b.forall(0, list_m_nil, list_rec_body, "default");
    let list_rec_body = b.forall(0, list_motive_ty, list_rec_body, "implicit");
    let list_rec_ty = b.forall(0, ids.type_u, list_rec_body, "implicit");
    let list_rhs_nil = b.lam(0, list_minor_cons_ty, ids.b1, "default");
    let list_rhs_nil = b.lam(0, list_m_nil, list_rhs_nil, "default");
    let list_rhs_nil = b.lam(0, list_motive_ty, list_rhs_nil, "implicit");
    let list_rhs_nil = b.lam(0, ids.type_u, list_rhs_nil, "implicit");
    let list_rec_u1u = b.c(list_rec, &[ids.lu1, ids.lu]);
    let list_ih_call = {
        let a = b.app3(list_rec_u1u, ids.b5, ids.b4, ids.b3);
        b.app2(a, ids.b2, ids.b0)
    };
    let list_cons_rhs_body = b.app3(ids.b2, ids.b1, ids.b0, list_ih_call);
    let list_b4 = b.app(list_u, ids.b4);
    let list_rhs_cons = b.lam(0, list_b4, list_cons_rhs_body, "default");
    let list_rhs_cons = b.lam(0, ids.b3, list_rhs_cons, "default");
    let list_rhs_cons = b.lam(0, list_minor_cons_ty, list_rhs_cons, "default");
    let list_rhs_cons = b.lam(0, list_m_nil, list_rhs_cons, "default");
    let list_rhs_cons = b.lam(0, list_motive_ty, list_rhs_cons, "implicit");
    let list_rhs_cons = b.lam(0, ids.type_u, list_rhs_cons, "implicit");
    let u = ids.u;
    let u1 = ids.u1;
    b.push(format!(
        r#"{{"inductive":{{"types":[{{"name":{list},"levelParams":[{u}],"type":{list_ty},"isUnsafe":false,"numParams":1,"numIndices":0,"numNested":0,"all":[{list}],"ctors":[{list_nil},{list_cons}],"isRec":true,"isReflexive":false}}],"ctors":[{{"name":{list_nil},"levelParams":[{u}],"type":{list_nil_ty},"isUnsafe":false,"induct":{list},"cidx":0,"numParams":1,"numFields":0}},{{"name":{list_cons},"levelParams":[{u}],"type":{list_cons_ty},"isUnsafe":false,"induct":{list},"cidx":1,"numParams":1,"numFields":2}}],"recs":[{{"name":{list_rec},"levelParams":[{u1},{u}],"type":{list_rec_ty},"isUnsafe":false,"all":[{list}],"numParams":1,"numIndices":0,"numMotives":1,"numMinors":2,"k":false,"rules":[{{"ctor":{list_nil},"nfields":0,"rhs":{list_rhs_nil}}},{{"ctor":{list_cons},"nfields":2,"rhs":{list_rhs_cons}}}]}}]}}}}"#
    ));
    (list, list_nil, list_cons, list_rec)
}

pub(crate) fn emit_string(
    b: &mut NdjsonBuilder,
    ids: &CoreIds,
    list_char: u64) -> (u64, u64, u64, u64,
) {
    let str_n = b.name(0, "String");
    let str_mk = b.name(str_n, "mk");
    let str_rec = b.name(str_n, "rec");
    let str_c = b.c(str_n, &[]);
    let str_mk_ty = b.forall(0, list_char, str_c, "default");
    let str_mk_c = b.c(str_mk, &[]);
    let str_motive_ty = b.forall(0, str_c, ids.sort_u, "default");
    let str_mk_b0 = b.app(str_mk_c, ids.b0);
    let str_m_mk = b.app(ids.b1, str_mk_b0);
    let str_minor_ty = b.forall(0, list_char, str_m_mk, "default");
    let str_m_major = b.app(ids.b2, ids.b0);
    let str_rec_body = b.forall(0, str_c, str_m_major, "default");
    let str_rec_body = b.forall(0, str_minor_ty, str_rec_body, "default");
    let str_rec_ty = b.forall(0, str_motive_ty, str_rec_body, "implicit");
    let str_rhs_body = b.app(ids.b1, ids.b0);
    let str_rhs = b.lam(0, list_char, str_rhs_body, "default");
    let str_rhs = b.lam(0, str_minor_ty, str_rhs, "default");
    let str_rhs = b.lam(0, str_motive_ty, str_rhs, "implicit");
    let u = ids.u;
    let type0 = ids.type0;
    b.push(format!(
        r#"{{"inductive":{{"types":[{{"name":{str_n},"levelParams":[],"type":{type0},"isUnsafe":false,"numParams":0,"numIndices":0,"numNested":0,"all":[{str_n}],"ctors":[{str_mk}],"isRec":false,"isReflexive":false}}],"ctors":[{{"name":{str_mk},"levelParams":[],"type":{str_mk_ty},"isUnsafe":false,"induct":{str_n},"cidx":0,"numParams":0,"numFields":1}}],"recs":[{{"name":{str_rec},"levelParams":[{u}],"type":{str_rec_ty},"isUnsafe":false,"all":[{str_n}],"numParams":0,"numIndices":0,"numMotives":1,"numMinors":1,"k":false,"rules":[{{"ctor":{str_mk},"nfields":1,"rhs":{str_rhs}}}]}}]}}}}"#
    ));
    (str_n, str_c, str_mk_c, str_rec)
}

pub(crate) fn emit_eq_and_false(b: &mut NdjsonBuilder, ids: &CoreIds) -> (u64, u64, u64, u64) {
    let eq_n = b.name(0, "Eq");
    let eq_refl = b.name(eq_n, "refl");
    let eq_rec = b.name(eq_n, "rec");
    let eq_ty = b.forall(0, ids.b1, ids.prop, "default");
    let eq_ty = b.forall(0, ids.b0, eq_ty, "default");
    let eq_ty = b.forall(0, ids.sort_u, eq_ty, "implicit");
    let eq_u = b.c(eq_n, &[ids.lu]);
    let eq_a_a = b.app3(eq_u, ids.b1, ids.b0, ids.b0);
    let eq_refl_ty = b.forall(0, ids.b0, eq_a_a, "default");
    let eq_refl_ty = b.forall(0, ids.sort_u, eq_refl_ty, "implicit");
    let eq_a_x_m = b.app3(eq_u, ids.b2, ids.b1, ids.b0);
    let eq_m_inner = b.forall(0, eq_a_x_m, ids.sort_u1, "default");
    let eq_motive_ty = b.forall(0, ids.b1, eq_m_inner, "default");
    let eq_refl_u = b.c(eq_refl, &[ids.lu]);
    let eq_refl_a = b.app2(eq_refl_u, ids.b2, ids.b1);
    let eq_minor_ty = b.app2(ids.b0, ids.b1, eq_refl_a);
    let eq_a_b = b.app3(eq_u, ids.b4, ids.b3, ids.b0);
    let eq_m_b_h = b.app2(ids.b3, ids.b1, ids.b0);
    let eq_rec_h = b.forall(0, eq_a_b, eq_m_b_h, "default");
    let eq_rec_b = b.forall(0, ids.b3, eq_rec_h, "default");
    let eq_rec_minor = b.forall(0, eq_minor_ty, eq_rec_b, "default");
    let eq_rec_motive = b.forall(0, eq_motive_ty, eq_rec_minor, "implicit");
    let eq_rec_a = b.forall(0, ids.b0, eq_rec_motive, "implicit");
    let eq_rec_ty = b.forall(0, ids.sort_u, eq_rec_a, "implicit");
    let eq_rhs = b.lam(0, eq_minor_ty, ids.b0, "default");
    let eq_rhs = b.lam(0, eq_motive_ty, eq_rhs, "implicit");
    let eq_rhs = b.lam(0, ids.b0, eq_rhs, "implicit");
    let eq_rhs = b.lam(0, ids.sort_u, eq_rhs, "implicit");
    let u = ids.u;
    let u1 = ids.u1;
    let prop = ids.prop;
    b.push(format!(
        r#"{{"inductive":{{"types":[{{"name":{eq_n},"levelParams":[{u}],"type":{eq_ty},"isUnsafe":false,"numParams":2,"numIndices":1,"numNested":0,"all":[{eq_n}],"ctors":[{eq_refl}],"isRec":false,"isReflexive":false}}],"ctors":[{{"name":{eq_refl},"levelParams":[{u}],"type":{eq_refl_ty},"isUnsafe":false,"induct":{eq_n},"cidx":0,"numParams":2,"numFields":0}}],"recs":[{{"name":{eq_rec},"levelParams":[{u1},{u}],"type":{eq_rec_ty},"isUnsafe":false,"all":[{eq_n}],"numParams":2,"numIndices":1,"numMotives":1,"numMinors":1,"k":true,"rules":[{{"ctor":{eq_refl},"nfields":0,"rhs":{eq_rhs}}}]}}]}}}}"#
    ));

    let false_n = b.name(0, "False");
    let false_rec = b.name(false_n, "rec");
    let false_c = b.c(false_n, &[]);
    let false_motive_ty = b.forall(0, false_c, ids.sort_u, "default");
    let false_m_major = b.app(ids.b1, ids.b0);
    let false_rec_body = b.forall(0, false_c, false_m_major, "default");
    let false_rec_ty = b.forall(0, false_motive_ty, false_rec_body, "implicit");
    b.push(format!(
        r#"{{"inductive":{{"types":[{{"name":{false_n},"levelParams":[],"type":{prop},"isUnsafe":false,"numParams":0,"numIndices":0,"numNested":0,"all":[{false_n}],"ctors":[],"isRec":false,"isReflexive":false}}],"ctors":[],"recs":[{{"name":{false_rec},"levelParams":[{u}],"type":{false_rec_ty},"isUnsafe":false,"all":[{false_n}],"numParams":0,"numIndices":0,"numMotives":1,"numMinors":0,"k":false,"rules":[]}}]}}}}"#
    ));
    (eq_n, eq_refl, eq_rec, false_c)
}

pub(crate) fn emit_lift(b: &mut NdjsonBuilder, ids: &CoreIds, quot: u64, rel: u64) {
    let (eq, _, _, _) = emit_eq_and_false(b, ids);
    let lift_name = b.name(quot, "lift");
    let eq = b.c(eq, &[ids.lu1]);
    let quot = b.c(quot, &[ids.lu]);
    let source = b.app2(quot, ids.b4, ids.b3);
    let result = b.forall(0, source, ids.b3, "default");
    let left = b.app(ids.b3, ids.b2);
    let right = b.app(ids.b3, ids.b1);
    let equal = b.app3(eq, ids.b4, left, right);
    let related = b.app2(ids.b4, ids.b1, ids.b0);
    let respects = b.forall(0, related, equal, "default");
    let respects = b.forall(0, ids.b4, respects, "default");
    let respects = b.forall(0, ids.b3, respects, "default");
    let function = b.forall(0, ids.b2, ids.b1, "default");
    let ty = b.forall(0, respects, result, "default");
    let ty = b.forall(0, function, ty, "default");
    let ty = b.forall(0, ids.sort_u1, ty, "implicit");
    let ty = b.forall(0, rel, ty, "implicit");
    let ty = b.forall(0, ids.sort_u, ty, "implicit");
    let (u, v) = (ids.u, ids.u1);
    b.push(format!(
        r#"{{"quot":{{"kind":"lift","levelParams":[{u},{v}],"name":{lift_name},"type":{ty}}}}}"#
    ));
}
