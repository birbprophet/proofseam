use super::builder::{CoreIds, NdjsonBuilder, accept, emit_bool, emit_char, emit_nat};
use super::builder_types::{emit_eq_and_false, emit_lift, emit_list, emit_string};
use super::{SCALING, SHIFT_RIGHT, reject};

pub(crate) fn rejects_forged_nat_beq_zero_axiom_false() -> Result<(), String> {
    let mut b = NdjsonBuilder::version("3.1.0");
    let ids = CoreIds::new(&mut b);
    let nat = emit_nat(&mut b, &ids);
    let (boolean, f, _, rec) = emit_bool(&mut b, &ids);
    let (_, _, _, bottom) = emit_eq_and_false(&mut b, &ids);
    let n = b.name(0, "Nat");
    let beq = b.name(n, "beq");
    let ty = b.forall(0, nat, boolean, "default");
    let ty = b.forall(0, nat, ty, "default");
    let value = b.lam(0, nat, f, "default");
    let value = b.lam(0, nat, value, "default");
    b.definition(beq, "", ty, value);
    let identity = b.forall(0, ids.b0, ids.b1, "default");
    let trivial = b.forall(0, ids.prop, identity, "default");
    let identity = b.lam(0, ids.b0, ids.b0, "default");
    let proof = b.lam(0, ids.prop, identity, "default");
    let motive = b.lam(0, boolean, ids.prop, "default");
    let cases = b.c(rec, &[ids.l1]);
    let predicate = b.app3(cases, motive, trivial, bottom);
    let op = b.c(beq, &[]);
    let test = b.app2(op, ids.b0, ids.b0);
    let goal = b.app(predicate, test);
    let goal = b.forall(0, nat, goal, "default");
    let witness = b.lam(0, nat, proof, "default");
    b.theorem("witness", goal, witness);
    let witness = b.name(0, "witness");
    let witness = b.c(witness, &[]);
    let zero = b.nat_lit("0");
    let applied = b.app(witness, zero);
    let mut control = b.clone();
    control.theorem("control", trivial, applied);
    accept(&control.finish())?;
    b.theorem("invalid", bottom, applied);
    reject(&b.finish(), "type mismatch")
}

pub(crate) fn noncanonical_operations_follow_their_declared_bodies() -> Result<(), String> {
    for (part, lhs, rhs, native) in [
        ("add", "1", "2", "3"),
        ("sub", "4", "1", "3"),
        ("mul", "2", "3", "6"),
        ("div", "9", "3", "3"),
        ("mod", "5", "3", "2"),
        ("shiftLeft", "3", "2", "12"),
        ("shiftRight", "12", "2", "3"),
        ("pow", "2", "3", "8"),
        ("beq", "0", "0", "true"),
        ("ble", "0", "1", "true"),
    ] {
        let mut b = NdjsonBuilder::version("3.1.0");
        let ids = CoreIds::new(&mut b);
        let nat = emit_nat(&mut b, &ids);
        let (boolean, f, t, _) = emit_bool(&mut b, &ids);
        let (eq, refl, _, _) = emit_eq_and_false(&mut b, &ids);
        let (result, constant, wrong) = if native == "true" {
            (boolean, f, t)
        } else {
            (nat, b.nat_lit("0"), b.nat_lit(native))
        };
        let prefix = b.name(0, "Nat");
        let name = b.name(prefix, part);
        let ty = b.forall(0, nat, result, "default");
        let ty = b.forall(0, nat, ty, "default");
        let body = b.lam(0, nat, constant, "default");
        let body = b.lam(0, nat, body, "default");
        b.definition(name, "", ty, body);
        let left = b.nat_lit(lhs);
        let right = b.nat_lit(rhs);
        let op = b.c(name, &[]);
        let call = b.app2(op, left, right);
        let eq = b.c(eq, &[ids.l1]);
        let refl = b.c(refl, &[ids.l1]);
        let proof = b.app2(refl, result, call);
        let correct = b.app3(eq, result, call, constant);
        let mut control = b.clone();
        control.theorem("control", correct, proof);
        accept(&control.finish())?;
        let incorrect = b.app3(eq, result, call, wrong);
        b.theorem("invalid", incorrect, proof);
        reject(&b.finish(), "type mismatch")?;
    }
    Ok(())
}

pub(crate) fn certified_shift_and_power_evaluate_large_literals() -> Result<(), String> {
    accept(SCALING)?;
    for (value, wrong) in [
        ("3541774862152233910272", "3541774862152233910273"),
        ("717897987691852588770249", "717897987691852588770248"),
    ] {
        let from = format!(r#""natVal":"{value}""#);
        assert_eq!(SCALING.matches(&from).count(), 1);
        reject(
            &SCALING.replace(&from, &format!(r#""natVal":"{wrong}""#)),
            "type mismatch",
        )?;
    }
    Ok(())
}

pub(crate) fn right_shift_by_a_huge_count_requires_certified_division() -> Result<(), String> {
    accept(SHIFT_RIGHT)?;
    for (from, to, reason) in [
        (
            r#""natVal":"0""#,
            r#""natVal":"1""#,
            "line 301: type mismatch",
        ),
        (
            "div_rec_fuel_lemma",
            "renamed_fuel_lemma",
            "line 301: kernel recursion depth limit exceeded",
        ),
    ] {
        assert_eq!(SHIFT_RIGHT.matches(from).count(), 1);
        reject(&SHIFT_RIGHT.replace(from, to), reason)?;
    }
    Ok(())
}

pub(crate) fn checks_primitive_constructor_names_and_large_recursive_add() -> Result<(), String> {
    let mut b = NdjsonBuilder::version("3.1.0");
    let ids = CoreIds::new(&mut b);
    let nat = emit_nat(&mut b, &ids);
    emit_bool(&mut b, &ids);
    let families = b.lines.join("\n");
    for ctor in ["zero", "succ", "false", "true"] {
        reject(
            &families.replace(&format!(r#""str":"{ctor}""#), r#""str":"other""#),
            "invalid primitive constructors",
        )?;
    }
    let (eq, refl, _, _) = emit_eq_and_false(&mut b, &ids);
    let n = b.name(0, "Nat");
    let rec = b.name(n, "rec");
    let succ = b.name(n, "succ");
    let add = b.name(n, "add");
    let rec = b.c(rec, &[ids.l1]);
    let succ = b.c(succ, &[]);
    let motive = b.lam(0, nat, nat, "default");
    let step = b.app(succ, ids.b0);
    let step = b.lam(0, nat, step, "default");
    let step = b.lam(0, nat, step, "default");
    let body = b.app3(rec, motive, ids.b1, step);
    let body = b.app(body, ids.b0);
    let body = b.lam(0, nat, body, "default");
    let body = b.lam(0, nat, body, "default");
    let ty = b.forall(0, nat, nat, "default");
    let ty = b.forall(0, nat, ty, "default");
    b.definition(add, "", ty, body);
    let add = b.c(add, &[]);
    let x = b.nat_lit("5");
    let y = b.nat_lit("10000000");
    let sum = b.nat_lit("10000005");
    let call = b.app2(add, x, y);
    let eq = b.c(eq, &[ids.l1]);
    let refl = b.c(refl, &[ids.l1]);
    let ty = b.app3(eq, nat, call, sum);
    let proof = b.app2(refl, nat, sum);
    b.theorem("large", ty, proof);
    accept(&b.finish())
}

pub(crate) fn quotient_constructor_requires_the_primitive_quotient() -> Result<(), String> {
    for forged in [false, true] {
        let mut b = NdjsonBuilder::version("3.1.0");
        let ids = CoreIds::new(&mut b);
        let quot = b.name(0, "Quot");
        let mk = b.name(quot, "mk");
        let u = ids.u;
        let rel = b.forall(0, ids.b1, ids.prop, "default");
        let rel = b.forall(0, ids.b0, rel, "default");
        let ty = b.forall(0, rel, ids.sort_u, "default");
        let ty = b.forall(0, ids.sort_u, ty, "implicit");
        if forged {
            let body = b.lam(0, rel, ids.b1, "default");
            let body = b.lam(0, ids.sort_u, body, "implicit");
            b.definition(quot, &u.to_string(), ty, body);
        } else {
            b.push(format!(
                r#"{{"quot":{{"kind":"type","levelParams":[{u}],"name":{quot},"type":{ty}}}}}"#
            ));
        }
        let head = b.c(quot, &[ids.lu]);
        let result = b.app2(head, ids.b2, ids.b1);
        let ty = b.forall(0, ids.b1, result, "default");
        let ty = b.forall(0, rel, ty, "default");
        let ty = b.forall(0, ids.sort_u, ty, "implicit");
        let mut fake_ctor = b.clone();
        b.push(format!(
            r#"{{"quot":{{"kind":"ctor","levelParams":[{u}],"name":{mk},"type":{ty}}}}}"#
        ));
        if forged {
            reject(&b.finish(), "invalid quotient declaration: Quot.mk")?;
        } else {
            emit_lift(&mut b, &ids, quot, rel);
            let valid = b.finish();
            accept(&valid)?;
            reject(
                &valid.replace(r#""str":"refl""#, r#""str":"other""#),
                "invalid quotient declaration: Quot.lift",
            )?;
            let ty = fake_ctor.forall(0, ids.prop, ids.prop, "default");
            let body = fake_ctor.lam(0, ids.prop, ids.b0, "default");
            fake_ctor.definition(mk, "", ty, body);
            emit_lift(&mut fake_ctor, &ids, quot, rel);
            reject(
                &fake_ctor.finish(),
                "invalid quotient declaration: Quot.lift",
            )?;
        }
    }
    Ok(())
}

pub(crate) fn recursors_strip_only_definitionally_equal_annotations() -> Result<(), String> {
    for wrapper in ["optParam", "autoParam", "semiOutParam", "outParam"] {
        for forged in [false, true] {
            let mut b = NdjsonBuilder::version("3.1.0");
            let ids = CoreIds::new(&mut b);
            let nat = emit_nat(&mut b, &ids);
            let (boolean, _, _, _) = emit_bool(&mut b, &ids);
            let name = b.name(0, wrapper);
            let head = b.c(name, &[]);
            let field = b.app(head, nat);
            let (result, body, field) = if matches!(wrapper, "optParam" | "autoParam") {
                let domain = if wrapper == "optParam" { ids.b0 } else { nat };
                let result = b.forall(0, domain, ids.type0, "default");
                let body = b.lam(0, domain, if forged { boolean } else { ids.b1 }, "default");
                let zero = b.nat_lit("0");
                (result, body, b.app(field, zero))
            } else {
                (ids.type0, if forged { boolean } else { ids.b0 }, field)
            };
            let ty = b.forall(0, ids.type0, result, "default");
            let value = b.lam(0, ids.type0, body, "default");
            b.definition(name, "", ty, value);
            emit_char(&mut b, &ids, nat, field);
            if forged {
                reject(&b.finish(), "recursor signature mismatch")?;
            } else {
                accept(&b.finish())?;
            }
        }
    }
    Ok(())
}

pub(crate) fn constructor_elimination_sort_with_nested_imax() -> Result<(), String> {
    let mut b = NdjsonBuilder::version("3.1.0");
    let ids = CoreIds::new(&mut b);
    let r = b.name(0, "R");
    let elim = b.name(r, "ctorElimType");
    let su = b.lvl_succ(ids.lu);
    let inner = b.level_pair("imax", su, ids.lu1);
    let nested = b.level_pair("imax", su, inner);
    let declared = b.level_pair("max", ids.l1, nested);
    let reduced = b.level_pair("max", ids.l1, inner);
    let declared = b.sort(declared);
    let reduced = b.sort(reduced);
    let domain = b.sort(inner);
    let lift = b.forall(0, domain, reduced, "default");
    let fields = b.forall(0, ids.b3, ids.b3, "default");
    let fields = b.forall(0, ids.b2, fields, "default");
    let branch = b.app(ids.b0, fields);
    let value = b.lam(0, lift, branch, "default");
    let value = b.lam(0, ids.sort_u1, value, "default");
    let value = b.lam(0, ids.type_u, value, "default");
    let ty = b.forall(0, lift, declared, "default");
    let ty = b.forall(0, ids.sort_u1, ty, "default");
    let ty = b.forall(0, ids.type_u, ty, "default");
    b.definition(elim, &format!("{},{}", ids.u, ids.u1), ty, value);
    let stream = b.finish();
    accept(&stream)?;
    reject(
        &stream.replace(
            &format!(r#""imax":[{su},{inner}]"#),
            &format!(r#""max":[{su},{inner}]"#),
        ),
        "type mismatch",
    )
}

pub(crate) fn str_lit_env_toggle_exploit_stream() -> String {
    let mut b = NdjsonBuilder::new();
    let ids = CoreIds::new(&mut b);
    let nat_c = emit_nat(&mut b, &ids);
    let (ch_c, ch_of_nat_c) = emit_char(&mut b, &ids, nat_c, nat_c);
    let (list, list_nil, list_cons, list_rec) = emit_list(&mut b, &ids);
    let list_zero = b.c(list, &[0]);
    let list_char = b.app(list_zero, ch_c);
    let (str_n, str_c, str_mk_c, str_rec) = emit_string(&mut b, &ids, list_char);
    let (eq_n, eq_refl, eq_rec, false_c) = emit_eq_and_false(&mut b, &ids);

    let lit_a = b.str_lit("a");
    let nat_97 = b.nat_lit("97");
    let ch_97 = b.app(ch_of_nat_c, nat_97);
    let list_nil_0 = b.c(list_nil, &[0]);
    let list_cons_0 = b.c(list_cons, &[0]);
    let nil_char = b.app(list_nil_0, ch_c);
    let char_list_a = b.app3(list_cons_0, ch_c, ch_97, nil_char);
    let str_mk_a = b.app(str_mk_c, char_list_a);
    let str_mk_empty = b.app(str_mk_c, nil_char);
    let eq_1 = b.c(eq_n, &[ids.l1]);
    let eq_refl_1 = b.c(eq_refl, &[ids.l1]);
    let str_lit_old = b.name(0, "strLitOld");
    let str_lit_old_ty = b.app3(eq_1, str_c, lit_a, str_mk_a);
    let str_lit_old_val = b.app2(eq_refl_1, str_c, lit_a);
    b.push(format!(
        r#"{{"thm":{{"name":{str_lit_old},"levelParams":[],"type":{str_lit_old_ty},"value":{str_lit_old_val},"all":[{str_lit_old}]}}}}"#
    ));

    let str_of_list = b.name(str_n, "ofList");
    let str_of_list_ty = b.forall(0, list_char, str_c, "default");
    let str_of_list_val = b.lam(0, list_char, str_mk_empty, "default");
    b.push(format!(
        r#"{{"def":{{"name":{str_of_list},"levelParams":[],"type":{str_of_list_ty},"value":{str_of_list_val},"hints":"abbrev","safety":"safe","all":[{str_of_list}]}}}}"#
    ));

    let true_p_inner = b.forall(0, ids.b0, ids.b1, "default");
    let true_p = b.forall(0, ids.prop, true_p_inner, "default");
    let true_p_val_inner = b.lam(0, ids.b0, ids.b0, "default");
    let true_p_val = b.lam(0, ids.prop, true_p_val_inner, "default");
    let list_rec_10 = b.c(list_rec, &[ids.l1, 0]);
    let list_const_prop = b.lam(0, list_char, ids.prop, "default");
    let list_cons_false_ih = b.lam(0, ids.prop, false_c, "default");
    let list_cons_false_tl = b.lam(0, list_char, list_cons_false_ih, "default");
    let list_cons_false = b.lam(0, ch_c, list_cons_false_tl, "default");
    let is_nil = b.app3(list_rec_10, ch_c, list_const_prop, true_p);
    let is_nil = b.app(is_nil, list_cons_false);
    let str_rec_1 = b.c(str_rec, &[ids.l1]);
    let str_const_prop = b.lam(0, str_c, ids.prop, "default");
    let is_empty_str = b.app2(str_rec_1, str_const_prop, is_nil);
    let is_empty_b1 = b.app(is_empty_str, ids.b1);
    let eq_a_b_for_m = b.app3(eq_1, str_c, lit_a, ids.b0);
    let bad_motive_inner = b.lam(0, eq_a_b_for_m, is_empty_b1, "default");
    let bad_motive = b.lam(0, str_c, bad_motive_inner, "default");
    let eq_rec_01 = b.c(eq_rec, &[0, ids.l1]);
    let str_lit_old_c = b.c(str_lit_old, &[]);
    let bad_val = b.app3(eq_rec_01, str_c, lit_a, bad_motive);
    let bad_val = b.app3(bad_val, true_p_val, str_mk_a, str_lit_old_c);
    let bad_n = b.name(0, "bad");
    b.push(format!(
        r#"{{"thm":{{"name":{bad_n},"levelParams":[],"type":{false_c},"value":{bad_val},"all":[{bad_n}]}}}}"#
    ));
    b.finish()
}

pub(crate) fn rejects_str_lit_env_toggle_zero_axiom_false() -> Result<(), String> {
    reject(
        &str_lit_env_toggle_exploit_stream(),
        "unknown constant: String.ofList",
    )
}
