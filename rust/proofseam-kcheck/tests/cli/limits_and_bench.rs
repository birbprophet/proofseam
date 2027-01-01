use super::builder::{CoreIds, NdjsonBuilder, accept, emit_nat};
use super::builder_types::emit_eq_and_false;
use super::streams::meta_line;
use super::{FAMILIES, reject, reject_standard, run_cli, run_standard};

pub fn nested_applications(count: u32) -> String {
    let mut b = NdjsonBuilder::new();
    let ids = CoreIds::new(&mut b);
    let nat = emit_nat(&mut b, &ids);
    let step = b.lam(0, nat, ids.b0, "default");
    let mut value = b.nat_lit("0");
    for _ in 0..count {
        value = b.app(step, value);
    }
    let name = b.name(0, "nested");
    b.definition(name, "", nat, value);
    b.finish()
}

pub fn resource_limits_fail_closed_with_a_diagnostic() -> Result<(), String> {
    let mut chain = NdjsonBuilder::new();
    let mut level = 0;
    for _ in 0..300_000 {
        level = chain.lvl_succ(level);
    }
    let ty = chain.sort(level);
    let name = chain.name(0, "chain");
    chain.definition(name, "", ty, ty);
    reject(&chain.finish(), "universe level limit exceeded")?;

    let deep = nested_applications(100_000);
    reject(&deep, "recursion depth limit exceeded")?;
    reject_standard(
        &["--max-nodes", "1000"],
        &deep,
        "external id limit exceeded",
    )?;
    let shallow = nested_applications(100);
    accept(&shallow)?;
    reject_standard(
        &["--max-depth=50"],
        &shallow,
        "recursion depth limit exceeded",
    )?;
    reject_standard(&["--max-steps", "50"], &shallow, "step limit exceeded")?;
    let raised = run_standard(&["--max-depth", "250000", "--max-steps=2000000000"], &deep)?;
    assert!(
        raised.status.success(),
        "{}",
        String::from_utf8_lossy(&raised.stderr)
    );
    for flag in ["--max-steps", "--max-depth", "--max-nodes"] {
        for value in ["0", "-1", "many", "99999999999999999999"] {
            let output = run_cli(&[flag, value, "-"], "")?;
            assert_eq!(output.status.code(), Some(2));
        }
    }
    Ok(())
}

pub fn quadratic_names_and_literals_fail_closed() -> Result<(), String> {
    let mut names = NdjsonBuilder::new();
    let mut name = 0;
    for _ in 0..2_000 {
        name = names.name(name, &"n".repeat(64));
    }
    reject_standard(
        &["--max-nodes", "100000"],
        &names.finish(),
        "name limit exceeded",
    )?;
    let mut literal = NdjsonBuilder::new();
    literal.nat_lit(&"9".repeat(2 << 20));
    reject(&literal.finish(), "natural literal limit exceeded")?;
    accept(&squared("3", 2, "81"))?;
    reject(
        &squared("18446744073709551616", 40, "0"),
        "kernel reduction step limit exceeded",
    )
}

pub fn repeated_records_and_literal_conversion_fail_closed() -> Result<(), String> {
    for (key, first, record) in [
        ("in", 1_u32, r#""str":{"pre":0,"str":"a"}"#),
        ("il", 1, r#""succ":0"#),
        ("ie", 0, r#""sort":0"#),
    ] {
        let lines: Vec<String> = std::iter::once(meta_line("3.1.0"))
            .chain(
                (first..first.saturating_add(9)).map(|id| format!("{{\"{key}\":{id},{record}}}")),
            )
            .collect();
        reject_standard(
            &["--parse-only", "--max-nodes", "8"],
            &lines.join("\n"),
            "external id limit exceeded",
        )?;
    }
    let mut mixed = NdjsonBuilder::new();
    for _ in 0..3 {
        let name = mixed.name(0, "a");
        let level = mixed.lvl_param(name);
        mixed.sort(level);
    }
    reject_standard(
        &["--max-nodes", "8"],
        &mixed.finish(),
        "external id limit exceeded",
    )?;
    let mut large = NdjsonBuilder::new();
    large.nat_lit(&"9".repeat(1 << 20));
    reject_standard(
        &["--max-steps", "50"],
        &large.finish(),
        "natural literal conversion step limit exceeded",
    )?;
    let mut many = NdjsonBuilder::new();
    for _ in 0..51 {
        many.nat_lit("7");
    }
    reject_standard(
        &["--max-steps", "50"],
        &many.finish(),
        "natural literal conversion step limit exceeded",
    )
}

pub fn squared(base: &str, rounds: u32, expected: &str) -> String {
    let mut b = NdjsonBuilder::new();
    let ids = CoreIds::new(&mut b);
    let nat = emit_nat(&mut b, &ids);
    let (eq, refl, _, _) = emit_eq_and_false(&mut b, &ids);
    let prefix = b.name(0, "Nat");
    let rec = b.name(prefix, "rec");
    let succ = b.name(prefix, "succ");
    let rec = b.c(rec, &[ids.l1]);
    let succ = b.c(succ, &[]);
    let motive = b.lam(0, nat, nat, "default");
    let ty = b.forall(0, nat, nat, "default");
    let ty = b.forall(0, nat, ty, "default");
    let zero = b.nat_lit("0");
    let increment = b.app(succ, ids.b0);
    let mut operation = 0;
    for (label, base, step) in [("add", ids.b1, increment), ("mul", zero, 0)] {
        let step = if label == "mul" {
            b.app2(operation, ids.b0, ids.b3)
        } else {
            step
        };
        let step = b.lam(0, nat, step, "default");
        let step = b.lam(0, nat, step, "default");
        let body = b.app3(rec, motive, base, step);
        let body = b.app(body, ids.b0);
        let body = b.lam(0, nat, body, "default");
        let body = b.lam(0, nat, body, "default");
        let name = b.name(prefix, label);
        b.definition(name, "", ty, body);
        operation = b.c(name, &[]);
    }
    let mut value = b.nat_lit(base);
    for _ in 0..rounds {
        value = b.app2(operation, value, value);
    }
    let expected = b.nat_lit(expected);
    let eq = b.c(eq, &[ids.l1]);
    let refl = b.c(refl, &[ids.l1]);
    let goal = b.app3(eq, nat, value, expected);
    let proof = b.app2(refl, nat, expected);
    b.theorem("squared", goal, proof);
    b.finish()
}

pub fn deep_lambda() -> String {
    let mut b = NdjsonBuilder::new();
    let name = b.name(0, "deepLambda");
    let prop = b.sort(0);
    let mut ty = b.bvar(1024);
    let mut value = b.bvar(0);
    for idx in (0..1024).rev() {
        let domain = b.bvar(idx);
        ty = b.forall(0, domain, ty, "default");
        value = b.lam(0, domain, value, "default");
    }
    ty = b.forall(0, prop, ty, "default");
    value = b.lam(0, prop, value, "default");
    b.push(format!(
        r#"{{"thm":{{"name":{name},"levelParams":[],"type":{ty},"value":{value},"all":[{name}]}}}}"#
    ));
    b.finish()
}

pub fn deep_recursion() -> String {
    let stream = FAMILIES.replace(r#""natVal":"2""#, r#""natVal":"192""#);
    assert_ne!(stream, FAMILIES);
    stream
}

pub fn checks_deep_streams() -> Result<(), String> {
    for stream in [deep_lambda(), deep_recursion()] {
        let out = run_cli(&["--strict-axioms", "-"], &stream)?;
        assert!(
            out.status.success(),
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
    }
    Ok(())
}
