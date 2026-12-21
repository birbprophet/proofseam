use std::io::Write;
use std::process::{Command, Output, Stdio};

fn run_cli(args: &[&str], stdin_data: &str) -> Result<Output, String> {
    let bin = env!("CARGO_BIN_EXE_proofseam-kcheck");
    let mut child = Command::new(bin)
        .args(args)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|err| format!("spawn failed: {err}"))?;
    if let Some(mut stdin) = child.stdin.take() {
        stdin
            .write_all(stdin_data.as_bytes())
            .map_err(|err| format!("stdin write failed: {err}"))?;
    }
    child
        .wait_with_output()
        .map_err(|err| format!("wait failed: {err}"))
}

fn meta_line(format_version: &str) -> String {
    format!(
        "{{\"meta\":{{\"exporter\":{{\"name\":\"lean4export\",\"version\":\"{format_version}\"}},\"format\":{{\"version\":\"{format_version}\"}},\"lean\":{{\"version\":\"4.36.0\",\"githash\":\"0000000000000000000000000000000000000000\"}}}}}}"
    )
}

fn valid_stream(format_version: &str) -> String {
    [
        meta_line(format_version),
        String::from("{\"in\":1,\"str\":{\"pre\":0,\"str\":\"propext\"}}"),
        String::from("{\"in\":2,\"str\":{\"pre\":0,\"str\":\"u\"}}"),
        String::from("{\"in\":3,\"str\":{\"pre\":0,\"str\":\"myId\"}}"),
        String::from("{\"in\":4,\"str\":{\"pre\":0,\"str\":\"propIdThm\"}}"),
        String::from("{\"in\":5,\"str\":{\"pre\":0,\"str\":\"myOpaque\"}}"),
        String::from("{\"in\":6,\"str\":{\"pre\":0,\"str\":\"Quot\"}}"),
        String::from("{\"in\":7,\"str\":{\"pre\":0,\"str\":\"MyInd\"}}"),
        String::from("{\"in\":8,\"str\":{\"pre\":7,\"str\":\"mk\"}}"),
        String::from("{\"in\":9,\"str\":{\"pre\":7,\"str\":\"rec\"}}"),
        String::from("{\"in\":10,\"str\":{\"pre\":0,\"str\":\"a\"}}"),
        String::from("{\"in\":11,\"str\":{\"pre\":0,\"str\":\"x\"}}"),
        String::from("{\"il\":1,\"param\":2}"),
        String::from("{\"il\":2,\"succ\":0}"),
        String::from("{\"ie\":0,\"sort\":0}"),
        String::from("{\"ie\":1,\"sort\":1}"),
        String::from("{\"ie\":2,\"sort\":2}"),
        String::from("{\"ie\":3,\"bvar\":0}"),
        String::from("{\"ie\":4,\"bvar\":1}"),
        String::from(
            "{\"ie\":5,\"forallE\":{\"name\":11,\"type\":3,\"body\":4,\"binderInfo\":\"default\"}}",
        ),
        String::from(
            "{\"ie\":6,\"forallE\":{\"name\":10,\"type\":1,\"body\":5,\"binderInfo\":\"implicit\"}}",
        ),
        String::from(
            "{\"ie\":7,\"lam\":{\"name\":11,\"type\":3,\"body\":3,\"binderInfo\":\"default\"}}",
        ),
        String::from(
            "{\"ie\":8,\"lam\":{\"name\":10,\"type\":1,\"body\":7,\"binderInfo\":\"implicit\"}}",
        ),
        String::from(
            "{\"ie\":9,\"forallE\":{\"name\":10,\"type\":0,\"body\":5,\"binderInfo\":\"default\"}}",
        ),
        String::from("{\"ie\":10,\"const\":{\"name\":3,\"us\":[0]}}"),
        String::from(
            "{\"ie\":11,\"letE\":{\"name\":11,\"type\":9,\"value\":10,\"body\":3,\"nondep\":false}}",
        ),
        String::from(
            "{\"ie\":12,\"forallE\":{\"name\":0,\"type\":4,\"body\":0,\"binderInfo\":\"default\"}}",
        ),
        String::from(
            "{\"ie\":13,\"forallE\":{\"name\":0,\"type\":3,\"body\":12,\"binderInfo\":\"default\"}}",
        ),
        String::from(
            "{\"ie\":14,\"forallE\":{\"name\":0,\"type\":13,\"body\":1,\"binderInfo\":\"default\"}}",
        ),
        String::from(
            "{\"ie\":15,\"forallE\":{\"name\":10,\"type\":1,\"body\":14,\"binderInfo\":\"implicit\"}}",
        ),
        String::from("{\"ie\":16,\"const\":{\"name\":7,\"us\":[]}}"),
        String::from(r#"{"ie":17,"const":{"name":8,"us":[]}}"#),
        String::from(r#"{"ie":18,"forallE":{"name":0,"type":16,"body":1,"binderInfo":"default"}}"#),
        String::from(r#"{"ie":19,"app":{"fn":3,"arg":17}}"#),
        String::from(r#"{"ie":20,"bvar":2}"#),
        String::from(r#"{"ie":21,"app":{"fn":20,"arg":3}}"#),
        String::from(r#"{"ie":22,"forallE":{"name":0,"type":16,"body":21,"binderInfo":"default"}}"#),
        String::from(r#"{"ie":23,"forallE":{"name":0,"type":19,"body":22,"binderInfo":"default"}}"#),
        String::from(r#"{"ie":24,"forallE":{"name":0,"type":18,"body":23,"binderInfo":"default"}}"#),
        String::from(r#"{"ie":25,"lam":{"name":0,"type":19,"body":3,"binderInfo":"default"}}"#),
        String::from(r#"{"ie":26,"lam":{"name":0,"type":18,"body":25,"binderInfo":"default"}}"#),
        String::from("{\"axiom\":{\"name\":1,\"levelParams\":[],\"type\":9,\"isUnsafe\":false}}"),
        String::from(
            "{\"def\":{\"name\":3,\"levelParams\":[2],\"type\":6,\"value\":8,\"hints\":\"abbrev\",\"safety\":\"safe\",\"all\":[3]}}",
        ),
        String::from(
            "{\"thm\":{\"name\":4,\"levelParams\":[],\"type\":9,\"value\":11,\"all\":[4]}}",
        ),
        String::from(
            "{\"opaque\":{\"name\":5,\"levelParams\":[2],\"type\":6,\"value\":8,\"isUnsafe\":false,\"all\":[5]}}",
        ),
        String::from("{\"quot\":{\"name\":6,\"levelParams\":[2],\"type\":15,\"kind\":\"type\"}}"),
        String::from(
            "{\"inductive\":{\"types\":[{\"name\":7,\"levelParams\":[],\"type\":2,\"isUnsafe\":false,\"numParams\":0,\"numIndices\":0,\"numNested\":0,\"all\":[7],\"ctors\":[8],\"isRec\":false,\"isReflexive\":false}],\"ctors\":[{\"name\":8,\"levelParams\":[],\"type\":16,\"isUnsafe\":false,\"induct\":7,\"cidx\":0,\"numParams\":0,\"numFields\":0}],\"recs\":[{\"name\":9,\"levelParams\":[2],\"type\":24,\"isUnsafe\":false,\"all\":[7],\"numParams\":0,\"numIndices\":0,\"numMotives\":1,\"numMinors\":1,\"k\":false,\"rules\":[{\"ctor\":8,\"nfields\":0,\"rhs\":26}]}]}}",
        ),
    ]
    .join("\n")
}

#[test]
fn accepts_valid_310_and_320_streams_from_stdin() -> Result<(), String> {
    for version in ["3.1.0", "3.2.0"] {
        let out = run_cli(&["-"], &valid_stream(version))?;
        assert!(
            out.status.success(),
            "stderr: {}",
            String::from_utf8_lossy(&out.stderr)
        );
        let stdout = String::from_utf8_lossy(&out.stdout);
        assert!(stdout.contains(&format!("format={version}")));
        assert!(stdout.contains("decls=8"));
        assert!(stdout.contains("axioms=1"));
        assert!(stdout.contains("defs=1"));
        assert!(stdout.contains("thms=1"));
        assert!(stdout.contains("opaques=1"));
        assert!(stdout.contains("quots=1"));
        assert!(stdout.contains("inductives=1"));
        assert!(stdout.contains("ctors=1"));
        assert!(stdout.contains("recs=1"));
    }
    Ok(())
}

#[test]
fn strict_and_allow_axiom_policy_exit_codes() -> Result<(), String> {
    let stream = valid_stream("3.2.0");

    let strict = run_cli(&["--strict-axioms", "-"], &stream)?;
    assert_eq!(strict.status.code(), Some(3));
    assert!(String::from_utf8_lossy(&strict.stderr).contains("propext"));

    let allowed = run_cli(
        &["--strict-axioms", "--allow-axiom", "propext", "-"],
        &stream,
    )?;
    assert!(
        allowed.status.success(),
        "stderr: {}",
        String::from_utf8_lossy(&allowed.stderr)
    );

    let custom_ax_stream = [
        meta_line("3.2.0"),
        String::from("{\"in\":1,\"str\":{\"pre\":0,\"str\":\"sorryAx\"}}"),
        String::from("{\"ie\":0,\"sort\":0}"),
        String::from("{\"axiom\":{\"name\":1,\"levelParams\":[],\"type\":0,\"isUnsafe\":false}}"),
    ]
    .join("\n");
    let rejected = run_cli(&["-"], &custom_ax_stream)?;
    assert_eq!(rejected.status.code(), Some(3));
    assert!(String::from_utf8_lossy(&rejected.stderr).contains("sorryAx"));

    let permitted = run_cli(&["--allow-axiom", "sorryAx", "-"], &custom_ax_stream)?;
    assert!(permitted.status.success());
    Ok(())
}

#[test]
fn rejects_duplicate_and_open_expr_and_bad_format() -> Result<(), String> {
    let duplicate_stream = [
        meta_line("3.1.0"),
        String::from("{\"in\":1,\"str\":{\"pre\":0,\"str\":\"t\"}}"),
        String::from("{\"ie\":0,\"sort\":0}"),
        String::from("{\"ie\":1,\"bvar\":0}"),
        String::from("{\"ie\":2,\"bvar\":1}"),
        String::from(
            "{\"ie\":3,\"forallE\":{\"name\":0,\"type\":1,\"body\":2,\"binderInfo\":\"default\"}}",
        ),
        String::from(
            "{\"ie\":4,\"forallE\":{\"name\":0,\"type\":0,\"body\":3,\"binderInfo\":\"default\"}}",
        ),
        String::from(
            "{\"ie\":5,\"lam\":{\"name\":0,\"type\":1,\"body\":1,\"binderInfo\":\"default\"}}",
        ),
        String::from(
            "{\"ie\":6,\"lam\":{\"name\":0,\"type\":0,\"body\":5,\"binderInfo\":\"default\"}}",
        ),
        String::from(
            "{\"thm\":{\"name\":1,\"levelParams\":[],\"type\":4,\"value\":6,\"all\":[1]}}",
        ),
        String::from(
            "{\"thm\":{\"name\":1,\"levelParams\":[],\"type\":4,\"value\":6,\"all\":[1]}}",
        ),
    ]
    .join("\n");
    let dup = run_cli(&["-"], &duplicate_stream)?;
    assert_eq!(dup.status.code(), Some(1));
    assert!(String::from_utf8_lossy(&dup.stderr).contains("duplicate declaration"));

    let open_expr_stream = [
        meta_line("3.1.0"),
        String::from("{\"in\":1,\"str\":{\"pre\":0,\"str\":\"t\"}}"),
        String::from("{\"ie\":0,\"bvar\":0}"),
        String::from(
            "{\"thm\":{\"name\":1,\"levelParams\":[],\"type\":0,\"value\":0,\"all\":[1]}}",
        ),
    ]
    .join("\n");
    let open = run_cli(&["-"], &open_expr_stream)?;
    assert_eq!(open.status.code(), Some(1));
    assert!(String::from_utf8_lossy(&open.stderr).contains("loose bound variables"));

    let bad_ver_stream = format!("{}\n", meta_line("3.0.0"));
    let bad = run_cli(&["-"], &bad_ver_stream)?;
    assert_eq!(bad.status.code(), Some(1));
    assert!(String::from_utf8_lossy(&bad.stderr).contains("unsupported format version"));
    Ok(())
}

#[test]
fn rejects_forged_false_and_ill_typed_and_level_mismatch() -> Result<(), String> {
    let forged_false = [
        meta_line("3.2.0"),
        String::from("{\"in\":1,\"str\":{\"pre\":0,\"str\":\"forgedFalse\"}}"),
        String::from("{\"ie\":0,\"sort\":0}"),
        String::from("{\"ie\":1,\"bvar\":0}"),
        String::from(
            "{\"ie\":2,\"forallE\":{\"name\":0,\"type\":0,\"body\":1,\"binderInfo\":\"default\"}}",
        ),
        String::from(
            "{\"ie\":3,\"lam\":{\"name\":0,\"type\":0,\"body\":0,\"binderInfo\":\"default\"}}",
        ),
        String::from(
            "{\"thm\":{\"name\":1,\"levelParams\":[],\"type\":2,\"value\":3,\"all\":[1]}}",
        ),
    ]
    .join("\n");
    let forged = run_cli(&["-"], &forged_false)?;
    assert_eq!(forged.status.code(), Some(1));
    assert!(String::from_utf8_lossy(&forged.stderr).contains("type mismatch"));

    let parse_only = run_cli(&["--parse-only", "-"], &forged_false)?;
    assert!(parse_only.status.success());

    let non_prop_thm = [
        meta_line("3.2.0"),
        String::from("{\"in\":1,\"str\":{\"pre\":0,\"str\":\"notAProp\"}}"),
        String::from("{\"il\":1,\"succ\":0}"),
        String::from("{\"ie\":0,\"sort\":0}"),
        String::from("{\"ie\":1,\"sort\":1}"),
        String::from(
            "{\"thm\":{\"name\":1,\"levelParams\":[],\"type\":1,\"value\":0,\"all\":[1]}}",
        ),
    ]
    .join("\n");
    let non_prop = run_cli(&["-"], &non_prop_thm)?;
    assert_eq!(non_prop.status.code(), Some(1));
    assert!(String::from_utf8_lossy(&non_prop.stderr).contains("Prop"));

    let undeclared_lvl = [
        meta_line("3.2.0"),
        String::from("{\"in\":1,\"str\":{\"pre\":0,\"str\":\"badLvl\"}}"),
        String::from("{\"in\":2,\"str\":{\"pre\":0,\"str\":\"u\"}}"),
        String::from("{\"il\":1,\"param\":2}"),
        String::from("{\"il\":2,\"succ\":1}"),
        String::from("{\"ie\":0,\"sort\":1}"),
        String::from("{\"ie\":1,\"sort\":2}"),
        String::from(
            "{\"def\":{\"name\":1,\"levelParams\":[],\"type\":1,\"value\":0,\"hints\":\"abbrev\",\"safety\":\"safe\",\"all\":[1]}}",
        ),
    ]
    .join("\n");
    let bad_lvl = run_cli(&["-"], &undeclared_lvl)?;
    assert_eq!(bad_lvl.status.code(), Some(1));
    assert!(String::from_utf8_lossy(&bad_lvl.stderr).contains("undeclared universe parameter"));
    Ok(())
}

#[test]
fn accepts_proof_irrelevance_and_beta_app_fixture() -> Result<(), String> {
    let stream = [
        meta_line("3.2.0"),
        String::from("{\"in\":1,\"str\":{\"pre\":0,\"str\":\"P\"}}"),
        String::from("{\"in\":2,\"str\":{\"pre\":0,\"str\":\"p1\"}}"),
        String::from("{\"in\":3,\"str\":{\"pre\":0,\"str\":\"p2\"}}"),
        String::from("{\"in\":4,\"str\":{\"pre\":0,\"str\":\"F\"}}"),
        String::from("{\"in\":5,\"str\":{\"pre\":0,\"str\":\"irrel\"}}"),
        String::from("{\"ie\":0,\"sort\":0}"),
        String::from("{\"ie\":1,\"const\":{\"name\":1,\"us\":[]}}"),
        String::from("{\"ie\":2,\"const\":{\"name\":2,\"us\":[]}}"),
        String::from("{\"ie\":3,\"const\":{\"name\":3,\"us\":[]}}"),
        String::from(
            "{\"ie\":4,\"forallE\":{\"name\":0,\"type\":1,\"body\":0,\"binderInfo\":\"default\"}}",
        ),
        String::from("{\"ie\":5,\"const\":{\"name\":4,\"us\":[]}}"),
        String::from("{\"ie\":6,\"app\":{\"fn\":5,\"arg\":2}}"),
        String::from("{\"ie\":7,\"app\":{\"fn\":5,\"arg\":3}}"),
        String::from(
            "{\"ie\":8,\"forallE\":{\"name\":0,\"type\":6,\"body\":7,\"binderInfo\":\"default\"}}",
        ),
        String::from("{\"ie\":9,\"bvar\":0}"),
        String::from(
            "{\"ie\":10,\"lam\":{\"name\":0,\"type\":6,\"body\":9,\"binderInfo\":\"default\"}}",
        ),
        String::from("{\"axiom\":{\"name\":1,\"levelParams\":[],\"type\":0,\"isUnsafe\":false}}"),
        String::from("{\"axiom\":{\"name\":2,\"levelParams\":[],\"type\":1,\"isUnsafe\":false}}"),
        String::from("{\"axiom\":{\"name\":3,\"levelParams\":[],\"type\":1,\"isUnsafe\":false}}"),
        String::from("{\"axiom\":{\"name\":4,\"levelParams\":[],\"type\":4,\"isUnsafe\":false}}"),
        String::from(
            "{\"thm\":{\"name\":5,\"levelParams\":[],\"type\":8,\"value\":10,\"all\":[5]}}",
        ),
    ]
    .join("\n");
    let out = run_cli(
        &[
            "--allow-axiom",
            "P",
            "--allow-axiom",
            "p1",
            "--allow-axiom",
            "p2",
            "--allow-axiom",
            "F",
            "-",
        ],
        &stream,
    )?;
    assert!(
        out.status.success(),
        "stderr: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(String::from_utf8_lossy(&out.stdout).contains("thms=1"));
    Ok(())
}

#[test]
fn reads_from_file_path() -> Result<(), String> {
    let dir = std::env::temp_dir().join(format!("proofseam-kcheck-test-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).map_err(|err| format!("mkdir failed: {err}"))?;
    let path = dir.join("sample.ndjson");
    std::fs::write(&path, valid_stream("3.1.0")).map_err(|err| format!("write failed: {err}"))?;
    let path_str = path.to_string_lossy().into_owned();
    let out = run_cli(&[&path_str], "")?;
    let _ = std::fs::remove_dir_all(&dir);
    assert!(
        out.status.success(),
        "stderr: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(String::from_utf8_lossy(&out.stdout).contains("decls=8"));
    Ok(())
}

const FAMILIES: &str = include_str!("families.ndjson");

fn reject(stream: &str, reason: &str) -> Result<(), String> {
    let output = run_cli(&["--strict-axioms", "-"], stream)?;
    let message = String::from_utf8_lossy(&output.stderr);
    assert_eq!(output.status.code(), Some(1), "{message}");
    assert!(message.contains(reason), "expected {reason}, got {message}");
    Ok(())
}

fn altered(before: &str, after: &str, reason: &str) -> Result<(), String> {
    assert_eq!(FAMILIES.matches(before).count(), 1);
    let mut stream = String::new();
    let mut changed = false;
    for line in FAMILIES.lines() {
        stream.push_str(&line.replace(before, after));
        stream.push('\n');
        changed |= line.contains(before);
        if changed && (line.starts_with(r#"{"inductive":"#) || line.starts_with(r#"{"thm":"#)) {
            break;
        }
    }
    reject(&stream, reason)
}

#[test]
fn accepts_lean_export_with_mutual_nested_higher_order_iota_eta_and_k() -> Result<(), String> {
    let out = run_cli(&["--strict-axioms", "-"], FAMILIES)?;
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let summary = String::from_utf8_lossy(&out.stdout);
    assert!(summary.contains("axioms=0 defs=7 thms=11"));
    assert!(summary.contains("inductives=16 ctors=22 recs=17"));
    Ok(())
}

#[test]
fn rejects_large_elimination_of_or_and_exists() -> Result<(), String> {
    altered(
        r#""body":282,"name":11,"type":477"#,
        r#""body":56,"name":11,"type":477"#,
        "signature mismatch",
    )?;
    altered(
        r#""body":282,"name":11,"type":521"#,
        r#""body":56,"name":11,"type":521"#,
        "signature mismatch",
    )?;
    altered(
        r#""levelParams":[],"name":109,"numIndices""#,
        r#""levelParams":[2],"name":109,"numIndices""#,
        "forbidden large elimination",
    )?;
    altered(
        r#""levelParams":[2],"name":116,"numIndices""#,
        r#""levelParams":[9,2],"name":116,"numIndices""#,
        "forbidden large elimination",
    )
}

#[test]
fn rejects_forged_motive_rule_index_and_recursive_call() -> Result<(), String> {
    altered(
        r#""type":107},{"all""#,
        r#""type":57},{"all""#,
        "signature mismatch",
    )?;
    altered(
        r#""nfields":2,"rhs":55"#,
        r#""nfields":1,"rhs":55"#,
        "arity mismatch",
    )?;
    altered(
        r#""ctor":5,"nfields":2,"rhs":55"#,
        r#""ctor":4,"nfields":2,"rhs":55"#,
        "rule constructor",
    )?;
    altered(r#""rhs":509"#, r#""rhs":504"#, "rule mismatch")?;
    altered(
        r#""name":19,"us":[1]},"ie":144"#,
        r#""name":25,"us":[1]},"ie":144"#,
        "rule mismatch",
    )?;
    altered(
        r#""cidx":1,"induct":1,"#,
        r#""cidx":0,"induct":1,"#,
        "constructor metadata",
    )?;
    altered(
        r#""numNested":1,"numParams":1"#,
        r#""numNested":0,"numParams":1"#,
        "unexpected nested",
    )
}

#[test]
fn rejects_k_transport_when_indices_are_not_definitionally_equal() -> Result<(), String> {
    altered(
        r#""arg":663,"fn":664"#,
        r#""arg":8,"fn":664"#,
        "type mismatch",
    )?;
    altered(
        r#""k":true,"levelParams":[2,9]"#,
        r#""k":false,"levelParams":[2,9]"#,
        "recursor metadata",
    )
}

#[test]
fn rejects_nested_capture_and_negative_container_arguments() -> Result<(), String> {
    let (prefix, rest) = FAMILIES
        .split_once(r#"{"inductive":{"ctors":[{"cidx":0,"induct":15,"#)
        .ok_or("missing Rose")?;
    let block = rest
        .lines()
        .next()
        .ok_or("missing constructor")?
        .replace(r#""type":65}"#, r#""type":167}"#);
    let captured = r#"{"ie":162,"letE":{"name":3,"type":6,"value":3,"body":8,"nondep":false}}
{"ie":163,"app":{"fn":59,"arg":162}}
{"ie":164,"app":{"fn":58,"arg":163}}
{"ie":165,"forallE":{"name":3,"type":164,"body":62,"binderInfo":"default"}}
{"ie":166,"forallE":{"name":3,"type":3,"body":165,"binderInfo":"default"}}
{"ie":167,"forallE":{"name":3,"type":56,"body":166,"binderInfo":"implicit"}}"#;
    let start = r#"{"inductive":{"ctors":[{"cidx":0,"induct":15,"#;
    reject(
        &format!("{prefix}{captured}\n{start}{block}"),
        "captures a local field",
    )?;
    let negative = captured.replace(
        r#"{"ie":163,"app":{"fn":59,"arg":162}}"#,
        r#"{"ie":163,"forallE":{"name":3,"type":60,"body":8,"binderInfo":"default"}}"#,
    );
    reject(
        &format!("{prefix}{negative}\n{start}{block}"),
        "non-positive occurrence",
    )
}

#[test]
fn rejects_negative_bad_and_oversized_fields() -> Result<(), String> {
    let input = valid_stream("3.2.0").replace("MyInd", "Bad");
    let (prefix, block) = input
        .split_once(r#"{"inductive":"#)
        .ok_or("missing inductive")?;
    let block = block
        .replace(r#""type":16,"isUnsafe""#, r#""type":29,"isUnsafe""#)
        .replace(r#""numFields":0"#, r#""numFields":1"#);
    let prefix = prefix
        .lines()
        .filter(|s| !s.starts_with(r#"{"axiom":"#))
        .collect::<Vec<_>>()
        .join("\n");
    let bad = r#"{"ie":27,"forallE":{"name":0,"type":0,"body":3,"binderInfo":"default"}}
{"ie":28,"forallE":{"name":0,"type":16,"body":27,"binderInfo":"default"}}
{"ie":29,"forallE":{"name":0,"type":28,"body":16,"binderInfo":"default"}}"#;
    let stream = format!("{prefix}\n{bad}\n{{\"inductive\":{block}");
    reject(&stream, "non-positive occurrence")?;
    reject(
        &stream.replace(r#""type":28,"body":16"#, r#""type":2,"body":16"#),
        "field universe",
    )
}

#[test]
fn rejects_unrelated_axiom_using_a_qualified_name_as_one_component() -> Result<(), String> {
    let stream = [
        meta_line("3.2.0"),
        String::from(r#"{"in":1,"str":{"pre":0,"str":"Classical.choice"}}"#),
        String::from(r#"{"ie":0,"sort":0}"#),
        String::from(r#"{"axiom":{"name":1,"levelParams":[],"type":0,"isUnsafe":false}}"#),
    ]
    .join("\n");
    let output = run_cli(&["-"], &stream)?;
    assert_eq!(output.status.code(), Some(3));
    assert!(String::from_utf8_lossy(&output.stderr).contains(r"Classical\.choice"));
    Ok(())
}

#[test]
fn rejects_wrong_constructor_results_and_parameter_index_counts() -> Result<(), String> {
    altered(
        r#""body":163,"name":34,"type":162},"ie":164"#,
        r#""body":162,"name":34,"type":162},"ie":164"#,
        "wrong constructor result",
    )?;
    altered(
        r#""name":42,"numIndices":0,"numNested""#,
        r#""name":42,"numIndices":1,"numNested""#,
        "truncated telescope",
    )?;
    altered(
        r#""name":4,"numFields":0,"numParams":1"#,
        r#""name":4,"numFields":0,"numParams":0"#,
        "constructor metadata",
    )?;
    altered(
        r#""name":25,"numIndices":0,"numMinors":3,"numMotives":2"#,
        r#""name":25,"numIndices":0,"numMinors":3,"numMotives":1"#,
        "recursor metadata",
    )
}

#[test]
fn rejects_forged_primitive_and_missing_recursor() -> Result<(), String> {
    let stream = valid_stream("3.2.0")
        .lines()
        .filter(|s| !s.starts_with(r#"{"axiom":"#))
        .collect::<Vec<_>>()
        .join("\n");
    reject(
        &stream.replace("MyInd", "Nat"),
        "invalid primitive constructors",
    )?;
    let (prefix, _) = stream.split_once(r#""recs":["#).ok_or("missing recursor")?;
    reject(&format!("{prefix}\"recs\":[]}}}}"), "missing recursors")
}
