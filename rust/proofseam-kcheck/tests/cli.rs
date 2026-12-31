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
        match stdin.write_all(stdin_data.as_bytes()) {
            Err(err) if err.kind() != std::io::ErrorKind::BrokenPipe => {
                return Err(format!("stdin write failed: {err}"));
            }
            _ => {}
        }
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
    let mut lines = [
        meta_line(format_version),
        String::from("{\"in\":1,\"str\":{\"pre\":0,\"str\":\"identity\"}}"),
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
        String::from(
            r#"{"ie":22,"forallE":{"name":0,"type":16,"body":21,"binderInfo":"default"}}"#,
        ),
        String::from(
            r#"{"ie":23,"forallE":{"name":0,"type":19,"body":22,"binderInfo":"default"}}"#,
        ),
        String::from(
            r#"{"ie":24,"forallE":{"name":0,"type":18,"body":23,"binderInfo":"default"}}"#,
        ),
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
    ];
    if format_version == "3.2.0" {
        let old = r#""isRec":false,"isReflexive":false"#;
        let new = r#""isRec":false,"isImpredicative":false,"isK":false,"hasProjections":true,"hasEta":true,"hasLargeElim":true"#;
        if let Some(last) = lines.last_mut() {
            *last = last.replacen(old, new, 1);
        }
    }
    lines.join("\n")
}

#[test]
fn accepts_valid_310_and_320_streams_from_stdin() -> Result<(), String> {
    for format in ["3.1.0", "3.2.0"] {
        for parse_only in [false, true] {
            let mut args = vec!["--allow-axiom", "identity", "-"];
            if parse_only {
                args.push("--parse-only");
            }
            let out = run_cli(&args, &valid_stream(format))?;
            assert!(
                out.status.success(),
                "stderr: {}",
                String::from_utf8_lossy(&out.stderr)
            );
            let stdout = String::from_utf8_lossy(&out.stdout);
            assert!(stdout.contains(&format!("format={format}")));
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
    }
    Ok(())
}

#[test]
fn strict_and_allow_axiom_policy_exit_codes() -> Result<(), String> {
    let stream = valid_stream("3.1.0");

    let strict = run_cli(&["--strict-axioms", "-"], &stream)?;
    assert_eq!(strict.status.code(), Some(3));
    assert!(String::from_utf8_lossy(&strict.stderr).contains("identity"));

    let allowed = run_cli(
        &["--strict-axioms", "--allow-axiom", "identity", "-"],
        &stream,
    )?;
    assert!(
        allowed.status.success(),
        "stderr: {}",
        String::from_utf8_lossy(&allowed.stderr)
    );

    let custom_ax_stream = [
        meta_line("3.1.0"),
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

    for version in ["3.0.0", "3.2", "3.2.0.0", "3.1.1", "3.2.1"] {
        let bad_ver_stream = format!("{}\n", meta_line(version));
        let bad = run_cli(&["-"], &bad_ver_stream)?;
        assert_eq!(bad.status.code(), Some(1));
        assert!(String::from_utf8_lossy(&bad.stderr).contains("unsupported format version"));
    }
    Ok(())
}

#[test]
fn rejects_forged_false_and_ill_typed_and_level_mismatch() -> Result<(), String> {
    let forged_false = [
        meta_line("3.1.0"),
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
        meta_line("3.1.0"),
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
        meta_line("3.1.0"),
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
        meta_line("3.1.0"),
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
    let out = run_cli(&["--allow-axiom", "identity", &path_str], "")?;
    let _ = std::fs::remove_dir_all(&dir);
    assert!(
        out.status.success(),
        "stderr: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(String::from_utf8_lossy(&out.stdout).contains("decls=8"));
    Ok(())
}

#[cfg(unix)]
#[test]
fn a_refused_pipe_keeps_its_refusal_and_never_waits_for_a_second_writer() -> Result<(), String> {
    let failed = |err: std::io::Error| err.to_string();
    let dir = std::env::temp_dir().join(format!("proofseam-kcheck-pipe-{}", std::process::id()));
    std::fs::create_dir_all(&dir).map_err(failed)?;
    let stream = [
        meta_line("3.1.0"),
        String::from("{\"in\":1,\"str\":{\"pre\":0,\"str\":\"assumed\"}}"),
        String::from("{\"in\":2,\"str\":{\"pre\":0,\"str\":\"claim\"}}"),
        String::from("{\"ie\":0,\"sort\":0}"),
        String::from("{\"axiom\":{\"name\":1,\"levelParams\":[],\"type\":0,\"isUnsafe\":false}}"),
        String::from(
            "{\"thm\":{\"all\":[2],\"levelParams\":[],\"name\":2,\"type\":0,\"value\":0}}",
        ),
    ]
    .join("\n");
    let (file, pipe) = (dir.join("file.ndjson"), dir.join("pipe.ndjson"));
    std::fs::write(&file, &stream).map_err(failed)?;
    let explained = run_cli(&[&file.to_string_lossy()], "")?;
    assert_eq!(explained.status.code(), Some(1));
    let made = Command::new("mkfifo").arg(&pipe).status().map_err(failed)?;
    assert!(made.success());
    let mut child = Command::new(env!("CARGO_BIN_EXE_proofseam-kcheck"))
        .arg(&pipe)
        .stderr(Stdio::piped())
        .spawn()
        .map_err(failed)?;
    std::fs::write(&pipe, &stream).map_err(failed)?;
    let mut code = None;
    for _ in 0..600 {
        code = child.try_wait().map_err(failed)?;
        if code.is_some() {
            break;
        }
        std::thread::sleep(std::time::Duration::from_millis(50));
    }
    if code.is_none() {
        child.kill().map_err(failed)?;
    }
    let output = child.wait_with_output().map_err(failed)?;
    std::fs::remove_dir_all(&dir).map_err(failed)?;
    assert_eq!(code.and_then(|status| status.code()), Some(3));
    assert!(String::from_utf8_lossy(&output.stderr).contains("disallowed axiom: assumed"));
    Ok(())
}

fn exits(child: &mut std::process::Child) -> Result<Option<i32>, String> {
    for _ in 0..1_200 {
        if let Some(status) = child.try_wait().map_err(|err| err.to_string())? {
            return Ok(status.code());
        }
        std::thread::sleep(std::time::Duration::from_millis(50));
    }
    child.kill().map_err(|err| err.to_string())?;
    Ok(None)
}

#[test]
fn a_bad_record_is_refused_while_its_pipe_stays_open() -> Result<(), String> {
    let failed = |err: std::io::Error| err.to_string();
    let dir = std::env::temp_dir().join(format!("kcheck-open-{}", std::process::id()));
    std::fs::create_dir_all(&dir).map_err(failed)?;
    let head = meta_line("3.1.0") + "\n{\"ie\":0,\"sort\":0}\n";
    let apps = (1..40_000).map(|id| {
        let function = id - 1;
        format!("{{\"app\":{{\"arg\":0,\"fn\":{function}}},\"ie\":{id}}}\n")
    });
    let long = head + &apps.collect::<String>();
    for (case, (prefix, line)) in [(String::new(), 1), (long, 40_002)].iter().enumerate() {
        for jobs in ["1", "2", "8"] {
            for piped in [false, true] {
                let pipe = dir.join(format!("{case}-{jobs}-{piped}"));
                let made = Command::new("mkfifo").arg(&pipe).status().map_err(failed)?;
                assert!(made.success());
                let mut command = Command::new(env!("CARGO_BIN_EXE_proofseam-kcheck"));
                command.args(["--jobs", jobs]).stderr(Stdio::piped());
                if piped {
                    command.arg("-").stdin(Stdio::piped());
                } else {
                    command.arg(&pipe);
                }
                let mut child = command.spawn().map_err(failed)?;
                let mut writer: Box<dyn Write> = match child.stdin.take() {
                    Some(input) => Box::new(input),
                    None => Box::new(std::fs::File::create(&pipe).map_err(failed)?),
                };
                writer.write_all(prefix.as_bytes()).map_err(failed)?;
                writer.write_all(b"{}\n").map_err(failed)?;
                writer.flush().map_err(failed)?;
                let code = exits(&mut child)?;
                drop(writer);
                let output = child.wait_with_output().map_err(failed)?;
                let message = String::from_utf8_lossy(&output.stderr);
                assert_eq!(code, Some(1), "{case} {jobs} {piped} {message}");
                assert!(message.contains(&format!("line {line}:")), "{message}");
            }
        }
    }
    std::fs::remove_dir_all(&dir).map_err(failed)
}

#[test]
fn only_a_bounded_number_of_jobs_is_taken() -> Result<(), String> {
    for (jobs, valid) in [
        ("0", false),
        ("1", true),
        ("256", true),
        ("257", false),
        ("65535", false),
        ("18446744073709551616", false),
        ("-1", false),
        ("two", false),
        ("", false),
    ] {
        for args in [vec!["--jobs", jobs], vec![&*format!("--jobs={jobs}")]] {
            let output = run_standard(&args, FLAGS_320)?;
            let code = if valid { 0 } else { 2 };
            let message = String::from_utf8_lossy(&output.stderr);
            assert_eq!(output.status.code(), Some(code), "{jobs} {message}");
            assert_eq!(message.contains("from 1 to 256"), !valid, "{message}");
        }
    }
    Ok(())
}

#[test]
fn reclaiming_reports_exactly_what_a_plain_run_reports() -> Result<(), String> {
    let forged = [FORGED_CHOICES_320, FORGED_NESTED_320];
    let sound = [SCALING, FAMILIES, FLAGS_320, NESTED_320, CHOICES_320];
    for stream in sound.into_iter().chain(forged) {
        for jobs in ["1", "8"] {
            let plain = run_standard(&["--jobs", jobs], stream)?;
            let found = run_standard(&["--reclaim", "--jobs", jobs], stream)?;
            assert_eq!(found, plain);
        }
    }
    Ok(())
}

const SCALING: &str = include_str!("../vectors/scaling.ndjson");
const SHIFT_RIGHT: &str = include_str!("../vectors/shift-right.ndjson");
const FAMILIES: &str = include_str!("../vectors/families.ndjson");
const FLAGS_320: &str = include_str!("../vectors/flags320.ndjson");
const NESTED_320: &str = include_str!("../vectors/nested320.ndjson");
const IMPREDICATIVE_320: &str = include_str!("../vectors/impredicative320.ndjson");
const FORGED_IMPREDICATIVE_320: &str = include_str!("../vectors/forged-impredicative320.ndjson");
const CHOICES_320: &str = include_str!("../vectors/choices320.ndjson");
const FORGED_CHOICES_320: &str = include_str!("../vectors/forged-choices320.ndjson");
const PROP_ETA_320: &str = include_str!("../vectors/prop-eta320.ndjson");
const FORGED_NESTED_320: &str = include_str!("../vectors/forged-nested320.ndjson");
const PARAMETER_ONLY_320: &str = include_str!("../vectors/parameter-only320.ndjson");
const FORGED_NESTED_IMPREDICATIVE_320: &str =
    include_str!("../vectors/forged-nested-impredicative320.ndjson");
const NESTED_ELIM_320: &str = include_str!("../vectors/nested-elim320.ndjson");
const FORGED_NESTED_ELIM_320: &str = include_str!("../vectors/forged-nested-elim320.ndjson");
const FORGED_ERASED_NESTED_320: &str = include_str!("../vectors/forged-erased-nested320.ndjson");
const ANNOTATIONS: &str = include_str!("../vectors/annotations.ndjson");
const FORGED: &str = include_str!("../vectors/forged.ndjson");
const LEVELS: &str = include_str!("../vectors/levels.ndjson");
const LEVEL_TYPES: &str = include_str!("../vectors/level-types.ndjson");
const LEVEL_PROJECTIONS: &str = include_str!("../vectors/level-projections.ndjson");
const LEVEL_RECURSORS: &str = include_str!("../vectors/level-recursors.ndjson");
const FORGED_LEVELS: &str = include_str!("../vectors/forged-levels.ndjson");
const FORGED_LEVEL_NAMES: &str = include_str!("../vectors/forged-level-names.ndjson");
const FORGED_LEVEL_TYPES: &str = include_str!("../vectors/forged-level-types.ndjson");
const FORGED_LEVEL_PROJECTIONS: &str = include_str!("../vectors/forged-level-projections.ndjson");
const BYTES_320: &str = include_str!("../vectors/bytes320.ndjson");
const FORGED_BYTES_EXTRA_FIELD_320: &str =
    include_str!("../vectors/forged-bytes-extra-field320.ndjson");
const FORGED_BYTES_LATE_320: &str = include_str!("../vectors/forged-bytes-late320.ndjson");
const FORGED_BYTES_COLLAPSED_320: &str =
    include_str!("../vectors/forged-bytes-collapsed320.ndjson");
const STANDARD_AXIOMS: [&str; 7] = [
    "--strict-axioms",
    "--allow-axiom",
    "propext",
    "--allow-axiom",
    "Classical.choice",
    "--allow-axiom",
    "Quot.sound",
];

fn run_standard(extra: &[&str], stream: &str) -> Result<Output, String> {
    let args = [&STANDARD_AXIOMS, extra, &["-"]].concat();
    run_cli(&args, stream)
}

fn reject_standard(extra: &[&str], stream: &str, reason: &str) -> Result<(), String> {
    let output = run_standard(extra, stream)?;
    let message = String::from_utf8_lossy(&output.stderr);
    assert_eq!(output.status.code(), Some(1), "{message}");
    assert!(message.contains(reason), "expected {reason}, got {message}");
    Ok(())
}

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
fn instantiates_shared_terms_by_their_own_universe_parameters() -> Result<(), String> {
    accept(LEVELS)?;
    accept(LEVEL_TYPES)?;
    accept(LEVEL_PROJECTIONS)?;
    accept(LEVEL_RECURSORS)?;
    reject(FORGED_LEVELS, "line 46: type mismatch")?;
    reject(FORGED_LEVEL_NAMES, "line 45: type mismatch")?;
    reject(FORGED_LEVEL_TYPES, "line 29: type mismatch")?;
    reject(FORGED_LEVEL_PROJECTIONS, "line 79: type mismatch")
}

#[test]
fn byte_array_literals_equal_their_typed_constructor_form() -> Result<(), String> {
    accept(BYTES_320)?;
    let literal = r#""byteArrayVal":"01ff""#;
    assert_eq!(BYTES_320.matches(literal).count(), 1);
    reject(
        &BYTES_320.replace(literal, r#""byteArrayVal":"01fe""#),
        "type mismatch",
    )?;
    for malformed in [r#""01FF""#, r#""01f""#, r#""0x01""#, r#""01fg""#, "[1,255]"] {
        reject(
            &BYTES_320.replace(literal, &format!(r#""byteArrayVal":{malformed}"#)),
            "expected lowercase hex bytes",
        )?;
    }
    reject(FORGED_BYTES_EXTRA_FIELD_320, "type mismatch")?;
    reject(FORGED_BYTES_LATE_320, "unknown constant: UInt8.ofNat")?;
    reject(FORGED_BYTES_COLLAPSED_320, "type mismatch")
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
    for version in ["3.1.0", "3.2.0"] {
        let input = valid_stream(version).replace("MyInd", "Bad");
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
        )?;
    }
    Ok(())
}
#[test]
fn rejects_unrelated_axiom_using_a_qualified_name_as_one_component() -> Result<(), String> {
    let stream = [
        meta_line("3.1.0"),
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
    let stream = valid_stream("3.1.0")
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

#[derive(Clone)]
struct NdjsonBuilder {
    lines: Vec<String>,
    next_name: u64,
    next_level: u64,
    next_expr: u64,
}

const fn take_id(slot: &mut u64) -> u64 {
    let id = *slot;
    *slot = id.saturating_add(1);
    id
}

impl NdjsonBuilder {
    fn new() -> Self {
        Self::version("3.1.0")
    }

    fn version(version: &str) -> Self {
        Self {
            lines: vec![meta_line(version)],
            next_name: 1,
            next_level: 1,
            next_expr: 0,
        }
    }

    fn name(&mut self, pre: u64, part: &str) -> u64 {
        let id = take_id(&mut self.next_name);
        self.lines.push(format!(
            r#"{{"in":{id},"str":{{"pre":{pre},"str":"{part}"}}}}"#
        ));
        id
    }

    fn lvl_param(&mut self, name: u64) -> u64 {
        let id = take_id(&mut self.next_level);
        self.lines.push(format!(r#"{{"il":{id},"param":{name}}}"#));
        id
    }

    fn lvl_succ(&mut self, inner: u64) -> u64 {
        let id = take_id(&mut self.next_level);
        self.lines.push(format!(r#"{{"il":{id},"succ":{inner}}}"#));
        id
    }

    fn sort(&mut self, lvl: u64) -> u64 {
        let id = take_id(&mut self.next_expr);
        self.lines.push(format!(r#"{{"ie":{id},"sort":{lvl}}}"#));
        id
    }

    fn bvar(&mut self, idx: u64) -> u64 {
        let id = take_id(&mut self.next_expr);
        self.lines.push(format!(r#"{{"ie":{id},"bvar":{idx}}}"#));
        id
    }

    fn c(&mut self, name: u64, us: &[u64]) -> u64 {
        let id = take_id(&mut self.next_expr);
        let us_s = us.iter().map(u64::to_string).collect::<Vec<_>>().join(",");
        self.lines.push(format!(
            r#"{{"ie":{id},"const":{{"name":{name},"us":[{us_s}]}}}}"#
        ));
        id
    }

    fn app(&mut self, fn_e: u64, arg_e: u64) -> u64 {
        let id = take_id(&mut self.next_expr);
        self.lines.push(format!(
            r#"{{"ie":{id},"app":{{"fn":{fn_e},"arg":{arg_e}}}}}"#
        ));
        id
    }

    fn app2(&mut self, f: u64, a: u64, b: u64) -> u64 {
        let fa = self.app(f, a);
        self.app(fa, b)
    }

    fn app3(&mut self, f: u64, a: u64, b: u64, c: u64) -> u64 {
        let fab = self.app2(f, a, b);
        self.app(fab, c)
    }

    fn forall(&mut self, name: u64, ty: u64, body: u64, info: &str) -> u64 {
        let id = take_id(&mut self.next_expr);
        self.lines.push(format!(
            r#"{{"ie":{id},"forallE":{{"name":{name},"type":{ty},"body":{body},"binderInfo":"{info}"}}}}"#
        ));
        id
    }

    fn lam(&mut self, name: u64, ty: u64, body: u64, info: &str) -> u64 {
        let id = take_id(&mut self.next_expr);
        self.lines.push(format!(
            r#"{{"ie":{id},"lam":{{"name":{name},"type":{ty},"body":{body},"binderInfo":"{info}"}}}}"#
        ));
        id
    }

    fn level_pair(&mut self, kind: &str, lhs: u64, rhs: u64) -> u64 {
        let id = take_id(&mut self.next_level);
        self.push(format!(r#"{{"il":{id},"{kind}":[{lhs},{rhs}]}}"#));
        id
    }

    fn definition(&mut self, name: u64, levels: &str, ty: u64, value: u64) {
        self.push(format!(
            r#"{{"def":{{"name":{name},"levelParams":[{levels}],"type":{ty},"value":{value},"hints":"abbrev","safety":"safe","all":[{name}]}}}}"#
        ));
    }

    fn theorem(&mut self, name: &str, ty: u64, value: u64) {
        let name = self.name(0, name);
        self.push(format!(
            r#"{{"thm":{{"name":{name},"levelParams":[],"type":{ty},"value":{value},"all":[{name}]}}}}"#
        ));
    }

    fn nat_lit(&mut self, n: &str) -> u64 {
        let id = take_id(&mut self.next_expr);
        self.lines.push(format!(r#"{{"ie":{id},"natVal":"{n}"}}"#));
        id
    }

    fn str_lit(&mut self, s: &str) -> u64 {
        let id = take_id(&mut self.next_expr);
        self.lines.push(format!(r#"{{"ie":{id},"strVal":"{s}"}}"#));
        id
    }

    fn push(&mut self, line: String) {
        self.lines.push(line);
    }

    fn finish(self) -> String {
        self.lines.join("\n")
    }
}

struct CoreIds {
    u: u64,
    u1: u64,
    lu: u64,
    lu1: u64,
    l1: u64,
    prop: u64,
    type0: u64,
    sort_u: u64,
    sort_u1: u64,
    type_u: u64,
    b0: u64,
    b1: u64,
    b2: u64,
    b3: u64,
    b4: u64,
    b5: u64,
}

impl CoreIds {
    fn new(b: &mut NdjsonBuilder) -> Self {
        let u = b.name(0, "u");
        let u1 = b.name(0, "u_1");
        let lu = b.lvl_param(u);
        let lu1 = b.lvl_param(u1);
        let l1 = b.lvl_succ(0);
        let l_u_succ = b.lvl_succ(lu);
        Self {
            u,
            u1,
            lu,
            lu1,
            l1,
            prop: b.sort(0),
            type0: b.sort(l1),
            sort_u: b.sort(lu),
            sort_u1: b.sort(lu1),
            type_u: b.sort(l_u_succ),
            b0: b.bvar(0),
            b1: b.bvar(1),
            b2: b.bvar(2),
            b3: b.bvar(3),
            b4: b.bvar(4),
            b5: b.bvar(5),
        }
    }
}

fn emit_nat(b: &mut NdjsonBuilder, ids: &CoreIds) -> u64 {
    let nat = b.name(0, "Nat");
    let nat_zero = b.name(nat, "zero");
    let nat_succ = b.name(nat, "succ");
    let nat_rec = b.name(nat, "rec");
    let nat_c = b.c(nat, &[]);
    let nat_to_nat = b.forall(0, nat_c, nat_c, "default");
    let nat_motive_ty = b.forall(0, nat_c, ids.sort_u, "default");
    let nat_zero_c = b.c(nat_zero, &[]);
    let nat_succ_c = b.c(nat_succ, &[]);
    let nat_succ_b1 = b.app(nat_succ_c, ids.b1);
    let nat_m_zero = b.app(ids.b0, nat_zero_c);
    let nat_m_succ_ih = b.app(ids.b2, ids.b0);
    let nat_m_succ_body = b.app(ids.b3, nat_succ_b1);
    let nat_m_succ_step = b.forall(0, nat_m_succ_ih, nat_m_succ_body, "default");
    let nat_minor_succ_ty = b.forall(0, nat_c, nat_m_succ_step, "default");
    let nat_m_major = b.app(ids.b3, ids.b0);
    let nat_rec_body = b.forall(0, nat_c, nat_m_major, "default");
    let nat_rec_body = b.forall(0, nat_minor_succ_ty, nat_rec_body, "default");
    let nat_rec_body = b.forall(0, nat_m_zero, nat_rec_body, "default");
    let nat_rec_ty = b.forall(0, nat_motive_ty, nat_rec_body, "implicit");
    let nat_rhs_zero = b.lam(0, nat_minor_succ_ty, ids.b1, "default");
    let nat_rhs_zero = b.lam(0, nat_m_zero, nat_rhs_zero, "default");
    let nat_rhs_zero = b.lam(0, nat_motive_ty, nat_rhs_zero, "implicit");
    let nat_rec_u = b.c(nat_rec, &[ids.lu]);
    let nat_ih_call = {
        let a = b.app3(nat_rec_u, ids.b3, ids.b2, ids.b1);
        b.app(a, ids.b0)
    };
    let nat_succ_rhs_body = b.app2(ids.b1, ids.b0, nat_ih_call);
    let nat_rhs_succ = b.lam(0, nat_c, nat_succ_rhs_body, "default");
    let nat_rhs_succ = b.lam(0, nat_minor_succ_ty, nat_rhs_succ, "default");
    let nat_rhs_succ = b.lam(0, nat_m_zero, nat_rhs_succ, "default");
    let nat_rhs_succ = b.lam(0, nat_motive_ty, nat_rhs_succ, "implicit");
    let u = ids.u;
    let type0 = ids.type0;
    b.push(format!(
        r#"{{"inductive":{{"types":[{{"name":{nat},"levelParams":[],"type":{type0},"isUnsafe":false,"numParams":0,"numIndices":0,"numNested":0,"all":[{nat}],"ctors":[{nat_zero},{nat_succ}],"isRec":true,"isReflexive":false}}],"ctors":[{{"name":{nat_zero},"levelParams":[],"type":{nat_c},"isUnsafe":false,"induct":{nat},"cidx":0,"numParams":0,"numFields":0}},{{"name":{nat_succ},"levelParams":[],"type":{nat_to_nat},"isUnsafe":false,"induct":{nat},"cidx":1,"numParams":0,"numFields":1}}],"recs":[{{"name":{nat_rec},"levelParams":[{u}],"type":{nat_rec_ty},"isUnsafe":false,"all":[{nat}],"numParams":0,"numIndices":0,"numMotives":1,"numMinors":2,"k":false,"rules":[{{"ctor":{nat_zero},"nfields":0,"rhs":{nat_rhs_zero}}},{{"ctor":{nat_succ},"nfields":1,"rhs":{nat_rhs_succ}}}]}}]}}}}"#
    ));
    nat_c
}

fn emit_char(b: &mut NdjsonBuilder, ids: &CoreIds, nat_c: u64, field: u64) -> (u64, u64) {
    let ch = b.name(0, "Char");
    let ch_of_nat = b.name(ch, "ofNat");
    let ch_rec = b.name(ch, "rec");
    let ch_c = b.c(ch, &[]);
    let ch_of_nat_ty = b.forall(0, field, ch_c, "default");
    let ch_of_nat_c = b.c(ch_of_nat, &[]);
    let ch_motive_ty = b.forall(0, ch_c, ids.sort_u, "default");
    let ch_ctor_b0 = b.app(ch_of_nat_c, ids.b0);
    let ch_m_ctor = b.app(ids.b1, ch_ctor_b0);
    let ch_minor_ty = b.forall(0, nat_c, ch_m_ctor, "default");
    let ch_m_major = b.app(ids.b2, ids.b0);
    let ch_rec_body = b.forall(0, ch_c, ch_m_major, "default");
    let ch_rec_body = b.forall(0, ch_minor_ty, ch_rec_body, "default");
    let ch_rec_ty = b.forall(0, ch_motive_ty, ch_rec_body, "implicit");
    let ch_rhs_body = b.app(ids.b1, ids.b0);
    let ch_rhs = b.lam(0, nat_c, ch_rhs_body, "default");
    let ch_rhs = b.lam(0, ch_minor_ty, ch_rhs, "default");
    let ch_rhs = b.lam(0, ch_motive_ty, ch_rhs, "implicit");
    let u = ids.u;
    let type0 = ids.type0;
    b.push(format!(
        r#"{{"inductive":{{"types":[{{"name":{ch},"levelParams":[],"type":{type0},"isUnsafe":false,"numParams":0,"numIndices":0,"numNested":0,"all":[{ch}],"ctors":[{ch_of_nat}],"isRec":false,"isReflexive":false}}],"ctors":[{{"name":{ch_of_nat},"levelParams":[],"type":{ch_of_nat_ty},"isUnsafe":false,"induct":{ch},"cidx":0,"numParams":0,"numFields":1}}],"recs":[{{"name":{ch_rec},"levelParams":[{u}],"type":{ch_rec_ty},"isUnsafe":false,"all":[{ch}],"numParams":0,"numIndices":0,"numMotives":1,"numMinors":1,"k":false,"rules":[{{"ctor":{ch_of_nat},"nfields":1,"rhs":{ch_rhs}}}]}}]}}}}"#
    ));
    (ch_c, ch_of_nat_c)
}

fn emit_list(b: &mut NdjsonBuilder, ids: &CoreIds) -> (u64, u64, u64, u64) {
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

fn emit_string(b: &mut NdjsonBuilder, ids: &CoreIds, list_char: u64) -> (u64, u64, u64, u64) {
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

fn emit_eq_and_false(b: &mut NdjsonBuilder, ids: &CoreIds) -> (u64, u64, u64, u64) {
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

fn accept(stream: &str) -> Result<(), String> {
    let out = run_cli(&["--strict-axioms", "-"], stream)?;
    assert_eq!(
        out.status.code(),
        Some(0),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(String::from_utf8_lossy(&out.stdout).contains("axioms=0"));
    Ok(())
}

fn emit_bool(b: &mut NdjsonBuilder, ids: &CoreIds) -> (u64, u64, u64, u64) {
    let name = b.name(0, "Bool");
    let no = b.name(name, "false");
    let yes = b.name(name, "true");
    let rec = b.name(name, "rec");
    let ty = b.c(name, &[]);
    let f = b.c(no, &[]);
    let t = b.c(yes, &[]);
    let motive = b.forall(0, ty, ids.sort_u, "default");
    let mf = b.app(ids.b0, f);
    let mt = b.app(ids.b1, t);
    let major = b.app(ids.b3, ids.b0);
    let sig = b.forall(0, ty, major, "default");
    let sig = b.forall(0, mt, sig, "default");
    let sig = b.forall(0, mf, sig, "default");
    let sig = b.forall(0, motive, sig, "implicit");
    let mut rule = |rhs| {
        let rhs = b.lam(0, mt, rhs, "default");
        let rhs = b.lam(0, mf, rhs, "default");
        b.lam(0, motive, rhs, "implicit")
    };
    let rf = rule(ids.b1);
    let rt = rule(ids.b0);
    let u = ids.u;
    let sort = ids.type0;
    b.push(format!(
        r#"{{"inductive":{{"types":[{{"name":{name},"levelParams":[],"type":{sort},"isUnsafe":false,"numParams":0,"numIndices":0,"numNested":0,"all":[{name}],"ctors":[{no},{yes}],"isRec":false,"isReflexive":false}}],"ctors":[{{"name":{no},"levelParams":[],"type":{ty},"isUnsafe":false,"induct":{name},"cidx":0,"numParams":0,"numFields":0}},{{"name":{yes},"levelParams":[],"type":{ty},"isUnsafe":false,"induct":{name},"cidx":1,"numParams":0,"numFields":0}}],"recs":[{{"name":{rec},"levelParams":[{u}],"type":{sig},"isUnsafe":false,"all":[{name}],"numParams":0,"numIndices":0,"numMotives":1,"numMinors":2,"k":false,"rules":[{{"ctor":{no},"nfields":0,"rhs":{rf}}},{{"ctor":{yes},"nfields":0,"rhs":{rt}}}]}}]}}}}"#
    ));
    (ty, f, t, rec)
}

#[test]
fn rejects_forged_nat_beq_zero_axiom_false() -> Result<(), String> {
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

#[test]
fn noncanonical_operations_follow_their_declared_bodies() -> Result<(), String> {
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

#[test]
fn certified_shift_and_power_evaluate_large_literals() -> Result<(), String> {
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

#[test]
fn right_shift_by_a_huge_count_requires_certified_division() -> Result<(), String> {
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

#[test]
fn checks_primitive_constructor_names_and_large_recursive_add() -> Result<(), String> {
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

fn emit_lift(b: &mut NdjsonBuilder, ids: &CoreIds, quot: u64, rel: u64) {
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

#[test]
fn quotient_constructor_requires_the_primitive_quotient() -> Result<(), String> {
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

#[test]
fn recursors_strip_only_definitionally_equal_annotations() -> Result<(), String> {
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

#[test]
fn constructor_elimination_sort_with_nested_imax() -> Result<(), String> {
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

fn str_lit_env_toggle_exploit_stream() -> String {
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

#[test]
fn rejects_str_lit_env_toggle_zero_axiom_false() -> Result<(), String> {
    reject(
        &str_lit_env_toggle_exploit_stream(),
        "unknown constant: String.ofList",
    )
}

#[test]
fn accepts_inner_binder_annotations_and_canonical_axioms() -> Result<(), String> {
    let out = run_standard(&[], ANNOTATIONS)?;
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let summary = String::from_utf8_lossy(&out.stdout);
    assert!(summary.contains("axioms=3 defs=5 thms=1"));
    assert!(summary.contains("inductives=8 ctors=14 recs=9"));
    for (name, params, id, ty) in [
        ("propext", "[]", 100, 647),
        ("Classical.choice", "[2]", 106, 670),
        ("Quot.sound", "[2]", 113, 724),
    ] {
        let row = |value: u32| {
            format!(
                r#"{{"axiom":{{"isUnsafe":false,"levelParams":{params},"name":{id},"type":{value}}}}}"#
            )
        };
        let original = row(ty);
        assert_eq!(ANNOTATIONS.matches(&original).count(), 1);
        let (prefix, _) = ANNOTATIONS
            .split_once(&original)
            .ok_or("missing standard axiom")?;
        reject_standard(
            &[],
            &format!("{prefix}{}\n", row(540)),
            &format!("standard axiom does not have its canonical type: {name}"),
        )?;
    }
    Ok(())
}

#[test]
fn rejects_standard_axioms_with_forged_types() -> Result<(), String> {
    for path in [
        vec!["propext"],
        vec!["Classical", "choice"],
        vec!["Quot", "sound"],
    ] {
        let mut b = NdjsonBuilder::new();
        let ids = CoreIds::new(&mut b);
        let (_, _, _, absurd) = emit_eq_and_false(&mut b, &ids);
        let mut name = 0;
        for part in &path {
            name = b.name(name, part);
        }
        b.push(format!(
            r#"{{"axiom":{{"name":{name},"levelParams":[],"type":{absurd},"isUnsafe":false}}}}"#
        ));
        let proof = b.c(name, &[]);
        b.theorem("boom", absurd, proof);
        let stream = b.finish();
        let reason = format!(
            "standard axiom does not have its canonical type: {}",
            path.join(".")
        );
        reject_standard(&[], &stream, &reason)?;
        let output = run_cli(&["-"], &stream)?;
        assert_eq!(output.status.code(), Some(1));
        let renamed = stream.replace(r#""str":"propext""#, r#""str":"assumed""#);
        if path == ["propext"] {
            let allowed = run_cli(
                &["--strict-axioms", "--allow-axiom", "assumed", "-"],
                &renamed,
            )?;
            assert!(allowed.status.success());
        }
    }
    Ok(())
}

#[test]
fn rejects_standard_axioms_over_forged_families() -> Result<(), String> {
    let reason = "standard axiom does not have its canonical type:";
    reject_standard(&[], FORGED, &format!("{reason} Classical.choice"))?;
    let without_choice = FORGED
        .lines()
        .filter(|line| {
            !line.starts_with(r#"{"thm":"#)
                && (!line.starts_with(r#"{"axiom":"#) || line.contains(r#""levelParams":[]"#))
        })
        .collect::<Vec<_>>()
        .join("\n");
    reject_standard(&[], &without_choice, &format!("{reason} propext"))
}

#[test]
fn rejects_unvalidated_record_fields() -> Result<(), String> {
    for flag in [
        "hasLargeElim",
        "hasEta",
        "hasProjections",
        "isK",
        "isImpredicative",
    ] {
        for (record, label) in [
            (r#""isReflexive":false"#, "inductive.type"),
            (r#""cidx":0"#, "inductive.ctor"),
            (r#""k":false"#, "inductive.rec"),
        ] {
            let stream = FAMILIES.replacen(record, &format!(r#"{record},"{flag}":true"#), 1);
            reject(&stream, &format!("unexpected field in '{label}'"))?;
            let parse_only = run_cli(&["--parse-only", "-"], &stream)?;
            assert_eq!(parse_only.status.code(), Some(1));
        }
    }
    Ok(())
}

#[test]
fn accepts_real_320_fixture_and_rejects_forged_inductive_flags() -> Result<(), String> {
    accept(FLAGS_320)?;
    for (from, to) in [
        (r#""isRec":true"#, r#""isRec":false"#),
        (r#""isImpredicative":false"#, r#""isImpredicative":true"#),
        (r#""hasProjections":true"#, r#""hasProjections":false"#),
        (r#""isK":false,"isRec":true"#, r#""isK":true,"isRec":true"#),
    ] {
        reject(&FLAGS_320.replacen(from, to, 1), "incorrect")?;
    }
    reject(
        &FLAGS_320.replacen(r#""isImpredicative":true"#, r#""isImpredicative":false"#, 1),
        "field universe exceeds inductive universe",
    )?;
    accept(&FLAGS_320.replacen(r#""hasEta":true"#, r#""hasEta":false"#, 1))?;
    reject(
        &FLAGS_320.replacen(r#""hasLargeElim":true"#, r#""hasLargeElim":false"#, 1),
        "forbidden large elimination",
    )?;
    reject(
        &FLAGS_320.replacen(r#""isK":true"#, r#""isK":false"#, 1),
        "recursor metadata mismatch",
    )?;
    reject(
        &FLAGS_320.replace(r#""k":true"#, r#""k":false"#),
        "recursor metadata",
    )?;
    reject(
        &FLAGS_320.replace(r#""isUnsafe":false"#, r#""isUnsafe":true"#),
        "unsafe",
    )?;
    let line = r#""isK":true,"isRec":false,"isUnsafe":false,"levelParams":[],"name":1,"numIndices":0,"numNested":0,"numParams":0,"type":0"#;
    for unknown in [r#","isReflexive":false"#, r#","isNested":true"#] {
        let with_unknown = format!("{line}{unknown}");
        assert!(FLAGS_320.contains(line));
        reject(
            &FLAGS_320.replace(line, &with_unknown),
            "unexpected field in 'inductive.type'",
        )?;
    }
    reject(
        &FLAGS_320.replace(r#""isK":true,"#, ""),
        "missing 'isK' field",
    )?;
    let nested = FLAGS_320.replacen(
        r#""name":13,"numIndices":0,"numNested":0"#,
        r#""name":13,"numIndices":0,"numNested":1"#,
        1,
    );
    reject(&nested, "nested family count mismatch")?;
    reject(
        &FAMILIES.replace(
            r#""isRec":true,"isReflexive":false"#,
            r#""isRec":true,"isReflexive":true"#,
        ),
        "incorrect recursion flags",
    )
}

#[test]
fn accepts_320_direct_nested_and_rejects_indirect_nested_impredicativity() -> Result<(), String> {
    accept(NESTED_320)?;
    reject(
        FORGED_NESTED_320,
        "field universe exceeds inductive universe",
    )?;
    reject(
        &FORGED_NESTED_320.replace(
            r#""hasEta":false,"hasLargeElim":false,"hasProjections":true,"isImpredicative":false,"isK":false,"isRec":true"#,
            r#""hasEta":false,"hasLargeElim":false,"hasProjections":false,"isImpredicative":true,"isK":false,"isRec":true"#,
        ),
        "incorrect nested projections flag",
    )?;
    reject(
        &NESTED_320.replace(
            r#""hasEta":false,"hasLargeElim":false,"hasProjections":false,"isImpredicative":true,"isK":false,"isRec":true"#,
            r#""hasEta":false,"hasLargeElim":false,"hasProjections":false,"isImpredicative":false,"isK":false,"isRec":true"#,
        ),
        "field universe exceeds inductive universe",
    )?;
    reject(FORGED_ERASED_NESTED_320, "unexpected nested inductive")
}

#[test]
fn rejects_large_elimination_around_small_eliminating_containers() -> Result<(), String> {
    accept(NESTED_ELIM_320)?;
    reject(
        FORGED_NESTED_ELIM_320,
        "incorrect nested large-elimination flag",
    )
}

#[test]
fn rejects_families_declared_predicative_around_impredicative_ones() -> Result<(), String> {
    accept(PARAMETER_ONLY_320)?;
    reject(
        FORGED_NESTED_IMPREDICATIVE_320,
        "incorrect nested impredicativity flag",
    )?;
    for (from, to) in [
        (
            r#""isImpredicative":false,"isK":false,"isRec":true"#,
            r#""isImpredicative":true,"isK":false,"isRec":true"#,
        ),
        (
            r#""isImpredicative":true,"isK":false,"isRec":false"#,
            r#""isImpredicative":false,"isK":false,"isRec":false"#,
        ),
    ] {
        assert_eq!(FORGED_NESTED_IMPREDICATIVE_320.matches(from).count(), 1);
        accept(&FORGED_NESTED_IMPREDICATIVE_320.replace(from, to))?;
    }
    Ok(())
}

#[test]
fn accepts_declared_impredicativity_within_its_universe_bounds() -> Result<(), String> {
    accept(IMPREDICATIVE_320)?;
    reject(
        FORGED_IMPREDICATIVE_320,
        "field universe exceeds inductive universe",
    )?;
    reject(
        &FLAGS_320.replace(
            r#""hasEta":false,"hasLargeElim":true,"hasProjections":false,"isImpredicative":false"#,
            r#""hasEta":false,"hasLargeElim":true,"hasProjections":false,"isImpredicative":true"#,
        ),
        "incorrect impredicativity flag",
    )
}

#[test]
fn expands_proofs_of_structures_with_eta_before_reducing_them() -> Result<(), String> {
    let limited =
        |stream: &str| run_cli(&["--strict-axioms", "--max-steps", "100000", "-"], stream);
    let forged = PROP_ETA_320.rfind(r#"{"thm":"#).ok_or("missing theorem")?;
    let output = limited(PROP_ETA_320.get(..forged).ok_or("bad offset")?)?;
    let message = String::from_utf8_lossy(&output.stderr);
    assert_eq!(output.status.code(), Some(0), "{message}");
    reject(PROP_ETA_320, "line 414: type mismatch")?;
    for (flag, reason) in [
        ("hasEta", "incorrect eta flag"),
        ("hasProjections", "incorrect projections flag"),
        ("hasLargeElim", "incorrect large-elimination flag"),
    ] {
        let (denied, granted) = (format!(r#""{flag}":false"#), format!(r#""{flag}":true"#));
        assert!(IMPREDICATIVE_320.contains(&denied));
        reject(&IMPREDICATIVE_320.replacen(&denied, &granted, 1), reason)?;
    }
    let old = [
        r#""hasEta":true,"hasLargeElim":true,"hasProjections":true,"isImpredicative":false,"isK":false,"#,
        r#""hasEta":false,"hasLargeElim":true,"hasProjections":false,"isImpredicative":false,"isK":true,"#,
    ]
    .iter()
    .fold(
        PROP_ETA_320.replace(r#""version":"3.2.0""#, r#""version":"3.1.0""#),
        |stream, flags| stream.replace(flags, r#""isReflexive":false,"#),
    );
    reject(&old, "line 162: type mismatch")
}

#[test]
fn accepts_declared_flag_choices_and_honors_them() -> Result<(), String> {
    accept(CHOICES_320)?;
    reject(FORGED_CHOICES_320, "type mismatch")?;
    for (from, to, reason) in [
        (
            r#""isK":false,"hasProjections":true,"hasEta":true,"hasLargeElim":true"#,
            r#""isK":false,"hasProjections":true,"hasEta":false,"hasLargeElim":true"#,
            "incorrect large-elimination flag",
        ),
        (
            r#""isK":false,"hasProjections":false,"hasEta":false,"hasLargeElim":true"#,
            r#""isK":false,"hasProjections":false,"hasEta":true,"hasLargeElim":true"#,
            "incorrect eta flag",
        ),
        (
            r#""isK":false,"hasProjections":false,"hasEta":false,"hasLargeElim":false"#,
            r#""isK":false,"hasProjections":true,"hasEta":false,"hasLargeElim":false"#,
            "incorrect projections flag",
        ),
    ] {
        assert!(CHOICES_320.contains(from));
        reject(&CHOICES_320.replacen(from, to, 1), reason)?;
    }
    let mut forged_k = String::from(CHOICES_320);
    for (from, to) in [
        (
            r#""isK":false,"hasProjections":false,"hasEta":false,"hasLargeElim":false"#,
            r#""isK":true,"hasProjections":false,"hasEta":false,"hasLargeElim":false"#,
        ),
        (
            r#""numMinors":2,"k":false,"rules":[]"#,
            r#""numMinors":2,"k":true,"rules":[]"#,
        ),
    ] {
        assert_eq!(forged_k.matches(from).count(), 1);
        forged_k = forged_k.replace(from, to);
    }
    reject(&forged_k, "incorrect K-like flag")
}

fn nested_applications(count: u32) -> String {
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

#[test]
fn resource_limits_fail_closed_with_a_diagnostic() -> Result<(), String> {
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

#[test]
fn quadratic_names_and_literals_fail_closed() -> Result<(), String> {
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

#[test]
fn repeated_records_and_literal_conversion_fail_closed() -> Result<(), String> {
    for (key, first, record) in [
        ("in", 1, r#""str":{"pre":0,"str":"a"}"#),
        ("il", 1, r#""succ":0"#),
        ("ie", 0, r#""sort":0"#),
    ] {
        let lines: Vec<String> = std::iter::once(meta_line("3.1.0"))
            .chain((first..first + 9).map(|id| format!("{{\"{key}\":{id},{record}}}")))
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

fn squared(base: &str, rounds: u32, expected: &str) -> String {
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

fn deep_lambda() -> String {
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

fn deep_recursion() -> String {
    let stream = FAMILIES.replace(r#""natVal":"2""#, r#""natVal":"192""#);
    assert_ne!(stream, FAMILIES);
    stream
}

#[test]
fn checks_deep_streams() -> Result<(), String> {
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

fn measure(
    bin: &std::path::Path,
    path: &std::path::Path,
    expected: &[u8],
    parse_only: bool,
) -> std::io::Result<()> {
    let mut samples = Vec::with_capacity(101);
    let mut command = Command::new(bin);
    command.arg("--strict-axioms");
    if parse_only {
        command.arg("--parse-only");
    }
    command.arg(path);
    for i in 0..106 {
        let start = std::time::Instant::now();
        let output = command.output()?;
        let elapsed = start.elapsed().as_nanos();
        assert!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        assert_eq!(output.stdout, expected);
        if i >= 5 {
            samples.push(elapsed);
        }
    }
    samples.sort_unstable();
    let p50 = *samples
        .get(50)
        .ok_or_else(|| std::io::Error::other("no median"))?;
    let p95 = samples
        .get(95)
        .ok_or_else(|| std::io::Error::other("no p95"))?;
    let rate = u128::from(path.metadata()?.len())
        .saturating_mul(1_000_000_000)
        .checked_div(p50)
        .unwrap_or_default();
    writeln!(
        std::io::stdout(),
        "{} {} parse_only={parse_only} p50_ns={p50} p95_ns={p95} bytes/s={rate}",
        bin.display(),
        path.display()
    )
}

#[test]
#[ignore = "release benchmark with GNU time and an optional KCHECK_BASELINE binary"]
fn benchmark_streams() -> std::io::Result<()> {
    let dir = std::env::temp_dir().join(format!("kcheck-bench-{}", std::process::id()));
    std::fs::create_dir(&dir)?;
    let current = std::path::PathBuf::from(env!("CARGO_BIN_EXE_proofseam-kcheck"));
    let baseline = std::env::var_os("KCHECK_BASELINE").map(std::path::PathBuf::from);
    let lambda = deep_lambda();
    let rec = deep_recursion();
    for (label, data) in [
        ("families", FAMILIES),
        ("lambda", &lambda),
        ("recursor", &rec),
    ] {
        let path = dir.join(format!("{label}.ndjson"));
        std::fs::write(&path, data)?;
        let expected = Command::new(&current)
            .arg("--strict-axioms")
            .arg(&path)
            .output()?;
        assert!(
            expected.status.success(),
            "{}",
            String::from_utf8_lossy(&expected.stderr)
        );
        for bin in baseline.iter().chain([&current]) {
            measure(bin, &path, &expected.stdout, false)?;
            measure(bin, &path, &expected.stdout, true)?;
            let mut peak = 0;
            for _ in 0..11 {
                let output = Command::new("time")
                    .args(["-f", "%M"])
                    .arg(bin)
                    .arg("--strict-axioms")
                    .arg(&path)
                    .output()?;
                assert!(output.status.success());
                assert_eq!(output.stdout, expected.stdout);
                let rss = String::from_utf8_lossy(&output.stderr)
                    .trim()
                    .parse::<u64>()
                    .map_err(std::io::Error::other)?;
                peak = peak.max(rss);
            }
            writeln!(std::io::stdout(), "peak_rss_kib={peak}")?;
            if std::env::var_os("KCHECK_MEMUSAGE").is_some() {
                let output = Command::new(bin)
                    .env("LD_PRELOAD", "libmemusage.so")
                    .arg("--strict-axioms")
                    .arg(&path)
                    .output()?;
                assert!(output.status.success());
                assert_eq!(output.stdout, expected.stdout);
                let stats = String::from_utf8_lossy(&output.stderr);
                assert!(stats.contains("Memory usage summary"));
                for line in stats.lines().take(6) {
                    writeln!(std::io::stdout(), "{line}")?;
                }
            }
        }
        std::fs::remove_file(path)?;
    }
    std::fs::remove_dir(dir)
}
