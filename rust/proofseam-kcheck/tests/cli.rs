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

fn valid_stream(format_version: &str) -> String {
    [
        format!(
            "{{\"meta\":{{\"exporter\":{{\"name\":\"lean4export\",\"version\":\"{format_version}\"}},\"format\":{{\"version\":\"{format_version}\"}},\"lean\":{{\"version\":\"4.36.0\",\"githash\":\"0000000000000000000000000000000000000000\"}}}}}}"
        ),
        String::from("{\"in\":1,\"str\":{\"pre\":0,\"str\":\"propext\"}}"),
        String::from("{\"in\":2,\"str\":{\"pre\":0,\"str\":\"u\"}}"),
        String::from("{\"in\":3,\"str\":{\"pre\":0,\"str\":\"myDef\"}}"),
        String::from("{\"in\":4,\"str\":{\"pre\":0,\"str\":\"myThm\"}}"),
        String::from("{\"in\":5,\"str\":{\"pre\":0,\"str\":\"myOpaque\"}}"),
        String::from("{\"in\":6,\"str\":{\"pre\":0,\"str\":\"Quot\"}}"),
        String::from("{\"in\":7,\"str\":{\"pre\":0,\"str\":\"MyInd\"}}"),
        String::from("{\"in\":8,\"str\":{\"pre\":0,\"str\":\"mk\"}}"),
        String::from("{\"in\":9,\"str\":{\"pre\":0,\"str\":\"rec\"}}"),
        String::from("{\"il\":1,\"param\":2}"),
        String::from("{\"il\":2,\"succ\":0}"),
        String::from("{\"il\":3,\"max\":[1,2]}"),
        String::from("{\"il\":4,\"imax\":[1,2]}"),
        String::from("{\"ie\":0,\"sort\":0}"),
        String::from("{\"ie\":1,\"bvar\":0}"),
        String::from(
            "{\"ie\":2,\"lam\":{\"name\":2,\"type\":0,\"body\":1,\"binderInfo\":\"default\"}}",
        ),
        String::from("{\"ie\":3,\"sort\":3}"),
        String::from("{\"axiom\":{\"name\":1,\"levelParams\":[],\"type\":0,\"isUnsafe\":false}}"),
        String::from(
            "{\"def\":{\"name\":3,\"levelParams\":[2],\"type\":0,\"value\":2,\"hints\":\"abbrev\",\"safety\":\"safe\",\"all\":[3]}}",
        ),
        String::from("{\"thm\":{\"name\":4,\"levelParams\":[2],\"type\":0,\"value\":2,\"all\":[4]}}"),
        String::from(
            "{\"opaque\":{\"name\":5,\"levelParams\":[],\"type\":0,\"value\":2,\"isUnsafe\":false,\"all\":[5]}}",
        ),
        String::from("{\"quot\":{\"name\":6,\"levelParams\":[2],\"type\":3,\"kind\":\"type\"}}"),
        String::from(
            "{\"inductive\":{\"types\":[{\"name\":7,\"levelParams\":[],\"type\":0,\"isUnsafe\":false,\"numParams\":0,\"numIndices\":0,\"numNested\":0,\"all\":[7],\"ctors\":[8],\"isRec\":false,\"isReflexive\":false}],\"ctors\":[{\"name\":8,\"levelParams\":[],\"type\":0,\"isUnsafe\":false,\"induct\":7,\"cidx\":0,\"numParams\":0,\"numFields\":0}],\"recs\":[{\"name\":9,\"levelParams\":[],\"type\":0,\"isUnsafe\":false,\"all\":[7],\"numParams\":0,\"numIndices\":0,\"numMotives\":1,\"numMinors\":1,\"k\":false,\"rules\":[{\"ctor\":8,\"nfields\":0,\"rhs\":2}]}]}}",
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
    assert!(allowed.status.success());

    let custom_ax_stream = [
        "{\"meta\":{\"exporter\":{\"name\":\"lean4export\",\"version\":\"3.2.0\"},\"format\":{\"version\":\"3.2.0\"},\"lean\":{\"version\":\"4.36.0\",\"githash\":\"0000000000000000000000000000000000000000\"}}}",
        "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"sorryAx\"}}",
        "{\"ie\":0,\"sort\":0}",
        "{\"axiom\":{\"name\":1,\"levelParams\":[],\"type\":0,\"isUnsafe\":false}}",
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
        "{\"meta\":{\"exporter\":{\"name\":\"lean4export\",\"version\":\"3.1.0\"},\"format\":{\"version\":\"3.1.0\"},\"lean\":{\"version\":\"4.36.0\",\"githash\":\"0000000000000000000000000000000000000000\"}}}",
        "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"t\"}}",
        "{\"ie\":0,\"sort\":0}",
        "{\"thm\":{\"name\":1,\"levelParams\":[],\"type\":0,\"value\":0,\"all\":[1]}}",
        "{\"thm\":{\"name\":1,\"levelParams\":[],\"type\":0,\"value\":0,\"all\":[1]}}",
    ]
    .join("\n");
    let dup = run_cli(&["-"], &duplicate_stream)?;
    assert_eq!(dup.status.code(), Some(1));
    assert!(String::from_utf8_lossy(&dup.stderr).contains("duplicate declaration"));

    let open_expr_stream = [
        "{\"meta\":{\"exporter\":{\"name\":\"lean4export\",\"version\":\"3.1.0\"},\"format\":{\"version\":\"3.1.0\"},\"lean\":{\"version\":\"4.36.0\",\"githash\":\"0000000000000000000000000000000000000000\"}}}",
        "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"t\"}}",
        "{\"ie\":0,\"bvar\":0}",
        "{\"thm\":{\"name\":1,\"levelParams\":[],\"type\":0,\"value\":0,\"all\":[1]}}",
    ]
    .join("\n");
    let open = run_cli(&["-"], &open_expr_stream)?;
    assert_eq!(open.status.code(), Some(1));
    assert!(String::from_utf8_lossy(&open.stderr).contains("loose bound variables"));

    let bad_ver_stream = "{\"meta\":{\"exporter\":{\"name\":\"lean4export\",\"version\":\"3.0.0\"},\"format\":{\"version\":\"3.0.0\"},\"lean\":{\"version\":\"4.36.0\",\"githash\":\"0000000000000000000000000000000000000000\"}}}\n";
    let bad = run_cli(&["-"], bad_ver_stream)?;
    assert_eq!(bad.status.code(), Some(1));
    assert!(String::from_utf8_lossy(&bad.stderr).contains("unsupported format version"));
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
    assert!(out.status.success());
    assert!(String::from_utf8_lossy(&out.stdout).contains("decls=8"));
    Ok(())
}
