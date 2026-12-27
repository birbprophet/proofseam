use std::io::Write;
use std::process::{Command, Output, Stdio};

const ANON_DEF: &str = include_str!("../vectors/anonymous-name-def.ndjson");
const ANON_BOOL: &str = include_str!("../vectors/anonymous-name-bool.ndjson");
const ANON_NAT_BLE: &str = include_str!("../vectors/anonymous-name-nat-ble.ndjson");
const ANON_QUOT_LIFT: &str = include_str!("../vectors/anonymous-name-quot-lift.ndjson");

const META: &str = r#"{"meta":{"exporter":{"name":"lean4export","version":"3.2.0"},"format":{"version":"3.2.0"},"lean":{"version":"4.38.0-rc1","githash":"4b0b4e960f459d46bcc702df65fcda065cba602f"}}}"#;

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

#[test]
fn anonymous_name_def_accepted_across_worker_counts() -> Result<(), String> {
    for jobs in ["1", "4"] {
        let out = run_cli(&["--jobs", jobs, "-"], ANON_DEF)?;
        let stdout = String::from_utf8_lossy(&out.stdout);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(out.status.success(), "jobs={jobs} stderr={stderr}");
        assert!(
            stdout.contains("names=31 levels=3 exprs=116 decls=14"),
            "jobs={jobs} stdout={stdout}"
        );
    }
    Ok(())
}

#[test]
fn anonymous_name_inductive_prefix_accepted() -> Result<(), String> {
    let prefix = ANON_BOOL.lines().take(80).collect::<Vec<_>>().join("\n");
    let stream = format!("{prefix}\n");
    for jobs in ["1", "4"] {
        let out = run_cli(&["--jobs", jobs, "-"], &stream)?;
        let stdout = String::from_utf8_lossy(&out.stdout);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(out.status.success(), "jobs={jobs} stderr={stderr}");
        assert!(
            stdout.contains("inductives=3 ctors=3 recs=3"),
            "jobs={jobs} stdout={stdout}"
        );
    }
    Ok(())
}

#[test]
fn anonymous_name_soundness_bugs_reject_in_kernel() -> Result<(), String> {
    let cases = [
        ("bool", ANON_BOOL, "error: line 101: type mismatch"),
        ("nat-ble", ANON_NAT_BLE, "error: line 102: type mismatch"),
        ("quot-lift", ANON_QUOT_LIFT, "non-positive occurrence"),
    ];
    for (label, stream, expected) in cases {
        for jobs in ["1", "4"] {
            let out = run_cli(&["--jobs", jobs, "-"], stream)?;
            let stderr = String::from_utf8_lossy(&out.stderr);
            assert_eq!(
                out.status.code(),
                Some(1),
                "case={label} jobs={jobs} stderr={stderr}"
            );
            assert!(
                !stderr.contains("out of valid range"),
                "case={label} jobs={jobs} parse-time reject: {stderr}"
            );
            assert!(
                !stderr.contains("name id 0"),
                "case={label} jobs={jobs} parse-time reject: {stderr}"
            );
            assert!(
                stderr.contains(expected),
                "case={label} jobs={jobs} expected '{expected}' got '{stderr}'"
            );
        }
    }
    Ok(())
}

#[test]
fn anonymous_name_edge_cases_and_bounds() -> Result<(), String> {
    let generic_order = ANON_DEF.replace(
        r#"{"def":{"all":[0],"hints":{"regular":1},"levelParams":[],"name":0,"safety":"safe","type":90,"value":92}}"#,
        r#"{"def":{"name":0,"levelParams":[],"type":90,"value":92,"hints":{"regular":1},"safety":"safe","all":[0]}}"#,
    );
    assert_ne!(generic_order, ANON_DEF);
    let generic_out = run_cli(&["-"], &generic_order)?;
    assert!(
        generic_out.status.success(),
        "generic order stderr={}",
        String::from_utf8_lossy(&generic_out.stderr)
    );

    let duplicate = format!(
        "{ANON_DEF}{{\"def\":{{\"all\":[0],\"hints\":{{\"regular\":1}},\"levelParams\":[],\"name\":0,\"safety\":\"safe\",\"type\":90,\"value\":92}}}}\n"
    );
    let dup_out = run_cli(&["-"], &duplicate)?;
    let dup_err = String::from_utf8_lossy(&dup_out.stderr);
    assert_eq!(dup_out.status.code(), Some(1), "dup stderr={dup_err}");
    assert!(dup_err.contains("duplicate"), "dup stderr={dup_err}");

    let out_of_range = ANON_DEF.replace(
        r#"{"const":{"name":0,"us":[]},"ie":98}"#,
        r#"{"const":{"name":32,"us":[]},"ie":98}"#,
    );
    assert_ne!(out_of_range, ANON_DEF);
    let oor_out = run_cli(&["-"], &out_of_range)?;
    let oor_err = String::from_utf8_lossy(&oor_out.stderr);
    assert_eq!(oor_out.status.code(), Some(1), "oor stderr={oor_err}");
    assert!(
        oor_err.contains("out of valid range 0..32"),
        "oor stderr={oor_err}"
    );

    let anon_level_fast = [
        META,
        r#"{"ie":0,"sort":0}"#,
        r#"{"ie":1,"sort":0}"#,
        r#"{"def":{"all":[0],"hints":"abbrev","levelParams":[0],"name":0,"safety":"safe","type":0,"value":1}}"#,
    ]
    .join("\n");
    let anon_lp_fast_out = run_cli(&["-"], &format!("{anon_level_fast}\n"))?;
    let anon_lp_fast_err = String::from_utf8_lossy(&anon_lp_fast_out.stderr);
    assert_eq!(
        anon_lp_fast_out.status.code(),
        Some(1),
        "anon_lp_fast stderr={anon_lp_fast_err}"
    );

    let anon_level_generic = [
        META,
        r#"{"ie":0,"sort":0}"#,
        r#"{"ie":1,"sort":0}"#,
        r#"{"def":{"name":0,"levelParams":[0],"type":0,"value":1,"hints":"abbrev","safety":"safe","all":[0]}}"#,
    ]
    .join("\n");
    let anon_lp_gen_out = run_cli(&["-"], &format!("{anon_level_generic}\n"))?;
    let anon_lp_gen_err = String::from_utf8_lossy(&anon_lp_gen_out.stderr);
    assert_eq!(
        anon_lp_gen_out.status.code(),
        Some(1),
        "anon_lp_gen stderr={anon_lp_gen_err}"
    );

    let anon_axiom = [
        META,
        r#"{"ie":0,"sort":0}"#,
        r#"{"axiom":{"name":0,"levelParams":[],"type":0,"isUnsafe":false}}"#,
    ]
    .join("\n");
    let ax_out = run_cli(&["-"], &format!("{anon_axiom}\n"))?;
    let ax_err = String::from_utf8_lossy(&ax_out.stderr);
    assert_eq!(ax_out.status.code(), Some(3), "ax stderr={ax_err}");
    assert!(ax_err.contains("disallowed axiom"), "ax stderr={ax_err}");

    let renamed_bool_type = ANON_DEF.replace(
        r#"{"const":{"name":0,"us":[]},"ie":98}"#,
        r#"{"const":{"name":15,"us":[]},"ie":98}"#,
    );
    assert_ne!(renamed_bool_type, ANON_DEF);
    let collision_out = run_cli(&["-"], &renamed_bool_type)?;
    assert_eq!(collision_out.status.code(), Some(1));

    Ok(())
}
