use std::io::Write;
use std::process::{Command, Stdio};

use super::builder::accept;
use super::streams::{meta_line, valid_stream};
use super::{
    BYTES_320, FAMILIES, FLAGS_320, FORGED_BYTES_COLLAPSED_320, FORGED_BYTES_EXTRA_FIELD_320,
    FORGED_BYTES_LATE_320, FORGED_LEVELS, FORGED_LEVEL_NAMES, FORGED_LEVEL_PROJECTIONS,
    FORGED_LEVEL_TYPES, LEVELS, LEVEL_PROJECTIONS, LEVEL_RECURSORS, LEVEL_TYPES, altered, reject,
    run_cli, run_standard,
};

#[cfg(unix)]
pub(crate) fn a_refused_pipe_keeps_its_refusal_and_never_waits_for_a_second_writer(
    ) -> Result<(,
), String> {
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

pub(crate) fn exits(child: &mut std::process::Child) -> Result<Option<i32>, String> {
    for _ in 0..1_200 {
        if let Some(status) = child.try_wait().map_err(|err| err.to_string())? {
            return Ok(status.code());
        }
        std::thread::sleep(std::time::Duration::from_millis(50));
    }
    child.kill().map_err(|err| err.to_string())?;
    Ok(None)
}

pub(crate) fn a_bad_record_is_refused_while_its_pipe_stays_open() -> Result<(), String> {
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

pub(crate) fn only_a_bounded_number_of_jobs_is_taken() -> Result<(), String> {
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

pub(crate) fn accepts_lean_export_with_mutual_nested_higher_order_iota_eta_and_k(
    ) -> Result<(,
), String> {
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

pub(crate) fn instantiates_shared_terms_by_their_own_universe_parameters() -> Result<(), String> {
    accept(LEVELS)?;
    accept(LEVEL_TYPES)?;
    accept(LEVEL_PROJECTIONS)?;
    accept(LEVEL_RECURSORS)?;
    reject(FORGED_LEVELS, "line 46: type mismatch")?;
    reject(FORGED_LEVEL_NAMES, "line 45: type mismatch")?;
    reject(FORGED_LEVEL_TYPES, "line 29: type mismatch")?;
    reject(FORGED_LEVEL_PROJECTIONS, "line 79: type mismatch")
}

pub(crate) fn byte_array_literals_equal_their_typed_constructor_form() -> Result<(), String> {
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

pub(crate) fn rejects_large_elimination_of_or_and_exists() -> Result<(), String> {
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

pub(crate) fn rejects_forged_motive_rule_index_and_recursive_call() -> Result<(), String> {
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

pub(crate) fn rejects_k_transport_when_indices_are_not_definitionally_equal(
    ) -> Result<(,
), String> {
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

pub(crate) fn rejects_nested_capture_and_negative_container_arguments() -> Result<(), String> {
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

pub(crate) fn rejects_negative_bad_and_oversized_fields() -> Result<(), String> {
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
pub(crate) fn rejects_unrelated_axiom_using_a_qualified_name_as_one_component(
    ) -> Result<(,
), String> {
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

pub(crate) fn rejects_wrong_constructor_results_and_parameter_index_counts() -> Result<(), String> {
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

pub(crate) fn rejects_forged_primitive_and_missing_recursor() -> Result<(), String> {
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
