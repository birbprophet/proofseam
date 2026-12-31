use std::io::Write;
use std::process::{Command, Output, Stdio};

#[path = "support/xorshift.rs"]
mod xorshift;

use xorshift::Xorshift64;

const META: &str = r#"{"meta":{"exporter":{"name":"lean4export","version":"3.2.0"},"format":{"version":"3.2.0"},"lean":{"version":"4.38.0-rc1","githash":"4b0b4e960f459d46bcc702df65fcda065cba602f"}}}"#;

fn pick_below(rng: &mut Xorshift64, limit: usize) -> usize {
    let raw = u64::try_from(limit.max(1)).unwrap_or(1);
    let idx = rng.next().checked_rem(raw).unwrap_or(0);
    usize::try_from(idx).unwrap_or(0)
}

fn run_cli(args: &[&str], stdin_data: &[u8]) -> Result<Output, String> {
    let bin = env!("CARGO_BIN_EXE_proofseam-kcheck");
    let mut child = Command::new(bin)
        .args(args)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|err| format!("spawn failed: {err}"))?;
    if let Some(mut stdin) = child.stdin.take() {
        match stdin.write_all(stdin_data) {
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

fn pad_to_fallback(stream: &str) -> String {
    let extra = stream.lines().count().saturating_mul(2);
    let mut out = String::with_capacity(stream.len().saturating_add(extra));
    for line in stream.lines() {
        out.push(' ');
        out.push_str(line);
        out.push('\n');
    }
    out
}

fn outcome(out: &Output) -> (Option<i32>, String) {
    let text = if out.status.success() {
        String::from_utf8_lossy(&out.stdout).into_owned()
    } else {
        String::from_utf8_lossy(&out.stderr).into_owned()
    };
    (out.status.code(), text)
}

fn assert_parity(label: &str, canonical: &str, parse_only: bool) -> Result<(), String> {
    let fallback = pad_to_fallback(canonical);
    let args: &[&str] = if parse_only {
        &["--parse-only", "--jobs", "1", "-"]
    } else {
        &["--jobs", "1", "-"]
    };
    let fast_out = run_cli(args, canonical.as_bytes())?;
    let slow_out = run_cli(args, fallback.as_bytes())?;
    let fast = outcome(&fast_out);
    let slow = outcome(&slow_out);
    if fast != slow {
        return Err(format!(
            "{label} (parse_only={parse_only}): fast={fast:?} != slow={slow:?}"
        ));
    }
    if parse_only {
        let par_out = run_cli(&["--parse-only", "--jobs", "4", "-"], canonical.as_bytes())?;
        let par = outcome(&par_out);
        if fast != par {
            return Err(format!("{label} (jobs=4): fast={fast:?} != par={par:?}"));
        }
    }
    Ok(())
}

fn push_name(lines: &mut Vec<String>, next_name: &mut usize, line: String) -> usize {
    let id = *next_name;
    lines.push(line);
    *next_name = next_name.saturating_add(1);
    id
}

fn push_exprs(lines: &mut Vec<String>, rng: &mut Xorshift64, names: &[usize], next_name: usize) {
    lines.push(r#"{"ie":0,"sort":0}"#.into());
    lines.push(r#"{"ie":1,"sort":1}"#.into());
    let mut next_expr = 2_usize;
    let info = ["default", "implicit", "instImplicit", "strictImplicit"];
    for _ in 0..160_usize {
        let kind = pick_below(rng, 10);
        let a = pick_below(rng, next_expr);
        let b = pick_below(rng, next_expr);
        let line = match kind {
            0..=4 => format!(r#"{{"app":{{"arg":{a},"fn":{b}}},"ie":{next_expr}}}"#),
            5 => {
                let bi = info.get(pick_below(rng, 4)).copied().unwrap_or("default");
                let nm = pick_below(rng, next_name);
                format!(
                    r#"{{"ie":{next_expr},"lam":{{"binderInfo":"{bi}","body":{a},"name":{nm},"type":{b}}}}}"#
                )
            }
            6 => {
                let bi = info.get(pick_below(rng, 4)).copied().unwrap_or("default");
                let nm = pick_below(rng, next_name);
                format!(
                    r#"{{"forallE":{{"binderInfo":"{bi}","body":{a},"name":{nm},"type":{b}}},"ie":{next_expr}}}"#
                )
            }
            7 => {
                let nm = names
                    .get(pick_below(rng, names.len()))
                    .copied()
                    .unwrap_or(1);
                format!(r#"{{"const":{{"name":{nm},"us":[]}},"ie":{next_expr}}}"#)
            }
            8 => {
                let nm = names
                    .get(pick_below(rng, names.len()))
                    .copied()
                    .unwrap_or(1);
                format!(r#"{{"const":{{"name":{nm},"us":[1,2]}},"ie":{next_expr}}}"#)
            }
            _ => format!(r#"{{"bvar":{},"ie":{next_expr}}}"#, pick_below(rng, 4)),
        };
        lines.push(line);
        next_expr = next_expr.saturating_add(1);
    }
}

fn canonical_stream(rng: &mut Xorshift64, decls: usize, inject_edge: bool) -> String {
    let mut lines = vec![META.to_string()];
    let mut next_name = 1_usize;
    let base_a = push_name(
        &mut lines,
        &mut next_name,
        r#"{"in":1,"str":{"pre":0,"str":"Base"}}"#.into(),
    );
    let mut names = vec![base_a];
    for i in 0..24_usize {
        let pre = names
            .get(pick_below(rng, names.len()))
            .copied()
            .unwrap_or(0);
        let cur = next_name;
        let line = match i.checked_rem(6).unwrap_or(0) {
            0 => format!(r#"{{"in":{cur},"str":{{"pre":{pre},"str":"s{i}"}}}}"#),
            1 => format!(
                r#"{{"in":{cur},"num":{{"i":{},"pre":{pre}}}}}"#,
                i.checked_rem(10).unwrap_or(0)
            ),
            2 => format!(
                r#"{{"in":{cur},"num":{{"i":{},"pre":{pre}}}}}"#,
                i.saturating_add(10)
            ),
            3 => format!(r#"{{"in":{cur},"str":{{"pre":{pre},"str":"123"}}}}"#),
            4 => format!(r#"{{"in":{cur},"str":{{"pre":{pre},"str":"a.b"}}}}"#),
            _ => format!(r#"{{"in":{cur},"str":{{"pre":{pre},"str":"x\\y"}}}}"#),
        };
        let id = push_name(&mut lines, &mut next_name, line);
        names.push(id);
    }
    lines.push(r#"{"il":1,"succ":0}"#.into());
    let p_name = names.get(1).copied().unwrap_or(1);
    lines.push(format!(r#"{{"il":2,"param":{p_name}}}"#));
    push_exprs(&mut lines, rng, &names, next_name);
    for d in 0..decls {
        let cur = next_name;
        let nm = push_name(
            &mut lines,
            &mut next_name,
            format!(r#"{{"in":{cur},"str":{{"pre":0,"str":"d{d}"}}}}"#),
        );
        let lp = if d.is_multiple_of(3) { "[]" } else { "[1]" };
        let line = match d.checked_rem(4).unwrap_or(0) {
            0 => format!(
                r#"{{"thm":{{"all":[{nm}],"levelParams":{lp},"name":{nm},"type":0,"value":0}}}}"#
            ),
            1 => format!(
                r#"{{"def":{{"all":[{nm}],"hints":"abbrev","levelParams":{lp},"name":{nm},"safety":"safe","type":1,"value":0}}}}"#
            ),
            2 => format!(
                r#"{{"def":{{"all":[{nm}],"hints":"opaque","levelParams":{lp},"name":{nm},"safety":"safe","type":1,"value":0}}}}"#
            ),
            _ => format!(
                r#"{{"def":{{"all":[{nm}],"hints":{{"regular":{}}},"levelParams":{lp},"name":{nm},"safety":"safe","type":1,"value":0}}}}"#,
                d.checked_rem(7).unwrap_or(0)
            ),
        };
        lines.push(line);
    }
    if inject_edge {
        let edge = match pick_below(rng, 10) {
            0 => {
                r#"{"def":{"all":[1],"hints":"abbrev","levelParams":[],"name":1,"safety":"unsafe","type":1,"value":0}}"#
            }
            1 => {
                r#"{"def":{"all":[0],"hints":"abbrev","levelParams":[],"name":0,"safety":"safe","type":1,"value":0}}"#
            }
            2 => r#"{"thm":{"all":[1],"levelParams":[],"name":1,"type":1,"value":999999}}"#,
            3 => r#"{"const":{"name":0,"us":[]},"ie":99999}"#,
            4 => r#"{"app":{"arg":00,"fn":0},"ie":99999}"#,
            5 => r#"{"in":999,"str":{"pre":0,"str":"bad"}}"#,
            6 => r#"{"in":999,"num":{"i":01,"pre":0}}"#,
            7 => r#"{"ie":0,"\u0069e":0,"sort":0}"#,
            8 => {
                r#"{"def":{"all":[1],"hints":"abbrev","levelParams":[0],"name":1,"safety":"safe","type":1,"value":0}}"#
            }
            _ => r#"{"thm":{"all":[1],"levelParams":[],"name":1,"type":0,"value":0}}"#,
        };
        lines.push(edge.to_string());
    }
    format!("{}\n", lines.join("\n"))
}

#[test]
fn fast_path_matches_strict_fallback_across_canonical_and_malformed_streams() -> Result<(), String>
{
    let mut rng = Xorshift64::new(0x5341_3031_5357_4152);
    for round in 0..40_usize {
        let inject = !round.is_multiple_of(2);
        let stream = canonical_stream(&mut rng, 12, inject);
        assert_parity(&format!("round-{round}"), &stream, true)?;
    }
    let clean = canonical_stream(&mut rng, 4, false);
    assert_parity("clean-full", &clean, false)?;
    Ok(())
}

#[test]
fn sequential_id_carry_and_const_arity_parity() -> Result<(), String> {
    let mut lines = vec![
        META.to_string(),
        r#"{"in":1,"str":{"pre":0,"str":"C"}}"#.into(),
        r#"{"il":1,"succ":0}"#.into(),
        r#"{"ie":0,"sort":0}"#.into(),
    ];
    for id in 1..1_050_usize {
        let line = if id.is_multiple_of(101) {
            format!(r#"{{"const":{{"name":1,"us":[]}},"ie":{id}}}"#)
        } else if id.is_multiple_of(53) {
            format!(r#"{{"const":{{"name":1,"us":[0,1,0,1]}},"ie":{id}}}"#)
        } else if id.is_multiple_of(37) {
            format!(
                r#"{{"ie":{id},"lam":{{"binderInfo":"instImplicit","body":0,"name":0,"type":0}}}}"#
            )
        } else if id.is_multiple_of(29) {
            format!(
                r#"{{"forallE":{{"binderInfo":"strictImplicit","body":0,"name":1,"type":0}},"ie":{id}}}"#
            )
        } else {
            let arg = id.saturating_sub(1);
            let fn_id = if id.is_multiple_of(7) {
                0
            } else {
                id.saturating_sub(1)
            };
            format!(r#"{{"app":{{"arg":{arg},"fn":{fn_id}}},"ie":{id}}}"#)
        };
        lines.push(line);
    }
    let stream = format!("{}\n", lines.join("\n"));
    assert_parity("carry-1050", &stream, true)?;
    let out = run_cli(&["--parse-only", "--jobs", "1", "-"], stream.as_bytes())?;
    let stdout = String::from_utf8_lossy(&out.stdout);
    if !out.status.success() || !stdout.contains("exprs=1050") {
        return Err(format!(
            "unexpected carry result: rc={:?} stdout={stdout} stderr={}",
            out.status.code(),
            String::from_utf8_lossy(&out.stderr)
        ));
    }
    Ok(())
}

#[test]
fn noncanonical_and_escaped_variants_match_strict_parser() -> Result<(), String> {
    let cases = [
        r#"{"in":1,"str":{"pre":0,"str":"α.β\\γ"}}"#,
        r#"{"in":1,"str":{"pre":0,"str":"a\u0062c"}}"#,
        r#"{"in":1,"num":{"pre":0,"i":42}}"#,
        r#"{"in":1,"str":{"pre":0,"str":"N"}}"#,
    ];
    for (idx, name_line) in cases.iter().enumerate() {
        let stream = [
            META,
            name_line,
            r#"{"ie":0,"sort":0}"#,
            r#"{"app":{"fn":0,"arg":0},"ie":1}"#,
            r#"{"ie":2,"lam":{"name":1,"type":0,"body":0,"binderInfo":"default"}}"#,
            r#"{"const":{"name":1,"us":[]},"ie":3}"#,
            r#"{"def":{"name":1,"levelParams":[],"type":0,"value":0,"hints":"abbrev","safety":"safe","all":[1]}}"#,
        ]
        .join("\n")
            + "\n";
        assert_parity(&format!("variant-{idx}"), &stream, true)?;
    }
    let truncated = [
        META,
        r#"{"in":1,"str":{"pre":0,"str":"N"}}"#,
        r#"{"app":{"arg":0"#,
    ]
    .join("\n");
    let fast_out = run_cli(&["--parse-only", "--jobs", "1", "-"], truncated.as_bytes())?;
    let slow_out = run_cli(
        &["--parse-only", "--jobs", "1", "-"],
        pad_to_fallback(&truncated).as_bytes(),
    )?;
    if outcome(&fast_out) != outcome(&slow_out) {
        return Err(format!(
            "truncated mismatch: {:?} != {:?}",
            outcome(&fast_out),
            outcome(&slow_out)
        ));
    }
    Ok(())
}

const DIRECT_RECORDS: [&str; 14] = [
    r#"{"in":1,"str":{"pre":0,"str":"α"}}"#,
    r#"{"in":2,"num":{"i":123,"pre":1}}"#,
    r#"{"il":1,"param":1}"#,
    r#"{"il":2,"succ":1}"#,
    r#"{"il":3,"max":[1,2]}"#,
    r#"{"il":4,"imax":[3,1]}"#,
    r#"{"ie":0,"sort":4}"#,
    r#"{"bvar":0,"ie":1}"#,
    r#"{"const":{"name":2,"us":[1,2,3]},"ie":2}"#,
    r#"{"app":{"arg":1,"fn":2},"ie":3}"#,
    r#"{"ie":4,"lam":{"binderInfo":"default","body":3,"name":0,"type":0}}"#,
    r#"{"forallE":{"binderInfo":"implicit","body":4,"name":2,"type":0},"ie":5}"#,
    r#"{"ie":6,"letE":{"body":5,"name":1,"nondep":false,"type":0,"value":3}}"#,
    r#"{"ie":7,"proj":{"idx":0,"struct":6,"typeName":1}}"#,
];

#[test]
fn canonical_records_match_json_at_each_read_boundary() -> Result<(), Box<dyn std::error::Error>> {
    let stream = format!("{META}\n{}\n", DIRECT_RECORDS.join("\n"));
    let args = ["--parse-only", "--jobs", "1"];
    let reference = run_cli(
        &["--parse-only", "--jobs", "1", "-"],
        pad_to_fallback(&stream).as_bytes(),
    )?;
    assert!(reference.status.success());
    let path = std::env::temp_dir().join(format!("kcheck-split-{}.ndjson", std::process::id()));
    let mut file = std::fs::File::create_new(&path)?;
    let mut input = Vec::new();
    let mut start = META.len().saturating_add(1);
    for record in DIRECT_RECORDS {
        for split in 0..=record.len() {
            input.clear();
            input.resize(
                (1_usize << 18).saturating_sub(start.saturating_add(split)),
                b' ',
            );
            input.extend_from_slice(stream.as_bytes());
            std::io::Seek::rewind(&mut file)?;
            file.write_all(&input)?;
            file.set_len(u64::try_from(input.len())?)?;
            let result = Command::new(env!("CARGO_BIN_EXE_proofseam-kcheck"))
                .args(args)
                .arg(&path)
                .output()?;
            assert_eq!(
                outcome(&result),
                outcome(&reference),
                "{record} split {split}"
            );
        }
        start = start.saturating_add(record.len()).saturating_add(1);
    }
    drop(file);
    std::fs::remove_file(path)?;
    Ok(())
}

#[test]
fn direct_record_mutations_preserve_json_verdicts() -> Result<(), String> {
    let args = ["--parse-only", "--jobs", "1", "-"];
    let mut head = format!("{META}\n");
    for record in DIRECT_RECORDS {
        let check = |bytes: &[u8], valid: bool| -> Result<(), String> {
            let padding = format!("\n{:160}\n", "");
            let tail = padding.as_bytes();
            let direct = [head.as_bytes(), bytes, tail].concat();
            let json = [head.as_bytes(), b" ", bytes, tail].concat();
            let expected = run_cli(&args, &json)?;
            assert_eq!(expected.status.success(), valid, "{record} {bytes:?}");
            assert_eq!(
                outcome(&run_cli(&args, &direct)?),
                outcome(&expected),
                "{record} {bytes:?}"
            );
            Ok(())
        };
        let (key, value) = ["in", "il", "ie"]
            .into_iter()
            .find_map(|key| {
                let (_, rest) = record.split_once(&format!(r#""{key}":"#))?;
                let id = rest.split([',', '}']).next()?;
                Some((key, id))
            })
            .ok_or("missing id")?;
        let field = format!(r#""{key}":{value}"#);
        for wrong in ["999", "18446744073709551616", "00", "-1"] {
            check(
                record
                    .replace(&field, &format!(r#""{key}":{wrong}"#))
                    .as_bytes(),
                false,
            )?;
        }
        if value != "0" {
            check(
                record.replace(&field, &format!(r#""{key}":0"#)).as_bytes(),
                false,
            )?;
        }
        let escaped = field.replace('i', r"\u0069");
        check(record.replace(&field, &escaped).as_bytes(), true)?;
        check(
            record
                .replace(&field, &format!("{field},{escaped}"))
                .as_bytes(),
            false,
        )?;
        check(record.replace(':', " :\t").as_bytes(), true)?;
        check(
            record
                .replace('α', r"\u03b1")
                .replace("default", r"def\u0061ult")
                .as_bytes(),
            true,
        )?;
        check(format!("{record}x").as_bytes(), false)?;
        check(
            record.strip_suffix('}').ok_or("missing brace")?.as_bytes(),
            false,
        )?;
        let mut invalid = record.as_bytes().to_vec();
        let offset = record
            .find('α')
            .or_else(|| record.find(':'))
            .ok_or("no field")?;
        *invalid.get_mut(offset).ok_or("missing byte")? = 0xff;
        check(&invalid, false)?;
        if record.contains(r#""param":"#) {
            check(
                record.replace(r#""param":1"#, r#""param":0"#).as_bytes(),
                false,
            )?;
        }
        head.push_str(record);
        head.push('\n');
    }
    Ok(())
}
