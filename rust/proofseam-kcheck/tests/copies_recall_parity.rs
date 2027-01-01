#![forbid(unsafe_code)]

#[path = "copies_recall_parity/core_recall.rs"]
mod core_recall;

use std::fmt::Write as _;
use std::io::ErrorKind;
use std::process::{Command, Output, Stdio};

const BIN: &str = env!("CARGO_BIN_EXE_proofseam-kcheck");
const META: &str = r#"{"meta":{"exporter":{"name":"lean4export","version":"3.1.0"},"format":{"version":"3.1.0"},"lean":{"version":"4","githash":"0"}}}"#;

fn run_cli(args: &[&str], stdin_data: &str) -> Result<Output, String> {
    let mut child = Command::new(BIN)
        .args(args)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|err| format!("spawn failed: {err}"))?;
    let Some(mut stdin) = child.stdin.take() else {
        return Err(String::from("missing stdin pipe"));
    };
    input_result(&mut stdin, stdin_data.as_bytes())?;
    drop(stdin);
    child
        .wait_with_output()
        .map_err(|err| format!("wait failed: {err}"))
}

fn input_result(stdin: &mut impl std::io::Write, data: &[u8]) -> Result<(), String> {
    match stdin.write_all(data) {
        Ok(()) => match stdin.flush() {
            Ok(()) => Ok(()),
            Err(err) if err.kind() == ErrorKind::BrokenPipe => Ok(()),
            Err(err) => Err(format!("flush failed: {err}")),
        },
        Err(err) if err.kind() == ErrorKind::BrokenPipe => Ok(()),
        Err(err) => Err(format!("write failed: {err}")),
    }
}

fn stream_prelude(binders: usize) -> (String, usize, usize, Vec<usize>) {
    let mut out = String::new();
    let _ = writeln!(out, "{META}");
    let _ = writeln!(out, r#"{{"il":1,"succ":0}}"#);
    for (id, name) in [(1, "A"), (2, "f"), (3, "g"), (4, "p")] {
        let _ = writeln!(out, r#"{{"in":{id},"str":{{"pre":0,"str":"{name}"}}}}"#);
    }
    let _ = writeln!(out, r#"{{"ie":0,"sort":1}}"#);
    let _ = writeln!(out, r#"{{"ie":1,"const":{{"name":1,"us":[]}}}}"#);
    let _ = writeln!(
        out,
        r#"{{"ie":2,"forallE":{{"name":0,"type":1,"body":1,"binderInfo":"default"}}}}"#
    );
    let _ = writeln!(
        out,
        r#"{{"ie":3,"forallE":{{"name":0,"type":1,"body":2,"binderInfo":"default"}}}}"#
    );
    let _ = writeln!(out, r#"{{"ie":4,"const":{{"name":2,"us":[]}}}}"#);
    let _ = writeln!(out, r#"{{"ie":5,"const":{{"name":3,"us":[]}}}}"#);
    let _ = writeln!(out, r#"{{"ie":6,"const":{{"name":4,"us":[]}}}}"#);
    for (name, ty) in [(1, 0), (2, 2), (3, 3), (4, 1)] {
        let _ = writeln!(
            out,
            r#"{{"axiom":{{"name":{name},"levelParams":[],"type":{ty},"isUnsafe":false}}}}"#
        );
    }
    let mut ne = 7_usize;
    let mut bvars = Vec::with_capacity(binders);
    for k in 0..binders {
        let id = ne;
        ne = ne.saturating_add(1);
        let _ = writeln!(out, r#"{{"ie":{id},"bvar":{k}}}"#);
        bvars.push(id);
    }
    let mut ty = 1_usize;
    for _ in 0..binders {
        let id = ne;
        ne = ne.saturating_add(1);
        let _ = writeln!(
            out,
            r#"{{"ie":{id},"forallE":{{"name":0,"type":1,"body":{ty},"binderInfo":"default"}}}}"#
        );
        ty = id;
    }
    let mut distant = Vec::new();
    for &bv in &bvars {
        let (a, b, c) = (ne, ne.saturating_add(1), ne.saturating_add(2));
        ne = ne.saturating_add(3);
        let _ = writeln!(out, r#"{{"ie":{a},"app":{{"fn":4,"arg":{bv}}}}}"#);
        let _ = writeln!(out, r#"{{"ie":{b},"app":{{"fn":5,"arg":{a}}}}}"#);
        let _ = writeln!(out, r#"{{"ie":{c},"app":{{"fn":{b},"arg":{bv}}}}}"#);
        distant.push(c);
    }
    (out, ne, ty, distant)
}

fn build_open_dag_stream(decls: usize, binders: usize, bad_at: Option<usize>) -> String {
    let (mut out, mut ne, ty, mut distant) = stream_prelude(binders);
    let mut nn = 5_usize;
    for i in 0..decls {
        let name = nn;
        nn = nn.saturating_add(1);
        let _ = writeln!(out, r#"{{"in":{name},"str":{{"pre":0,"str":"d{i}"}}}}"#);
        if bad_at == Some(i) {
            let _ = writeln!(
                out,
                r#"{{"def":{{"name":{name},"levelParams":[],"type":{ty},"value":6,"hints":{{"regular":1}},"safety":"safe","all":[{name}]}}}}"#
            );
            continue;
        }
        let span = distant.len().max(1);
        let pick = |v: usize| v.checked_rem(span).unwrap_or(0);
        let d0 = distant.get(pick(i.wrapping_mul(3))).copied().unwrap_or(6);
        let d1 = distant
            .get(pick(i.wrapping_mul(7).wrapping_add(1)))
            .copied()
            .unwrap_or(6);
        let ids: [usize; 8] = core::array::from_fn(|off| ne.saturating_add(off));
        ne = ne.saturating_add(8);
        let [x0, x1, x2, y0, y1, y2, z0, z1] = ids;
        for (id, f, a) in [
            (x0, 4, d0),
            (x1, 5, x0),
            (x2, x1, d1),
            (y0, 4, d0),
            (y1, 5, y0),
            (y2, y1, d1),
            (z0, 5, x2),
            (z1, z0, y2),
        ] {
            let _ = writeln!(out, r#"{{"ie":{id},"app":{{"fn":{f},"arg":{a}}}}}"#);
        }
        let mut body = z1;
        for _ in 0..binders {
            let l = ne;
            ne = ne.saturating_add(1);
            let _ = writeln!(
                out,
                r#"{{"ie":{l},"lam":{{"name":0,"type":1,"body":{body},"binderInfo":"default"}}}}"#
            );
            body = l;
        }
        let _ = writeln!(
            out,
            r#"{{"def":{{"name":{name},"levelParams":[],"type":{ty},"value":{body},"hints":{{"regular":1}},"safety":"safe","all":[{name}]}}}}"#
        );
        if i.trailing_zeros() >= 3 && distant.len() < 256 {
            distant.push(z1);
        }
    }
    out
}

#[test]
fn open_dag_streams_match_across_jobs_and_reject_invalid_defs() -> Result<(), String> {
    for binders in [2_usize, 6, 12, 34] {
        for (bad_at, expect_code, label) in [(None, 0, "valid"), (Some(47), 1, "bad")] {
            let stream = build_open_dag_stream(96, binders, bad_at);
            let j1 = run_cli(
                &[
                    "--jobs",
                    "1",
                    "--allow-axiom",
                    "A",
                    "--allow-axiom",
                    "f",
                    "--allow-axiom",
                    "g",
                    "--allow-axiom",
                    "p",
                    "-",
                ],
                &stream,
            )?;
            for jobs in ["4", "8"] {
                let other = run_cli(
                    &[
                        "--jobs",
                        jobs,
                        "--allow-axiom",
                        "A",
                        "--allow-axiom",
                        "f",
                        "--allow-axiom",
                        "g",
                        "--allow-axiom",
                        "p",
                        "-",
                    ],
                    &stream,
                )?;
                assert_eq!(j1.status.code(), Some(expect_code), "{label} {binders} j1");
                assert_eq!(
                    j1.status.code(),
                    other.status.code(),
                    "{label} {binders} j{jobs}"
                );
                assert_eq!(j1.stdout, other.stdout, "{label} {binders} j{jobs} stdout");
                assert_eq!(j1.stderr, other.stderr, "{label} {binders} j{jobs} stderr");
            }
        }
    }
    Ok(())
}

fn check_limit_parity(stream: &str, flag: &str, values: &[&str]) -> Result<(), String> {
    let mut saw_refused = false;
    let mut saw_ok = false;
    for value in values {
        let j1 = run_cli(
            &[
                "--jobs",
                "1",
                flag,
                value,
                "--allow-axiom",
                "A",
                "--allow-axiom",
                "f",
                "--allow-axiom",
                "g",
                "--allow-axiom",
                "p",
                "-",
            ],
            stream,
        )?;
        for jobs in ["4", "8"] {
            let other = run_cli(
                &[
                    "--jobs",
                    jobs,
                    flag,
                    value,
                    "--allow-axiom",
                    "A",
                    "--allow-axiom",
                    "f",
                    "--allow-axiom",
                    "g",
                    "--allow-axiom",
                    "p",
                    "-",
                ],
                stream,
            )?;
            assert_eq!(
                j1.status.code(),
                other.status.code(),
                "{flag}={value} j{jobs}"
            );
            assert_eq!(j1.stdout, other.stdout, "{flag}={value} j{jobs} stdout");
            assert_eq!(j1.stderr, other.stderr, "{flag}={value} j{jobs} stderr");
        }
        if j1.status.success() {
            saw_ok = true;
        } else {
            saw_refused = true;
        }
    }
    assert!(
        saw_refused && saw_ok,
        "{flag}: refused={saw_refused} ok={saw_ok}"
    );
    Ok(())
}

#[test]
fn tight_limits_on_open_dag_streams_agree_across_jobs() -> Result<(), String> {
    let stream = build_open_dag_stream(80, 12, None);
    check_limit_parity(
        &stream,
        "--max-steps",
        &["10", "50", "200", "2000", "100000"],
    )?;
    check_limit_parity(&stream, "--max-nodes", &["64", "256", "4096", "65536"])?;
    Ok(())
}
