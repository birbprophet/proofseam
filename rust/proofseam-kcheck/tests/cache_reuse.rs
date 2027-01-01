#![forbid(unsafe_code)]

#[path = "cache_reuse/core_and_overflow.rs"]
mod core_and_overflow;

use std::fmt::Write as _;
use std::io::Write as _;
use std::process::{Command, Output, Stdio};

const BIN: &str = env!("CARGO_BIN_EXE_proofseam-kcheck");
const BYTES320: &str = concat!(
    include_str!("../vectors/bytes320/part-01.ndjson"),
    include_str!("../vectors/bytes320/part-02.ndjson"),
    include_str!("../vectors/bytes320/part-03.ndjson"),
    include_str!("../vectors/bytes320/part-04.ndjson"),
    include_str!("../vectors/bytes320/part-05.ndjson"),
    include_str!("../vectors/bytes320/part-06.ndjson"),
    include_str!("../vectors/bytes320/part-07.ndjson"),
    include_str!("../vectors/bytes320/part-08.ndjson"),
    include_str!("../vectors/bytes320/part-09.ndjson"),
    include_str!("../vectors/bytes320/part-10.ndjson"),
    include_str!("../vectors/bytes320/part-11.ndjson"),
);
const BITWISE320: &str = concat!(
    include_str!("../vectors/bitwise320/part-01.ndjson"),
    include_str!("../vectors/bitwise320/part-02.ndjson"),
    include_str!("../vectors/bitwise320/part-03.ndjson"),
    include_str!("../vectors/bitwise320/part-04.ndjson"),
    include_str!("../vectors/bitwise320/part-05.ndjson"),
    include_str!("../vectors/bitwise320/part-06.ndjson"),
    include_str!("../vectors/bitwise320/part-07.ndjson"),
    include_str!("../vectors/bitwise320/part-08.ndjson"),
    include_str!("../vectors/bitwise320/part-09.ndjson"),
    include_str!("../vectors/bitwise320/part-10.ndjson"),
    include_str!("../vectors/bitwise320/part-11.ndjson"),
    include_str!("../vectors/bitwise320/part-12.ndjson"),
    include_str!("../vectors/bitwise320/part-13.ndjson"),
    include_str!("../vectors/bitwise320/part-14.ndjson"),
    include_str!("../vectors/bitwise320/part-15.ndjson"),
    include_str!("../vectors/bitwise320/part-16.ndjson"),
    include_str!("../vectors/bitwise320/part-17.ndjson"),
    include_str!("../vectors/bitwise320/part-18.ndjson"),
);
const DIVISION310: &str = concat!(
    include_str!("../vectors/division310/part-01.ndjson"),
    include_str!("../vectors/division310/part-02.ndjson"),
    include_str!("../vectors/division310/part-03.ndjson"),
    include_str!("../vectors/division310/part-04.ndjson"),
    include_str!("../vectors/division310/part-05.ndjson"),
    include_str!("../vectors/division310/part-06.ndjson"),
    include_str!("../vectors/division310/part-07.ndjson"),
    include_str!("../vectors/division310/part-08.ndjson"),
    include_str!("../vectors/division310/part-09.ndjson"),
    include_str!("../vectors/division310/part-10.ndjson"),
    include_str!("../vectors/division310/part-11.ndjson"),
    include_str!("../vectors/division310/part-12.ndjson"),
    include_str!("../vectors/division310/part-13.ndjson"),
    include_str!("../vectors/division310/part-14.ndjson"),
    include_str!("../vectors/division310/part-15.ndjson"),
    include_str!("../vectors/division310/part-16.ndjson"),
    include_str!("../vectors/division310/part-17.ndjson"),
    include_str!("../vectors/division310/part-18.ndjson"),
);
const FAMILIES: &str = concat!(
    include_str!("../vectors/families/part-01.ndjson"),
    include_str!("../vectors/families/part-02.ndjson"),
);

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
    stdin
        .write_all(stdin_data.as_bytes())
        .map_err(|err| format!("write failed: {err}"))?;
    drop(stdin);
    child
        .wait_with_output()
        .map_err(|err| format!("wait failed: {err}"))
}

fn build_multi_decl_stream(decls: usize, inject_bad_at: Option<usize>) -> String {
    let meta = FAMILIES.lines().next().unwrap_or_default();
    let mut out = String::new();
    let _ = writeln!(out, "{meta}");
    let _ = writeln!(out, r#"{{"in":1,"str":{{"pre":0,"str":"u"}}}}"#);
    let _ = writeln!(out, r#"{{"in":2,"str":{{"pre":0,"str":"v"}}}}"#);
    let _ = writeln!(out, r#"{{"in":3,"str":{{"pre":0,"str":"P"}}}}"#);
    let _ = writeln!(out, r#"{{"in":4,"str":{{"pre":0,"str":"p0"}}}}"#);
    let _ = writeln!(out, r#"{{"il":1,"param":1}}"#);
    let _ = writeln!(out, r#"{{"il":2,"param":2}}"#);
    let _ = writeln!(out, r#"{{"il":3,"succ":0}}"#);
    let _ = writeln!(out, r#"{{"il":4,"max":[1,2]}}"#);
    let _ = writeln!(out, r#"{{"il":5,"imax":[1,2]}}"#);
    let _ = writeln!(out, r#"{{"ie":0,"sort":0}}"#);
    let _ = writeln!(out, r#"{{"ie":1,"sort":3}}"#);
    let _ = writeln!(out, r#"{{"ie":2,"const":{{"name":3,"us":[]}}}}"#);
    let _ = writeln!(out, r#"{{"ie":3,"const":{{"name":4,"us":[]}}}}"#);
    let _ = writeln!(
        out,
        r#"{{"axiom":{{"name":3,"levelParams":[],"type":0,"isUnsafe":false}}}}"#
    );
    let _ = writeln!(
        out,
        r#"{{"axiom":{{"name":4,"levelParams":[],"type":2,"isUnsafe":false}}}}"#
    );
    let mut next_name = 5_usize;
    let mut next_expr = 4_usize;
    let mut prev = 3_usize;
    for at in 0..decls {
        let name = next_name;
        next_name = next_name.saturating_add(1);
        let _ = writeln!(out, r#"{{"in":{name},"str":{{"pre":0,"str":"d{at}"}}}}"#);
        if inject_bad_at == Some(at) {
            let _ = writeln!(
                out,
                r#"{{"thm":{{"name":{name},"levelParams":[],"type":2,"value":0,"all":[{name}]}}}}"#
            );
            continue;
        }
        if at.trailing_zeros() >= 2 {
            let _ = writeln!(
                out,
                r#"{{"def":{{"name":{name},"levelParams":[1,2],"type":1,"value":0,"hints":{{"regular":1}},"safety":"safe","all":[{name}]}}}}"#
            );
        } else if at & 1 == 0 {
            let bv = next_expr;
            next_expr = next_expr.saturating_add(1);
            let lam = next_expr;
            next_expr = next_expr.saturating_add(1);
            let app = next_expr;
            next_expr = next_expr.saturating_add(1);
            let _ = writeln!(out, r#"{{"ie":{bv},"bvar":0}}"#);
            let _ = writeln!(
                out,
                r#"{{"ie":{lam},"lam":{{"name":0,"type":2,"body":{bv},"binderInfo":"default"}}}}"#
            );
            let _ = writeln!(out, r#"{{"ie":{app},"app":{{"fn":{lam},"arg":{prev}}}}}"#);
            let _ = writeln!(
                out,
                r#"{{"thm":{{"name":{name},"levelParams":[],"type":2,"value":{app},"all":[{name}]}}}}"#
            );
            let c = next_expr;
            next_expr = next_expr.saturating_add(1);
            let _ = writeln!(out, r#"{{"ie":{c},"const":{{"name":{name},"us":[]}}}}"#);
            prev = c;
        } else {
            let _ = writeln!(
                out,
                r#"{{"def":{{"name":{name},"levelParams":[],"type":2,"value":{prev},"hints":"abbrev","safety":"safe","all":[{name}]}}}}"#
            );
            let c = next_expr;
            next_expr = next_expr.saturating_add(1);
            let _ = writeln!(out, r#"{{"ie":{c},"const":{{"name":{name},"us":[]}}}}"#);
            prev = c;
        }
    }
    out
}

#[test]
fn schedule_determinism_holds_across_corpus_and_multi_decl_streams() -> Result<(), String> {
    let synthetic = build_multi_decl_stream(120, None);
    let cases = [
        ("bytes320", BYTES320, vec![]),
        ("bitwise320", BITWISE320, vec![]),
        ("division310", DIVISION310, vec![]),
        ("families", FAMILIES, vec![]),
        (
            "synthetic",
            synthetic.as_str(),
            vec!["--allow-axiom", "P", "--allow-axiom", "p0"],
        ),
    ];
    for (label, stream, extra) in cases {
        let mut args1 = vec!["--jobs", "1"];
        args1.extend(&extra);
        args1.push("-");
        let mut args8 = vec!["--jobs", "8"];
        args8.extend(&extra);
        args8.push("-");
        let out1 = run_cli(&args1, stream)?;
        let out8 = run_cli(&args8, stream)?;
        assert_eq!(out1.status.code(), Some(0), "{label} j1 failed");
        assert_eq!(out1.status.code(), out8.status.code(), "{label} exit");
        assert_eq!(out1.stdout, out8.stdout, "{label} stdout");
        assert_eq!(out1.stderr, out8.stderr, "{label} stderr");
    }
    Ok(())
}

#[test]
fn tight_step_limits_and_failed_rollbacks_match_across_jobs() -> Result<(), String> {
    let good = build_multi_decl_stream(80, None);
    let mut saw_limit = false;
    let mut saw_ok = false;
    for max_steps in ["1", "2", "5", "10", "50", "10000"] {
        let out1 = run_cli(
            &[
                "--jobs",
                "1",
                "--allow-axiom",
                "P",
                "--allow-axiom",
                "p0",
                "--max-steps",
                max_steps,
                "-",
            ],
            &good,
        )?;
        let out8 = run_cli(
            &[
                "--jobs",
                "8",
                "--allow-axiom",
                "P",
                "--allow-axiom",
                "p0",
                "--max-steps",
                max_steps,
                "-",
            ],
            &good,
        )?;
        assert_eq!(out1.status.code(), out8.status.code(), "{max_steps} exit");
        assert_eq!(out1.stdout, out8.stdout, "{max_steps} stdout");
        assert_eq!(out1.stderr, out8.stderr, "{max_steps} stderr");
        if out1.status.success() {
            saw_ok = true;
        } else {
            saw_limit = true;
        }
    }
    assert!(saw_limit && saw_ok);

    for bad_at in [1_usize, 15, 45, 79] {
        let bad = build_multi_decl_stream(80, Some(bad_at));
        let out1 = run_cli(
            &[
                "--jobs",
                "1",
                "--allow-axiom",
                "P",
                "--allow-axiom",
                "p0",
                "-",
            ],
            &bad,
        )?;
        let out8 = run_cli(
            &[
                "--jobs",
                "8",
                "--allow-axiom",
                "P",
                "--allow-axiom",
                "p0",
                "-",
            ],
            &bad,
        )?;
        assert_eq!(out1.status.code(), Some(1), "bad_at={bad_at} j1");
        assert_eq!(out1.status.code(), out8.status.code(), "bad_at={bad_at}");
        assert_eq!(out1.stdout, out8.stdout, "bad_at={bad_at}");
        assert_eq!(out1.stderr, out8.stderr, "bad_at={bad_at}");
    }
    Ok(())
}

fn build_shared_prefix_args_stream(num_thms: usize) -> String {
    let meta = FAMILIES.lines().next().unwrap_or_default();
    let mut out = String::new();
    let _ = writeln!(out, "{meta}");
    let _ = writeln!(out, r#"{{"in":1,"str":{{"pre":0,"str":"P"}}}}"#);
    let _ = writeln!(out, r#"{{"in":2,"str":{{"pre":0,"str":"p"}}}}"#);
    let _ = writeln!(out, r#"{{"in":3,"str":{{"pre":0,"str":"F"}}}}"#);
    let _ = writeln!(out, r#"{{"ie":0,"sort":0}}"#);
    let _ = writeln!(out, r#"{{"ie":1,"const":{{"name":1,"us":[]}}}}"#);
    let _ = writeln!(out, r#"{{"ie":2,"const":{{"name":2,"us":[]}}}}"#);
    let mut next_expr = 3_usize;
    let mut f_ty = 1_usize;
    for _ in 0..1024 {
        let id = next_expr;
        next_expr = next_expr.saturating_add(1);
        let _ = writeln!(
            out,
            r#"{{"ie":{id},"forallE":{{"name":0,"type":1,"body":{f_ty},"binderInfo":"default"}}}}"#
        );
        f_ty = id;
    }
    let f_const = next_expr;
    next_expr = next_expr.saturating_add(1);
    let _ = writeln!(out, r#"{{"ie":{f_const},"const":{{"name":3,"us":[]}}}}"#);
    let _ = writeln!(
        out,
        r#"{{"axiom":{{"name":1,"levelParams":[],"type":0,"isUnsafe":false}}}}"#
    );
    let _ = writeln!(
        out,
        r#"{{"axiom":{{"name":2,"levelParams":[],"type":1,"isUnsafe":false}}}}"#
    );
    let _ = writeln!(
        out,
        r#"{{"axiom":{{"name":3,"levelParams":[],"type":{f_ty},"isUnsafe":false}}}}"#
    );
    let mut prefix = f_const;
    for _ in 0..1023 {
        let id = next_expr;
        next_expr = next_expr.saturating_add(1);
        let _ = writeln!(out, r#"{{"ie":{id},"app":{{"fn":{prefix},"arg":2}}}}"#);
        prefix = id;
    }
    let bv = next_expr;
    next_expr = next_expr.saturating_add(1);
    let _ = writeln!(out, r#"{{"ie":{bv},"bvar":0}}"#);
    let mut prev = 2_usize;
    let mut next_name = 4_usize;
    for i in 0..num_thms {
        let name = next_name;
        next_name = next_name.saturating_add(1);
        let _ = writeln!(out, r#"{{"in":{name},"str":{{"pre":0,"str":"t{i}"}}}}"#);
        let app = next_expr;
        next_expr = next_expr.saturating_add(1);
        let let_e = next_expr;
        next_expr = next_expr.saturating_add(1);
        let _ = writeln!(
            out,
            r#"{{"ie":{app},"app":{{"fn":{prefix},"arg":{prev}}}}}"#
        );
        let _ = writeln!(
            out,
            r#"{{"ie":{let_e},"letE":{{"name":0,"type":1,"value":{app},"body":{bv},"nondep":false}}}}"#
        );
        let _ = writeln!(
            out,
            r#"{{"thm":{{"name":{name},"levelParams":[],"type":1,"value":{let_e},"all":[{name}]}}}}"#
        );
        let c = next_expr;
        next_expr = next_expr.saturating_add(1);
        let _ = writeln!(out, r#"{{"ie":{c},"const":{{"name":{name},"us":[]}}}}"#);
        prev = c;
    }
    out
}

#[test]
fn shared_prefix_args_respect_max_nodes_epoch_boundary() -> Result<(), String> {
    let single = build_shared_prefix_args_stream(2_100);
    let out_single = run_cli(
        &[
            "--jobs",
            "1",
            "--max-nodes",
            "2100000",
            "--allow-axiom",
            "P",
            "--allow-axiom",
            "p",
            "--allow-axiom",
            "F",
            "-",
        ],
        &single,
    )?;
    assert_eq!(
        out_single.status.code(),
        Some(0),
        "single-batch j1 failed: {}",
        String::from_utf8_lossy(&out_single.stderr)
    );

    let two_batch = build_shared_prefix_args_stream(4_100);
    let out_j1 = run_cli(
        &[
            "--jobs",
            "1",
            "--max-nodes",
            "2100000",
            "--allow-axiom",
            "P",
            "--allow-axiom",
            "p",
            "--allow-axiom",
            "F",
            "-",
        ],
        &two_batch,
    )?;
    let out_j8 = run_cli(
        &[
            "--jobs",
            "8",
            "--max-nodes",
            "2100000",
            "--allow-axiom",
            "P",
            "--allow-axiom",
            "p",
            "--allow-axiom",
            "F",
            "-",
        ],
        &two_batch,
    )?;
    assert_eq!(
        out_j1.status.code(),
        Some(0),
        "two-batch j1 failed: {}",
        String::from_utf8_lossy(&out_j1.stderr)
    );
    assert_eq!(out_j1.status.code(), out_j8.status.code());
    assert_eq!(out_j1.stdout, out_j8.stdout);
    assert_eq!(out_j1.stderr, out_j8.stderr);
    Ok(())
}
