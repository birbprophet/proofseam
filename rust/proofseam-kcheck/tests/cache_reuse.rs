#![forbid(unsafe_code)]

use std::fmt::Write as _;
use std::io::Write as _;
use std::process::{Command, Output, Stdio};

use proofseam_kcheck_core::env::{Declaration, DeclarationHeader, ReducibilityHint, Safety};
use proofseam_kcheck_core::expr::{ExportNode, Proof};
use proofseam_kcheck_core::level::Level;
use proofseam_kcheck_core::limits::Limits;
use proofseam_kcheck_core::nbe::{Checker, Switches, Tables};
use proofseam_kcheck_core::policy::AxiomPolicy;

const BIN: &str = env!("CARGO_BIN_EXE_proofseam-kcheck");
const BYTES320: &str = include_str!("../vectors/bytes320.ndjson");
const BITWISE320: &str = include_str!("../vectors/bitwise320.ndjson");
const DIVISION310: &str = include_str!("../vectors/division310.ndjson");
const FAMILIES: &str = include_str!("../vectors/families.ndjson");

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

fn decl_header(name: &str, ty: proofseam_kcheck_core::expr::ExprId) -> DeclarationHeader {
    DeclarationHeader {
        name: String::from(name),
        level_params: Vec::new(),
        ty,
    }
}

fn run_core_parity_case(
    limits: Limits,
    switches: Switches,
    decls: usize,
    inject_bad_at: Option<usize>,
) -> Result<(), String> {
    let policy = AxiomPolicy::custom(["P", "p0"].map(String::from));
    let mut tables = Tables::new(limits, limits.max_nodes);
    let mut checker = Checker::new(&mut tables, policy, limits, switches, false)
        .map_err(|err| format!("checker new: {err:?}"))?;
    let zero = tables
        .push_level(Level::Zero)
        .ok_or_else(|| String::from("zero level"))?;
    let empty_us = tables
        .intern_levels(&[])
        .ok_or_else(|| String::from("empty levels"))?;
    let prop_ex = tables
        .push_export(ExportNode::Sort(zero))
        .ok_or_else(|| String::from("sort export"))?;
    let prop = tables
        .resolve_export(prop_ex)
        .ok_or_else(|| String::from("sort expr"))?;
    let prop_name = tables
        .intern_name("P")
        .ok_or_else(|| String::from("P name"))?;
    let prop_ty_ex = tables
        .push_export(ExportNode::Const(prop_name, empty_us))
        .ok_or_else(|| String::from("P export"))?;
    let prop_ty = tables
        .resolve_export(prop_ty_ex)
        .ok_or_else(|| String::from("P expr"))?;
    let proof_name = tables
        .intern_name("p0")
        .ok_or_else(|| String::from("p0 name"))?;
    let proof_ex = tables
        .push_export(ExportNode::Const(proof_name, empty_us))
        .ok_or_else(|| String::from("p0 export"))?;
    let mut prev = tables
        .resolve_export(proof_ex)
        .ok_or_else(|| String::from("p0 expr"))?;
    let axioms = [
        Declaration::Axiom {
            header: decl_header("P", prop),
            is_unsafe: false,
        },
        Declaration::Axiom {
            header: decl_header("p0", prop_ty),
            is_unsafe: false,
        },
    ];
    checker
        .enlist(&mut tables, &axioms)
        .map_err(|err| format!("enlist axioms: {err:?}"))?;
    for at in 0..decls {
        let name = format!("c{at}");
        let name_id = tables
            .intern_name(&name)
            .ok_or_else(|| String::from("decl name"))?;
        let val = if inject_bad_at == Some(at) {
            prop
        } else {
            prev
        };
        let decl = if at.trailing_zeros() >= 1 {
            Declaration::Definition {
                header: decl_header(&name, prop_ty),
                value: val,
                hints: ReducibilityHint::Abbrev,
                safety: Safety::Safe,
                all: vec![name.clone()],
            }
        } else {
            Declaration::Theorem {
                header: decl_header(&name, prop_ty),
                value: Proof::Term(val),
                all: vec![name.clone()],
            }
        };
        checker
            .enlist(&mut tables, &[decl])
            .map_err(|err| format!("enlist {name}: {err:?}"))?;
        let c_ex = tables
            .push_export(ExportNode::Const(name_id, empty_us))
            .ok_or_else(|| String::from("const export"))?;
        if inject_bad_at != Some(at) {
            prev = tables
                .resolve_export(c_ex)
                .ok_or_else(|| String::from("const expr"))?;
        }
    }
    let len = checker.len();
    let mut reused = checker
        .worker(&tables)
        .map_err(|err| format!("reused worker: {err:?}"))?;
    for at in 0..len {
        let mut fresh = checker
            .worker(&tables)
            .map_err(|err| format!("fresh worker: {err:?}"))?;
        let r = reused.verify(at..at.saturating_add(1)).map(|_| ());
        let f = fresh.verify(at..at.saturating_add(1)).map(|_| ());
        assert_eq!(r, f, "item {at} limits={limits:?} switches={switches:?}");
    }
    Ok(())
}

#[test]
fn reused_core_matches_fresh_core_across_valid_rejected_and_tight_budgets() -> Result<(), String> {
    for switches in [Switches::ALL, Switches::NONE] {
        run_core_parity_case(Limits::DEFAULT, switches, 40, None)?;
        run_core_parity_case(Limits::DEFAULT, switches, 40, Some(17))?;
        for max_steps in [8_u64, 12, 25, 500] {
            let limits = Limits {
                max_steps,
                ..Limits::DEFAULT
            };
            run_core_parity_case(limits, switches, 20, None)?;
        }
        for max_nodes in [64_u32, 256, 4_096] {
            let limits = Limits {
                max_nodes,
                ..Limits::DEFAULT
            };
            run_core_parity_case(limits, switches, 20, None)?;
        }
    }
    Ok(())
}

fn push_balanced_prop_tree(
    out: &mut String,
    next_name: &mut usize,
    next_expr: &mut usize,
    prefix: &str,
    leaves: usize,
    bot_id: usize,
) -> usize {
    let mut layer = Vec::with_capacity(leaves);
    for i in 0..leaves {
        let nm = *next_name;
        *next_name = next_name.saturating_add(1);
        let _ = writeln!(
            out,
            r#"{{"in":{nm},"str":{{"pre":0,"str":"{prefix}{i}"}}}}"#
        );
        let _ = writeln!(
            out,
            r#"{{"def":{{"name":{nm},"levelParams":[],"type":0,"value":{bot_id},"hints":"abbrev","safety":"safe","all":[{nm}]}}}}"#
        );
        let eid = *next_expr;
        *next_expr = next_expr.saturating_add(1);
        let _ = writeln!(out, r#"{{"ie":{eid},"const":{{"name":{nm},"us":[]}}}}"#);
        layer.push(eid);
    }
    while layer.len() > 1 {
        let mut next = Vec::with_capacity(layer.len().saturating_add(1).wrapping_shr(1));
        let mut iter = layer.into_iter();
        while let Some(left) = iter.next() {
            if let Some(right) = iter.next() {
                let eid = *next_expr;
                *next_expr = next_expr.saturating_add(1);
                let _ = writeln!(
                    out,
                    r#"{{"ie":{eid},"forallE":{{"name":0,"type":{left},"body":{right},"binderInfo":"default"}}}}"#
                );
                next.push(eid);
            } else {
                next.push(left);
            }
        }
        layer = next;
    }
    layer.into_iter().next().unwrap_or(bot_id)
}

fn build_quote_map_overflow_inductive(depth: usize, leaves: usize, bad_type: bool) -> String {
    let meta = FAMILIES.lines().next().unwrap_or_default();
    let mut out = String::new();
    let _ = writeln!(out, "{meta}");
    let _ = writeln!(out, r#"{{"in":1,"str":{{"pre":0,"str":"D"}}}}"#);
    let _ = writeln!(out, r#"{{"in":2,"str":{{"pre":1,"str":"mk"}}}}"#);
    let _ = writeln!(out, r#"{{"in":3,"str":{{"pre":1,"str":"rec"}}}}"#);
    let _ = writeln!(out, r#"{{"in":4,"str":{{"pre":0,"str":"u"}}}}"#);
    let _ = writeln!(out, r#"{{"il":1,"succ":0}}"#);
    let _ = writeln!(out, r#"{{"il":2,"param":4}}"#);
    let _ = writeln!(out, r#"{{"ie":0,"sort":0}}"#);
    let _ = writeln!(out, r#"{{"ie":1,"sort":1}}"#);
    let _ = writeln!(out, r#"{{"ie":2,"sort":2}}"#);
    let _ = writeln!(out, r#"{{"ie":3,"bvar":0}}"#);
    let _ = writeln!(
        out,
        r#"{{"ie":4,"forallE":{{"name":0,"type":0,"body":3,"binderInfo":"default"}}}}"#
    );
    let mut next_name = 5_usize;
    let mut next_expr = 5_usize;
    let w0 = push_balanced_prop_tree(&mut out, &mut next_name, &mut next_expr, "a", leaves, 4);
    let w1 = push_balanced_prop_tree(&mut out, &mut next_name, &mut next_expr, "b", leaves, 4);
    let mut dag = 4_usize;
    for k in 0..depth {
        let w = if k & 1 == 0 { w0 } else { w1 };
        let r = next_expr;
        next_expr = next_expr.saturating_add(1);
        let _ = writeln!(
            out,
            r#"{{"ie":{r},"forallE":{{"name":0,"type":{w},"body":{dag},"binderInfo":"default"}}}}"#
        );
        let n = next_expr;
        next_expr = next_expr.saturating_add(1);
        let _ = writeln!(
            out,
            r#"{{"ie":{n},"forallE":{{"name":0,"type":{dag},"body":{r},"binderInfo":"default"}}}}"#
        );
        dag = n;
    }
    let d_const = next_expr;
    next_expr = next_expr.saturating_add(1);
    let _ = writeln!(out, r#"{{"ie":{d_const},"const":{{"name":1,"us":[]}}}}"#);
    let mk_ty = next_expr;
    next_expr = next_expr.saturating_add(1);
    let _ = writeln!(
        out,
        r#"{{"ie":{mk_ty},"forallE":{{"name":0,"type":{dag},"body":{d_const},"binderInfo":"default"}}}}"#
    );
    let motive_ty = next_expr;
    next_expr = next_expr.saturating_add(1);
    let _ = writeln!(
        out,
        r#"{{"ie":{motive_ty},"forallE":{{"name":0,"type":{d_const},"body":2,"binderInfo":"default"}}}}"#
    );
    let mk_const = next_expr;
    next_expr = next_expr.saturating_add(1);
    let _ = writeln!(out, r#"{{"ie":{mk_const},"const":{{"name":2,"us":[]}}}}"#);
    let mk_app = next_expr;
    next_expr = next_expr.saturating_add(1);
    let _ = writeln!(
        out,
        r#"{{"ie":{mk_app},"app":{{"fn":{mk_const},"arg":3}}}}"#
    );
    let bv1 = next_expr;
    next_expr = next_expr.saturating_add(1);
    let _ = writeln!(out, r#"{{"ie":{bv1},"bvar":1}}"#);
    let bv2 = next_expr;
    next_expr = next_expr.saturating_add(1);
    let _ = writeln!(out, r#"{{"ie":{bv2},"bvar":2}}"#);
    let mot_t = next_expr;
    next_expr = next_expr.saturating_add(1);
    let _ = writeln!(out, r#"{{"ie":{mot_t},"app":{{"fn":{bv2},"arg":3}}}}"#);
    let t_pi = next_expr;
    next_expr = next_expr.saturating_add(1);
    let _ = writeln!(
        out,
        r#"{{"ie":{t_pi},"forallE":{{"name":0,"type":{d_const},"body":{mot_t},"binderInfo":"default"}}}}"#
    );
    let mot_mk_x = next_expr;
    next_expr = next_expr.saturating_add(1);
    let _ = writeln!(
        out,
        r#"{{"ie":{mot_mk_x},"app":{{"fn":{bv1},"arg":{mk_app}}}}}"#
    );
    let minor_ty = next_expr;
    next_expr = next_expr.saturating_add(1);
    let _ = writeln!(
        out,
        r#"{{"ie":{minor_ty},"forallE":{{"name":0,"type":{dag},"body":{mot_mk_x},"binderInfo":"default"}}}}"#
    );
    let rec_body = next_expr;
    next_expr = next_expr.saturating_add(1);
    let _ = writeln!(
        out,
        r#"{{"ie":{rec_body},"forallE":{{"name":0,"type":{minor_ty},"body":{t_pi},"binderInfo":"default"}}}}"#
    );
    let rec_ty = next_expr;
    next_expr = next_expr.saturating_add(1);
    let _ = writeln!(
        out,
        r#"{{"ie":{rec_ty},"forallE":{{"name":0,"type":{motive_ty},"body":{rec_body},"binderInfo":"default"}}}}"#
    );
    let min_x = next_expr;
    next_expr = next_expr.saturating_add(1);
    if bad_type {
        let _ = writeln!(out, r#"{{"ie":{min_x},"bvar":0}}"#);
    } else {
        let _ = writeln!(out, r#"{{"ie":{min_x},"app":{{"fn":{bv1},"arg":3}}}}"#);
    }
    let lam1 = next_expr;
    next_expr = next_expr.saturating_add(1);
    let _ = writeln!(
        out,
        r#"{{"ie":{lam1},"lam":{{"name":0,"type":{dag},"body":{min_x},"binderInfo":"default"}}}}"#
    );
    let lam2 = next_expr;
    next_expr = next_expr.saturating_add(1);
    let _ = writeln!(
        out,
        r#"{{"ie":{lam2},"lam":{{"name":0,"type":{minor_ty},"body":{lam1},"binderInfo":"default"}}}}"#
    );
    let lam3 = next_expr;
    let _ = writeln!(
        out,
        r#"{{"ie":{lam3},"lam":{{"name":0,"type":{motive_ty},"body":{lam2},"binderInfo":"default"}}}}"#
    );
    let _ = writeln!(
        out,
        r#"{{"inductive":{{"types":[{{"name":1,"levelParams":[],"type":1,"numParams":0,"numIndices":0,"numNested":0,"all":[1],"ctors":[2],"isRec":false,"isReflexive":false,"isUnsafe":false}}],"ctors":[{{"name":2,"levelParams":[],"type":{mk_ty},"induct":1,"cidx":0,"numParams":0,"numFields":1,"isUnsafe":false}}],"recs":[{{"name":3,"levelParams":[4],"type":{rec_ty},"all":[1],"numParams":0,"numIndices":0,"numMotives":1,"numMinors":1,"rules":[{{"ctor":2,"nfields":1,"rhs":{lam3}}}],"k":false,"isUnsafe":false}}]}}}}"#
    );
    out
}

#[test]
fn quote_map_overflow_shared_dag_accepts_under_tight_budget_with_paired_controls()
-> Result<(), String> {
    for depth in [42_usize, 43] {
        let valid = build_quote_map_overflow_inductive(depth, 40_000, false);
        let out_j1 = run_cli(
            &[
                "--strict-axioms",
                "--jobs",
                "1",
                "--max-steps",
                "960000",
                "-",
            ],
            &valid,
        )?;
        assert_eq!(
            out_j1.status.code(),
            Some(0),
            "depth={depth} j1 failed: {}",
            String::from_utf8_lossy(&out_j1.stderr)
        );
        let out_j8 = run_cli(
            &[
                "--strict-axioms",
                "--jobs",
                "8",
                "--max-steps",
                "960000",
                "-",
            ],
            &valid,
        )?;
        assert_eq!(out_j1.status.code(), out_j8.status.code());
        assert_eq!(out_j1.stdout, out_j8.stdout);
        assert_eq!(out_j1.stderr, out_j8.stderr);

        let negative = build_quote_map_overflow_inductive(depth, 40_000, true);
        let neg_out = run_cli(&["--strict-axioms", "--jobs", "1", "-"], &negative)?;
        assert_eq!(
            neg_out.status.code(),
            Some(1),
            "depth={depth} negative control must fail closed"
        );
    }
    Ok(())
}
