#![forbid(unsafe_code)]

use std::fmt::Write as _;
use std::io::ErrorKind;
use std::process::{Command, Output, Stdio};

use proofseam_kcheck_core::check::KernelError;
use proofseam_kcheck_core::env::{Declaration, DeclarationHeader, ReducibilityHint, Safety};
use proofseam_kcheck_core::expr::{ExportId, ExportNode, Proof};
use proofseam_kcheck_core::level::Level;
use proofseam_kcheck_core::limits::Limits;
use proofseam_kcheck_core::nbe::{Checker, Switches, Tables};
use proofseam_kcheck_core::policy::AxiomPolicy;

const BIN: &str = env!("CARGO_BIN_EXE_proofseam-kcheck");
const META: &str = r#"{"meta":{"exporter":{"name":"lean4export","version":"3.1.0"},"format":{"version":"3.1.0"},"lean":{"version":"4","githash":"0"}}}"#;

const fn without(bit: u32) -> Switches {
    Switches(Switches::ALL.0 ^ (1_u32.wrapping_shl(bit)))
}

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

fn decl_header(name: &str, ty: proofseam_kcheck_core::expr::ExprId) -> DeclarationHeader {
    DeclarationHeader {
        name: String::from(name),
        level_params: Vec::new(),
        ty,
    }
}

struct CoreSeed {
    sort: proofseam_kcheck_core::expr::ExprId,
    arr2: proofseam_kcheck_core::expr::ExprId,
    a_ex: ExportId,
    f_ex: ExportId,
    g_ex: ExportId,
    d0: ExportId,
}

fn seed_core(tables: &mut Tables, checker: &mut Checker) -> Result<CoreSeed, String> {
    let zero = tables
        .push_level(Level::Zero)
        .ok_or_else(|| String::from("zero"))?;
    let empty_us = tables
        .intern_levels(&[])
        .ok_or_else(|| String::from("empty_us"))?;
    let sort_ex = tables
        .push_export(ExportNode::Sort(zero))
        .ok_or_else(|| String::from("sort_ex"))?;
    let sort = tables
        .resolve_export(sort_ex)
        .ok_or_else(|| String::from("sort"))?;
    let a_name = tables.intern_name("A").ok_or_else(|| String::from("A"))?;
    let a_ex = tables
        .push_export(ExportNode::Const(a_name, empty_us))
        .ok_or_else(|| String::from("a_ex"))?;
    let arr1_ex = tables
        .push_export(ExportNode::Forall(a_ex, a_ex))
        .ok_or_else(|| String::from("arr1_ex"))?;
    let arr1 = tables
        .resolve_export(arr1_ex)
        .ok_or_else(|| String::from("arr1"))?;
    let arr2_ex = tables
        .push_export(ExportNode::Forall(a_ex, arr1_ex))
        .ok_or_else(|| String::from("arr2_ex"))?;
    let arr2 = tables
        .resolve_export(arr2_ex)
        .ok_or_else(|| String::from("arr2"))?;
    let f_name = tables.intern_name("f").ok_or_else(|| String::from("f"))?;
    let f_ex = tables
        .push_export(ExportNode::Const(f_name, empty_us))
        .ok_or_else(|| String::from("f_ex"))?;
    let g_name = tables.intern_name("g").ok_or_else(|| String::from("g"))?;
    let g_ex = tables
        .push_export(ExportNode::Const(g_name, empty_us))
        .ok_or_else(|| String::from("g_ex"))?;
    let axioms = [
        Declaration::Axiom {
            header: decl_header("A", sort),
            is_unsafe: false,
        },
        Declaration::Axiom {
            header: decl_header("f", arr1),
            is_unsafe: false,
        },
        Declaration::Axiom {
            header: decl_header("g", arr2),
            is_unsafe: false,
        },
    ];
    checker
        .enlist(tables, &axioms)
        .map_err(|err| format!("enlist axioms: {err:?}"))?;
    let bv0 = tables
        .push_export(ExportNode::BVar(0))
        .ok_or_else(|| String::from("bv0"))?;
    let bv1 = tables
        .push_export(ExportNode::BVar(1))
        .ok_or_else(|| String::from("bv1"))?;
    let d0_0 = tables
        .push_export(ExportNode::App(f_ex, bv0))
        .ok_or_else(|| String::from("d0_0"))?;
    let d0_1 = tables
        .push_export(ExportNode::App(g_ex, d0_0))
        .ok_or_else(|| String::from("d0_1"))?;
    let d0 = tables
        .push_export(ExportNode::App(d0_1, bv1))
        .ok_or_else(|| String::from("d0"))?;
    Ok(CoreSeed {
        sort,
        arr2,
        a_ex,
        f_ex,
        g_ex,
        d0,
    })
}

fn push_branch(tables: &mut Tables, seed: &CoreSeed) -> Result<ExportId, String> {
    let x0 = tables
        .push_export(ExportNode::App(seed.f_ex, seed.d0))
        .ok_or_else(|| String::from("x0"))?;
    let x1 = tables
        .push_export(ExportNode::App(seed.g_ex, x0))
        .ok_or_else(|| String::from("x1"))?;
    tables
        .push_export(ExportNode::App(x1, seed.d0))
        .ok_or_else(|| String::from("x2"))
}

fn check_core_open_dag(
    switches: Switches,
    limits: Limits,
    decls: usize,
    bad_at: Option<usize>,
) -> Result<Vec<Result<(), KernelError>>, String> {
    let policy = AxiomPolicy::custom(["A", "f", "g"].map(String::from));
    let mut tables = Tables::new(limits, limits.max_nodes);
    let mut checker = Checker::new(&mut tables, policy, limits, switches, false)
        .map_err(|err| format!("checker new: {err:?}"))?;
    let seed = seed_core(&mut tables, &mut checker)?;
    for i in 0..decls {
        let name = format!("k{i}");
        let body = if bad_at == Some(i) {
            seed.sort
        } else {
            let x2 = push_branch(&mut tables, &seed)?;
            let y2 = push_branch(&mut tables, &seed)?;
            let z0 = tables
                .push_export(ExportNode::App(seed.g_ex, x2))
                .ok_or_else(|| String::from("z0"))?;
            let z1 = tables
                .push_export(ExportNode::App(z0, y2))
                .ok_or_else(|| String::from("z1"))?;
            let l0 = tables
                .push_export(ExportNode::Lam(seed.a_ex, z1))
                .ok_or_else(|| String::from("l0"))?;
            let l1 = tables
                .push_export(ExportNode::Lam(seed.a_ex, l0))
                .ok_or_else(|| String::from("l1"))?;
            tables
                .resolve_export(l1)
                .ok_or_else(|| String::from("body"))?
        };
        let decl = if i & 1 == 0 {
            Declaration::Definition {
                header: decl_header(&name, seed.arr2),
                value: body,
                hints: ReducibilityHint::Regular(1),
                safety: Safety::Safe,
                all: vec![name.clone()],
            }
        } else {
            Declaration::Theorem {
                header: decl_header(&name, seed.arr2),
                value: Proof::Term(body),
                all: vec![name.clone()],
            }
        };
        checker
            .enlist(&mut tables, &[decl])
            .map_err(|err| format!("enlist {name}: {err:?}"))?;
    }
    let len = checker.len();
    let mut reused = checker
        .worker(&tables)
        .map_err(|err| format!("reused worker: {err:?}"))?;
    let mut verdicts = Vec::with_capacity(len);
    for at in 0..len {
        let mut fresh = checker
            .worker(&tables)
            .map_err(|err| format!("fresh worker: {err:?}"))?;
        let r = reused.verify(at..at.saturating_add(1)).map(|_| ());
        let f = fresh.verify(at..at.saturating_add(1)).map(|_| ());
        assert_eq!(r, f, "item {at} switches={switches:?} limits={limits:?}");
        verdicts.push(r.map_err(|(_, err)| err));
    }
    Ok(verdicts)
}

#[test]
fn unshared_branch_outline_matches_base_step_limit() -> Result<(), String> {
    let mut out = String::new();
    let _ = writeln!(out, "{META}");
    let _ = writeln!(out, r#"{{"il":1,"succ":0}}"#);
    for (id, name) in [(1, "A"), (2, "f"), (3, "g"), (4, "d")] {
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
    let _ = writeln!(
        out,
        r#"{{"axiom":{{"name":1,"levelParams":[],"type":0,"isUnsafe":false}}}}"#
    );
    let _ = writeln!(
        out,
        r#"{{"axiom":{{"name":2,"levelParams":[],"type":2,"isUnsafe":false}}}}"#
    );
    let _ = writeln!(
        out,
        r#"{{"axiom":{{"name":3,"levelParams":[],"type":3,"isUnsafe":false}}}}"#
    );
    let _ = writeln!(out, r#"{{"ie":6,"bvar":0}}"#);
    let mut left = 6_usize;
    let mut ne = 7_usize;
    for _ in 0..3 {
        let id = ne;
        ne = ne.saturating_add(1);
        let _ = writeln!(out, r#"{{"ie":{id},"app":{{"fn":4,"arg":{left}}}}}"#);
        left = id;
    }
    let mut right = 6_usize;
    for _ in 0..3 {
        let id = ne;
        ne = ne.saturating_add(1);
        let _ = writeln!(out, r#"{{"ie":{id},"app":{{"fn":4,"arg":{right}}}}}"#);
        right = id;
    }
    let (g_left, body, lam) = (ne, ne.saturating_add(1), ne.saturating_add(2));
    let _ = writeln!(out, r#"{{"ie":{g_left},"app":{{"fn":5,"arg":{left}}}}}"#);
    let _ = writeln!(
        out,
        r#"{{"ie":{body},"app":{{"fn":{g_left},"arg":{right}}}}}"#
    );
    let _ = writeln!(
        out,
        r#"{{"ie":{lam},"lam":{{"name":0,"type":1,"body":{body},"binderInfo":"default"}}}}"#
    );
    let _ = writeln!(
        out,
        r#"{{"def":{{"name":4,"levelParams":[],"type":2,"value":{lam},"hints":{{"regular":1}},"safety":"safe","all":[4]}}}}"#
    );
    for jobs in ["1", "4", "8"] {
        let res = run_cli(
            &[
                "--jobs",
                jobs,
                "--max-steps",
                "15",
                "--allow-axiom",
                "A",
                "--allow-axiom",
                "f",
                "--allow-axiom",
                "g",
                "-",
            ],
            &out,
        )?;
        assert_eq!(
            res.status.code(),
            Some(0),
            "jobs={jobs} stderr={}",
            String::from_utf8_lossy(&res.stderr)
        );
    }
    Ok(())
}

#[test]
fn shared_tiny_recall_chain_matches_base_step_limit() -> Result<(), String> {
    let mut out = String::new();
    let _ = writeln!(out, "{META}");
    let _ = writeln!(out, r#"{{"il":1,"succ":0}}"#);
    for (id, name) in [(1, "A"), (2, "f"), (3, "g"), (4, "d")] {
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
    let _ = writeln!(
        out,
        r#"{{"axiom":{{"name":1,"levelParams":[],"type":0,"isUnsafe":false}}}}"#
    );
    let _ = writeln!(
        out,
        r#"{{"axiom":{{"name":2,"levelParams":[],"type":2,"isUnsafe":false}}}}"#
    );
    let _ = writeln!(
        out,
        r#"{{"axiom":{{"name":3,"levelParams":[],"type":3,"isUnsafe":false}}}}"#
    );
    let _ = writeln!(out, r#"{{"ie":6,"bvar":0}}"#);
    let mut ne = 7_usize;
    let mut xs = Vec::with_capacity(201);
    xs.push(6_usize);
    for _ in 0..200 {
        let prev = xs.last().copied().unwrap_or(6);
        let id = ne;
        ne = ne.saturating_add(1);
        let _ = writeln!(out, r#"{{"ie":{id},"app":{{"fn":4,"arg":{prev}}}}}"#);
        xs.push(id);
    }
    let mut y = 6_usize;
    for &x in xs.iter().skip(1) {
        let g_x = ne;
        ne = ne.saturating_add(1);
        let next_y = ne;
        ne = ne.saturating_add(1);
        let _ = writeln!(out, r#"{{"ie":{g_x},"app":{{"fn":5,"arg":{x}}}}}"#);
        let _ = writeln!(out, r#"{{"ie":{next_y},"app":{{"fn":{g_x},"arg":{y}}}}}"#);
        y = next_y;
    }
    let lam = ne;
    let _ = writeln!(
        out,
        r#"{{"ie":{lam},"lam":{{"name":0,"type":1,"body":{y},"binderInfo":"default"}}}}"#
    );
    let _ = writeln!(
        out,
        r#"{{"def":{{"name":4,"levelParams":[],"type":2,"value":{lam},"hints":{{"regular":1}},"safety":"safe","all":[4]}}}}"#
    );
    for jobs in ["1", "4", "8"] {
        let ok = run_cli(
            &[
                "--jobs",
                jobs,
                "--max-steps",
                "410",
                "--allow-axiom",
                "A",
                "--allow-axiom",
                "f",
                "--allow-axiom",
                "g",
                "-",
            ],
            &out,
        )?;
        assert_eq!(
            ok.status.code(),
            Some(0),
            "jobs={jobs} stderr={}",
            String::from_utf8_lossy(&ok.stderr)
        );
    }
    Ok(())
}

#[test]
fn copies_and_recall_switches_match_reference_oracle() -> Result<(), String> {
    let switch_sets = [
        Switches::NONE,
        without(10),
        without(7),
        without(0),
        Switches::ALL,
    ];
    for bad_at in [None, Some(13_usize)] {
        let mut baseline = None;
        for switches in switch_sets {
            let verdicts = check_core_open_dag(switches, Limits::DEFAULT, 32, bad_at)?;
            if let Some(ref expected) = baseline {
                assert_eq!(
                    &verdicts, expected,
                    "switches={switches:?} bad_at={bad_at:?}"
                );
            } else {
                baseline = Some(verdicts);
            }
        }
        let Some(ref verdicts) = baseline else {
            return Err(String::from("missing baseline"));
        };
        if bad_at.is_some() {
            assert!(verdicts.iter().any(Result::is_err));
        } else {
            assert!(verdicts.iter().all(Result::is_ok));
        }
    }
    Ok(())
}
