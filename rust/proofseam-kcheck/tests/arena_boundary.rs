use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet};
use std::error::Error;
use std::hash::{BuildHasher, BuildHasherDefault, DefaultHasher};
use std::io::{ErrorKind, Write};
use std::path::Path;
use std::process::{Command, Output, Stdio};
use std::str::SplitAsciiWhitespace;

use proofseam_kcheck_core::expr::{BinderInfo, Expr, ExprArena, ExprId, ExprMark, FVarId};
use proofseam_kcheck_core::level::{Level, LevelArena, LevelId, NameId, NameTable};
use proofseam_kcheck_core::limits::{Limits, payload_limit};
use proofseam_kcheck_core::nat::{Nat, NatError};

#[path = "support/xorshift.rs"]
mod xorshift;

use xorshift::{Xorshift64, assert_never_stalls};

type Result<T> = std::result::Result<T, Box<dyn Error>>;

const BOUNDARY_VECTORS: &str = include_str!("../vectors/arena-boundary.ndjson");
const META_310: &str = r#"{"meta":{"exporter":{"name":"lean4export","version":"3.1.0"},"format":{"version":"3.1.0"},"lean":{"version":"4.36.0","githash":"0000000000000000000000000000000000000000"}}}"#;
const META_320: &str = r#"{"meta":{"exporter":{"name":"lean4export","version":"3.2.0"},"format":{"version":"3.2.0"},"lean":{"version":"4.36.0","githash":"0000000000000000000000000000000000000000"}}}"#;
const SEED_COUNT: u32 = 64;
const MAX_SEED_COUNT: u32 = 1024;

fn seed_count(default: u32) -> Result<u32> {
    assert!(default > 0 && default <= MAX_SEED_COUNT);
    match std::env::var("PROOFSEAM_KCHECK_SEEDS") {
        Ok(raw) => {
            let parsed = raw
                .trim()
                .parse::<u32>()
                .map_err(|err| format!("invalid PROOFSEAM_KCHECK_SEEDS={raw:?}: {err}"))?;
            if parsed == 0 || parsed > MAX_SEED_COUNT {
                return Err(format!(
                    "PROOFSEAM_KCHECK_SEEDS must be in 1..={MAX_SEED_COUNT}, got {parsed}"
                )
                .into());
            }
            Ok(parsed)
        }
        Err(std::env::VarError::NotPresent) => Ok(default),
        Err(err) => Err(format!("unreadable PROOFSEAM_KCHECK_SEEDS: {err}").into()),
    }
}

fn run_kcheck(args: &[&str], stdin_data: &str) -> Result<Output> {
    let bin = env!("CARGO_BIN_EXE_proofseam-kcheck");
    let mut child = Command::new(bin)
        .args(args)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()?;
    if let Some(mut stdin) = child.stdin.take() {
        match stdin.write_all(stdin_data.as_bytes()) {
            Err(err) if err.kind() != ErrorKind::BrokenPipe => return Err(err.into()),
            _ => {}
        }
    }
    Ok(child.wait_with_output()?)
}

fn live_arena_oracle() -> Result<Option<String>> {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../lean");
    let build = match Command::new("lake")
        .current_dir(&dir)
        .args(["build", "proofseam.kcheck.arena"])
        .status()
    {
        Ok(status) => status,
        Err(err) if err.kind() == ErrorKind::NotFound => return Ok(None),
        Err(err) => return Err(err.into()),
    };
    assert!(build.success(), "Lean arena oracle build failed: {build}");
    let mut child = Command::new("lake")
        .current_dir(dir)
        .args(["env", "lean", "--stdin"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()?;
    child.stdin.take().ok_or("missing Lean stdin")?.write_all(
        b"import proofseam.kcheck.arena\n#eval IO.println (Proofseam.KCheck.Arena.emitText 181)\n",
    )?;
    let output = child.wait_with_output()?;
    let rows = String::from_utf8(output.stdout)?;
    assert!(output.status.success(), "Lean arena oracle failed: {rows}");
    Ok(Some(rows))
}

fn hash_nat(nat: &Nat) -> u64 {
    BuildHasherDefault::<DefaultHasher>::default().hash_one(nat)
}

fn trim_u64_limbs(mut limbs: Vec<u64>) -> Vec<u64> {
    while limbs.last() == Some(&0) {
        limbs.pop();
    }
    limbs
}

fn assert_nat_canonical(nat: &Nat, expected_trimmed: &[u64]) {
    if expected_trimmed.is_empty() {
        assert!(nat.is_zero(), "expected zero nat, got {nat:?}");
        assert_eq!(nat.as_limbs(), &[0_u64]);
        assert_eq!(nat.to_u64(), Some(0));
        assert_eq!(*nat, Nat::ZERO);
    } else {
        assert!(!nat.is_zero(), "expected nonzero nat, got zero");
        assert_eq!(nat.as_limbs(), expected_trimmed);
        assert_ne!(nat.as_limbs().last(), Some(&0));
        if let [single] = expected_trimmed {
            assert_eq!(nat.to_u64(), Some(*single));
        } else {
            assert_eq!(nat.to_u64(), None);
        }
    }
    assert_eq!(Nat::from_limbs(nat.as_limbs().to_vec()), *nat);
    let dec = nat.to_string();
    assert_eq!(Nat::parse_decimal_canonical(&dec), Ok(nat.clone()));
}

#[derive(Clone, Debug)]
enum ExportRec {
    NameStr {
        id: u64,
        pre: u64,
        empty: bool,
    },
    NameNum {
        id: u64,
        pre: u64,
    },
    LevelSucc {
        id: u64,
        inner: u64,
    },
    LevelParam {
        id: u64,
        name: u64,
    },
    LevelMax {
        id: u64,
        lhs: u64,
        rhs: u64,
    },
    LevelIMax {
        id: u64,
        lhs: u64,
        rhs: u64,
    },
    ExprBVar {
        id: u64,
        idx: u64,
    },
    ExprSort {
        id: u64,
        lvl: u64,
    },
    ExprConst {
        id: u64,
        name: u64,
        us: Vec<u64>,
    },
    ExprApp {
        id: u64,
        fn_idx: u64,
        arg_idx: u64,
    },
    ExprLam {
        id: u64,
        name: u64,
        ty: u64,
        body: u64,
    },
    ExprForall {
        id: u64,
        name: u64,
        ty: u64,
        body: u64,
    },
    ExprLet {
        id: u64,
        name: u64,
        ty: u64,
        val: u64,
        body: u64,
    },
    ExprProj {
        id: u64,
        type_name: u64,
        struct_idx: u64,
    },
    ExprMData {
        id: u64,
        inner: u64,
    },
}

impl ExportRec {
    fn to_ndjson(&self, fast_path: bool, ordinal: usize) -> String {
        match self {
            Self::NameStr { id, pre, empty } => {
                let part = if *empty {
                    String::new()
                } else {
                    format!("n{ordinal}")
                };
                format!(r#"{{"in":{id},"str":{{"pre":{pre},"str":"{part}"}}}}"#)
            }
            Self::NameNum { id, pre } => {
                format!(r#"{{"in":{id},"num":{{"pre":{pre},"i":{ordinal}}}}}"#)
            }
            Self::LevelSucc { id, inner } => format!(r#"{{"il":{id},"succ":{inner}}}"#),
            Self::LevelParam { id, name } => format!(r#"{{"il":{id},"param":{name}}}"#),
            Self::LevelMax { id, lhs, rhs } => format!(r#"{{"il":{id},"max":[{lhs},{rhs}]}}"#),
            Self::LevelIMax { id, lhs, rhs } => format!(r#"{{"il":{id},"imax":[{lhs},{rhs}]}}"#),
            Self::ExprBVar { id, idx } => format!(r#"{{"ie":{id},"bvar":{idx}}}"#),
            Self::ExprSort { id, lvl } => format!(r#"{{"ie":{id},"sort":{lvl}}}"#),
            Self::ExprConst { id, name, us } => {
                let list = us.iter().map(u64::to_string).collect::<Vec<_>>().join(",");
                format!(r#"{{"ie":{id},"const":{{"name":{name},"us":[{list}]}}}}"#)
            }
            Self::ExprApp {
                id,
                fn_idx,
                arg_idx,
            } => {
                if fast_path {
                    format!(r#"{{"app":{{"arg":{arg_idx},"fn":{fn_idx}}},"ie":{id}}}"#)
                } else {
                    format!(r#"{{"ie":{id},"app":{{"fn":{fn_idx},"arg":{arg_idx}}}}}"#)
                }
            }
            Self::ExprLam { id, name, ty, body } => {
                if fast_path {
                    format!(
                        r#"{{"ie":{id},"lam":{{"binderInfo":"default","body":{body},"name":{name},"type":{ty}}}}}"#
                    )
                } else {
                    format!(
                        r#"{{"ie":{id},"lam":{{"name":{name},"type":{ty},"body":{body},"binderInfo":"default"}}}}"#
                    )
                }
            }
            Self::ExprForall { id, name, ty, body } => {
                if fast_path {
                    format!(
                        r#"{{"forallE":{{"binderInfo":"default","body":{body},"name":{name},"type":{ty}}},"ie":{id}}}"#
                    )
                } else {
                    format!(
                        r#"{{"ie":{id},"forallE":{{"name":{name},"type":{ty},"body":{body},"binderInfo":"default"}}}}"#
                    )
                }
            }
            Self::ExprLet {
                id,
                name,
                ty,
                val,
                body,
            } => format!(
                r#"{{"ie":{id},"letE":{{"name":{name},"type":{ty},"value":{val},"body":{body},"nondep":false}}}}"#
            ),
            Self::ExprProj {
                id,
                type_name,
                struct_idx,
            } => format!(
                r#"{{"ie":{id},"proj":{{"typeName":{type_name},"idx":0,"struct":{struct_idx}}}}}"#
            ),
            Self::ExprMData { id, inner } => {
                format!(r#"{{"ie":{id},"mdata":{{"data":{{}},"expr":{inner}}}}}"#)
            }
        }
    }
}

#[derive(Clone, Copy, Debug)]
enum ArenaOp {
    ExpBVar(u32),
    ExpApp(u32, u32),
    ExpLam(u32, u32),
    ExpForall(u32, u32),
    SesBVar(u32),
    SesApp(u32, u32),
    SesLam(u32, u32),
    SesForall(u32, u32),
    Rollback(usize),
    Evict,
}

struct Tokens<'a>(SplitAsciiWhitespace<'a>);

impl<'a> Tokens<'a> {
    fn word(&mut self) -> Result<&'a str> {
        self.0.next().ok_or_else(|| "truncated vector".into())
    }

    fn u64_val(&mut self) -> Result<u64> {
        Ok(self.word()?.parse()?)
    }

    fn u32_val(&mut self) -> Result<u32> {
        Ok(self.word()?.parse()?)
    }

    fn usize_val(&mut self) -> Result<usize> {
        Ok(self.word()?.parse()?)
    }

    fn bool_flag(&mut self) -> Result<bool> {
        match self.word()? {
            "0" => Ok(false),
            "1" => Ok(true),
            other => Err(format!("invalid boolean flag token: {other}").into()),
        }
    }

    fn u64_list(&mut self) -> Result<Vec<u64>> {
        let len = self.usize_val()?;
        let mut out = Vec::with_capacity(len);
        for _ in 0..len {
            out.push(self.u64_val()?);
        }
        Ok(out)
    }

    fn export_rec(&mut self) -> Result<ExportRec> {
        match self.word()? {
            "ns" => Ok(ExportRec::NameStr {
                id: self.u64_val()?,
                pre: self.u64_val()?,
                empty: self.bool_flag()?,
            }),
            "nn" => Ok(ExportRec::NameNum {
                id: self.u64_val()?,
                pre: self.u64_val()?,
            }),
            "ls" => Ok(ExportRec::LevelSucc {
                id: self.u64_val()?,
                inner: self.u64_val()?,
            }),
            "lp" => Ok(ExportRec::LevelParam {
                id: self.u64_val()?,
                name: self.u64_val()?,
            }),
            "lm" => Ok(ExportRec::LevelMax {
                id: self.u64_val()?,
                lhs: self.u64_val()?,
                rhs: self.u64_val()?,
            }),
            "li" => Ok(ExportRec::LevelIMax {
                id: self.u64_val()?,
                lhs: self.u64_val()?,
                rhs: self.u64_val()?,
            }),
            "eb" => Ok(ExportRec::ExprBVar {
                id: self.u64_val()?,
                idx: self.u64_val()?,
            }),
            "es" => Ok(ExportRec::ExprSort {
                id: self.u64_val()?,
                lvl: self.u64_val()?,
            }),
            "ec" => Ok(ExportRec::ExprConst {
                id: self.u64_val()?,
                name: self.u64_val()?,
                us: self.u64_list()?,
            }),
            "ea" => Ok(ExportRec::ExprApp {
                id: self.u64_val()?,
                fn_idx: self.u64_val()?,
                arg_idx: self.u64_val()?,
            }),
            "el" => Ok(ExportRec::ExprLam {
                id: self.u64_val()?,
                name: self.u64_val()?,
                ty: self.u64_val()?,
                body: self.u64_val()?,
            }),
            "ef" => Ok(ExportRec::ExprForall {
                id: self.u64_val()?,
                name: self.u64_val()?,
                ty: self.u64_val()?,
                body: self.u64_val()?,
            }),
            "et" => Ok(ExportRec::ExprLet {
                id: self.u64_val()?,
                name: self.u64_val()?,
                ty: self.u64_val()?,
                val: self.u64_val()?,
                body: self.u64_val()?,
            }),
            "ep" => Ok(ExportRec::ExprProj {
                id: self.u64_val()?,
                type_name: self.u64_val()?,
                struct_idx: self.u64_val()?,
            }),
            "em" => Ok(ExportRec::ExprMData {
                id: self.u64_val()?,
                inner: self.u64_val()?,
            }),
            tag => Err(format!("unknown export record tag: {tag}").into()),
        }
    }

    fn arena_op(&mut self) -> Result<ArenaOp> {
        match self.word()? {
            "eb" => Ok(ArenaOp::ExpBVar(self.u32_val()?)),
            "ea" => Ok(ArenaOp::ExpApp(self.u32_val()?, self.u32_val()?)),
            "el" => Ok(ArenaOp::ExpLam(self.u32_val()?, self.u32_val()?)),
            "ef" => Ok(ArenaOp::ExpForall(self.u32_val()?, self.u32_val()?)),
            "sb" => Ok(ArenaOp::SesBVar(self.u32_val()?)),
            "sa" => Ok(ArenaOp::SesApp(self.u32_val()?, self.u32_val()?)),
            "sl" => Ok(ArenaOp::SesLam(self.u32_val()?, self.u32_val()?)),
            "sf" => Ok(ArenaOp::SesForall(self.u32_val()?, self.u32_val()?)),
            "rb" => Ok(ArenaOp::Rollback(self.usize_val()?)),
            "ev" => Ok(ArenaOp::Evict),
            tag => Err(format!("unknown arena op tag: {tag}").into()),
        }
    }
}

fn snapshot_expr_arena(arena: &ExprArena) -> Vec<Expr> {
    (0..arena.len())
        .filter_map(|i| u32::try_from(i).ok().and_then(|id| arena.get(ExprId(id))))
        .collect()
}

fn snapshot_level_arena(arena: &LevelArena) -> Vec<Level> {
    (0..arena.len())
        .filter_map(|i| u32::try_from(i).ok().and_then(|id| arena.get(LevelId(id))))
        .collect()
}

fn apply_expr_node(arena: &mut ExprArena, op: ArenaOp) -> Option<ExprId> {
    match op {
        ArenaOp::ExpBVar(k) | ArenaOp::SesBVar(k) => arena.bvar(k),
        ArenaOp::ExpApp(f, a) | ArenaOp::SesApp(f, a) => arena.app(ExprId(f), ExprId(a)),
        ArenaOp::ExpLam(t, b) | ArenaOp::SesLam(t, b) => {
            arena.lam(NameId(0), ExprId(t), ExprId(b), BinderInfo::Default)
        }
        ArenaOp::ExpForall(t, b) | ArenaOp::SesForall(t, b) => {
            arena.forall(NameId(0), ExprId(t), ExprId(b), BinderInfo::Default)
        }
        ArenaOp::Rollback(_) | ArenaOp::Evict => None,
    }
}

fn apply_level_node(arena: &mut LevelArena, op: ArenaOp) -> Option<LevelId> {
    let shift = |x: u32| LevelId(x.saturating_add(1));
    match op {
        ArenaOp::ExpBVar(k) | ArenaOp::SesBVar(k) => arena.param(NameId(k.saturating_add(1))),
        ArenaOp::ExpApp(f, a) | ArenaOp::SesApp(f, a) => arena.max(shift(f), shift(a)),
        ArenaOp::ExpLam(t, b) | ArenaOp::SesLam(t, b) => arena.imax(shift(t), shift(b)),
        ArenaOp::ExpForall(t, b) | ArenaOp::SesForall(t, b) => arena.max(shift(b), shift(t)),
        ArenaOp::Rollback(_) | ArenaOp::Evict => None,
    }
}

fn replay_dag_vector(tokens: &mut Tokens<'_>, expected: bool) -> Result<()> {
    let max_ids = tokens.u32_val()?;
    let exp_names = tokens.usize_val()?;
    let exp_levels = tokens.usize_val()?;
    let exp_exprs = tokens.usize_val()?;
    let count = tokens.usize_val()?;
    let mut recs = Vec::with_capacity(count);
    for _ in 0..count {
        recs.push(tokens.export_rec()?);
    }
    let max_nodes_arg = max_ids.to_string();
    for (meta, fast_path) in [(META_310, false), (META_320, true)] {
        let mut lines = Vec::with_capacity(recs.len().saturating_add(1));
        lines.push(meta.to_string());
        for (idx, rec) in recs.iter().enumerate() {
            lines.push(rec.to_ndjson(fast_path, idx));
        }
        let mut payload = lines.join("\n");
        payload.push('\n');
        let out = run_kcheck(
            &["--parse-only", "--max-nodes", &max_nodes_arg, "-"],
            &payload,
        )?;
        let stdout = String::from_utf8_lossy(&out.stdout);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert_eq!(
            out.status.success(),
            expected,
            "fast_path={fast_path} stdout={stdout} stderr={stderr} payload={payload}"
        );
        if expected {
            assert!(
                stdout.contains(&format!(
                    "names={exp_names} levels={exp_levels} exprs={exp_exprs}"
                )),
                "unexpected summary: {stdout}"
            );
        } else {
            assert_eq!(
                (exp_names, exp_levels, exp_exprs),
                (0, 0, 0),
                "rejected DAG vector must emit zero sentinel counts"
            );
            assert_eq!(out.status.code(), Some(1), "stderr={stderr}");
            assert!(!stderr.trim().is_empty(), "empty stderr on rejected stream");
        }
    }
    Ok(())
}

fn replay_nat_limb_vector(tokens: &mut Tokens<'_>, expected_canonical: bool) -> Result<()> {
    let raw = tokens.u64_list()?;
    let expected_trimmed = tokens.u64_list()?;
    let raw_is_canonical = raw.last() != Some(&0);
    assert_eq!(raw_is_canonical, expected_canonical);
    let nat = Nat::from_limbs(raw);
    let canonical = Nat::from_limbs(expected_trimmed.clone());
    assert_nat_canonical(&nat, &expected_trimmed);
    assert_eq!(nat, canonical);
    assert_eq!(nat.cmp(&canonical), Ordering::Equal);
    assert_eq!(hash_nat(&nat), hash_nat(&canonical));
    Ok(())
}

fn replay_nat_cmp_vector(tokens: &mut Tokens<'_>, expected_verdict: bool) -> Result<()> {
    assert!(expected_verdict);
    let ord = match tokens.word()? {
        "lt" => Ordering::Less,
        "eq" => Ordering::Equal,
        "gt" => Ordering::Greater,
        other => return Err(format!("unknown ordering {other}").into()),
    };
    let lhs = Nat::from_limbs(tokens.u64_list()?);
    let rhs = Nat::from_limbs(tokens.u64_list()?);
    assert_eq!(lhs.cmp(&rhs), ord);
    assert_eq!(rhs.cmp(&lhs), ord.reverse());
    assert_eq!(lhs == rhs, ord == Ordering::Equal);
    if ord == Ordering::Equal {
        assert_eq!(hash_nat(&lhs), hash_nat(&rhs));
    }
    Ok(())
}

fn replay_nat_add_vector(tokens: &mut Tokens<'_>, expected_verdict: bool) -> Result<()> {
    assert!(expected_verdict);
    let lhs = Nat::from_limbs(tokens.u64_list()?);
    let rhs = Nat::from_limbs(tokens.u64_list()?);
    let sum_limbs = tokens.u64_list()?;
    let sum = lhs.add(&rhs);
    assert_eq!(sum, rhs.add(&lhs));
    assert_nat_canonical(&sum, &sum_limbs);
    assert_eq!(sum.sub(&lhs), rhs);
    assert_eq!(sum.sub(&rhs), lhs);
    Ok(())
}

fn replay_nat_dec_vector(tokens: &mut Tokens<'_>, expected_verdict: bool) -> Result<()> {
    let digits = tokens.u64_list()?;
    let mut text = String::with_capacity(digits.len());
    for d in &digits {
        if *d > 9 {
            return Err(format!("decimal digit out of range: {d}").into());
        }
        let ch = char::from(u8::try_from(*d)?.saturating_add(b'0'));
        text.push(ch);
    }
    let parsed = Nat::parse_decimal_canonical(&text);
    assert_eq!(parsed.is_ok(), expected_verdict, "text={text}");
    match parsed {
        Ok(nat) => {
            assert_eq!(nat.to_string(), text);
            if !nat.is_zero() {
                assert_ne!(nat.as_limbs().last(), Some(&0));
            }
        }
        Err(err) => {
            if digits.is_empty() {
                assert_eq!(err, NatError::EmptyInput);
            } else if digits.len() > 1 && digits.first() == Some(&0) {
                assert_eq!(err, NatError::LeadingZero);
            } else {
                return Err(
                    format!("unexpected nat decimal error {err:?} for digits {digits:?}").into(),
                );
            }
        }
    }
    Ok(())
}

struct ArenaReplay {
    exp_only_expr: ExprArena,
    dual_expr: ExprArena,
    exp_only_lvl: LevelArena,
    dual_lvl: LevelArena,
    in_session: bool,
    expr_mark: Option<ExprMark>,
    prefix_marks: Vec<ExprMark>,
    session_ops: Vec<ArenaOp>,
    export_expr_snap: Vec<Expr>,
    export_lvl_snap: Vec<Level>,
    export_len: usize,
}

impl ArenaReplay {
    fn new(export_cap: u32, session_cap: u32) -> Self {
        let total_cap = export_cap.saturating_add(session_cap);
        let dual_expr = ExprArena::with_max_nodes(total_cap);
        let mut init_mark_arena = dual_expr.clone();
        let prefix_marks = vec![init_mark_arena.open_scope()];
        Self {
            exp_only_expr: ExprArena::with_max_nodes(export_cap),
            dual_expr,
            exp_only_lvl: LevelArena::with_limits(Limits {
                max_nodes: export_cap.saturating_add(1),
                ..Limits::DEFAULT
            }),
            dual_lvl: LevelArena::with_limits(Limits {
                max_nodes: total_cap.saturating_add(1),
                ..Limits::DEFAULT
            }),
            in_session: false,
            expr_mark: None,
            prefix_marks,
            session_ops: Vec::new(),
            export_expr_snap: Vec::new(),
            export_lvl_snap: Vec::new(),
            export_len: 0,
        }
    }

    fn ensure_session(&mut self) {
        if !self.in_session {
            self.in_session = true;
            self.export_expr_snap = snapshot_expr_arena(&self.dual_expr);
            self.export_lvl_snap = snapshot_level_arena(&self.dual_lvl);
            self.expr_mark = Some(self.dual_expr.open_scope());
        }
    }

    fn mark_for_len(&self, target: usize) -> Result<ExprMark> {
        if let Some(&mark) = self.prefix_marks.get(target) {
            return Ok(mark);
        }
        let target_u32 = u32::try_from(target)?;
        let mut scratch = ExprArena::with_max_nodes(target_u32);
        for idx in 0..target_u32 {
            scratch.bvar(idx).ok_or("build mark scratch node")?;
        }
        assert_eq!(scratch.len(), target);
        Ok(scratch.open_scope())
    }

    fn step_export(&mut self, op: ArenaOp, expected_ok: bool) {
        assert!(!self.in_session);
        let before_expr = snapshot_expr_arena(&self.exp_only_expr);
        let before_len = self.dual_expr.len();
        let res_expr = apply_expr_node(&mut self.exp_only_expr, op);
        assert_eq!(res_expr.is_some(), expected_ok, "op={op:?}");
        if res_expr.is_none() {
            assert_eq!(snapshot_expr_arena(&self.exp_only_expr), before_expr);
        } else {
            assert_eq!(apply_expr_node(&mut self.dual_expr, op), res_expr);
            if self.dual_expr.len() > before_len {
                let mut mark_arena = self.dual_expr.clone();
                self.prefix_marks.push(mark_arena.open_scope());
            }
        }
        let before_lvl = snapshot_level_arena(&self.exp_only_lvl);
        let res_lvl = apply_level_node(&mut self.exp_only_lvl, op);
        assert_eq!(res_lvl.is_some(), expected_ok, "lvl op={op:?}");
        if res_lvl.is_none() {
            assert_eq!(snapshot_level_arena(&self.exp_only_lvl), before_lvl);
        } else {
            assert_eq!(apply_level_node(&mut self.dual_lvl, op), res_lvl);
        }
        self.export_len = self.exp_only_expr.len();
        assert_eq!(self.dual_expr.len(), self.export_len);
        assert_eq!(self.dual_lvl.len().saturating_sub(1), self.export_len);
        assert_eq!(self.prefix_marks.len(), self.export_len.saturating_add(1));
    }

    fn step_session(&mut self, op: ArenaOp, expected_ok: bool) {
        self.ensure_session();
        let before_lvl = snapshot_level_arena(&self.dual_lvl);
        let res_lvl = apply_level_node(&mut self.dual_lvl, op);
        assert_eq!(res_lvl.is_some(), expected_ok, "ses lvl op={op:?}");
        if res_lvl.is_none() {
            assert_eq!(snapshot_level_arena(&self.dual_lvl), before_lvl);
        }
        assert_eq!(
            snapshot_level_arena(&self.dual_lvl).get(..self.export_lvl_snap.len()),
            Some(self.export_lvl_snap.as_slice())
        );

        let before_expr = snapshot_expr_arena(&self.dual_expr);
        let before_expr_len = self.dual_expr.len();
        let res_expr = apply_expr_node(&mut self.dual_expr, op);
        assert_eq!(res_expr.is_some(), expected_ok, "ses expr op={op:?}");
        if res_expr.is_none() {
            assert_eq!(snapshot_expr_arena(&self.dual_expr), before_expr);
        } else if self.dual_expr.len() > before_expr_len {
            self.session_ops.push(op);
        }
        assert_eq!(self.dual_expr.len(), self.dual_lvl.len().saturating_sub(1));
        assert_eq!(
            self.session_ops.len(),
            self.dual_expr.len().saturating_sub(self.export_len)
        );
        assert_eq!(
            snapshot_expr_arena(&self.dual_expr).get(..self.export_expr_snap.len()),
            Some(self.export_expr_snap.as_slice())
        );
    }

    fn step_rollback(&mut self, mark: usize, expected_ok: bool) -> Result<()> {
        self.ensure_session();
        let total_lvl = self.dual_lvl.len().saturating_sub(1);
        let total_expr = self.dual_expr.len();
        assert_eq!(total_lvl, total_expr);
        let legal = mark >= self.export_len && mark <= total_lvl;
        assert_eq!(legal, expected_ok, "rb mark={mark} exp={}", self.export_len);
        if legal {
            let before_lvl_len = self.dual_lvl.len();
            let target_lvl = mark.saturating_add(1);
            assert!(self.dual_lvl.rollback(target_lvl).is_some());
            assert_eq!(self.dual_lvl.len(), target_lvl);
            for evicted in target_lvl..before_lvl_len {
                assert_eq!(self.dual_lvl.get(LevelId(u32::try_from(evicted)?)), None);
            }
            assert_eq!(
                snapshot_level_arena(&self.dual_lvl).get(..self.export_lvl_snap.len()),
                Some(self.export_lvl_snap.as_slice())
            );

            let before_expr = snapshot_expr_arena(&self.dual_expr);
            let before_expr_len = self.dual_expr.len();
            let scope_mark = self.expr_mark.take().ok_or("missing expr scope mark")?;
            assert!(self.dual_expr.close_scope(scope_mark).is_some());
            assert_eq!(self.dual_expr.len(), self.export_len);
            assert_eq!(snapshot_expr_arena(&self.dual_expr), self.export_expr_snap);
            for evicted in self.export_len..before_expr_len {
                assert_eq!(self.dual_expr.get(ExprId(u32::try_from(evicted)?)), None);
            }
            self.expr_mark = Some(self.dual_expr.open_scope());
            let keep_session = mark.saturating_sub(self.export_len);
            self.session_ops.truncate(keep_session);
            for (offset, &kept_op) in self.session_ops.iter().enumerate() {
                let expected_id = ExprId(u32::try_from(self.export_len.saturating_add(offset))?);
                assert_eq!(
                    apply_expr_node(&mut self.dual_expr, kept_op),
                    Some(expected_id)
                );
            }
            assert_eq!(self.dual_expr.len(), mark);
            assert_eq!(
                snapshot_expr_arena(&self.dual_expr).as_slice(),
                before_expr.get(..mark).ok_or("rollback expr prefix")?
            );
            for evicted in mark..before_expr_len {
                assert_eq!(self.dual_expr.get(ExprId(u32::try_from(evicted)?)), None);
            }
        } else {
            let supplied_mark = self.mark_for_len(mark)?;
            let before_expr = snapshot_expr_arena(&self.dual_expr);
            let mut probe = self.dual_expr.clone();
            assert_eq!(probe.close_scope(supplied_mark), None);
            assert_eq!(snapshot_expr_arena(&probe), before_expr);
            assert_eq!(self.dual_expr.len(), total_expr);
            assert_eq!(self.dual_lvl.len().saturating_sub(1), total_lvl);
        }
        Ok(())
    }

    fn step_evict(&mut self, expected_ok: bool) -> Result<()> {
        assert!(expected_ok);
        let before_lvl_len = self.dual_lvl.len();
        let target_lvl = self.export_len.saturating_add(1);
        assert!(self.dual_lvl.rollback(target_lvl).is_some());
        assert_eq!(self.dual_lvl.len(), target_lvl);
        for evicted in target_lvl..before_lvl_len {
            assert_eq!(self.dual_lvl.get(LevelId(u32::try_from(evicted)?)), None);
        }
        if self.in_session {
            assert_eq!(snapshot_level_arena(&self.dual_lvl), self.export_lvl_snap);
        }
        if let Some(m) = self.expr_mark.take() {
            let before_expr_len = self.dual_expr.len();
            assert!(self.dual_expr.close_scope(m).is_some());
            assert_eq!(self.dual_expr.len(), self.export_len);
            for evicted in self.export_len..before_expr_len {
                assert_eq!(self.dual_expr.get(ExprId(u32::try_from(evicted)?)), None);
            }
            assert_eq!(snapshot_expr_arena(&self.dual_expr), self.export_expr_snap);
            self.expr_mark = Some(self.dual_expr.open_scope());
        } else {
            assert_eq!(self.dual_expr.len(), self.export_len);
        }
        self.session_ops.clear();
        Ok(())
    }
}

fn replay_arena_vector(tokens: &mut Tokens<'_>, expected_verdict: bool) -> Result<()> {
    assert!(expected_verdict);
    let export_cap = tokens.u32_val()?;
    let session_cap = tokens.u32_val()?;
    let final_exp = tokens.usize_val()?;
    let final_ses = tokens.usize_val()?;
    let op_count = tokens.usize_val()?;
    let mut outcomes = Vec::with_capacity(op_count);
    for _ in 0..op_count {
        outcomes.push(tokens.bool_flag()?);
    }
    let mut ops = Vec::with_capacity(op_count);
    for _ in 0..op_count {
        ops.push(tokens.arena_op()?);
    }
    let mut state = ArenaReplay::new(export_cap, session_cap);
    for (&op, &expected_ok) in ops.iter().zip(outcomes.iter()) {
        match op {
            ArenaOp::ExpBVar(_)
            | ArenaOp::ExpApp(_, _)
            | ArenaOp::ExpLam(_, _)
            | ArenaOp::ExpForall(_, _) => state.step_export(op, expected_ok),
            ArenaOp::SesBVar(_)
            | ArenaOp::SesApp(_, _)
            | ArenaOp::SesLam(_, _)
            | ArenaOp::SesForall(_, _) => state.step_session(op, expected_ok),
            ArenaOp::Rollback(mark) => state.step_rollback(mark, expected_ok)?,
            ArenaOp::Evict => state.step_evict(expected_ok)?,
        }
    }
    assert_eq!(state.export_len, final_exp);
    assert_eq!(state.dual_expr.len(), final_exp.saturating_add(final_ses));
    assert_eq!(
        state.dual_lvl.len().saturating_sub(1),
        final_exp.saturating_add(final_ses)
    );
    Ok(())
}

fn parse_row(row: &str) -> Result<(&str, bool, &str)> {
    let fields = row
        .strip_prefix("[\"")
        .and_then(|s| s.strip_suffix("\"]"))
        .ok_or(row)?;
    let (domain, rest) = fields.split_once("\",").ok_or(row)?;
    let (verdict, input) = rest.split_once(",\"").ok_or(row)?;
    for (label, field) in [("domain", domain), ("verdict", verdict), ("input", input)] {
        if field.is_empty() || field.contains('"') || field.contains('\\') {
            return Err(format!("invalid {label} field in row: {row}").into());
        }
    }
    let expected = match verdict {
        "true" => true,
        "false" => false,
        other => return Err(format!("invalid verdict {other:?} in row: {row}").into()),
    };
    Ok((domain, expected, input))
}

#[test]
fn lean_arena_boundary_vectors() -> Result<()> {
    assert!(!BOUNDARY_VECTORS.is_empty(), "empty boundary fixture");
    let mut counts = BTreeMap::<&str, (usize, usize)>::new();
    let mut seen = BTreeSet::new();
    for row in BOUNDARY_VECTORS.lines() {
        let (domain, expected, input) = parse_row(row)?;
        assert!(seen.insert((domain, input)), "duplicate vector row: {row}");
        let mut tokens = Tokens(input.split_ascii_whitespace());
        match domain {
            "dag" => replay_dag_vector(&mut tokens, expected)?,
            "nat_limb" => replay_nat_limb_vector(&mut tokens, expected)?,
            "nat_cmp" => replay_nat_cmp_vector(&mut tokens, expected)?,
            "nat_add" => replay_nat_add_vector(&mut tokens, expected)?,
            "nat_dec" => replay_nat_dec_vector(&mut tokens, expected)?,
            "arena" => replay_arena_vector(&mut tokens, expected)?,
            _ => return Err(format!("unknown domain {domain}").into()),
        }
        assert_eq!(tokens.0.next(), None, "trailing tokens in row: {row}");
        let (yes, no) = counts.entry(domain).or_default();
        let slot = if expected { yes } else { no };
        *slot = slot.saturating_add(1);
    }
    assert_eq!(
        counts,
        BTreeMap::from([
            ("arena", (8, 0)),
            ("dag", (10, 47)),
            ("nat_add", (13, 0)),
            ("nat_cmp", (14, 0)),
            ("nat_dec", (3, 3)),
            ("nat_limb", (5, 14)),
        ])
    );
    Ok(())
}

#[test]
fn lean_arena_boundary_oracle_sync() -> Result<()> {
    if let Some(live) = live_arena_oracle()? {
        assert_eq!(
            live, BOUNDARY_VECTORS,
            "arena-boundary.ndjson drifted from live Lean oracle"
        );
    }
    Ok(())
}

struct Rng(Xorshift64);

impl Rng {
    fn from_seed(seed: u32) -> Self {
        Self(Xorshift64::new(
            u64::from(seed).wrapping_mul(0x9e37_79b9_7f4a_7c15),
        ))
    }

    const fn next_u64(&mut self) -> u64 {
        self.0.next()
    }

    fn below(&mut self, bound: usize) -> usize {
        if bound == 0 {
            return 0;
        }
        let b = u64::try_from(bound).unwrap_or(u64::MAX);
        usize::try_from(self.next_u64().checked_rem(b).unwrap_or(0)).unwrap_or(0)
    }

    fn limbs(&mut self, max_len: usize) -> Vec<u64> {
        let len = self.below(max_len.saturating_add(1));
        let mut out = Vec::with_capacity(len);
        for _ in 0..len {
            let limb = match self.below(5) {
                0 => 0,
                1 => u64::MAX,
                2 => 1,
                _ => self.next_u64(),
            };
            out.push(limb);
        }
        out
    }
}

#[test]
fn no_seed_stalls_the_arena_generator() {
    for seed in (0..4_096).chain([u32::MAX]) {
        let mut rng = Rng::from_seed(seed);
        assert_never_stalls(&format!("seed {seed}"), || rng.next_u64());
    }
}

fn push_random_expr(
    rng: &mut Rng,
    lines: &mut Vec<String>,
    id: usize,
    names_len: usize,
    levels_len: usize,
    fast_path: bool,
) {
    if id == 0 || rng.below(5) == 0 {
        let line = match rng.below(3) {
            0 => format!(r#"{{"ie":{id},"bvar":{}}}"#, rng.below(16)),
            1 => format!(r#"{{"ie":{id},"sort":{}}}"#, rng.below(levels_len)),
            _ => format!(r#"{{"ie":{id},"natVal":"{}"}}"#, rng.next_u64()),
        };
        lines.push(line);
        return;
    }
    let lhs = rng.below(id);
    let rhs = rng.below(id);
    let name_prefix = rng.below(names_len);
    let strict_name = rng.below(names_len.saturating_sub(1)).saturating_add(1);
    let line = match rng.below(6) {
        0 if fast_path => format!(r#"{{"app":{{"arg":{rhs},"fn":{lhs}}},"ie":{id}}}"#),
        0 => format!(r#"{{"ie":{id},"app":{{"fn":{lhs},"arg":{rhs}}}}}"#),
        1 if fast_path => format!(
            r#"{{"ie":{id},"lam":{{"binderInfo":"default","body":{rhs},"name":{name_prefix},"type":{lhs}}}}}"#
        ),
        1 => format!(
            r#"{{"ie":{id},"lam":{{"name":{name_prefix},"type":{lhs},"body":{rhs},"binderInfo":"default"}}}}"#
        ),
        2 if fast_path => format!(
            r#"{{"forallE":{{"binderInfo":"default","body":{rhs},"name":{name_prefix},"type":{lhs}}},"ie":{id}}}"#
        ),
        2 => format!(
            r#"{{"ie":{id},"forallE":{{"name":{name_prefix},"type":{lhs},"body":{rhs},"binderInfo":"default"}}}}"#
        ),
        3 => {
            let body = rng.below(id);
            format!(
                r#"{{"ie":{id},"letE":{{"name":{name_prefix},"type":{lhs},"value":{rhs},"body":{body},"nondep":false}}}}"#
            )
        }
        4 => {
            let lvl = rng.below(levels_len);
            format!(r#"{{"ie":{id},"const":{{"name":{strict_name},"us":[{lvl}]}}}}"#)
        }
        _ => format!(r#"{{"ie":{id},"proj":{{"typeName":{strict_name},"idx":0,"struct":{lhs}}}}}"#),
    };
    lines.push(line);
}

fn build_valid_dag_stream(rng: &mut Rng, fast_path: bool) -> (String, usize, usize, usize) {
    let mut lines = vec![if fast_path { META_320 } else { META_310 }.to_string()];
    let mut names_len = 1_usize;
    let mut levels_len = 1_usize;
    let name_count = rng.below(4).saturating_add(2);
    for _ in 0..name_count {
        let pre = rng.below(names_len);
        let id = names_len;
        if rng.below(2) == 0 {
            lines.push(format!(
                r#"{{"in":{id},"str":{{"pre":{pre},"str":"s{id}"}}}}"#
            ));
        } else {
            lines.push(format!(
                r#"{{"in":{id},"num":{{"pre":{pre},"i":{}}}}}"#,
                rng.below(99)
            ));
        }
        names_len = names_len.saturating_add(1);
    }
    let level_count = rng.below(4).saturating_add(2);
    for _ in 0..level_count {
        let id = levels_len;
        let line = match rng.below(4) {
            0 => format!(r#"{{"il":{id},"succ":{}}}"#, rng.below(levels_len)),
            1 => format!(
                r#"{{"il":{id},"param":{}}}"#,
                rng.below(names_len.saturating_sub(1)).saturating_add(1)
            ),
            2 => format!(
                r#"{{"il":{id},"max":[{},{}]}}"#,
                rng.below(levels_len),
                rng.below(levels_len)
            ),
            _ => format!(
                r#"{{"il":{id},"imax":[{},{}]}}"#,
                rng.below(levels_len),
                rng.below(levels_len)
            ),
        };
        lines.push(line);
        levels_len = levels_len.saturating_add(1);
    }
    let expr_count = rng.below(8).saturating_add(4);
    for id in 0..expr_count {
        push_random_expr(rng, &mut lines, id, names_len, levels_len, fast_path);
    }
    let mut text = lines.join("\n");
    text.push('\n');
    (
        text,
        names_len.saturating_sub(1),
        levels_len.saturating_sub(1),
        expr_count,
    )
}

#[derive(Default)]
struct DagCoverage {
    valid_dags: usize,
    fast_path_streams: usize,
    id_limit_rejections: usize,
    anon_name_rejections: usize,
    by_kind: [usize; 8],
}

fn mutated_dag_line(
    seed: u32,
    rng: &mut Rng,
    names: usize,
    levels: usize,
    exprs: usize,
) -> (usize, bool, String, &'static str) {
    let next_n = names.saturating_add(1);
    let next_l = levels.saturating_add(1);
    let kind = usize::try_from(seed.checked_rem(8).unwrap_or(0)).unwrap_or(0);
    let mut is_anon_name = false;
    let (line, expected) = match kind {
        0 => (
            format!(r#"{{"app":{{"arg":{exprs},"fn":0}},"ie":{exprs}}}"#),
            "out of bounds",
        ),
        1 => {
            let fwd = exprs.saturating_add(2);
            (
                format!(r#"{{"ie":{exprs},"app":{{"fn":0,"arg":{fwd}}}}}"#),
                "out of bounds",
            )
        }
        2 => {
            let use_anon = seed.wrapping_div(8).is_multiple_of(2);
            is_anon_name = use_anon;
            let bad_n = if use_anon { 0 } else { next_n };
            (
                format!(r#"{{"ie":{exprs},"const":{{"name":{bad_n},"us":[]}}}}"#),
                "out of valid range",
            )
        }
        3 => (
            format!(r#"{{"il":{next_l},"succ":{next_l}}}"#),
            "level id out of bounds",
        ),
        4 => (
            format!(
                r#"{{"forallE":{{"binderInfo":"default","body":{exprs},"name":0,"type":0}},"ie":{exprs}}}"#
            ),
            "expr id out of bounds",
        ),
        5 => {
            let prev = exprs.saturating_sub(1);
            (format!(r#"{{"ie":{prev},"bvar":0}}"#), "expected expr id")
        }
        6 => {
            let skip = exprs.saturating_add(1);
            (format!(r#"{{"ie":{skip},"bvar":0}}"#), "expected expr id")
        }
        _ => {
            let tail = rng.below(999);
            (
                format!(r#"{{"ie":{exprs},"natVal":"0{tail}"}}"#),
                "leading zero",
            )
        }
    };
    (kind, is_anon_name, line, expected)
}

#[test]
fn multi_seed_differential_dag_and_ndjson_reader() -> Result<()> {
    let seeds = seed_count(SEED_COUNT)?;
    let seeds_usize = usize::try_from(seeds)?;
    let mut executed_seeds = 0_u32;
    let mut cov = DagCoverage::default();
    for seed in 1..=seeds {
        let mut rng = Rng::from_seed(seed);
        let fast_path = seed.is_multiple_of(2);
        let (stream, names, levels, exprs) = build_valid_dag_stream(&mut rng, fast_path);
        let total = names.saturating_add(levels).saturating_add(exprs);
        let exact_cap = total.to_string();
        let ok_out = run_kcheck(&["--parse-only", "--max-nodes", &exact_cap, "-"], &stream)?;
        let stdout = String::from_utf8_lossy(&ok_out.stdout);
        let stderr = String::from_utf8_lossy(&ok_out.stderr);
        assert!(ok_out.status.success(), "seed={seed} stderr={stderr}");
        assert!(
            stdout.contains(&format!("names={names} levels={levels} exprs={exprs}")),
            "seed={seed} stdout={stdout}"
        );
        cov.valid_dags = cov.valid_dags.saturating_add(1);
        if fast_path {
            cov.fast_path_streams = cov.fast_path_streams.saturating_add(1);
        }

        let tight_cap = total.saturating_sub(1).max(1).to_string();
        let cap_out = run_kcheck(&["--parse-only", "--max-nodes", &tight_cap, "-"], &stream)?;
        let cap_err = String::from_utf8_lossy(&cap_out.stderr);
        assert_eq!(cap_out.status.code(), Some(1), "seed={seed}");
        assert!(
            cap_err.contains("limit exceeded"),
            "seed={seed} err={cap_err}"
        );
        cov.id_limit_rejections = cov.id_limit_rejections.saturating_add(1);

        let (kind, is_anon_name, mutated, expected_substr) =
            mutated_dag_line(seed, &mut rng, names, levels, exprs);
        let bad_stream = format!("{stream}{mutated}\n");
        let bad_out = run_kcheck(&["--parse-only", "-"], &bad_stream)?;
        let bad_err = String::from_utf8_lossy(&bad_out.stderr);
        assert_eq!(bad_out.status.code(), Some(1), "seed={seed} bad={mutated}");
        assert!(
            bad_err.contains(expected_substr),
            "seed={seed} expected '{expected_substr}' got '{bad_err}'"
        );
        if is_anon_name {
            cov.anon_name_rejections = cov.anon_name_rejections.saturating_add(1);
        }
        if let Some(slot) = cov.by_kind.get_mut(kind) {
            *slot = slot.saturating_add(1);
        }
        executed_seeds = executed_seeds.saturating_add(1);
    }

    assert!(executed_seeds > 0 && executed_seeds == seeds);
    assert!(cov.valid_dags >= seeds_usize);
    assert!(cov.fast_path_streams >= seeds_usize.wrapping_shr(1));
    assert!(cov.id_limit_rejections >= seeds_usize);
    assert!(cov.anon_name_rejections >= seeds_usize.wrapping_shr(4));
    for count in cov.by_kind {
        assert!(count >= seeds_usize.wrapping_shr(3));
    }
    Ok(())
}

#[test]
fn multi_seed_differential_canonical_nat_limbs() -> Result<()> {
    let seeds = seed_count(SEED_COUNT)?;
    let seeds_usize = usize::try_from(seeds)?;
    let mut executed_seeds = 0_u32;
    let mut zero_cases = 0_usize;
    let mut multi_limb_cases = 0_usize;
    let mut padded_cases = 0_usize;
    let mut carry_u64_max_cases = 0_usize;
    let mut leading_zero_rejections = 0_usize;

    for seed in 1..=seeds {
        let mut rng = Rng::from_seed(seed.wrapping_add(10_000));
        for _ in 0..16 {
            let raw_lhs = rng.limbs(5);
            let raw_rhs = rng.limbs(5);
            let raw_third = rng.limbs(4);
            let trimmed_lhs = trim_u64_limbs(raw_lhs.clone());
            let trimmed_rhs = trim_u64_limbs(raw_rhs.clone());
            let lhs = Nat::from_limbs(raw_lhs);
            let rhs = Nat::from_limbs(raw_rhs);
            let third = Nat::from_limbs(raw_third);

            assert_nat_canonical(&lhs, &trimmed_lhs);
            assert_nat_canonical(&rhs, &trimmed_rhs);
            if lhs.is_zero() || rhs.is_zero() {
                zero_cases = zero_cases.saturating_add(1);
            }
            if lhs.as_limbs().len() >= 2 || rhs.as_limbs().len() >= 2 {
                multi_limb_cases = multi_limb_cases.saturating_add(1);
            }

            let mut padded = trimmed_lhs;
            let extra_zeros = rng.below(4).saturating_add(1);
            padded.resize(padded.len().saturating_add(extra_zeros), 0);
            let nat_padded = Nat::from_limbs(padded);
            assert_eq!(nat_padded, lhs);
            assert_eq!(nat_padded.cmp(&lhs), Ordering::Equal);
            assert_eq!(hash_nat(&nat_padded), hash_nat(&lhs));
            padded_cases = padded_cases.saturating_add(1);

            let sum = lhs.add(&rhs);
            assert_eq!(sum, rhs.add(&lhs));
            assert_eq!(sum.add(&third), lhs.add(&rhs.add(&third)));
            assert_eq!(sum.sub(&lhs), rhs);
            assert_eq!(sum.sub(&rhs), lhs);
            if lhs.as_limbs().first() == Some(&u64::MAX) && !rhs.is_zero() {
                carry_u64_max_cases = carry_u64_max_cases.saturating_add(1);
            }
            if lhs < rhs {
                assert_eq!(lhs.sub(&rhs), Nat::ZERO);
            }
            assert_eq!(lhs.mul(&rhs), rhs.mul(&lhs));
            assert_eq!(
                lhs.add(&rhs).mul(&third),
                lhs.mul(&third).add(&rhs.mul(&third))
            );

            let (quot, rem) = lhs.div_rem(&rhs);
            assert_eq!(quot.mul(&rhs).add(&rem), lhs);
            if rhs.is_zero() {
                assert_eq!(quot, Nat::ZERO);
                assert_eq!(rem, lhs);
            } else {
                assert!(rem < rhs);
            }

            let shift = rng.below(130);
            assert_eq!(lhs.shl(shift).shr(shift), lhs);

            assert_eq!(lhs.cmp(&lhs), Ordering::Equal);
            assert_eq!(lhs.cmp(&rhs), rhs.cmp(&lhs).reverse());
            assert_eq!(lhs.add(&third).cmp(&rhs.add(&third)), lhs.cmp(&rhs));
            if lhs <= rhs && rhs <= third {
                assert!(lhs <= third);
            }

            let dec = lhs.to_string();
            assert_eq!(Nat::parse_decimal_canonical(&dec), Ok(lhs.clone()));
            let with_leading_zero = format!("0{dec}");
            assert_eq!(
                Nat::parse_decimal_canonical(&with_leading_zero),
                Err(NatError::LeadingZero)
            );
            assert_eq!(Nat::parse_decimal(&with_leading_zero), Ok(lhs));
            leading_zero_rejections = leading_zero_rejections.saturating_add(1);
        }
        let max_plus_one = Nat::from_u64(u64::MAX).add(&Nat::ONE);
        assert_nat_canonical(&max_plus_one, &[0, 1]);
        assert_eq!(max_plus_one.pred(), Some(Nat::from_u64(u64::MAX)));
        assert_eq!(Nat::ZERO.pred(), None);
        assert_eq!(Nat::parse_decimal_canonical(""), Err(NatError::EmptyInput));
        assert_eq!(
            Nat::parse_decimal_canonical("12x"),
            Err(NatError::InvalidDigit { byte: b'x' })
        );
        executed_seeds = executed_seeds.saturating_add(1);
    }

    assert!(executed_seeds > 0 && executed_seeds == seeds);
    assert!(zero_cases >= seeds_usize);
    assert!(multi_limb_cases >= seeds_usize.saturating_mul(8));
    assert!(padded_cases >= seeds_usize.saturating_mul(16));
    assert!(carry_u64_max_cases >= seeds_usize.wrapping_shr(1));
    assert!(leading_zero_rejections >= seeds_usize.saturating_mul(16));
    Ok(())
}

#[derive(Default)]
struct ArenaCoverage {
    export_cap_rejections: usize,
    session_cap_rejections: usize,
    invalid_child_rejections: usize,
    payload_cap_rejections: usize,
    height_cap_rejections: usize,
    name_cap_rejections: usize,
    dedup_hits_at_cap: usize,
    rollback_cycles: usize,
    evicted_ids_verified_none: usize,
}

fn check_name_table_limits(seed: u32, rng: &mut Rng, cov: &mut ArenaCoverage) -> Result<()> {
    let name_cap = rng.below(16).saturating_add(8);
    let mut names = NameTable::with_max_bytes(name_cap);
    let mut kept_names = Vec::new();
    let mut used_bytes = 0_usize;
    for idx in 0..8_u32 {
        let text = format!("k{seed}_{idx}");
        let before_len = names.len();
        if used_bytes.saturating_add(text.len()) <= name_cap {
            let id = names.intern(&text).ok_or("expected name intern")?;
            used_bytes = used_bytes.saturating_add(text.len());
            kept_names.push((id, text));
        } else {
            assert_eq!(names.intern(&text), None);
            assert_eq!(names.len(), before_len);
            cov.name_cap_rejections = cov.name_cap_rejections.saturating_add(1);
        }
    }
    for (id, text) in &kept_names {
        assert_eq!(names.get(*id), Some(text.as_str()));
        assert_eq!(names.lookup(text), Some(*id));
        assert_eq!(names.intern(text), Some(*id));
    }
    Ok(())
}

struct ExportFixture<'a> {
    seed: u32,
    total_cap: u32,
    session_cap: u32,
    ids: &'a [(ExprId, u32)],
    snapshot: &'a [Expr],
    closed: &'a [bool],
}

fn allocate_random_session_node(
    seed: u32,
    round: u32,
    step: u32,
    rng: &mut Rng,
    dual: &mut ExprArena,
) -> Result<ExprId> {
    let allocated = match rng.below(4) {
        0 => dual.fvar(FVarId(
            seed.saturating_mul(10_000)
                .saturating_add(round.saturating_mul(512))
                .saturating_add(step),
        )),
        1 => {
            let lhs = ExprId(u32::try_from(rng.below(dual.len()))?);
            let rhs = ExprId(u32::try_from(rng.below(dual.len()))?);
            dual.app(lhs, rhs)
        }
        2 => {
            let ty = ExprId(u32::try_from(rng.below(dual.len()))?);
            let body = ExprId(u32::try_from(rng.below(dual.len()))?);
            dual.lam(NameId(0), ty, body, BinderInfo::Default)
        }
        _ => {
            let lit = Nat::from_u64(
                u64::from(seed)
                    .saturating_mul(100_000)
                    .saturating_add(u64::from(round).saturating_mul(1024))
                    .saturating_add(u64::from(step)),
            );
            dual.nat_lit(lit)
        }
    };
    allocated.ok_or_else(|| "valid randomized session allocation failed".into())
}

fn check_expr_session_round(
    round: u32,
    rng: &mut Rng,
    dual: &mut ExprArena,
    fixture: &ExportFixture<'_>,
    cov: &mut ArenaCoverage,
) -> Result<()> {
    let seed = fixture.seed;
    let export_len = fixture.snapshot.len();
    let mark = dual.open_scope();
    let mut session_ids = Vec::new();
    let mut step = 0_u32;

    assert!(!dual.is_full());
    session_ids.push(allocate_random_session_node(seed, round, step, rng, dual)?);
    step = step.saturating_add(1);

    assert!(!dual.is_full());
    let spare_snap = snapshot_expr_arena(dual);
    let oob_id = ExprId(u32::try_from(dual.len().saturating_add(5))?);
    assert_eq!(dual.app(ExprId(0), oob_id), None);
    assert_eq!(snapshot_expr_arena(dual), spare_snap);
    cov.invalid_child_rejections = cov.invalid_child_rejections.saturating_add(1);

    assert!(!dual.is_full());
    let huge_str = "x".repeat(payload_limit(fixture.total_cap).saturating_add(1));
    assert_eq!(dual.str_lit(huge_str), None);
    assert_eq!(snapshot_expr_arena(dual), spare_snap);
    cov.payload_cap_rejections = cov.payload_cap_rejections.saturating_add(1);

    while !dual.is_full() {
        assert!(
            step < 256,
            "randomized session allocations did not fill arena"
        );
        session_ids.push(allocate_random_session_node(seed, round, step, rng, dual)?);
        step = step.saturating_add(1);
    }
    assert!(dual.is_full());
    assert_eq!(
        dual.len().saturating_sub(export_len),
        usize::try_from(fixture.session_cap)?
    );
    let full_snap = snapshot_expr_arena(dual);
    assert_eq!(dual.bvar(999_999_u32.saturating_sub(seed)), None);
    assert_eq!(snapshot_expr_arena(dual), full_snap);
    cov.session_cap_rejections = cov.session_cap_rejections.saturating_add(1);

    for &(id, k) in fixture.ids {
        assert_eq!(dual.bvar(k), Some(id));
    }

    let mut foreign = ExprArena::with_max_nodes(fixture.total_cap);
    let bad_mark = foreign.open_scope();
    let mut probe = dual.clone();
    assert_eq!(probe.close_scope(bad_mark), None);
    assert_eq!(snapshot_expr_arena(&probe), full_snap);

    let pre_close_len = dual.len();
    assert!(dual.close_scope(mark).is_some());
    assert_eq!(dual.close_scope(mark), None);
    assert_eq!(dual.len(), export_len);
    assert_eq!(snapshot_expr_arena(dual), fixture.snapshot);
    for (&(id, _), &was_closed) in fixture.ids.iter().zip(fixture.closed.iter()) {
        assert_eq!(dual.is_closed(id), was_closed);
    }
    for evicted in export_len..pre_close_len {
        assert_eq!(dual.get(ExprId(u32::try_from(evicted)?)), None);
        cov.evicted_ids_verified_none = cov.evicted_ids_verified_none.saturating_add(1);
    }
    assert_ne!(session_ids.len(), 0);
    cov.rollback_cycles = cov.rollback_cycles.saturating_add(1);
    Ok(())
}

fn check_level_limits_and_rollback(
    rng: &mut Rng,
    total_cap: u32,
    cov: &mut ArenaCoverage,
) -> Result<()> {
    let max_height = u32::try_from(rng.below(3).saturating_add(3))?;
    let mut levels = LevelArena::with_limits(Limits {
        max_nodes: total_cap.saturating_add(max_height).saturating_add(16),
        max_depth: max_height,
        ..Limits::DEFAULT
    });
    let p0 = levels.param(NameId(1)).ok_or("p0")?;
    let p1 = levels.param(NameId(2)).ok_or("p1")?;
    let m0 = levels.max(p0, p1).ok_or("m0")?;
    let exp_lvl_len = levels.len();
    let exp_lvl_snap = snapshot_level_arena(&levels);

    let s_lvl = levels.max(p1, p0).ok_or("s_lvl")?;
    assert!(levels.is_equiv(m0, s_lvl));
    let mut tall = p0;
    for _ in 0..max_height {
        tall = levels.succ(tall).ok_or("tall succ")?;
    }
    let before_tall_fail = snapshot_level_arena(&levels);
    assert_eq!(levels.succ(tall), None);
    assert_eq!(snapshot_level_arena(&levels), before_tall_fail);
    cov.height_cap_rejections = cov.height_cap_rejections.saturating_add(1);

    let mut capped_lvls = LevelArena::with_limits(Limits {
        max_nodes: 3,
        ..Limits::DEFAULT
    });
    let cp0 = capped_lvls.param(NameId(1)).ok_or("cp0")?;
    let cp1 = capped_lvls.param(NameId(2)).ok_or("cp1")?;
    let before_lvl_cap = snapshot_level_arena(&capped_lvls);
    assert_eq!(capped_lvls.param(NameId(3)), None);
    assert_eq!(snapshot_level_arena(&capped_lvls), before_lvl_cap);
    assert_eq!(capped_lvls.param(NameId(1)), Some(cp0));
    assert_eq!(capped_lvls.param(NameId(2)), Some(cp1));

    let oob_lvl = LevelId(u32::try_from(levels.len().saturating_add(7))?);
    assert_eq!(levels.succ(oob_lvl), None);
    assert_eq!(snapshot_level_arena(&levels), before_tall_fail);

    let before_rb_len = levels.len();
    assert!(levels.rollback(exp_lvl_len).is_some());
    assert_eq!(levels.len(), exp_lvl_len);
    assert_eq!(snapshot_level_arena(&levels), exp_lvl_snap);
    for evicted in exp_lvl_len..before_rb_len {
        assert_eq!(levels.get(LevelId(u32::try_from(evicted)?)), None);
    }
    assert!(levels.is_equiv(m0, m0));
    assert_eq!(levels.max(p0, p1), Some(m0));
    Ok(())
}

#[test]
fn multi_seed_differential_arena_limits_and_rollback() -> Result<()> {
    let seeds = seed_count(SEED_COUNT)?;
    let seeds_usize = usize::try_from(seeds)?;
    let mut executed_seeds = 0_u32;
    let mut cov = ArenaCoverage::default();
    for seed in 1..=seeds {
        let mut rng = Rng::from_seed(seed.wrapping_add(20_000));
        check_name_table_limits(seed, &mut rng, &mut cov)?;

        let export_cap = u32::try_from(rng.below(5).saturating_add(3))?;
        let session_cap = u32::try_from(rng.below(5).saturating_add(2))?;
        let total_cap = export_cap.saturating_add(session_cap);
        let mut export_only = ExprArena::with_max_nodes(export_cap);
        let mut dual = ExprArena::with_max_nodes(total_cap);

        let mut export_ids = Vec::new();
        for idx in 0..export_cap {
            let key = idx.saturating_add(seed.saturating_mul(100));
            let id_a = export_only.bvar(key).ok_or("export_only bvar")?;
            let id_b = dual.bvar(key).ok_or("dual bvar")?;
            assert_eq!(id_a, id_b);
            export_ids.push((id_a, key));
        }
        assert!(export_only.is_full());
        let exp_snap_only = snapshot_expr_arena(&export_only);
        assert_eq!(export_only.bvar(u32::MAX.saturating_sub(seed)), None);
        assert_eq!(snapshot_expr_arena(&export_only), exp_snap_only);
        cov.export_cap_rejections = cov.export_cap_rejections.saturating_add(1);
        for &(id, key) in &export_ids {
            assert_eq!(export_only.bvar(key), Some(id));
            cov.dedup_hits_at_cap = cov.dedup_hits_at_cap.saturating_add(1);
        }

        let export_snapshot = snapshot_expr_arena(&dual);
        let export_closed: Vec<bool> = export_ids
            .iter()
            .map(|&(id, _)| dual.is_closed(id))
            .collect();
        let fixture = ExportFixture {
            seed,
            total_cap,
            session_cap,
            ids: &export_ids,
            snapshot: &export_snapshot,
            closed: &export_closed,
        };
        for round in 0..3_u32 {
            check_expr_session_round(round, &mut rng, &mut dual, &fixture, &mut cov)?;
        }
        check_level_limits_and_rollback(&mut rng, total_cap, &mut cov)?;
        executed_seeds = executed_seeds.saturating_add(1);
    }

    assert!(executed_seeds > 0 && executed_seeds == seeds);
    assert!(cov.export_cap_rejections >= seeds_usize);
    assert!(cov.session_cap_rejections >= seeds_usize.saturating_mul(3));
    assert!(cov.invalid_child_rejections >= seeds_usize.saturating_mul(3));
    assert!(cov.payload_cap_rejections >= seeds_usize.saturating_mul(3));
    assert!(cov.height_cap_rejections >= seeds_usize);
    assert!(cov.name_cap_rejections >= seeds_usize);
    assert!(cov.dedup_hits_at_cap >= seeds_usize.saturating_mul(3));
    assert!(cov.rollback_cycles >= seeds_usize.saturating_mul(3));
    assert!(cov.evicted_ids_verified_none >= seeds_usize.saturating_mul(6));
    Ok(())
}
