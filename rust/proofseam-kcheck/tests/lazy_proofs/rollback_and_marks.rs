use std::fmt::Write as _;
use std::io::{ErrorKind, Write as _};
use std::process::{Command, Output, Stdio};

use proofseam_kcheck_core::expr::{ExportId, ExportNode, Expr, ExprArena, ExprId, Literal};
use proofseam_kcheck_core::level::{LevelId, NameId};
use proofseam_kcheck_core::nat::Nat;

use super::{ROUNDS, Result, Rng};

const META: &str = r#"{"meta":{"exporter":{"name":"lean4export","version":"3.2.0"},"format":{"version":"3.2.0"},"lean":{"version":"4","githash":"0"}}}"#;
const MALFORMED: [(&str, &str); 7] = [
    (
        r#"{"app":{"arg":ID,"fn":0},"ie":ID}"#,
        "expr id out of bounds",
    ),
    (r#"{"app":{"arg":0,"fn":0},"ie":0}"#, "expected expr id"),
    (
        r#"{"ie":ID,"lam":{"binderInfo":"odd","body":0,"name":0,"type":0}}"#,
        "invalid binderInfo",
    ),
    (
        r#"{"const":{"name":99,"us":[]},"ie":ID}"#,
        "out of valid range",
    ),
    (r#"{"ie":ID,"natVal":"07"}"#, "leading zero"),
    (r#"{"ie":ID,"byteArrayVal":"F"}"#, "lowercase hex"),
    (
        r#"{"app":{"arg":0,"fn":0,"fn":0},"ie":ID}"#,
        "duplicate key",
    ),
];

fn run(stream: &str) -> Result<Output> {
    let mut child = Command::new(env!("CARGO_BIN_EXE_proofseam-kcheck"))
        .args(["--strict-axioms", "-"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()?;
    if let Some(mut stdin) = child.stdin.take() {
        match stdin.write_all(stream.as_bytes()) {
            Err(err) if err.kind() != ErrorKind::BrokenPipe => return Err(err.into()),
            _ => {}
        }
    }
    Ok(child.wait_with_output()?)
}

fn theorem_stream(inserted: Option<(usize, &str)>, value: usize) -> Result<String> {
    let nodes = [
        r#"{"ie":ID,"sort":0}"#,
        r#"{"bvar":0,"ie":ID}"#,
        r#"{"bvar":1,"ie":ID}"#,
        r#"{"forallE":{"binderInfo":"default","body":2,"name":0,"type":1},"ie":ID}"#,
        r#"{"forallE":{"binderInfo":"default","body":3,"name":0,"type":0},"ie":ID}"#,
        r#"{"ie":ID,"lam":{"binderInfo":"default","body":1,"name":0,"type":1}}"#,
        r#"{"ie":ID,"lam":{"binderInfo":"default","body":5,"name":0,"type":0}}"#,
        r#"{"ie":ID,"lam":{"binderInfo":"default","body":1,"name":0,"type":0}}"#,
    ];
    let mut stream = format!("{META}\n");
    for part in 1..=2 {
        writeln!(
            stream,
            r#"{{"in":{part},"str":{{"pre":0,"str":"t{part}"}}}}"#
        )?;
    }
    for (id, node) in nodes.iter().enumerate() {
        if let Some((at, line)) = inserted
            && at == id
        {
            writeln!(stream, "{}", line.replace("ID", &id.to_string()))?;
        }
        writeln!(stream, "{}", node.replace("ID", &id.to_string()))?;
    }
    for (name, value) in [(1, 6), (2, value)] {
        writeln!(
            stream,
            r#"{{"thm":{{"all":[{name}],"levelParams":[],"name":{name},"type":4,"value":{value}}}}}"#
        )?;
    }
    Ok(stream)
}

#[test]
fn unreferenced_and_shared_nodes_stay_checked() -> Result<()> {
    let valid = run(&theorem_stream(None, 6)?)?;
    let stderr = String::from_utf8_lossy(&valid.stderr);
    assert!(valid.status.success(), "{stderr}");
    for value in [0, 4, 5, 7] {
        let refused = run(&theorem_stream(None, value)?)?;
        let stderr = String::from_utf8_lossy(&refused.stderr);
        assert_eq!(refused.status.code(), Some(1), "value={value}");
        assert!(stderr.starts_with("error: line 13: "), "{value}: {stderr}");
    }
    for at in 1..8 {
        for (line, reason) in MALFORMED {
            let refused = run(&theorem_stream(Some((at, line)), 6)?)?;
            let stderr = String::from_utf8_lossy(&refused.stderr);
            let place = format!("error: line {}: ", at.saturating_add(4));
            assert_eq!(refused.status.code(), Some(1), "{line}");
            assert!(stderr.starts_with(&place), "{at} {line}: {stderr}");
            assert!(stderr.contains(reason), "{at} {line}: {stderr}");
        }
    }
    Ok(())
}

#[derive(Clone, Debug, Eq, PartialEq)]
enum Payload {
    Levels(Vec<LevelId>),
    Nat(Nat),
    Text(String),
}

fn mint(exprs: &mut ExprArena, rng: &mut Rng) -> Result<ExportNode> {
    let seed = u32::try_from(rng.below(40))?;
    Ok(match rng.below(4) {
        0 => ExportNode::Const(
            NameId(1),
            exprs
                .intern_levels(&[LevelId(seed), LevelId(0)])
                .ok_or("levels")?,
        ),
        1 => ExportNode::Lit(
            exprs
                .intern_nat(Nat::from_u64(u64::from(seed)))
                .ok_or("nat")?,
        ),
        2 => ExportNode::Lit(Literal::Str(
            exprs
                .intern_text(format!("text {seed}").into())
                .ok_or("text")?,
        )),
        _ => ExportNode::Lit(Literal::Bytes(
            exprs
                .intern_text(format!("{seed:04x}").into())
                .ok_or("bytes")?,
        )),
    })
}

fn payload(exprs: &ExprArena, node: ExportNode) -> Option<Payload> {
    match node {
        ExportNode::Const(_, id) => exprs.get_levels(id).map(|ids| Payload::Levels(ids.into())),
        ExportNode::Lit(Literal::Nat(id)) => exprs.get_nat_lit(id).cloned().map(Payload::Nat),
        ExportNode::Lit(Literal::Str(id) | Literal::Bytes(id)) => {
            exprs.get_str_lit(id).map(|text| Payload::Text(text.into()))
        }
        _ => None,
    }
}

fn decoded(exprs: &mut ExprArena, id: ExportId) -> Option<Payload> {
    let term = exprs.resolve_export(id)?;
    let node = match exprs.get(term)? {
        Expr::Const { name, levels } => ExportNode::Const(name, levels),
        Expr::Lit(literal) => ExportNode::Lit(literal),
        _ => return None,
    };
    payload(exprs, node)
}

#[test]
fn rollback_never_changes_an_export_payload() -> Result<()> {
    let mut rng = Rng(89);
    let [mut scoped, mut dangling, mut stale, mut closed, mut kept] = [0_u32; 5];
    for round in 0..ROUNDS {
        let mut exprs = ExprArena::new();
        let mut records: Vec<(ExportId, ExportNode, Payload)> = Vec::new();
        let mut minted: Vec<ExportNode> = Vec::new();
        let mut marks = Vec::new();
        let mut open = None;
        for _ in 0..60 {
            match rng.below(8) {
                0 if open.is_none() => {
                    let mark = exprs.open_scope();
                    marks.push(mark);
                    open = Some((mark, exprs.export_len()));
                }
                1 | 2 => {
                    let Some((mark, exports)) = open else {
                        continue;
                    };
                    assert_eq!(exprs.export_len(), exports, "round={round}");
                    let used = if rng.below(3) == 0 {
                        *marks.get(rng.below(marks.len())).ok_or("mark")?
                    } else {
                        mark
                    };
                    let current = used == mark;
                    let accepted = exprs.close_scope(used).is_some();
                    assert_eq!(accepted, current, "round={round}");
                    if accepted {
                        open = None;
                        closed = closed.saturating_add(1);
                    } else {
                        stale = stale.saturating_add(1);
                    }
                }
                3 | 4 => minted.push(mint(&mut exprs, &mut rng)?),
                _ => {
                    let Some(&node) = minted.get(rng.below(minted.len().max(1))) else {
                        continue;
                    };
                    let live = payload(&exprs, node);
                    let pushed = exprs.push_export(node);
                    if open.is_some() {
                        assert_eq!(pushed, None, "round={round} accepted in a scope");
                        scoped = scoped.saturating_add(1);
                    } else if let Some(live) = live {
                        records.push((pushed.ok_or("refused a live payload")?, node, live));
                        kept = kept.saturating_add(1);
                    } else {
                        assert_eq!(pushed, None, "round={round} accepted a dangling id");
                        dangling = dangling.saturating_add(1);
                    }
                }
            }
            for (_, node, expected) in &records {
                assert_eq!(
                    payload(&exprs, *node).as_ref(),
                    Some(expected),
                    "round={round}"
                );
            }
        }
        for (id, _, expected) in records {
            assert_eq!(decoded(&mut exprs, id), Some(expected), "round={round}");
        }
    }
    let seen = [scoped, dangling, stale, closed, kept];
    assert!(seen.iter().all(|&count| count > 100), "{seen:?}");
    Ok(())
}

#[test]
fn foreign_marks_are_refused_without_touching_the_arena() -> Result<()> {
    let mut rng = Rng(97);
    for round in 0..ROUNDS {
        let seed = u64::try_from(rng.below(1_000))?;
        let (mut victim, mut other) = (ExprArena::new(), ExprArena::new());
        let literal = victim.intern_nat(Nat::from_u64(seed)).ok_or("literal")?;
        let node = ExportNode::Lit(literal);
        let export = victim.push_export(node).ok_or("literal export")?;
        other
            .push_export(ExportNode::BVar(0))
            .ok_or("bvar export")?;
        assert_eq!((victim.len(), other.len()), (0, 0));
        assert_eq!(victim.export_len(), other.export_len());
        let mut twin = victim.clone();
        let own = victim.open_scope();
        let extra = u64::try_from(rng.below(4))?;
        for step in 0..extra {
            let value = seed.saturating_add(2_000).saturating_add(step);
            victim
                .nat_lit(Nat::from_u64(value))
                .ok_or("session literal")?;
        }
        let before = format!("{victim:?}");
        for foreign in [other.open_scope(), twin.open_scope()] {
            assert_eq!(victim.close_scope(foreign), None, "round={round}");
            assert_eq!(format!("{victim:?}"), before, "round={round}");
        }
        victim.close_scope(own).ok_or("own mark")?;
        assert_eq!(victim.close_scope(own), None, "round={round}");
        let fresh = victim.intern_nat(Nat::from_u64(seed.saturating_add(1)));
        assert_ne!(fresh.ok_or("fresh literal")?, literal, "round={round}");
        let expected = Payload::Nat(Nat::from_u64(seed));
        assert_eq!(payload(&victim, node).as_ref(), Some(&expected));
        assert_eq!(
            decoded(&mut victim, export),
            Some(expected),
            "round={round}"
        );
    }
    Ok(())
}

fn assert_deduplicated(exprs: &mut ExprArena, label: &str) -> Result<()> {
    let count = exprs.len();
    for at in 0..count {
        let id = ExprId(u32::try_from(at)?);
        let again = match exprs.get(id).ok_or("node")? {
            Expr::App { fn_expr, arg_expr } => exprs.app(fn_expr, arg_expr),
            Expr::BVar(index) => exprs.bvar(index),
            Expr::Lit(Literal::Nat(nat)) => {
                let value = exprs.get_nat_lit(nat).cloned().ok_or("nat")?;
                exprs.nat_lit(value)
            }
            other => return Err(format!("unexpected node {other:?}").into()),
        };
        assert_eq!(again, Some(id), "{label}");
    }
    assert_eq!(exprs.len(), count, "{label}");
    Ok(())
}

fn allocate(exprs: &mut ExprArena, from: u64, count: u64) -> Result<()> {
    for value in from..from.saturating_add(count) {
        let own = exprs.nat_lit(Nat::from_u64(value)).ok_or("own literal")?;
        exprs.app(own, own).ok_or("own node")?;
    }
    Ok(())
}

fn assert_usable(exprs: &mut ExprArena, exports: &[ExportId], seed: u64) -> Result<()> {
    assert_deduplicated(exprs, "after refusal")?;
    let fresh = exprs
        .intern_nat(Nat::from_u64(seed.saturating_add(9_000)))
        .ok_or("fresh literal")?;
    let added = exprs
        .push_export(ExportNode::Lit(fresh))
        .ok_or("export refused after clone")?;
    let nodes: Vec<_> = (0..).map_while(|id| exprs.get(ExprId(id))).collect();
    let mark = exprs.open_scope();
    allocate(exprs, seed.saturating_add(6_000), 40)?;
    assert_eq!(exprs.push_export(ExportNode::BVar(0)), None);
    assert_deduplicated(exprs, "own scope")?;
    exprs.close_scope(mark).ok_or("own scope mark")?;
    assert_eq!(exprs.close_scope(mark), None);
    let kept: Vec<_> = (0..).map_while(|id| exprs.get(ExprId(id))).collect();
    assert_eq!(kept, nodes);
    assert_deduplicated(exprs, "after own scope")?;
    allocate(exprs, seed.saturating_add(8_000), 40)?;
    assert_deduplicated(exprs, "after growth")?;
    for (&export, value) in exports.iter().zip([seed, seed.saturating_add(1_000)]) {
        let expected = Payload::Nat(Nat::from_u64(value));
        assert_eq!(decoded(exprs, export), Some(expected));
    }
    let expected = Payload::Nat(Nat::from_u64(seed.saturating_add(9_000)));
    assert_eq!(decoded(exprs, added), Some(expected));
    assert_deduplicated(exprs, "after decoding")
}

#[test]
fn clones_never_accept_a_mark_from_their_original() -> Result<()> {
    let mut rng = Rng(101);
    for round in 0..ROUNDS {
        let seed = u64::try_from(rng.below(1_000))?;
        let mut original = ExprArena::new();
        let literal = original.intern_nat(Nat::from_u64(seed)).ok_or("literal")?;
        let node = ExportNode::Lit(literal);
        let export = original.push_export(node).ok_or("export")?;
        let second = Nat::from_u64(seed.saturating_add(1_000));
        let second = original.intern_nat(second).ok_or("second literal")?;
        let second = original.push_export(ExportNode::Lit(second));
        let exports = [export, second.ok_or("second export")?];
        allocate(&mut original, seed.saturating_add(3_000), 3)?;
        let mut early = original.clone();
        let mark = original.open_scope();
        let shared = u64::try_from(rng.below(20))?;
        allocate(&mut original, seed.saturating_add(2_000), shared)?;
        if rng.below(2) == 0 {
            original.resolve_export(export).ok_or("session decode")?;
        }
        let mut replaced = ExprArena::new();
        let replaced_mark = replaced.open_scope();
        replaced.clone_from(&original);
        let mut late = original.clone();
        let mut nested = late.clone();
        let mut after = original.clone();
        let after_mark = after.open_scope();
        original.close_scope(mark).ok_or("original mark")?;
        let mut closed = original.clone();
        let clones = [
            &mut early,
            &mut replaced,
            &mut late,
            &mut nested,
            &mut after,
            &mut closed,
        ];
        for clone in clones {
            for step in 0..u64::try_from(rng.below(4))? {
                let value = Nat::from_u64(seed.saturating_add(4_000).saturating_add(step));
                let own = clone.nat_lit(value).ok_or("own literal")?;
                clone.app(own, own).ok_or("own node")?;
                clone.app(ExprId(0), own).ok_or("shared child")?;
                clone.intern_levels(&[LevelId(u32::try_from(step)?)]);
                clone.intern_text(format!("own {step}").into());
            }
            let before = format!("{clone:?}");
            for foreign in [mark, replaced_mark] {
                assert_eq!(clone.close_scope(foreign), None, "round={round}");
                assert_eq!(format!("{clone:?}"), before, "round={round}");
            }
            let expected = Payload::Nat(Nat::from_u64(seed));
            assert_eq!(payload(clone, node), Some(expected), "round={round}");
        }
        after.close_scope(after_mark).ok_or("own mark")?;
        for clone in [
            &mut early,
            &mut replaced,
            &mut late,
            &mut nested,
            &mut after,
            &mut closed,
        ] {
            assert_usable(clone, &exports, seed)?;
        }
    }
    Ok(())
}
