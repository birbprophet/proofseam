#![forbid(unsafe_code)]

use std::io::{self, Write};
use std::process::{Command, Stdio};

const STREAM: &str = r#"{"in":1,"str":{"pre":0,"str":"warm"}}
{"in":2,"str":{"pre":0,"str":"next"}}
{"il":1,"succ":0}
{"ie":0,"sort":0}
{"ie":1,"sort":1}
{"ie":2,"bvar":0}
{"ie":3,"lam":{"name":0,"type":1,"body":2,"binderInfo":"default"}}
{"ie":4,"app":{"fn":3,"arg":0}}
{"ie":5,"app":{"fn":3,"arg":4}}
{"ie":6,"app":{"fn":3,"arg":5}}
{"def":{"name":1,"levelParams":[],"type":1,"value":5,"hints":"abbrev","safety":"safe","all":[1]}}
{"def":{"name":2,"levelParams":[],"type":1,"value":6,"hints":"abbrev","safety":"safe","all":[2]}}
"#;

fn run([steps, nodes, depth]: [u32; 3], stream: &str) -> io::Result<Option<String>> {
    let mut child = Command::new(env!("CARGO_BIN_EXE_proofseam-kcheck"))
        .args(["--jobs=1", "--strict-axioms"])
        .arg(format!("--max-steps={steps}"))
        .arg(format!("--max-nodes={nodes}"))
        .arg(format!("--max-depth={depth}"))
        .arg("-")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()?;
    child
        .stdin
        .take()
        .ok_or_else(|| io::Error::other("missing input pipe"))?
        .write_all(stream.as_bytes())?;
    let output = child.wait_with_output()?;
    if output.status.success() {
        assert!(String::from_utf8_lossy(&output.stdout).contains("decls=2 axioms=0 defs=2"));
        Ok(None)
    } else {
        assert_eq!(output.status.code(), Some(1));
        Ok(Some(String::from_utf8_lossy(&output.stderr).into_owned()))
    }
}

#[test]
fn fresh_cli_sessions_accept_at_and_above_each_cliff_only_for_valid_input() -> io::Result<()> {
    let meta = include_str!("../vectors/families/part-01.ndjson")
        .lines()
        .next()
        .ok_or_else(|| io::Error::other("missing metadata"))?;
    let valid = format!("{meta}\n{STREAM}");
    let tampered = valid.replace(r#""type":1,"value":6"#, r#""type":0,"value":6"#);
    let generous = [128, 64, 32];
    let mut tight = generous;
    for (axis, reason) in [
        &["step limit exceeded"][..],
        &["external id limit exceeded", "declaration limit exceeded"],
        &["depth limit exceeded"],
    ]
    .iter()
    .enumerate()
    {
        let probe = |cap| -> io::Result<bool> {
            let mut limits = generous;
            *limits
                .get_mut(axis)
                .ok_or_else(|| io::Error::other("axis"))? = cap;
            if let Some(message) = run(limits, &valid)? {
                assert!(
                    reason.iter().any(|kind| message.contains(kind)),
                    "{limits:?} {message}"
                );
                return Ok(false);
            }
            Ok(true)
        };
        let exact = tight
            .get_mut(axis)
            .ok_or_else(|| io::Error::other("axis"))?;
        let (mut lo, mut hi) = (2_u32, *exact);
        while lo < hi {
            let mid = lo.midpoint(hi);
            if probe(mid)? {
                hi = mid;
            } else {
                lo = mid.saturating_add(1);
            }
        }
        assert!(probe(lo)? && !probe(lo.saturating_sub(1))?);
        *exact = lo;
    }
    for limits in [tight, tight.map(|cap| cap.saturating_add(1)), generous] {
        assert_eq!(run(limits, &valid)?, None);
        let rejection = run(limits, &tampered)?;
        assert!(
            rejection
                .as_deref()
                .is_some_and(|s| s.contains("type mismatch")),
            "{limits:?} {rejection:?}"
        );
    }
    Ok(())
}
