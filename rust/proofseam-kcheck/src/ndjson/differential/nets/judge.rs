use std::panic::{AssertUnwindSafe, catch_unwind};

use super::super::super::tests::META;
use super::super::super::{CheckError, CheckErrorKind, Pool};
use super::super::{ALL, KEPT_ARENAS, Result, Verdict, current, pooled, stricter};

const NAMELESS: &str = "declaration name must not be empty";
const NATLESS: &str = "unknown constant: Nat";
const EMPTY_PARAM: &str = "empty universe parameter in declaration ";
const DUP_DECL: &str = "duplicate declaration: ";
const DUP_PARAM: &str = "duplicate universe parameter ";
const INVALID_EXPR: &str = "invalid expression id";
const INVALID_INDUCTIVE: &str = "invalid inductive block: ";
const INTRA_BLOCK_DUP: &str = "invalid inductive block: duplicate declaration";

fn spaced(bytes: &[u8]) -> Vec<u8> {
    let mut lines = Vec::with_capacity(bytes.len().saturating_mul(2));
    for line in bytes.split_inclusive(|&byte| byte == b'\n') {
        lines.push(b' ');
        lines.extend_from_slice(line);
    }
    lines
}

fn pinned_reject_pair(one: &CheckError, two: &CheckError) -> bool {
    if one.kind == CheckErrorKind::Parse && one.message == NAMELESS && one.line <= two.line {
        return true;
    }
    if one.line != two.line {
        return false;
    }
    match (&one.kind, &two.kind) {
        (CheckErrorKind::Duplicate, CheckErrorKind::Policy(name)) => {
            one.message.strip_prefix(DUP_DECL) == Some(name.as_str())
                || one
                    .message
                    .split_once(" in declaration ")
                    .is_some_and(|(head, decl)| head.starts_with(DUP_PARAM) && decl == name)
        }
        (CheckErrorKind::Parse, CheckErrorKind::TypeCheck) => {
            one.message.starts_with(EMPTY_PARAM) && two.message == INVALID_EXPR
        }
        (CheckErrorKind::Parse, CheckErrorKind::Policy(name)) => {
            one.message.strip_prefix(EMPTY_PARAM) == Some(name.as_str())
        }
        (CheckErrorKind::Duplicate, CheckErrorKind::TypeCheck) => {
            (one.message.starts_with(DUP_DECL) || one.message.starts_with(DUP_PARAM))
                && two.message.starts_with(INVALID_INDUCTIVE)
        }
        (CheckErrorKind::TypeCheck, CheckErrorKind::Duplicate) => one.message == INTRA_BLOCK_DUP,
        _ => false,
    }
}

fn settled(first: &Verdict, shared: &Verdict, bytes: &[u8]) -> bool {
    match (first, shared) {
        (Verdict::Reject(one), Verdict::Reject(two)) => pinned_reject_pair(one, two),
        (Verdict::Accept(_), Verdict::Reject(error))
            if error.kind == CheckErrorKind::TypeCheck && error.message == NATLESS =>
        {
            !bytes.windows(5).any(|word| word == b"\"Nat\"")
        }
        _ => stricter(first, shared),
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Run {
    Shared,
    Parallel,
    Generic,
    Caches(u32),
    First,
}

impl Run {
    fn label(self) -> String {
        match self {
            Self::Shared => String::from("shared core"),
            Self::Parallel => String::from("parallel blocks"),
            Self::Generic => String::from("generic lane"),
            Self::Caches(mask) => format!("caches {mask:#x}"),
            Self::First => String::from("first core"),
        }
    }
}

fn judge_with(
    bytes: &[u8],
    masks: &[u32],
    execute: impl Fn(Run) -> Verdict,
) -> Result<Option<bool>> {
    let run = |which: Run| {
        catch_unwind(AssertUnwindSafe(|| execute(which)))
            .map_err(|_| format!("{} panicked", which.label()))
    };
    let shared = run(Run::Shared)?;
    let mut any_limit = matches!(shared, Verdict::Limit);
    let mut anchor = (Run::Shared, shared);
    let mut check = |which: Run| -> Result<()> {
        let other = run(which)?;
        if matches!(other, Verdict::Limit) {
            any_limit = true;
            return Ok(());
        }
        if matches!(anchor.1, Verdict::Limit) {
            anchor = (which, other);
            return Ok(());
        }
        if anchor.1.agrees(&other) {
            Ok(())
        } else {
            Err(format!(
                "{} gives {other:?}, {} gives {:?}",
                which.label(),
                anchor.0.label(),
                anchor.1
            ))
        }
    };
    check(Run::Parallel)?;
    check(Run::Generic)?;
    for &mask in masks {
        check(Run::Caches(mask))?;
    }
    let first = run(Run::First)?;
    if matches!(first, Verdict::Limit) {
        any_limit = true;
    } else if !settled(&first, &anchor.1, bytes) && !anchor.1.agrees(&first) {
        return Err(format!(
            "{} gives {first:?}, {} gives {:?}",
            Run::First.label(),
            anchor.0.label(),
            anchor.1
        ));
    }
    if any_limit {
        Ok(None)
    } else {
        Ok(Some(matches!(anchor.1, Verdict::Accept(_))))
    }
}

pub(super) fn judge(bytes: &[u8], masks: &[u32]) -> Result<Option<bool>> {
    let small = Pool {
        jobs: 4,
        readers: 4,
        block: 97,
        ..Pool::ALONE
    };
    judge_with(bytes, masks, |which| match which {
        Run::Shared => pooled(bytes, ALL, Pool::ALONE),
        Run::Parallel => pooled(bytes, ALL, small),
        Run::Generic => pooled(spaced(bytes), ALL, Pool::ALONE),
        Run::Caches(mask) => pooled(bytes, mask, Pool::ALONE),
        Run::First => current(bytes),
    })
}

#[test]
fn nameless_accept_split_and_unpinned_kind_mismatch_fail_closed() {
    let anon = [
        META,
        r#"{"il":1,"succ":0}"#,
        r#"{"ie":0,"sort":0}"#,
        r#"{"ie":1,"sort":1}"#,
        r#"{"def":{"all":[0],"hints":"abbrev","levelParams":[],"name":0,"safety":"safe","type":1,"value":0}}"#,
    ]
    .join("\n");
    let anon = format!("{anon}\n");
    assert!(matches!(
        pooled(&anon, ALL, Pool::ALONE),
        Verdict::Accept(_)
    ));
    assert!(matches!(
        current(&anon),
        Verdict::Reject(error) if error.kind == CheckErrorKind::Parse && error.message == NAMELESS
    ));
    assert!(judge(anon.as_bytes(), &[0]).is_err());

    let reject = |kind, line, message: &str| {
        Verdict::Reject(CheckError {
            kind,
            line,
            message: message.into(),
        })
    };
    let accepted = pooled(&anon, ALL, Pool::ALONE);
    assert!(!settled(
        &reject(CheckErrorKind::Parse, 5, NAMELESS),
        &accepted,
        b""
    ));
    assert!(!settled(
        &reject(CheckErrorKind::Parse, 5, "unexpected field"),
        &reject(CheckErrorKind::TypeCheck, 5, "type mismatch"),
        b""
    ));
    assert!(!settled(
        &reject(CheckErrorKind::TypeCheck, 5, "type mismatch"),
        &reject(CheckErrorKind::Policy("a".into()), 5, "disallowed axiom: a"),
        b""
    ));
    assert!(!settled(
        &accepted,
        &reject(CheckErrorKind::TypeCheck, 5, NATLESS),
        br#"{"str":"Nat"}"#
    ));
    assert!(settled(
        &reject(CheckErrorKind::Parse, 5, NAMELESS),
        &reject(CheckErrorKind::TypeCheck, 7, "type mismatch"),
        b""
    ));
    assert!(settled(
        &reject(CheckErrorKind::Duplicate, 5, "duplicate declaration: a"),
        &reject(CheckErrorKind::Policy("a".into()), 5, "disallowed axiom: a"),
        b""
    ));
    assert!(settled(
        &reject(
            CheckErrorKind::Parse,
            5,
            "empty universe parameter in declaration a"
        ),
        &reject(CheckErrorKind::TypeCheck, 5, INVALID_EXPR),
        b""
    ));
    assert!(settled(
        &reject(CheckErrorKind::Duplicate, 5, "duplicate declaration: a"),
        &reject(
            CheckErrorKind::TypeCheck,
            5,
            "invalid inductive block: incorrect recursor name"
        ),
        b""
    ));
}

#[test]
fn secondary_limit_returns_open_without_masking_mismatches() {
    let accepted = pooled(format!("{META}\n"), ALL, Pool::ALONE);
    assert!(matches!(accepted, Verdict::Accept(_)));
    let rejected = Verdict::Reject(CheckError {
        kind: CheckErrorKind::TypeCheck,
        line: 2,
        message: "type mismatch".into(),
    });
    let masks = [0, ALL & !KEPT_ARENAS];
    let runs = [
        Run::Shared,
        Run::Parallel,
        Run::Generic,
        Run::Caches(0),
        Run::Caches(ALL & !KEPT_ARENAS),
        Run::First,
    ];
    assert_eq!(
        judge_with(b"", &masks, |_| accepted.clone()),
        Ok(Some(true))
    );
    assert_eq!(
        judge_with(b"", &masks, |_| rejected.clone()),
        Ok(Some(false))
    );
    for limited in runs {
        for base in [&accepted, &rejected] {
            let found = judge_with(b"", &masks, |which| {
                if which == limited {
                    Verdict::Limit
                } else {
                    base.clone()
                }
            });
            assert_eq!(found, Ok(None), "{limited:?} {base:?}");
        }
        for mismatched in runs {
            if mismatched == limited {
                continue;
            }
            for (base, other) in [(&accepted, &rejected), (&rejected, &accepted)] {
                let found = judge_with(b"", &masks, |which| {
                    if which == limited {
                        Verdict::Limit
                    } else if which == mismatched {
                        other.clone()
                    } else {
                        base.clone()
                    }
                });
                assert!(
                    found.is_err(),
                    "{limited:?} masked mismatch on {mismatched:?}: {found:?}"
                );
            }
        }
    }
}
