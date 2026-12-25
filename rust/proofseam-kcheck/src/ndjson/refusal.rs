use proofseam_kcheck_core::limits::Limits;
use proofseam_kcheck_core::policy::AxiomPolicy;

use super::tests::{META, NODES};
use super::{
    CheckError, CheckErrorKind, MAX_EXPLAINED, StreamSummary, check_ndjson_stream, explain_refusal,
};

const FAULTS: [(&str, Option<CheckErrorKind>); 5] = [
    ("", None),
    (
        r#"{"thm":{"all":[1],"levelParams":[],"name":1,"type":0,"value":0}}"#,
        Some(CheckErrorKind::TypeCheck),
    ),
    (
        r#"{"def":{"all":[2],"hints":"opaque","levelParams":[],"name":2,"safety":"safe","type":1,"value":0}}"#,
        Some(CheckErrorKind::Duplicate),
    ),
    (r#"{"ie":7}"#, Some(CheckErrorKind::Parse)),
    ("\u{1}", Some(CheckErrorKind::Parse)),
];

fn stream(exporter: &str, axioms: usize, fault: &str) -> String {
    let mut lines = vec![META.replace("lean4export", exporter)];
    lines.push(r#"{"in":1,"str":{"pre":0,"str":"claim"}}"#.into());
    lines.push(r#"{"in":2,"str":{"pre":0,"str":"known"}}"#.into());
    for (at, id) in (0..axioms).zip(3..) {
        lines.push(format!(
            r#"{{"in":{id},"str":{{"pre":0,"str":"assumed{at}"}}}}"#
        ));
    }
    lines.push(r#"{"il":1,"succ":0}"#.into());
    lines.push(r#"{"ie":0,"sort":0}"#.into());
    lines.push(r#"{"ie":1,"sort":1}"#.into());
    let (known, _) = &FAULTS[2];
    lines.push((*known).into());
    for id in (3_usize..).take(axioms) {
        lines.push(format!(
            r#"{{"axiom":{{"isUnsafe":false,"levelParams":[],"name":{id},"type":0}}}}"#
        ));
    }
    lines.push(fault.into());
    lines.join("\n")
}

fn check(text: &str, policy: AxiomPolicy) -> Result<StreamSummary, CheckError> {
    check_ndjson_stream(text.as_bytes(), policy, Limits::DEFAULT, NODES, false)
}

#[test]
fn a_refused_stream_is_never_accepted_and_only_its_own_faults_are_reported() {
    for (fault, kind) in FAULTS {
        for exporter in ["lean4export", "someone-else"] {
            for axioms in 0..=MAX_EXPLAINED {
                for allowed in 0..=axioms {
                    let names = |count| (0..count).map(|at| format!("assumed{at}"));
                    let policy = AxiomPolicy::custom(names(allowed));
                    let text = stream(exporter, axioms, fault);
                    let trusted = check(
                        &stream("lean4export", axioms, fault),
                        AxiomPolicy::custom(names(axioms)),
                    );
                    assert_eq!(trusted.as_ref().err().map(|err| err.kind.clone()), kind);
                    let plain = check(&text, policy.clone());
                    let found = plain.clone().map_err(|refusal| {
                        explain_refusal(refusal, policy, Limits::DEFAULT, NODES, || {
                            Some(text.as_bytes())
                        })
                    });
                    assert_eq!(found.is_ok(), plain.is_ok());
                    let refusals = axioms
                        .abs_diff(allowed)
                        .saturating_add(usize::from(exporter != "lean4export"));
                    let judged = matches!(
                        kind,
                        Some(CheckErrorKind::TypeCheck | CheckErrorKind::Duplicate)
                    );
                    let wanted = if refusals == 0 || judged && refusals < MAX_EXPLAINED {
                        trusted
                    } else {
                        plain
                    };
                    assert_eq!(found, wanted, "{exporter} {axioms} {allowed} {fault}");
                }
            }
        }
    }
}
