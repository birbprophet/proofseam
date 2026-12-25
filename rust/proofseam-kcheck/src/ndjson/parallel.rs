use std::io::{self, Read};

use proofseam_kcheck_core::limits::Limits;
use proofseam_kcheck_core::nbe::Switches;
use proofseam_kcheck_core::policy::AxiomPolicy;

use super::store::Shared;
use super::tests::META;
use super::{
    CheckError, CheckErrorKind, Pool, StreamState, StreamSummary, check_ndjson_stream, read_stream,
};
use crate::json::model::Generator;

const JOBS: [usize; 4] = [1, 2, 3, 8];
const FIXTURES: [&str; 6] = [
    include_str!("../../tests/families.ndjson"),
    include_str!("../../tests/flags320.ndjson"),
    include_str!("../../tests/nested320.ndjson"),
    include_str!("../../tests/scaling.ndjson"),
    include_str!("../../tests/forged-choices320.ndjson"),
    include_str!("../../tests/forged-levels.ndjson"),
];

fn check(text: &str, limits: Limits, pool: Pool) -> Result<StreamSummary, CheckError> {
    let policy = AxiomPolicy::custom(["P", "base"].map(String::from));
    let store = Shared::new(limits, limits.max_nodes, Switches::ALL, pool);
    let mut state = StreamState::new(store, policy, limits, limits.max_nodes, false);
    read_stream(text.as_bytes(), &mut state, pool)?;
    state.finish()
}

fn pool(jobs: usize, items: usize) -> Pool {
    Pool {
        items,
        readers: jobs,
        block: 211,
        ..Pool::new(jobs, 8 << 20)
    }
}

fn claims(generator: &mut Generator, count: usize) -> (String, Option<(usize, CheckErrorKind)>) {
    let mut lines = vec![META.to_string()];
    let names = ["P".into(), "base".into()].into_iter();
    let names = names.chain((0..count).map(|at| format!("c{at}")));
    for (id, name) in (1..).zip(names) {
        lines.push(format!(r#"{{"in":{id},"str":{{"pre":0,"str":"{name}"}}}}"#));
    }
    lines.push(r#"{"ie":0,"sort":0}"#.into());
    for at in 1..=count.saturating_add(2) {
        lines.push(format!(r#"{{"const":{{"name":{at},"us":[]}},"ie":{at}}}"#));
    }
    for (name, ty) in [(1, 0), (2, 1)] {
        lines.push(format!(
            r#"{{"axiom":{{"isUnsafe":false,"levelParams":[],"name":{name},"type":{ty}}}}}"#
        ));
    }
    let mut first = None;
    for at in 0..count {
        let name = at.saturating_add(3);
        let near = generator.below(at.saturating_add(1)).saturating_add(2);
        let far = generator
            .below(count.saturating_sub(at))
            .saturating_add(name);
        let thm = |name: usize, value: usize| {
            format!(
                r#"{{"thm":{{"all":[{name}],"levelParams":[],"name":{name},"type":1,"value":{value}}}}}"#
            )
        };
        let (line, fault) = match generator.below(40) {
            0..3 => (thm(name, far), Some(CheckErrorKind::TypeCheck)),
            3 => (thm(name, 0), Some(CheckErrorKind::TypeCheck)),
            4 => (thm(near, 2), Some(CheckErrorKind::Duplicate)),
            5 => (r#"{"ie":7}"#.into(), Some(CheckErrorKind::Parse)),
            6 => (
                format!(
                    r#"{{"axiom":{{"isUnsafe":false,"levelParams":[],"name":{name},"type":1}}}}"#
                ),
                Some(CheckErrorKind::Policy(format!("c{at}"))),
            ),
            7..20 => (
                format!(
                    r#"{{"def":{{"all":[{name}],"hints":"abbrev","levelParams":[],"name":{name},"safety":"safe","type":1,"value":{near}}}}}"#
                ),
                None,
            ),
            _ => (thm(name, near), None),
        };
        lines.push(line);
        if let (None, Some(kind)) = (&first, fault) {
            first = Some((lines.len(), kind));
        }
    }
    (lines.join("\n"), first)
}

#[test]
fn the_first_fault_decides_and_no_claim_sees_itself_or_a_later_one() {
    let mut generator = Generator(302);
    let (mut accepted, mut refused) = (0_usize, 0_usize);
    for _ in 0..600 {
        let count = generator.below(24).saturating_add(1);
        let (text, wanted) = claims(&mut generator, count);
        let items = generator.below(4).saturating_add(1);
        let found = JOBS.map(|jobs| check(&text, Limits::DEFAULT, pool(jobs, items)));
        let [alone, ..] = &found;
        for other in &found {
            assert_eq!(alone, other, "{text}");
        }
        let kind = alone.as_ref().err().map(|err| (err.line, err.kind.clone()));
        assert_eq!(kind, wanted, "{text}");
        let slot = if wanted.is_some() {
            &mut refused
        } else {
            &mut accepted
        };
        *slot = slot.saturating_add(1);
    }
    assert!(accepted > 100 && refused > 200, "{accepted} {refused}");
}

#[test]
fn every_step_budget_gives_one_verdict_whatever_the_number_of_jobs() {
    let mut generator = Generator(28);
    let mut limited = 0_usize;
    for text in FIXTURES {
        for _ in 0..40 {
            let budget = 1_usize << generator.below(14);
            let budget = generator.below(budget).saturating_add(1);
            let limits = Limits {
                max_steps: u64::try_from(budget).unwrap_or(1),
                ..Limits::DEFAULT
            };
            let items = generator.below(5).saturating_add(1);
            let alone = check(text, limits, pool(1, items));
            for jobs in JOBS {
                assert_eq!(check(text, limits, pool(jobs, items)), alone, "{budget}");
            }
            if alone.is_err_and(|err| err.kind == CheckErrorKind::Limit) {
                limited = limited.saturating_add(1);
            }
        }
    }
    assert!(limited > 40, "{limited}");
}

#[test]
fn a_limit_met_both_in_a_check_and_while_certifying_names_the_line() {
    let [_, _, _, scaling, ..] = FIXTURES;
    let mut lines: Vec<_> = scaling.lines().take(58).map(String::from).collect();
    lines.push(r#"{"ie":48,"lam":{"name":0,"type":36,"body":3,"binderInfo":"default"}}"#.into());
    let mut value = 47;
    for id in 49..349 {
        lines.push(format!(r#"{{"ie":{id},"app":{{"fn":48,"arg":{value}}}}}"#));
        value = id;
    }
    lines.push(format!(
        r#"{{"def":{{"name":6,"levelParams":[],"type":36,"value":{value},"hints":"abbrev","safety":"safe","all":[6]}}}}"#
    ));
    let text = lines.join("\n");
    let mut limited = 0_usize;
    for max_steps in (200..4_000).step_by(25) {
        let limits = Limits {
            max_steps,
            ..Limits::DEFAULT
        };
        let found = JOBS.map(|jobs| check(&text, limits, pool(jobs, 2)));
        let [alone, ..] = &found;
        for other in &found {
            assert_eq!(alone, other, "{max_steps}");
        }
        if let Err(err) = alone {
            assert_eq!((err.line, &err.kind), (lines.len(), &CheckErrorKind::Limit));
            limited = limited.saturating_add(1);
        }
    }
    assert!(limited > 40 && limited < 150, "{limited}");
}

struct Broken<'a> {
    text: &'a [u8],
    fails: bool,
}

impl Read for Broken<'_> {
    fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
        match self.text.read(buf) {
            Ok(0) if self.fails => Err(io::Error::other("reader failed")),
            other => other,
        }
    }
}

#[test]
fn a_failed_or_truncated_read_gives_one_verdict_and_a_failed_one_never_accepts() {
    let mut generator = Generator(41);
    for round in 0..900 {
        let text = FIXTURES.get(round % FIXTURES.len()).copied().unwrap_or("");
        let end = generator.below(text.len().saturating_add(1));
        let cut = text.as_bytes().get(..end).unwrap_or_default();
        let block = generator.below(3_000).saturating_add(1);
        for fails in [false, true] {
            let found = JOBS.map(|jobs| {
                let pool = Pool {
                    block,
                    ..pool(jobs, 2)
                };
                let reader = Broken { text: cut, fails };
                let policy = AxiomPolicy::custom(["P", "base"].map(String::from));
                let limits = Limits::DEFAULT;
                check_ndjson_stream(reader, policy, limits, limits.max_nodes, false, pool)
            });
            let [alone, ..] = &found;
            assert!(!fails || alone.is_err(), "{end}");
            for other in &found {
                assert_eq!(alone, other, "{end} {block}");
            }
        }
    }
}
