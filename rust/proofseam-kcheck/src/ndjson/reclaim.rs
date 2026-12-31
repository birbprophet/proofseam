use proofseam_kcheck_core::limits::Limits;
use proofseam_kcheck_core::nbe::Switches;
use proofseam_kcheck_core::policy::AxiomPolicy;

use super::store::Shared;
use super::vectors::{FIXTURES, FORGED};
use super::{CheckError, CheckErrorKind, Pool, StreamState, StreamSummary, read_stream};
use crate::json::model::Generator;

const JOBS: [usize; 3] = [1, 2, 8];
const WINDOWS: [usize; 3] = [64, 150, 700];

type Verdict = Result<StreamSummary, CheckError>;

fn check(text: &str, limits: Limits, jobs: usize, window: Option<usize>) -> (Verdict, usize) {
    let pool = Pool {
        items: 3,
        readers: jobs,
        block: 911,
        window,
        ..Pool::new(jobs, 8 << 20)
    };
    let policy = AxiomPolicy::custom(["P", "base", "Q"].map(String::from));
    let store = Shared::new(limits, limits.max_nodes, Switches::ALL, pool);
    let mut state = StreamState::new(store, policy, limits, limits.max_nodes, false);
    let read = read_stream(text.as_bytes(), &mut state, pool);
    let reclaimed = state.store.reclaimed();
    (read.and_then(|()| state.finish()), reclaimed)
}

struct Stream {
    lines: Vec<String>,
    next: usize,
}

impl Stream {
    fn term(&mut self, body: &str) -> usize {
        let id = self.next;
        self.lines.push(format!(r#"{{"ie":{id},{body}}}"#));
        self.next = id.saturating_add(1);
        id
    }

    fn app(&mut self, function: usize, arg: usize) -> usize {
        self.term(&format!(r#""app":{{"arg":{arg},"fn":{function}}}"#))
    }

    fn lam(&mut self, ty: usize, body: usize) -> usize {
        self.term(&format!(
            r#""lam":{{"binderInfo":"default","body":{body},"name":0,"type":{ty}}}"#
        ))
    }

    fn constant(&mut self, name: usize) -> usize {
        self.term(&format!(r#""const":{{"name":{name},"us":[]}}"#))
    }

    fn theorem(&mut self, name: usize, ty: usize, value: usize) {
        self.lines.push(format!(
            r#"{{"thm":{{"all":[{name}],"levelParams":[],"name":{name},"type":{ty},"value":{value}}}}}"#
        ));
    }

    fn definition(&mut self, name: usize, ty: usize, value: usize) {
        self.lines.push(format!(
            r#"{{"def":{{"all":[{name}],"hints":"abbrev","levelParams":[],"name":{name},"safety":"safe","type":{ty},"value":{value}}}}}"#
        ));
    }
}

fn pick(generator: &mut Generator, list: &[usize]) -> usize {
    let len = list.len();
    let back = match generator.below(3) {
        0 => len,
        _ => len.min(6),
    };
    let at = len.saturating_sub(generator.below(back)).saturating_sub(1);
    list.get(at).copied().unwrap_or(0)
}

fn stream(generator: &mut Generator, version: &str, faulty: bool) -> String {
    let meta = format!(
        r#"{{"meta":{{"exporter":{{"name":"lean4export","version":"{version}"}},"format":{{"version":"{version}"}},"lean":{{"version":"4","githash":"0"}}}}}}"#
    );
    let mut made = Stream {
        lines: vec![meta],
        next: 0,
    };
    let claims = generator.below(60).saturating_add(20);
    let names = ["P", "base"].map(String::from).into_iter();
    let names = names.chain((0..claims).map(|at| format!("c{at}")));
    for (id, name) in (1_usize..).zip(names) {
        let line = format!(r#"{{"in":{id},"str":{{"pre":0,"str":"{name}"}}}}"#);
        made.lines.push(line);
    }
    let prop = made.term(r#""sort":0"#);
    let p = made.constant(1);
    for (name, ty) in [(1, prop), (2, p)] {
        made.lines.push(format!(
            r#"{{"axiom":{{"isUnsafe":false,"levelParams":[],"name":{name},"type":{ty}}}}}"#
        ));
    }
    let own = made.term(r#""bvar":0"#);
    let wrap = made.lam(prop, own);
    let (mut types, mut proofs) = (vec![p], vec![made.constant(2)]);
    let broken = if faulty {
        generator.below(claims)
    } else {
        claims
    };
    for at in 0..claims {
        let name = at.saturating_add(3);
        for _ in 0..generator.below(9) {
            let ty = pick(generator, &types);
            let (left, right) = (pick(generator, &proofs), pick(generator, &proofs));
            let inner = made.lam(ty, left);
            let keep = made.lam(ty, own);
            let first = made.app(keep, right);
            proofs.push(first);
            proofs.push(made.app(inner, first));
            types.push(made.app(wrap, ty));
        }
        let (ty, value) = (pick(generator, &types), pick(generator, &proofs));
        let value = if at == broken {
            let wrong = [prop, ty, wrap, inner_of(&mut made, name)];
            wrong.get(generator.below(4)).copied().unwrap_or(prop)
        } else {
            value
        };
        if generator.below(4) == 0 {
            made.definition(name, ty, value);
        } else {
            made.theorem(name, ty, value);
        }
        proofs.push(made.constant(name));
    }
    made.lines.join("\n")
}

fn inner_of(made: &mut Stream, name: usize) -> usize {
    let later = made.constant(name);
    made.app(later, later)
}

fn place(verdict: &Verdict) -> Option<(usize, CheckErrorKind)> {
    let refused = verdict.as_ref().err();
    refused.map(|err| (err.line, err.kind.clone()))
}

#[test]
fn reclaiming_never_changes_a_verdict_or_where_it_falls() {
    let mut generator = Generator(484);
    let (mut accepted, mut refused, mut reclaimed) = (0_usize, 0_usize, 0_usize);
    for round in 0..72 {
        let version = if round % 4 == 0 { "3.1.0" } else { "3.2.0" };
        let text = stream(&mut generator, version, round % 3 == 0);
        let (whole, untouched) = check(&text, Limits::DEFAULT, 1, None);
        assert_eq!(untouched, 0);
        for window in WINDOWS {
            let (alone, items) = check(&text, Limits::DEFAULT, 1, Some(window));
            assert_eq!(place(&alone), place(&whole), "{text}");
            assert_eq!(alone.as_ref().ok(), whole.as_ref().ok(), "{text}");
            for jobs in JOBS {
                let found = check(&text, Limits::DEFAULT, jobs, Some(window));
                assert_eq!(found, (alone.clone(), items), "{jobs} {text}");
            }
            reclaimed = reclaimed.saturating_add(items);
        }
        let slot = if whole.is_ok() {
            &mut accepted
        } else {
            &mut refused
        };
        *slot = slot.saturating_add(1);
    }
    assert!(accepted > 35 && refused > 15, "{accepted} {refused}");
    assert!(reclaimed > 2_000, "{reclaimed}");
}

#[test]
fn a_reclaiming_check_spends_the_same_steps_at_every_number_of_jobs() {
    let mut generator = Generator(359);
    let (mut limited, mut reclaimed) = (0_usize, 0_usize);
    for _ in 0..30 {
        let text = stream(&mut generator, "3.2.0", false);
        for _ in 0..6 {
            let limits = Limits {
                max_steps: u64::try_from(generator.below(400)).unwrap_or(0) + 1,
                ..Limits::DEFAULT
            };
            let (alone, items) = check(&text, limits, 1, Some(64));
            for jobs in JOBS {
                let found = check(&text, limits, jobs, Some(64));
                assert_eq!(found, (alone.clone(), items), "{} {jobs}", limits.max_steps);
            }
            reclaimed = reclaimed.saturating_add(items);
            limited = limited.saturating_add(usize::from(
                alone.is_err_and(|err| err.kind == CheckErrorKind::Limit),
            ));
        }
    }
    assert!(limited > 40 && reclaimed > 600, "{limited} {reclaimed}");
}

#[test]
fn every_fixture_keeps_its_verdict_when_reclaimed() {
    let mut reclaimed = 0_usize;
    for text in FIXTURES.into_iter().chain(FORGED) {
        let (whole, _) = check(text, Limits::DEFAULT, 1, None);
        for jobs in JOBS {
            let (found, items) = check(text, Limits::DEFAULT, jobs, Some(64));
            assert_eq!(place(&found), place(&whole));
            assert_eq!(found.ok(), whole.clone().ok());
            reclaimed = reclaimed.saturating_add(items);
        }
    }
    assert!(reclaimed > 100, "{reclaimed}");
}
