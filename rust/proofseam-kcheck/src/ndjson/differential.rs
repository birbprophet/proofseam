mod arithmetic;
mod literals;
mod nets;
mod readers;
mod scoped;

use std::thread;

use proofseam_kcheck_core::limits::Limits;
use proofseam_kcheck_core::nat::Nat;
use proofseam_kcheck_core::nbe::Switches;
use proofseam_kcheck_core::policy::{AxiomPolicy, STANDARD_AXIOMS};

use super::store::{Shared, Store};
use super::tree::Tree;
use super::{CheckError, Pool, StreamState, StreamSummary, read_stream};

const ALL: u32 = u32::MAX;
const SWITCHES: u32 = 11;
const SHARED_LOCALS: u32 = 1 << 8;
const KEPT_ARENAS: u32 = 1 << 9;
const ASSUMED: [&str; 7] = ["A", "T", "R", "P", "l", "c", "k"];
const STACK: usize = 64 << 20;
const LIMITS: Limits = Limits {
    max_steps: 2_000_000,
    max_depth: 2_000,
    ..Limits::DEFAULT
};
const STRICTER: [&str; 2] = [
    "nested large-elimination flag",
    "nested impredicativity flag",
];

type Result<T> = std::result::Result<T, String>;

#[derive(Clone, Debug, Eq, PartialEq)]
enum Verdict {
    Accept(StreamSummary),
    Reject(CheckError),
    Limit,
}

impl Verdict {
    fn agrees(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Limit, _) | (_, Self::Limit) => true,
            (Self::Accept(one), Self::Accept(two)) => one == two,
            (Self::Reject(one), Self::Reject(two)) => {
                (&one.kind, one.line) == (&two.kind, two.line)
            }
            _ => false,
        }
    }
}

fn verdict(
    stream: &[u8],
    store: impl Store,
    limits: Limits,
    max_export: u32,
    pool: Pool,
) -> Verdict {
    let axioms = STANDARD_AXIOMS.into_iter().chain(ASSUMED);
    let axioms = axioms.map(String::from);
    let policy = AxiomPolicy::custom(axioms);
    let mut state = StreamState::new(store, policy, limits, max_export, false);
    let outcome = read_stream(stream, &mut state, pool).and_then(|()| state.finish());
    match outcome {
        Ok(summary) => Verdict::Accept(summary),
        Err(error)
            if ["limit", "exhausted"]
                .iter()
                .any(|word| error.message.contains(word)) =>
        {
            Verdict::Limit
        }
        Err(error) => Verdict::Reject(error),
    }
}

fn current(stream: impl AsRef<[u8]>) -> Verdict {
    let limits = LIMITS;
    verdict(
        stream.as_ref(),
        Tree::new(limits),
        limits,
        limits.max_nodes,
        Pool::ALONE,
    )
}

fn pooled(stream: impl AsRef<[u8]>, mask: u32, pool: Pool) -> Verdict {
    let store = Shared::new(LIMITS, LIMITS.max_nodes, Switches(mask), pool);
    verdict(stream.as_ref(), store, LIMITS, LIMITS.max_nodes, pool)
}

fn masked(stream: &str, mask: u32) -> Verdict {
    let alone = pooled(stream, mask, Pool::ALONE);
    let pool = Pool {
        jobs: 4,
        readers: 4,
        block: 97,
        ..Pool::ALONE
    };
    let shared = pooled(stream, mask, pool);
    assert_eq!(alone, shared, "{mask:#x} {stream}");
    let whole = pooled(stream, mask, Pool::new(1, 0));
    assert!(
        alone.agrees(&whole),
        "{alone:?} {whole:?} {mask:#x} {stream}"
    );
    alone
}

fn stricter(current: &Verdict, shared: &Verdict) -> bool {
    matches!((current, shared), (Verdict::Accept(_), Verdict::Reject(error))
        if STRICTER.iter().any(|rule| error.message.contains(rule)))
}

fn compare(label: &str, stream: &str, masks: &[u32]) -> Result<Option<bool>> {
    let (current, shared) = (current(stream), masked(stream, ALL));
    for &mask in masks {
        let other = masked(stream, mask);
        if !shared.agrees(&other) {
            return Err(format!(
                "{label}: caches {mask:#x} give {other:?}, all give {shared:?}\n{stream}"
            ));
        }
    }
    if !stricter(&current, &shared) && !current.agrees(&shared) {
        return Err(format!(
            "{label}: the first core gives {current:?}, the shared core gives {shared:?}\n{stream}"
        ));
    }
    Ok(match (&current, &shared) {
        (Verdict::Limit, _) | (_, Verdict::Limit) => None,
        (_, verdict) => Some(matches!(verdict, Verdict::Accept(_))),
    })
}

struct Random(u64);

impl Random {
    fn below(&mut self, bound: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        let bound = u64::try_from(bound.max(1)).unwrap_or(1);
        usize::try_from((self.0 >> 11).checked_rem(bound).unwrap_or(0)).unwrap_or(0)
    }

    fn pick<'a, T>(&mut self, items: &'a [T]) -> Option<&'a T> {
        items.get(self.below(items.len()))
    }
}

fn sweep(cases: u64, case: impl Fn(u64) -> Result<Option<bool>> + Send) -> Result<(u32, u32)> {
    thread::scope(|scope| {
        thread::Builder::new()
            .stack_size(STACK)
            .spawn_scoped(scope, move || {
                let (mut accepted, mut rejected) = (0_u32, 0_u32);
                for id in 0..cases {
                    match case(id)? {
                        Some(true) => accepted = accepted.saturating_add(1),
                        Some(false) => rejected = rejected.saturating_add(1),
                        None => {}
                    }
                }
                Ok::<_, String>((accepted, rejected))
            })
            .map_err(|err| err.to_string())?
            .join()
            .map_err(|_| String::from("worker failed"))?
    })
}

fn as_u64(n: usize) -> u64 {
    u64::try_from(n).unwrap_or(0)
}

fn decimal(value: &Nat) -> String {
    let mut digits = Vec::new();
    let mut rest = value.clone();
    while !rest.is_zero() {
        let (next, digit) = rest.div_rem_u64(10);
        digits.push(char::from_digit(u32::try_from(digit).unwrap_or(0), 10).unwrap_or('0'));
        rest = next;
    }
    digits.iter().rev().collect()
}
