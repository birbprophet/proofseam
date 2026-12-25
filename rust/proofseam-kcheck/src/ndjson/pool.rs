use std::ops::Range;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::thread::{Builder, scope};

use proofseam_kcheck_core::check::KernelError;
use proofseam_kcheck_core::limits::Limits;
use proofseam_kcheck_core::nbe::{Checker, Tables, Verified};

const BLOCK: usize = 1 << 19;
const STACK_BASE: usize = 8 << 20;
const STACK_PER_DEPTH: usize = 8 << 10;

#[derive(Clone, Copy, Debug)]
pub struct Pool {
    pub jobs: usize,
    pub readers: usize,
    pub stack: usize,
    pub items: usize,
    pub terms: u32,
    pub block: usize,
}

type Found = Result<Vec<Verified>, Fault>;

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Fault {
    Refused(usize, KernelError),
    Broken,
}

#[must_use]
pub fn stack_for(limits: Limits) -> usize {
    usize::try_from(limits.max_depth)
        .unwrap_or(usize::MAX)
        .saturating_mul(STACK_PER_DEPTH)
        .saturating_add(STACK_BASE)
}

impl Pool {
    #[cfg(test)]
    pub const ALONE: Self = Self {
        items: 1,
        ..Self::new(1, 8 << 20)
    };

    #[must_use]
    pub const fn new(jobs: usize, stack: usize) -> Self {
        Self {
            jobs,
            readers: 1,
            stack,
            items: 1 << 12,
            terms: 1 << 19,
            block: BLOCK,
        }
    }

    pub fn check(self, checker: &Checker, tables: &Tables) -> Found {
        let batches = checker.batches(checker.checked(), self.items, self.terms);
        let round = Round {
            checker,
            tables,
            batches: &batches,
            next: AtomicUsize::new(0),
            first: AtomicUsize::new(usize::MAX),
        };
        let jobs = self.jobs.min(batches.len());
        if jobs > 1 {
            scope(|scope| {
                let started: Vec<_> = (1..jobs)
                    .map(|_| {
                        let thread = Builder::new().stack_size(self.stack);
                        thread.spawn_scoped(scope, || round.work())
                    })
                    .collect();
                let mut found = round.work();
                for thread in started {
                    let other = thread.map_or(Err(Fault::Broken), |thread| {
                        thread.join().unwrap_or(Err(Fault::Broken))
                    });
                    found = merged(found, other);
                }
                found
            })
        } else {
            round.work()
        }
    }
}

fn merged(a: Found, b: Found) -> Found {
    match (a, b) {
        (Err(Fault::Broken), _) | (_, Err(Fault::Broken)) => Err(Fault::Broken),
        (Err(Fault::Refused(left, first)), Err(Fault::Refused(right, second))) => {
            Err(if left <= right {
                Fault::Refused(left, first)
            } else {
                Fault::Refused(right, second)
            })
        }
        (Err(only), Ok(_)) | (Ok(_), Err(only)) => Err(only),
        (Ok(mut all), Ok(more)) => {
            all.extend(more);
            Ok(all)
        }
    }
}

struct Round<'a> {
    checker: &'a Checker,
    tables: &'a Tables,
    batches: &'a [Range<usize>],
    next: AtomicUsize,
    first: AtomicUsize,
}

impl Round<'_> {
    fn work(&self) -> Found {
        let mut found = Vec::new();
        let mut worker = self
            .checker
            .worker(self.tables)
            .map_err(|_| Fault::Broken)?;
        while let Some(batch) = self.batches.get(self.next.fetch_add(1, Ordering::Relaxed)) {
            if batch.start > self.first.load(Ordering::Relaxed) {
                break;
            }
            found.push(worker.verify(batch.clone()).map_err(|(at, err)| {
                self.first.fetch_min(at, Ordering::Relaxed);
                Fault::Refused(at, err)
            })?);
        }
        Ok(found)
    }
}
