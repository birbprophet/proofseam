use std::ops::Range;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::mpsc::{Receiver, Sender, channel};
use std::sync::{Arc, Mutex};
use std::thread::{Builder, JoinHandle, scope};

use proofseam_kcheck_core::check::KernelError;
use proofseam_kcheck_core::limits::Limits;
use proofseam_kcheck_core::nbe::{Buffers, Checker, Snapshot, Tables, Verified};

const BLOCK: usize = 1 << 19;
const MOST_READERS: usize = 16;
const READERS_WHILE_CHECKING: usize = 2;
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
    pub span: usize,
}

type Found = Result<Vec<Verified>, Fault>;

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Fault {
    Refused(usize, KernelError),
    Failed,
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
            span: 1 << 22,
        }
    }

    #[must_use]
    pub fn readers_for(self, parse_only: bool) -> usize {
        self.jobs.min(if parse_only {
            MOST_READERS
        } else {
            READERS_WHILE_CHECKING
        })
    }

    pub fn check(
        self,
        checker: &Checker,
        tables: &Tables,
        cuts: &[usize],
        known: &[Verified],
    ) -> Found {
        let mut batches = Vec::new();
        for gap in gaps(checker, cuts, known) {
            batches.extend(checker.batches(gap, self.items, self.terms));
        }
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

fn gaps(checker: &Checker, cuts: &[usize], known: &[Verified]) -> Vec<Range<usize>> {
    let mut known: Vec<_> = known.iter().map(Verified::items).collect();
    known.extend(cuts.iter().map(|&cut| cut..cut));
    known.sort_unstable_by_key(|items| items.start);
    let mut found = Vec::new();
    let mut from = checker.checked();
    for items in known {
        if items.start > from {
            found.push(from..items.start);
        }
        from = from.max(items.end);
    }
    found.push(from..checker.len());
    found
}

struct Job {
    snapshot: Arc<Snapshot>,
    batch: Range<usize>,
}

type Jobs = Mutex<Receiver<Job>>;

pub struct Crew {
    pool: Pool,
    give: Sender<Job>,
    jobs: Arc<Jobs>,
    threads: Vec<JoinHandle<Vec<Verified>>>,
}

fn next_job(jobs: &Jobs) -> Option<Job> {
    jobs.lock().ok()?.recv().ok()
}

fn work_ahead(jobs: &Jobs) -> Vec<Verified> {
    let mut found = Vec::new();
    let mut buffers = Buffers::default();
    let mut next = next_job(jobs);
    while let Some(Job { snapshot, batch }) = next {
        let mut worker = snapshot.worker(buffers);
        buffers = Buffers::default();
        let mut batch = batch;
        next = loop {
            let checked = worker.verify(batch);
            if checked.is_err() {
                break next_job(jobs);
            }
            found.extend(checked);
            match next_job(jobs) {
                Some(job) if Arc::ptr_eq(&job.snapshot, &snapshot) => batch = job.batch,
                other => {
                    buffers = worker.retire();
                    break other;
                }
            }
        };
    }
    found
}

impl Crew {
    pub fn new(pool: Pool) -> Self {
        let (give, jobs) = channel();
        let mut crew = Self {
            pool,
            give,
            jobs: Arc::new(Mutex::new(jobs)),
            threads: Vec::new(),
        };
        crew.grow(pool.jobs.saturating_sub(pool.readers));
        crew
    }

    fn grow(&mut self, size: usize) {
        while self.threads.len() < size {
            let jobs = Arc::clone(&self.jobs);
            let thread = Builder::new().stack_size(self.pool.stack);
            let Ok(thread) = thread.spawn(move || work_ahead(&jobs)) else {
                return;
            };
            self.threads.push(thread);
        }
    }

    pub fn give(&self, checker: &Checker, tables: &Tables, items: Range<usize>) {
        let Some(snapshot) = checker.snapshot(tables).map(Arc::new) else {
            return;
        };
        for batch in checker.batches(items, self.pool.items, self.pool.terms) {
            let snapshot = Arc::clone(&snapshot);
            let _ = self.give.send(Job { snapshot, batch });
        }
    }

    pub fn finish(mut self) -> Found {
        self.grow(self.pool.jobs.saturating_sub(1));
        drop(self.give);
        let mut found = work_ahead(&self.jobs);
        for thread in self.threads {
            found.extend(thread.join().map_err(|_| Fault::Broken)?);
        }
        Ok(found)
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
        (Ok(mut all), Ok(more)) => {
            all.extend(more);
            Ok(all)
        }
        (Err(only), _) | (_, Err(only)) => Err(only),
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
        let (checker, tables) = (self.checker, self.tables);
        if checker.failed() {
            let mut inspector = checker.inspector(tables).map_err(|_| Fault::Broken)?;
            self.each(|batch| inspector.inspect(batch).map(|()| None))
        } else {
            let mut worker = checker.worker(tables).map_err(|_| Fault::Broken)?;
            self.each(|batch| worker.verify(batch).map(Some))
        }
    }

    fn each(
        &self,
        mut check: impl FnMut(Range<usize>) -> Result<Option<Verified>, (usize, KernelError)>,
    ) -> Found {
        let mut found = Vec::new();
        while let Some(batch) = self.batches.get(self.next.fetch_add(1, Ordering::Relaxed)) {
            if batch.start > self.first.load(Ordering::Relaxed) {
                break;
            }
            found.extend(check(batch.clone()).map_err(|(at, err)| {
                self.first.fetch_min(at, Ordering::Relaxed);
                Fault::Refused(at, err)
            })?);
        }
        Ok(found)
    }
}
