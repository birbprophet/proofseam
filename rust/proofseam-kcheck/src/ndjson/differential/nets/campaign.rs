use std::collections::BTreeMap;
use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::Mutex;
use std::sync::atomic::{AtomicU64, Ordering::Relaxed};
use std::thread;
use std::time::{Duration, Instant};

use super::super::{Random, Result, STACK};
use super::{FEATURES, Feature, NETS, Net, Seeds, fish};

const LEAST_CASES: u64 = 200;
const MAX_ATTEMPTS: u64 = LEAST_CASES.saturating_mul(16);
const BUILT_IN: [&str; 5] = [
    "rare-projections320.ndjson",
    "rare-opaque320.ndjson",
    "rare-quot-lift320.ndjson",
    "rare-quot-ind320.ndjson",
    "rare-text320.ndjson",
];
const BUNDLED: u64 = 1 << 23;

#[derive(Clone, Copy, Default)]
struct Count {
    accepted: u64,
    rejected: u64,
    open: u64,
}

#[derive(Default)]
struct Log {
    nets: BTreeMap<Net, Count>,
    features: BTreeMap<(Net, Feature), Count>,
    ops: BTreeMap<(Net, String), Count>,
    faults: Vec<String>,
}

impl Count {
    const fn add(&mut self, found: Option<bool>) {
        let slot = match found {
            Some(true) => &mut self.accepted,
            Some(false) => &mut self.rejected,
            None => &mut self.open,
        };
        *slot = slot.saturating_add(1);
    }

    const fn decided(self) -> u64 {
        self.accepted.saturating_add(self.rejected)
    }
}

fn number(name: &str, default: u64) -> Result<u64> {
    env::var(name).map_or(Ok(default), |raw| {
        raw.parse().map_err(|err| format!("{name}: {err}"))
    })
}

fn files(path: &Path, found: &mut Vec<PathBuf>) -> Result<()> {
    let describe = |err| format!("{}: {err}", path.display());
    if path.is_dir() {
        let mut inside: Vec<PathBuf> = fs::read_dir(path)
            .map_err(describe)?
            .filter_map(|entry| entry.ok().map(|entry| entry.path()))
            .collect();
        inside.sort();
        return inside.iter().try_for_each(|path| files(path, found));
    }
    if path.extension().is_some_and(|ext| ext == "ndjson") {
        found.push(path.into());
    }
    Ok(())
}

fn harvest(path: &Path, (quota, most): (usize, usize), random: &mut Random) -> Result<Seeds> {
    let text = fs::read_to_string(path).map_err(|err| format!("{}: {err}", path.display()))?;
    let label = path
        .file_name()
        .map_or_default(|name| name.to_string_lossy().into_owned());
    let small = super::super::as_u64(text.len()) < BUNDLED;
    let share = if small { 1 } else { quota };
    let mut seeds = Seeds::default();
    seeds.gather(&label, &text, (share, most), random)?;
    Ok(seeds)
}

fn merge(all: &mut Seeds, mut found: Seeds) {
    all.refused = all.refused.saturating_add(found.refused);
    all.faults.append(&mut found.faults);
    all.wide = all.wide.saturating_add(found.wide);
    for seed in found.all {
        for &feature in &seed.features {
            all.by.entry(feature).or_default().push(all.all.len());
        }
        all.all.push(seed);
    }
}

fn crew(jobs: u64, work: impl Fn() + Copy + Send + Sync) -> Result<()> {
    if jobs == 0 {
        return Err(String::from("worker count must be at least 1"));
    }
    thread::scope(|scope| {
        let mut handles = Vec::new();
        for _ in 0..jobs {
            let handle = thread::Builder::new()
                .stack_size(STACK)
                .spawn_scoped(scope, work)
                .map_err(|err| format!("worker spawn failed: {err}"))?;
            handles.push(handle);
        }
        let mut failed = false;
        for handle in handles {
            if handle.join().is_err() {
                failed = true;
            }
        }
        if failed {
            return Err(String::from("worker panicked"));
        }
        Ok(())
    })
}

fn check_log(log: &Log) -> Result<()> {
    if !log.faults.is_empty() {
        return Err(format!("{} faults: {:#?}", log.faults.len(), log.faults));
    }
    let total = NETS.into_iter().fold(0_u64, |sum, net| {
        sum.saturating_add(log.nets.get(&net).copied().map_or(0, Count::decided))
    });
    if total < LEAST_CASES {
        return Err(format!(
            "only {total} completed comparisons (need at least {LEAST_CASES})"
        ));
    }
    let missing: Vec<Net> = NETS
        .into_iter()
        .filter(|net| log.nets.get(net).copied().map_or(0, Count::decided) == 0)
        .collect();
    if !missing.is_empty() {
        return Err(format!("no completed comparisons for nets: {missing:?}"));
    }
    Ok(())
}

fn report(log: &Log, seeds: &Seeds) -> String {
    let mut lines = vec![format!(
        "seeds {} refused {} too wide {} skipped {}",
        seeds.all.len(),
        seeds.refused,
        seeds.wide,
        seeds.skipped.join(" ")
    )];
    for feature in FEATURES {
        let held = seeds.by.get(&feature).map_or(0, Vec::len);
        lines.push(format!("seed {feature:?} {held}"));
    }
    let row = |net: Net, name: &str, count: &Count| {
        let (yes, no, open) = (count.accepted, count.rejected, count.open);
        format!("{net:?} {name}: {yes} accepted {no} rejected {open} open")
    };
    lines.extend(log.nets.iter().map(|(net, n)| row(*net, "total", n)));
    let features = log.features.iter();
    lines.extend(features.map(|((net, feature), n)| row(*net, &format!("{feature:?}"), n)));
    lines.extend(log.ops.iter().map(|((net, op), n)| row(*net, op, n)));
    lines.push(format!("faults {}", log.faults.len()));
    lines.join("\n")
}

#[test]
fn campaign() -> Result<()> {
    let paths = env::var("PROOFSEAM_FUZZ_CORPUS").unwrap_or_else(|_| {
        BUILT_IN
            .map(|name| format!("{}/vectors/{name}", env!("CARGO_MANIFEST_DIR")))
            .join(":")
    });
    let out = env::var("PROOFSEAM_FUZZ_OUT").ok().map(PathBuf::from);
    let seconds = number("PROOFSEAM_FUZZ_SECONDS", 0)?;
    let first = number("PROOFSEAM_FUZZ_SEED", 1)?;
    let jobs = number("PROOFSEAM_FUZZ_JOBS", 4)?;
    let quota = usize::try_from(number("PROOFSEAM_FUZZ_QUOTA", 40)?).unwrap_or(40);
    let most = usize::try_from(number("PROOFSEAM_FUZZ_LINES", 2_500)?).unwrap_or(2_500);
    if let Some(out) = &out {
        fs::create_dir_all(out).map_err(|err| err.to_string())?;
    }
    let mut found = Vec::new();
    for path in paths.split(':') {
        files(Path::new(path), &mut found)?;
    }
    let (shelf, turn) = (Mutex::new(Seeds::default()), AtomicU64::new(0));
    crew(jobs, || {
        while let at = turn.fetch_add(1, Relaxed)
            && let Some(path) = usize::try_from(at).ok().and_then(|at| found.get(at))
        {
            let mut random = Random((first ^ at).wrapping_mul(0xd6e8_feb8_6659_fd93) | 1);
            let found = harvest(path, (quota, most), &mut random);
            let Ok(mut shelf) = shelf.lock() else { return };
            match found {
                Ok(seeds) => merge(&mut shelf, seeds),
                Err(_) => shelf.skipped.push(path.display().to_string()),
            }
        }
    })?;
    let gathered = shelf.into_inner().map_err(|err| err.to_string())?;
    if gathered.all.is_empty() {
        return Err(format!("no seeds in {paths}"));
    }
    let start = first.wrapping_shl(32);
    let (log_box, count, completed) = (
        Mutex::new(Log {
            faults: gathered.faults.clone(),
            ..Log::default()
        }),
        AtomicU64::new(start),
        AtomicU64::new(0),
    );
    let (seeds, log, count, completed, out) = (&gathered, &log_box, &count, &completed, &out);
    let started = Instant::now();
    let work = || {
        loop {
            let id = count.fetch_add(1, Relaxed);
            let attempts = id.wrapping_sub(start);
            let done = completed.load(Relaxed);
            let exhausted = done < LEAST_CASES && attempts >= MAX_ATTEMPTS;
            let timed = started.elapsed() >= Duration::from_secs(seconds);
            if exhausted || (done >= LEAST_CASES && timed) {
                return;
            }
            let turn = usize::try_from(id.checked_rem(5).unwrap_or(0)).unwrap_or(0);
            let Some(&net) = NETS.get(turn) else { continue };
            let Some(caught) = fish(net, seeds, id) else {
                continue;
            };
            let Ok(mut log) = log.lock() else { return };
            match caught.found {
                Ok(found) => {
                    log.nets.entry(net).or_default().add(found);
                    log.features
                        .entry((net, caught.feature))
                        .or_default()
                        .add(found);
                    log.ops.entry((net, caught.op)).or_default().add(found);
                    if found.is_some() {
                        completed.fetch_add(1, Relaxed);
                    }
                }
                Err(err) => {
                    if let Some(out) = out {
                        let _ = fs::write(out.join(format!("{net:?}-{id}.ndjson")), &caught.bytes);
                    }
                    log.faults
                        .push(err.lines().next().unwrap_or_default().into());
                }
            }
        }
    };
    crew(jobs, work)?;
    let log = log_box.into_inner().map_err(|err| err.to_string())?;
    let text = format!("{}\n{}\n", report(&log, seeds), log.faults.join("\n"));
    if let Some(out) = out {
        fs::write(out.join("report.txt"), text).map_err(|err| err.to_string())?;
    }
    check_log(&log)
}

#[test]
fn campaign_requires_completed_comparisons_for_every_net_and_valid_crew() {
    assert!(crew(0, || {}).is_err());
    assert!(check_log(&Log::default()).is_err());

    let mut open_only = Log::default();
    for net in NETS {
        open_only.nets.insert(
            net,
            Count {
                accepted: 0,
                rejected: 0,
                open: LEAST_CASES,
            },
        );
    }
    assert!(check_log(&open_only).is_err());

    let mut missing_one = Log::default();
    for net in [Net::Same, Net::Record, Net::Term, Net::Convert] {
        missing_one.nets.insert(
            net,
            Count {
                accepted: LEAST_CASES,
                rejected: 0,
                open: 0,
            },
        );
    }
    assert!(check_log(&missing_one).is_err());

    let mut short = Log::default();
    for net in NETS {
        short.nets.insert(
            net,
            Count {
                accepted: 1,
                rejected: 0,
                open: 0,
            },
        );
    }
    assert!(check_log(&short).is_err());

    let mut complete = Log::default();
    for net in NETS {
        complete.nets.insert(
            net,
            Count {
                accepted: 20,
                rejected: 20,
                open: 0,
            },
        );
    }
    assert!(check_log(&complete).is_ok());
}
