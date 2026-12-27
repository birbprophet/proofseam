use alloc::vec::Vec;

use super::super::fail::Res;
use super::super::value::{Cell, Heap, Val};

const RETURN_UNFOLDS: u32 = 4;

pub(super) trait Host {
    fn parts(&self) -> (&Heap<'_>, u64);
    fn spend(&mut self, cost: u64) -> Res<()>;
    fn attempt(&mut self, budget: u64, f: impl FnOnce(&mut Self) -> Res<bool>)
    -> Res<Option<bool>>;
}

#[derive(Clone, Copy, Eq, PartialEq)]
enum State {
    Fresh,
    MissedOnce,
    Empty,
    Indexed,
}

pub(super) struct ArgProbe {
    target: Val,
    state: State,
    scan_cost: u64,
    entries: Vec<(Val, u16)>,
}

impl ArgProbe {
    pub(super) const fn new() -> Self {
        Self {
            target: Val::NONE,
            state: State::Fresh,
            scan_cost: 0,
            entries: Vec::new(),
        }
    }

    fn sync(&mut self, at: Val) {
        if self.target != at {
            self.target = at;
            self.state = State::Fresh;
            self.scan_cost = 0;
            self.entries.clear();
        }
    }

    fn lookup(&self, goal: Val) -> Option<u16> {
        let pos = self
            .entries
            .binary_search_by_key(&goal, |&(val, _)| val)
            .ok()?;
        self.entries.get(pos).map(|&(_, idx)| idx)
    }

    fn finish_index(&mut self) {
        if self.entries.is_empty() {
            self.state = State::Empty;
            return;
        }
        self.entries.sort_unstable();
        self.entries.dedup_by_key(|entry| entry.0);
        self.state = State::Indexed;
    }
}

fn scan_fresh<H: Host>(
    core: &mut H,
    probe: &mut ArgProbe,
    at: Val,
    goal: Val,
    budget: u64,
    unfold: impl FnOnce(&mut H) -> Res<bool>,
) -> Res<bool> {
    if !matches!(
        core.parts().0.cell(at),
        Cell::App { .. } | Cell::AppStep { .. }
    ) {
        core.spend(1)?;
        probe.state = State::Empty;
        return Ok(false);
    }
    let reached = core.attempt(budget, |inner| {
        let (heap, room) = inner.parts();
        let (found, used) = heap.app_arg_within(at, goal, room);
        inner.spend(used)?;
        if !found {
            return Ok(false);
        }
        unfold(inner)
    })?;
    if reached == Some(true) {
        return Ok(true);
    }
    probe.state = State::MissedOnce;
    Ok(false)
}

fn scan_and_index<H: Host>(
    core: &mut H,
    probe: &mut ArgProbe,
    at: Val,
    goal: Val,
    budget: u64,
    unfold: impl FnOnce(&mut H) -> Res<bool>,
) -> Res<bool> {
    let mut complete = false;
    let mut hit = false;
    let mut scan_cost = 0_u64;
    let mut entries = core::mem::take(&mut probe.entries);
    entries.clear();
    let reached = core.attempt(budget, |inner| {
        let room = inner.parts().1;
        let (mut cur, mut past, mut used) = (at, 0_usize, 0_u64);
        loop {
            used = used.saturating_add(1);
            if used > room {
                complete = room == budget;
                scan_cost = used;
                inner.spend(used)?;
                return Ok(false);
            }
            match inner.parts().0.step_app_cursor(&mut cur, &mut past) {
                None => {
                    complete = true;
                    scan_cost = used;
                    inner.spend(used)?;
                    return Ok(false);
                }
                Some(arg) => {
                    if let Ok(idx) = u16::try_from(used.saturating_sub(1)) {
                        entries.push((arg, idx));
                    }
                    if arg == goal {
                        hit = true;
                        inner.spend(used)?;
                        return unfold(inner);
                    }
                }
            }
        }
    })?;
    if reached == Some(true) {
        return Ok(true);
    }
    if complete && !hit {
        probe.scan_cost = scan_cost;
        probe.entries = entries;
        probe.finish_index();
    } else {
        entries.clear();
        probe.entries = entries;
    }
    Ok(false)
}

pub(super) fn run<H: Host, L: Copy>(
    core: &mut H,
    probe: &mut ArgProbe,
    at: Val,
    look: L,
    goal: Val,
    budget: u64,
    mut step: impl FnMut(&mut H, Val, &L) -> Res<Option<(Val, L)>>,
) -> Res<bool> {
    let unfold = |inner: &mut H| {
        let (mut next, mut cur) = (at, look);
        for _ in 0..RETURN_UNFOLDS {
            let Some(after) = step(inner, next, &cur)? else {
                break;
            };
            (next, cur) = after;
            if next == goal {
                return Ok(true);
            }
        }
        Ok(false)
    };
    probe.sync(at);
    match probe.state {
        State::Fresh => scan_fresh(core, probe, at, goal, budget, unfold),
        State::MissedOnce => scan_and_index(core, probe, at, goal, budget, unfold),
        State::Empty => {
            core.spend(1)?;
            Ok(false)
        }
        State::Indexed => host_indexed(core, probe, goal, budget, unfold),
    }
}

fn host_indexed<H: Host>(
    core: &mut H,
    probe: &ArgProbe,
    goal: Val,
    budget: u64,
    unfold: impl FnOnce(&mut H) -> Res<bool>,
) -> Res<bool> {
    let found = probe.lookup(goal);
    let reached = core.attempt(budget, |inner| {
        let room = inner.parts().1;
        match found {
            None => {
                let used = probe.scan_cost.min(room.saturating_add(1));
                inner.spend(used)?;
                Ok(false)
            }
            Some(idx) => {
                let target_used = u64::from(idx).saturating_add(1);
                if target_used > room {
                    inner.spend(room.saturating_add(1))?;
                    return Ok(false);
                }
                inner.spend(target_used)?;
                unfold(inner)
            }
        }
    })?;
    Ok(reached == Some(true))
}
