use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;
use core::fmt::Write as _;

use super::super::constant::resolve_const_tel;
use super::super::fail::{Code, Fail};
use super::super::library::Library;
use super::super::model::script::{LIMITS, Made, Random, Script, Session, Setup, Verdict};
use super::super::table::Kept;
use super::super::tables::Tables;
use super::super::value::{Cell, EPOCH, VAST_EPOCH, WIDE_EPOCH};
use super::{Core, Switches};
use crate::limits::Limits;

const WIDE: Switches = Switches(1 << 12);
const VAST: Switches = Switches(1 << 13);
const PRIOR: Switches = Switches(Switches::ALL.0 ^ VAST.0);
const NARROW: Switches = Switches(PRIOR.0 ^ WIDE.0);
const MODES: [Switches; 6] = [Switches::ALL, PRIOR, NARROW, Switches::NONE, WIDE, VAST];
const FAMILIES: &str = include_str!("../model/families.tape");
const ARITHMETIC: &str = include_str!("../model/arithmetic.tape");
const COUNT: usize = 150;
const FUEL: usize = 1_200;
const BASE: &str = "(axiom N () Type) (axiom P () (-> N Prop)) (axiom op () (-> N N N))\n\
     (axiom a () N) (axiom mk () (! (n N) (P n)))\n";

fn grow(core: &mut Core<'_>, size: usize) -> Result<(), Code> {
    let mut at = core.sort(core.levels.zero())?;
    while core.heap.size() < size {
        at = core.heap.make(Cell::PiOf(at))?;
    }
    Ok(())
}

#[test]
fn a_heap_outlives_a_declaration_exactly_up_to_its_epoch() -> Result<(), Code> {
    let tables = Tables::new(Limits::DEFAULT, 1);
    let library = Library::new(Vec::new());
    for switches in MODES {
        let widened = [(13, VAST_EPOCH), (12, WIDE_EPOCH)];
        let mut stages = widened.into_iter().filter(|&(bit, _)| switches.has(bit));
        let [first, second] = [stages.next(), stages.next()].map(|at| at.map_or(EPOCH, |at| at.1));
        for (replays, most) in [
            (None, EPOCH),
            (Some(0), first),
            (Some(1), second),
            (Some(2), EPOCH),
        ] {
            let most = if switches.has(9) { most } else { 0 };
            let mut core = Core::new(&tables, &library, Limits::DEFAULT, switches, true, None);
            for _ in 0..replays.unwrap_or(0) {
                core = core.afresh();
            }
            if replays.is_some() {
                core.renew(0..0, Kept::Every);
            }
            let vast = switches.has(13) && replays == Some(0);
            assert_eq!(
                core.caches.recall.widened(),
                vast,
                "{switches:?} {replays:?}"
            );
            core.begin();
            for size in [
                1,
                EPOCH,
                EPOCH + 1,
                WIDE_EPOCH,
                WIDE_EPOCH + 1,
                VAST_EPOCH,
                VAST_EPOCH + 1,
            ] {
                core.reset();
                grow(&mut core, size)?;
                let before = core.heap.size();
                core.begin();
                let kept = core.heap.size() == before && before > 1;
                let fits = before <= most && before > 1;
                assert_eq!(kept, fits, "{switches:?} {most} {before}");
            }
        }
    }
    Ok(())
}

#[test]
fn a_heap_is_dropped_when_it_knew_later_constants_or_other_certified_words() -> Made<()> {
    let script = Script::parse(&[FAMILIES, ARITHMETIC].concat())?;
    let mut session = Session::open(&script, Setup::PLAIN).map_err(|err| format!("{err:?}"))?;
    session.run(&script).map_err(|err| format!("{err:?}"))?;
    let (mut changed, mut shrunk, mut found) = (0_usize, 0_usize, Ok(()));
    let work = |core: &mut Core<'_>| {
        found = (|| {
            let library = core.library;
            let last = library.constants.len();
            let steps = (0..last).flat_map(|at| [(at, at + 1), (at + 1, at), (at, at)]);
            for (from, to) in steps {
                core.look_back(from);
                core.begin();
                core.reset();
                grow(core, 8)?;
                let before = core.heap.size();
                core.look_back(to);
                let words = [from, to].map(|at| library.certified_before(at).words);
                let stale = to < from || words[0] != words[1];
                assert_eq!(core.heap.size() < before, stale, "{from} {to}");
                changed = changed.saturating_add(usize::from(to > from && stale));
                shrunk = shrunk.saturating_add(usize::from(to < from));
            }
            Ok::<(), Code>(())
        })();
    };
    let inside = session.checker.inside(&mut session.own.store, work);
    inside.map_err(|err| format!("{err:?}"))?;
    found.map_err(|err| format!("{err:?}"))?;
    assert!(changed > 0 && shrunk > 0, "{changed} {shrunk}");
    Ok(())
}

#[test]
fn telescopes_outlive_a_family_but_never_an_earlier_view_or_a_reset() -> Made<()> {
    let script = Script::parse(BASE)?;
    let mut session = Session::open(&script, Setup::PLAIN).map_err(|err| format!("{err:?}"))?;
    session.run(&script).map_err(|err| format!("{err:?}"))?;
    let mut found = Ok(());
    let work = |core: &mut Core<'_>| {
        found = (|| {
            let op = core
                .names
                .lookup("op")
                .ok_or_else(|| Code::from(Fail::Invalid))?;
            let all = core.library.constants.len();
            let place = core
                .library
                .place(op)
                .ok_or_else(|| Code::from(Fail::Invalid))?;
            let warm = |core: &mut Core<'_>, seen: bool| {
                let span = resolve_const_tel(core, op, 1);
                assert_eq!(span.is_some(), seen);
                assert_eq!(core.caches.telescopes.held(), usize::from(seen));
            };
            core.look_back(all);
            core.begin();
            warm(core, true);
            core.caches.begin_pending();
            warm(core, true);
            core.caches.end_pending();
            assert_eq!(core.caches.telescopes.held(), 1);
            core.reset();
            assert_eq!(core.caches.telescopes.held(), 0);
            warm(core, true);
            core.look_back(place);
            warm(core, false);
            core.look_back(all);
            warm(core, true);
            Ok::<(), Code>(())
        })();
    };
    let inside = session.checker.inside(&mut session.own.store, work);
    inside.map_err(|err| format!("{err:?}"))?;
    found.map_err(|err| format!("{err:?}"))
}

fn sum(random: &mut Random, fuel: usize) -> String {
    if fuel == 0 {
        return String::from(if random.below(2) == 0 { "x" } else { "a" });
    }
    let left = random.below(fuel);
    let right = fuel.saturating_sub(left).saturating_sub(1);
    format!("(op {} {})", sum(random, left), sum(random, right))
}

fn batch(seed: u64, wrong: Option<usize>) -> Made<Script> {
    let mut random = Random::new(seed);
    let mut text = String::from(BASE);
    for at in 0..COUNT {
        let goal = sum(&mut random, FUEL);
        let proof = if wrong == Some(at) {
            format!("(op {goal} a)")
        } else {
            goal.clone()
        };
        let _ = writeln!(
            text,
            "(thm t{at} () (! (x N) (P {goal})) (\\ (x N) (mk {proof})))"
        );
    }
    Script::parse(&text)
}

type Outcome = (u32, Option<usize>, Verdict);

fn verify(script: &Script, limits: Limits, switches: Switches) -> Made<Outcome> {
    let setup = Setup {
        switches,
        limits,
        ..Setup::PLAIN
    };
    let mut session = Session::open(script, setup).map_err(|err| format!("{err:?}"))?;
    session.enlist(script).map_err(|err| format!("{err:?}"))?;
    let (checker, tables) = (&session.checker, &session.own.store);
    let mut worker = checker.worker(tables).map_err(|err| format!("{err:?}"))?;
    let found = worker.verify(0..checker.len());
    let at = found.as_ref().err().map(|&(at, _)| at);
    let verdict = Verdict::from(&found.map(|_| ()).map_err(|(_, err)| err));
    Ok((worker.replays(), at, verdict))
}

#[test]
fn a_wide_epoch_never_refuses_what_a_narrow_one_accepts() -> Made<()> {
    let (mut rescued, mut limited) = (0_usize, 0_usize);
    for seed in 0..1 {
        let script = batch(seed, None)?;
        for max_nodes in [1 << 12, 3 << 14, 3 << 15, 1 << 19] {
            let limits = Limits {
                max_nodes,
                ..LIMITS
            };
            let (replays, _, wide) = verify(&script, limits, Switches::ALL)?;
            for older in [PRIOR, NARROW] {
                let (_, _, narrow) = verify(&script, limits, older)?;
                assert!(
                    wide == narrow || wide == Verdict::Accept,
                    "{seed} {max_nodes} {older:?} {wide:?} {narrow:?}"
                );
            }
            let rescue = wide == Verdict::Accept && replays > 0;
            rescued = rescued.saturating_add(usize::from(rescue));
            limited = limited.saturating_add(usize::from(wide == Verdict::Limit));
        }
    }
    assert!(rescued > 0 && limited > 0, "{rescued} {limited}");
    Ok(())
}

#[test]
fn a_retained_heap_still_refuses_the_first_wrong_claim() -> Made<()> {
    for seed in 0..3 {
        let wrong = Random::new(seed).below(COUNT);
        let script = batch(seed, Some(wrong))?;
        let first = wrong.saturating_add(5);
        for switches in MODES {
            let found = verify(&script, LIMITS, switches)?;
            assert_eq!(found, (0, Some(first), Verdict::Reject), "{switches:?}");
        }
    }
    Ok(())
}

#[test]
fn remembered_levels_answer_like_fresh_ones() -> Made<()> {
    let tables = Tables::new(Limits::DEFAULT, 1);
    let library = Library::new(Vec::new());
    let on = |switches| Core::new(&tables, &library, Limits::DEFAULT, switches, true, None);
    let (mut vast, mut prior) = (on(Switches::ALL), on(PRIOR));
    for core in [&mut vast, &mut prior] {
        core.renew(0..0, Kept::Every);
        core.levels.refuel(u64::MAX);
    }
    let mut random = Random::new(17);
    let mut made = Vec::from([vast.levels.zero()]);
    let (mut equal, mut apart) = (0_usize, 0_usize);
    for step in 0..6_000 {
        let [a, b] = [0, 1].map(|_| made.get(random.below(made.len())).copied());
        let (a, b) = (a.ok_or("a")?, b.ok_or("b")?);
        let next = [&mut vast, &mut prior].map(|core| match step % 5 {
            0 if made.len() < 80 => core.levels.succ(a),
            1 if made.len() < 80 => core.levels.max(a, b),
            2 if made.len() < 80 => core
                .levels
                .param(crate::level::NameId(u32::from(step % 7 < 3) + 1)),
            _ => core.level_imax(a, b).ok(),
        });
        assert_eq!(next[0], next[1], "{step}");
        if made.len() < 80 {
            made.extend(next[0]);
        }
        for (a, b) in [(a, b), (b, a), (a, b)] {
            let [left, right] =
                [&mut vast, &mut prior].map(|core| core.levels_equal(a, b).map_err(|_| "fuel"));
            assert_eq!(left, right, "{step} {a:?} {b:?}");
            equal += usize::from(a != b && left == Ok(true));
            apart += usize::from(left == Ok(false));
        }
    }
    assert!(equal > 20 && apart > 1_000, "{equal} {apart}");
    Ok(())
}
