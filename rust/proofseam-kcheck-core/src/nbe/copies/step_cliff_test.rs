use alloc::collections::BTreeMap;
use alloc::collections::btree_map::Entry;
use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;
use core::fmt::Write as _;

use super::super::model::script::{
    LIMITS, Made, Random, Script, Session, Setup, Shape, Verdict, renewed, roots,
};
use super::super::state::Switches;
use super::super::table::{Kept, index};
use crate::limits::Limits;

const PRIOR: Switches = Switches(Switches::ALL.0 ^ (1 << 13));
const DEPTH: usize = 12;
const CLIFFS: [u64; 4] = [151_754, 152_172, 151_461, 151_669];

fn sum(random: &mut Random, scope: usize, fuel: usize) -> String {
    if fuel == 0 {
        return format!("v{}", random.below(scope));
    }
    let left = random.below(fuel);
    let right = fuel.saturating_sub(left).saturating_sub(1);
    format!(
        "(op {} {})",
        sum(random, scope, left),
        sum(random, scope, right)
    )
}

fn shifted(random: &mut Random, term: &str) -> String {
    match random.below(4) {
        0 => format!("(let w N v0 {term})"),
        1 => format!("(let w N v1 (let u N w {term}))"),
        2 => format!("(id {term})"),
        _ => term.into(),
    }
}

fn tree(random: &mut Random, goal: &str, depth: usize, out: &mut String) {
    if depth == 0 {
        let _ = write!(out, "(mk {})", shifted(random, goal));
        return;
    }
    let [left, right] = [(); 2].map(|()| {
        let fuel = random.below(4).saturating_add(4);
        sum(random, 6, fuel)
    });
    let [held, wanted] = [&left, &right].map(|term| shifted(random, term));
    let _ = write!(out, "(join {held} {wanted} {goal} ");
    tree(random, &left, depth.saturating_sub(1), out);
    out.push(' ');
    tree(random, &right, depth.saturating_sub(1), out);
    out.push(')');
}

fn workload(seed: u64) -> Made<Script> {
    let mut random = Random::new(seed);
    let mut text = String::from(
        "(axiom N () Type) (axiom P () (-> N Prop)) (axiom op () (-> N N N))\n\
         (axiom mk () (! (n N) (P n)))\n\
         (axiom join () (! (a N) (b N) (c N) (h (P a)) (k (P b)) (P c)))\n\
         (def id () (-> N N) (\\ (n N) n))\n",
    );
    let binders = "(v0 N) (v1 N) (v2 N) (v3 N) (v4 N) (v5 N)";
    let goal = sum(&mut random, 6, 6);
    let _ = write!(text, "(thm t () (! {binders} (P {goal})) (\\ {binders} ");
    tree(&mut random, &goal, DEPTH, &mut text);
    text.push_str("))\n");
    Script::parse(&text)
}

fn judged(script: &Script, max_steps: u64) -> Verdict {
    let limits = Limits {
        max_steps,
        ..LIMITS
    };
    let setup = Setup {
        limits,
        ..Setup::PLAIN
    };
    Verdict::from(&renewed(script, setup))
}

#[test]
fn shifted_copies_keep_their_recorded_step_cliffs() -> Made<()> {
    for (seed, cliff) in (1_u64..).zip(CLIFFS) {
        let script = workload(seed)?;
        assert_eq!(judged(&script, cliff), Verdict::Accept, "seed {seed}");
        let short = cliff.saturating_sub(1);
        assert_eq!(judged(&script, short), Verdict::Limit, "seed {seed}");
    }
    Ok(())
}

fn nest(random: &mut Random, pool: &[String], goal: &str, depth: usize, out: &mut String) {
    let wraps = random.below(3);
    for _ in 0..wraps {
        out.push_str("((\\ (z N) ");
    }
    if depth == 0 {
        let _ = write!(out, "(mk {goal})");
    } else {
        let empty = String::new();
        let [left, right] = [(); 2].map(|()| pool.get(random.below(pool.len())).unwrap_or(&empty));
        let _ = write!(out, "(join {left} {right} {goal} ");
        nest(random, pool, left, depth.saturating_sub(1), out);
        out.push(' ');
        nest(random, pool, right, depth.saturating_sub(1), out);
        out.push(')');
    }
    for _ in 0..wraps {
        let _ = write!(out, ") v{})", random.below(6));
    }
}

pub(super) fn folded(script: &Script) -> Made<Script> {
    let mut made = Script {
        levels: script.levels.clone(),
        ..Script::default()
    };
    let (mut known, mut places) = (BTreeMap::new(), Vec::<u32>::new());
    for mut shape in script.shapes.iter().cloned() {
        let children = match &mut shape {
            Shape::App(a, b) | Shape::Lam(a, b) | Shape::Pi(a, b) => Vec::from([a, b]),
            Shape::Let(a, b, c) => Vec::from([a, b, c]),
            Shape::Proj(_, _, value) => Vec::from([value]),
            _ => Vec::new(),
        };
        for child in children {
            *child = *places.get(index(*child)).ok_or("child")?;
        }
        let place = match known.entry(format!("{shape:?}")) {
            Entry::Occupied(entry) => *entry.get(),
            Entry::Vacant(entry) => *entry.insert(made.shape(shape)?),
        };
        places.push(place);
    }
    made.items.clone_from(&script.items);
    for root in made.items.iter_mut().flatten().flat_map(roots) {
        root.0 = *places.get(index(root.0)).ok_or("root")?;
    }
    Ok(made)
}

fn nested(seed: u64, depth: usize) -> Made<Script> {
    let mut random = Random::new(seed);
    let mut text = String::from(
        "(axiom N () Type) (axiom P () (-> N Prop)) (axiom op () (-> N N N))\n\
         (axiom mk () (! (n N) (P n)))\n\
         (axiom join () (! (a N) (b N) (c N) (h (P a)) (k (P b)) (P c)))\n",
    );
    let binders = "(v0 N) (v1 N) (v2 N) (v3 N) (v4 N) (v5 N)";
    let pool: Vec<String> = (0..64).map(|_| sum(&mut random, 6, 8)).collect();
    let goal = sum(&mut random, 6, 6);
    let _ = write!(text, "(thm t () (! {binders} (P {goal})) (\\ {binders} ");
    nest(&mut random, &pool, &goal, depth, &mut text);
    text.push_str("))\n");
    Script::parse(&text)
}

fn attempted(
    script: &Script,
    max_steps: u64,
    kept: Option<(Kept, Switches)>,
) -> Made<(u64, Verdict)> {
    loaded(script, max_steps, kept, false)
}

fn loaded(
    script: &Script,
    max_steps: u64,
    kept: Option<(Kept, Switches)>,
    sealed: bool,
) -> Made<(u64, Verdict)> {
    let limits = Limits {
        max_steps,
        ..LIMITS
    };
    let setup = Setup {
        limits,
        switches: kept.map_or(Switches::ALL, |(_, switches)| switches),
        ..Setup::PLAIN
    };
    let mut session = Session::open(script, setup).map_err(|err| format!("{err:?}"))?;
    session.enlist(script).map_err(|err| format!("{err:?}"))?;
    if sealed {
        session.own.store.seal();
    }
    let (checker, tables) = (&session.checker, &session.own.store);
    let mut worker = checker.worker(tables).map_err(|err| format!("{err:?}"))?;
    let (steps, found) = if let Some((kept, _)) = kept {
        worker.attempt(kept)
    } else {
        let found = worker.verify(0..checker.len()).map(|_| ());
        (u64::from(worker.replays()), found.map_err(|(_, err)| err))
    };
    Ok((steps, Verdict::from(&found)))
}

#[test]
fn replay_accepts_at_the_lower_cliff_of_both_rules() -> Made<()> {
    let (mut saved, mut raised) = (0_usize, 0_usize);
    for seed in 1_800..2_300 {
        let script = folded(&nested(seed, 4)?)?;
        let [latest, every, vast] = [
            (Kept::Latest, PRIOR),
            (Kept::Every, PRIOR),
            (Kept::Every, Switches::ALL),
        ]
        .map(|rule| attempted(&script, LIMITS.max_steps, Some(rule)));
        let ((latest, first), (every, second), (vast, third)) = (latest?, every?, vast?);
        assert_eq!([first, second, third], [Verdict::Accept; 3], "seed {seed}");
        let least = latest.min(every).min(vast);
        let (_, found) = attempted(&script, least, None)?;
        assert_eq!(found, Verdict::Accept, "seed {seed}");
        let (_, short) = attempted(&script, least.saturating_sub(1), None)?;
        assert_eq!(short, Verdict::Limit, "seed {seed}");
        saved = saved.saturating_add(usize::from(every < latest));
        raised = raised.saturating_add(usize::from(every > latest));
    }
    assert!(saved > 100 && raised > 0, "{saved} {raised}");
    Ok(())
}

#[test]
fn load_time_outlines_never_raise_a_step_cliff() -> Made<()> {
    let (mut saved, mut raised) = (0_usize, 0_usize);
    for seed in 1_800..2_300 {
        let script = folded(&nested(seed, 4)?)?;
        let prior = [
            (Kept::Latest, PRIOR),
            (Kept::Every, PRIOR),
            (Kept::Every, Switches::ALL),
        ]
        .map(|rule| attempted(&script, LIMITS.max_steps, Some(rule)).map(|(steps, _)| steps));
        let [latest, every, vast] = prior;
        let (every, vast) = (every?, vast?);
        let least = latest?.min(every).min(vast);
        let rule = Some((Kept::Every, Switches::ALL));
        let (outlined, found) = loaded(&script, LIMITS.max_steps, rule, true)?;
        assert_eq!(found, Verdict::Accept, "seed {seed}");
        let (_, found) = loaded(&script, least, None, true)?;
        assert_eq!(found, Verdict::Accept, "seed {seed}: {outlined} {least}");
        let least = least.min(outlined).saturating_sub(1);
        let (replays, short) = loaded(&script, least, None, true)?;
        let (before, _) = attempted(&script, least, None)?;
        assert_eq!(short, Verdict::Limit, "seed {seed}: {outlined}");
        assert_eq!(replays, before.saturating_add(1), "seed {seed}");
        saved = saved.saturating_add(usize::from(outlined < every));
        raised = raised.saturating_add(usize::from(outlined > vast));
    }
    assert!(saved > 100, "{saved} {raised}");
    Ok(())
}

fn verify_with(
    script: &Script,
    setup: Setup,
) -> Made<(u32, Result<(), crate::check::KernelError>)> {
    let mut session = Session::open(script, setup).map_err(|err| format!("{err:?}"))?;
    session.enlist(script).map_err(|err| format!("{err:?}"))?;
    let (checker, tables) = (&session.checker, &session.own.store);
    let mut worker = checker.worker(tables).map_err(|err| format!("{err:?}"))?;
    let found = worker
        .verify(0..checker.len())
        .map(|_| ())
        .map_err(|(_, err)| err);
    Ok((worker.replays(), found))
}

#[test]
fn replay_gates_on_switch_and_resource_limits() -> Made<()> {
    use crate::check::KernelError;

    let step_script = workload(1)?;
    let [first_cliff, ..] = CLIFFS;
    let resource_cases = [
        Limits {
            max_steps: first_cliff.saturating_sub(1),
            ..LIMITS
        },
        Limits {
            max_depth: 1,
            ..LIMITS
        },
        Limits {
            max_nodes: 4,
            ..LIMITS
        },
    ];
    for limits in resource_cases {
        let plain = Switches(Switches::ALL.0 ^ (1 << 11));
        for (switches, expected_replays) in [
            (Switches::NONE, 0_u32),
            (plain, 3_u32),
            (Switches(plain.0 ^ (1 << 12)), 2_u32),
            (Switches(plain.0 ^ (1 << 12) ^ (1 << 13)), 1_u32),
            (Switches(Switches::ALL.0 ^ (1 << 12)), 3_u32),
            (Switches(Switches::ALL.0 ^ (1 << 13)), 3_u32),
            (Switches(Switches::ALL.0 ^ (1 << 12) ^ (1 << 13)), 2_u32),
            (Switches::ALL, 4_u32),
        ] {
            let (replays, found) = verify_with(
                &step_script,
                Setup {
                    switches,
                    limits,
                    ..Setup::PLAIN
                },
            )?;
            assert_eq!(replays, expected_replays, "{limits:?} {switches:?}");
            assert!(
                matches!(
                    found,
                    Err(KernelError::StepLimitExceeded
                        | KernelError::DepthLimitExceeded
                        | KernelError::ArenaExhausted)
                ),
                "{limits:?} {switches:?} -> {found:?}"
            );
        }
    }

    let semantic_cases = [
        "(axiom A () Type) (axiom B () Type) (axiom a () A) (thm bad () B a)\n",
        "(axiom A () Type) (axiom a () A) (thm bad () a a)\n",
        "(axiom A () Type) (axiom a () A) (thm bad () A (a a))\n",
        "(thm bad () (Sort 0) (bvar 0))\n",
    ];
    for text in semantic_cases {
        let script = Script::parse(text)?;
        let (replays, found) = verify_with(&script, Setup::PLAIN)?;
        assert_eq!(replays, 0, "{text}");
        assert!(
            found.is_err()
                && !matches!(
                    found,
                    Err(KernelError::StepLimitExceeded
                        | KernelError::DepthLimitExceeded
                        | KernelError::ArenaExhausted)
                ),
            "{text} -> {found:?}"
        );
    }
    Ok(())
}
