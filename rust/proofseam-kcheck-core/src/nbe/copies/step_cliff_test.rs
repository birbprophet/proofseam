use alloc::format;
use alloc::string::String;
use core::fmt::Write as _;

use super::super::model::script::{LIMITS, Made, Random, Script, Setup, Verdict, renewed};
use crate::limits::Limits;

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
