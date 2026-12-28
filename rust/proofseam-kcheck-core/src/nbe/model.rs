use alloc::collections::BTreeSet;
use alloc::string::String;
use alloc::vec::Vec;
use alloc::{format, vec};
use core::fmt::Write as _;

extern crate std;

pub(super) mod script;
mod tapes;

use super::conv::ALIGN_BUDGET;
use super::fail::{Code, Fail};
use super::state::{Core, Mode, STRIDE_BITS, Switches};
use super::table::index;
use super::term::Node;
use super::value::{Cell, FLAT_APP_LIMIT, Scope, Val};
use super::words::{WORDS, Word};
use super::{Checker, Entry, Tables, Verified};
use crate::check::KernelError;
use crate::env::{
    Declaration, DeclarationHeader, InductiveFlags, RecursorRule, ReducibilityHint, Safety,
};
use crate::expr::{ExportNode, ExprId};
use crate::level::{Level as Known, LevelId, NameId};
use crate::limits::Limits;
use crate::nat::Nat;
use crate::policy::AxiomPolicy;
use script::{
    LIMITS, Level, Made, Random, Script, Session, Setup, Shape, Verdict, current, expand, header,
    renewed, roots,
};
use tapes::{ARITHMETIC, BITS, BITWISE, CHOICES, DIVISION, FAMILIES, LAWS, TEXT};

const STYLES: [&str; 3] = [
    "((@ Bool.rec 1) (\\ (t Bool) (-> ((@ Eq 1) Bool (Nat.ble a b) t) Nat)) (\\ (_ ((@ Eq 1) Bool (Nat.ble a b) Bool.false)) n) y (Nat.ble a b) ((@ Eq.refl 1) Bool (Nat.ble a b)))",
    "((@ Decidable.rec 1) (le a b) (\\ (_ (Decidable (le a b))) Nat) (\\ (_ (-> (le a b) False)) n) y (decide a b))",
    "((@ Decidable.rec 1) (le a b) (\\ (_ (Decidable (le a b))) Nat) (\\ (_ (-> (le a b) False)) n) y (again a b))",
];
const NATIVE: [Word; 15] = [
    Word::Add,
    Word::Sub,
    Word::Mul,
    Word::Pow,
    Word::Beq,
    Word::Ble,
    Word::Div,
    Word::ModCore,
    Word::Mod,
    Word::Gcd,
    Word::Land,
    Word::Lor,
    Word::Xor,
    Word::ShiftLeft,
    Word::ShiftRight,
];
const KEPT_ARENAS: u32 = 9;
const SWITCHES: u32 = 11;

fn arithmetic(style: &str) -> String {
    let bits = [
        ("Nat.land", "0", "0", "Nat.mul"),
        ("Nat.lor", "(. Pair 1 p)", "(. Pair 0 p)", "either"),
        ("Nat.xor", "(. Pair 1 p)", "(. Pair 0 p)", "differ"),
    ]
    .map(|(name, left, right, digit)| {
        let words = [
            ("$name", name),
            ("$left", left),
            ("$right", right),
            ("$digit", digit),
        ];
        expand(BITS, &words)
    });
    let choices = expand(CHOICES, &[("$body", style)]);
    [ARITHMETIC, &choices, DIVISION, BITWISE, &bits.concat()].concat()
}

fn library(style: &str) -> Made<Script> {
    Script::parse(&[FAMILIES, &arithmetic(style)].concat())
}

fn raw(text: &str) -> String {
    "add sub mul pow beq ble div mod gcd land lor xor shift pred"
        .split_whitespace()
        .fold(String::from(text), |text, name| {
            text.replace(&format!("Nat.{name}"), &format!("Raw.{name}"))
        })
}

fn without(bit: u32) -> Switches {
    Switches(u32::MAX ^ (1 << bit))
}

fn setups() -> Vec<Setup> {
    let mut setups = Vec::from([Setup::PLAIN]);
    for switches in (0..SWITCHES).map(without).chain([Switches::NONE]) {
        setups.push(Setup {
            switches,
            ..Setup::PLAIN
        });
    }
    setups.push(Setup {
        resets: true,
        ..Setup::PLAIN
    });
    setups
}

fn verdict(script: &Script, setup: Setup) -> Verdict {
    Verdict::from(&renewed(script, setup))
}

fn certified(script: &Script, setup: Setup) -> Made<Vec<bool>> {
    let mut session = Session::open(script, setup).map_err(|err| format!("{err:?}"))?;
    session.run(script).map_err(|err| format!("{err:?}"))?;
    let checker = &session.checker;
    Ok(NATIVE.iter().map(|&word| checker.certified(word)).collect())
}

fn agreed(label: &str, script: &Script, setups: &[Setup]) -> Made<Verdict> {
    let v320 = setups.first().is_some_and(|setup| setup.v320);
    let old = current(script, v320).ok_or("not loaded")?;
    let mut last = Verdict::Limit;
    for &setup in setups {
        let new = verdict(script, setup);
        if !old.agrees(new) || !last.agrees(new) {
            return Err(format!(
                "{label}: {old:?} and {last:?} then {new:?} under {setup:?}"
            ));
        }
        if new != Verdict::Limit {
            last = new;
        }
    }
    Ok(if old == Verdict::Limit { old } else { last })
}

#[test]
fn every_setup_accepts_and_certifies_the_whole_library() -> Made<()> {
    for style in STYLES {
        let script = library(style)?;
        assert_eq!(current(&script, false), Some(Verdict::Accept));
        for setup in setups() {
            let found = certified(&script, setup)?;
            assert!(found.iter().all(|&known| known), "{setup:?} {found:?}");
        }
        let unnamed = Script::parse(&[FAMILIES, &raw(&arithmetic(style))].concat())?;
        let found = certified(&unnamed, Setup::PLAIN)?;
        assert!(!found.iter().any(|&known| known), "{found:?}");
    }
    Ok(())
}

fn law(text: &str) -> String {
    let words = [
        ("$eq0", "(@ Eq 0)"),
        ("$mk", "(@ Pair.mk 0 0) Nat Nat"),
        ("$refl", "(@ Eq.refl 1)"),
        (
            "$size",
            "(@ Rose.rec 1) (\\ (_ Rose) Nat) (\\ (_ ((@ List 0) Rose)) Nat) (\\ (_ ((@ List 0) Rose)) (i Nat) (Nat.succ i)) 0 (\\ (_ Rose) (_ ((@ List 0) Rose)) (i Nat) (j Nat) (Nat.add i j))",
        ),
        ("$two", "((@ Pair 0 0) Nat Nat)"),
    ];
    expand(&expand(text, &words), &[("$eq", "(@ Eq 1)")])
}

fn based() -> Made<Script> {
    Script::parse(&[FAMILIES, ARITHMETIC, TEXT].concat())
}

fn renew_items(items: &mut [Vec<Declaration>]) {
    for item in items {
        let (mut large, mut k) = (false, false);
        let family = item.first().map_or(0, |d| d.header().level_params.len());
        for decl in item.iter_mut() {
            if let Declaration::Recursor {
                header,
                rules,
                k: own,
                ..
            } = decl
            {
                (large, k) = (header.level_params.len() > family, *own);
                if !large {
                    rules.clear();
                }
            }
        }
        if let Some(Declaration::Inductive {
            header,
            num_indices,
            ctors,
            is_rec,
            flags,
            ..
        }) = item.first_mut()
        {
            let is_impredicative = header.name == "Some" || header.name == "t" && !large;
            let has_projections = ctors.len() == 1 && *num_indices == 0 && !is_impredicative;
            *flags = InductiveFlags::V320 {
                is_impredicative,
                is_k: k,
                has_projections,
                has_eta: has_projections && !*is_rec,
                has_large_elim: large,
            };
        }
    }
}

fn pair<A: Send, B>(
    a: impl FnOnce() -> Made<A> + Send,
    b: impl FnOnce() -> Made<B>,
) -> Made<(A, B)> {
    let (a, b) = std::thread::scope(|s| {
        let t = s.spawn(a);
        (t.join().unwrap_or(Err("panic".into())), b())
    });
    Ok((a?, b?))
}

const fn want(holds: bool) -> Verdict {
    if holds {
        Verdict::Accept
    } else {
        Verdict::Reject
    }
}

fn laws(v320: bool) -> Made<(usize, usize)> {
    let mut base = based()?;
    if v320 {
        renew_items(&mut base.items);
    }
    let base_len = base.items.len();
    let (mut holding, mut failing) = (0_usize, 0_usize);
    let setups: Vec<Setup> = setups().into_iter().map(|s| Setup { v320, ..s }).collect();
    for line in LAWS.lines() {
        let (sign, text) = line.split_at_checked(2).ok_or("short law")?;
        let mut script = base.clone();
        script.read(&law(text))?;
        if v320 && let Some(tail) = script.items.get_mut(base_len..) {
            renew_items(tail);
        }
        let holds = sign == "+ " || sign == "~ " && v320;
        count(if holds { &mut holding } else { &mut failing });
        let wanted = want(holds);
        let old = current(&script, v320).ok_or("not loaded")?;
        assert_eq!(old, wanted, "{v320} {text}");
        for &setup in &setups {
            assert_eq!(verdict(&script, setup), wanted, "{setup:?} {text}");
        }
    }
    Ok((holding, failing))
}

#[test]
fn laws_hold_or_fail_the_same_way_in_both_cores_and_formats() -> Made<()> {
    let (o, n) = pair(|| laws(false), || laws(true))?;
    assert!(n.0 > o.0 && o.0 > 25 && n.1 > 35, "{o:?} {n:?}");
    Ok(())
}

const fn count(slot: &mut usize) {
    *slot = slot.saturating_add(1);
}

fn universe(random: &mut Random, depth: usize) -> String {
    match if depth == 0 { 0 } else { random.below(6) } {
        0 => ["0", "1", "u", "v"]
            .get(random.below(4))
            .copied()
            .unwrap_or("0")
            .into(),
        1 | 2 => format!("(s {})", universe(random, depth.saturating_sub(1))),
        kind => {
            let (a, b) = (
                universe(random, depth.saturating_sub(1)),
                universe(random, depth.saturating_sub(1)),
            );
            format!("({} {a} {b})", if kind == 3 { "max" } else { "imax" })
        }
    }
}

fn at(script: &Script, level: usize, u: u32, v: u32) -> Made<u32> {
    let value = |inner| at(script, inner, u, v);
    Ok(match script.levels.get(level).ok_or("no level")? {
        Level::Zero => 0,
        Level::Succ(inner) => value(*inner)?.saturating_add(1),
        Level::Max(a, b) => value(*a)?.max(value(*b)?),
        Level::IMax(a, b) => match value(*b)? {
            0 => 0,
            b => value(*a)?.max(b),
        },
        Level::Param(name) if name == "u" => u,
        Level::Param(_) => v,
    })
}

fn sorts(script: &Script, item: usize) -> Vec<usize> {
    let mut found = Vec::new();
    let mut decls = script.items.get(item).cloned().unwrap_or_default();
    for root in decls.iter_mut().flat_map(roots) {
        match script.shapes.get(usize::try_from(root.0).unwrap_or(0)) {
            Some(Shape::Sort(level)) => found.push(*level),
            Some(Shape::Const(_, levels)) => found.extend(levels),
            _ => {}
        }
    }
    found
}

#[test]
fn universes_match_exactly_when_every_valuation_does() -> Made<()> {
    let base = based()?;
    let (mut equal, mut different) = (0, 0);
    let reset = Setup {
        resets: true,
        ..Setup::PLAIN
    };
    for seed in 0..700 {
        let mut random = Random::new(seed);
        let mut script = base.clone();
        let mut same = true;
        for name in 0..=random.below(4) {
            let (left, right) = (universe(&mut random, 3), universe(&mut random, 3));
            let right = if random.below(4) == 0 {
                right
            } else {
                left.clone()
            };
            let right = match random.below(3) {
                0 => format!("(max {right} {right})"),
                1 => format!("(imax 1 {right})"),
                _ => right,
            };
            let value = format!(
                "({} {right})",
                if random.below(2) == 0 { "@ poly" } else { "S" }
            );
            script.read(&format!("(def t{name} (u v) (S (s {left})) {value})"))?;
            let item = script.items.len() - 1;
            let &[value, ty] = sorts(&script, item).as_slice() else {
                return Err("expected two levels".into());
            };
            for (u, v) in (0..5).flat_map(|u| (0..5).map(move |v| (u, v))) {
                same &= at(&script, ty, u, v)? == at(&script, value, u, v)? + 1;
            }
        }
        count(if same { &mut equal } else { &mut different });
        let found = agreed("universe", &script, &[Setup::PLAIN, reset])?;
        assert_eq!(found, want(same), "{seed} {:?}", script.items.last());
    }
    assert!(equal > 150 && different > 150, "{equal} {different}");
    Ok(())
}

struct Sum {
    random: Random,
    most: u128,
    leaf: usize,
}

const fn gcd(mut a: u128, mut b: u128) -> u128 {
    while let Some(rest) = b.checked_rem(a) {
        (b, a) = (a, rest);
    }
    b
}

impl Sum {
    fn leaf(&mut self) -> (String, u128) {
        let value = u128::try_from(self.random.below(self.leaf)).unwrap_or(0);
        (format!("{value}"), value)
    }

    fn binary(&mut self, depth: usize) -> Option<(String, u128)> {
        let (left, a) = self.term(depth.saturating_sub(1));
        let (right, b) = self.term(depth.saturating_sub(1));
        let small = u32::try_from(b).ok();
        let (name, value) = match self.random.below(12) {
            0 => ("add", a.checked_add(b)?),
            1 => ("sub", a.saturating_sub(b)),
            2 => ("mul", a.checked_mul(b)?),
            3 => ("div", a.checked_div(b).unwrap_or(0)),
            4 => ("mod", a.checked_rem(b).unwrap_or(a)),
            5 => ("gcd", gcd(a, b)),
            6 => ("land", a & b),
            7 => ("lor", a | b),
            8 => ("xor", a ^ b),
            9 => ("pow", a.checked_pow(small?)?),
            10 => ("shiftLeft", a.checked_mul(1_u128.checked_shl(small?)?)?),
            _ => ("shiftRight", a.checked_shr(small?)?),
        };
        Some((format!("(Nat.{name} {left} {right})"), value))
    }

    fn term(&mut self, depth: usize) -> (String, u128) {
        if depth == 0 {
            return self.leaf();
        }
        let (text, value) = match self.random.below(12) {
            0 => {
                let (inner, value) = self.term(depth.saturating_sub(1));
                (
                    format!("((\\ (x Nat) (Nat.succ x)) {inner})"),
                    value.saturating_add(1),
                )
            }
            1 => {
                let (inner, value) = self.term(depth.saturating_sub(1));
                (
                    format!("(let x Nat {inner} (Nat.pred x))"),
                    value.saturating_sub(1),
                )
            }
            2 => {
                let ((left, _), (right, b)) = (
                    self.term(depth.saturating_sub(1)),
                    self.term(depth.saturating_sub(1)),
                );
                (
                    format!("(. Pair 1 ((@ Pair.mk 0 0) Nat Nat {left} {right}))"),
                    b,
                )
            }
            3 => {
                let ((left, a), (right, b)) = (
                    self.term(depth.saturating_sub(1)),
                    self.term(depth.saturating_sub(1)),
                );
                let (name, holds) = if self.random.below(2) == 0 {
                    ("beq", a == b)
                } else {
                    ("ble", a <= b)
                };
                let test = format!("(Nat.{name} {left} {right})");
                (
                    format!("((@ Bool.rec 1) (\\ (_ Bool) Nat) 2 3 {test})"),
                    if holds { 3 } else { 2 },
                )
            }
            _ => match self.binary(depth) {
                Some(found) => found,
                None => return self.leaf(),
            },
        };
        if value > self.most {
            self.leaf()
        } else {
            (text, value)
        }
    }
}

fn judged(script: &Script, known: bool) -> Made<Verdict> {
    if known {
        agreed("sum", script, &[Setup::PLAIN])
    } else {
        Ok(verdict(script, Setup::PLAIN))
    }
}

fn sums(seeds: core::ops::Range<u64>, most: u128, leaf: usize, unfolded: bool) -> Made<()> {
    let base: Vec<Script> = STYLES.iter().map(|s| library(s)).collect::<Made<_>>()?;
    let raw_base = if unfolded {
        STYLES
            .iter()
            .map(|s| Script::parse(&raw(&[FAMILIES, &arithmetic(s)].concat())))
            .collect::<Made<_>>()?
    } else {
        Vec::new()
    };
    for seed in seeds {
        let mut random = Random::new(seed);
        let style_idx = random.below(STYLES.len());
        let style = STYLES.get(style_idx).copied().ok_or("no style")?;
        let mut sum = Sum { random, most, leaf };
        let mut thms = String::new();
        for name in 0..12 {
            let (term, value) = sum.term(3);
            let _ = write!(
                thms,
                "(thm t{name} () ((@ Eq 1) Nat {term} {value}) ((@ Eq.refl 1) Nat {value}))"
            );
        }
        let (term, value) = sum.term(3);
        let wrong = match sum.random.below(3) {
            0 => value ^ 1,
            1 => value.saturating_add(2),
            _ => value.saturating_mul(2).saturating_add(1),
        };
        let last = format!("(thm t () ((@ Eq 1) Nat {term} {wrong}) ((@ Eq.refl 1) Nat {wrong}))");
        for raised in [false, true] {
            if raised && !unfolded {
                continue;
            }
            let turned = |text: &str| if raised { raw(text) } else { text.into() };
            let tpl = (if raised { &raw_base } else { &base })
                .get(style_idx)
                .ok_or("no base")?;
            let mut script = tpl.clone();
            script.read(&turned(&thms))?;
            let known = unfolded || style == STYLES[0];
            assert_eq!(judged(&script, known)?, Verdict::Accept, "{seed} {raised}");
            script.read(&turned(&last))?;
            let found = judged(&script, known)?;
            assert_eq!(found, Verdict::Reject, "{seed} {raised} {last}");
            assert_ne!(
                current(&script, false),
                Some(Verdict::Accept),
                "{seed} {last}"
            );
        }
    }
    Ok(())
}

#[test]
fn small_sums_have_one_value_computed_or_unfolded() -> Made<()> {
    sums(0..60, 40, 7, true)
}

#[test]
fn large_sums_have_the_value_plain_integers_give() -> Made<()> {
    let f = |r| sums(r, 1 << 100, 1 << 40, false);
    pair(|| f(100..160), || f(160..220))?;
    Ok(())
}

fn reachable(script: &Script, item: usize) -> Vec<usize> {
    let mut decls = script.items.get(item).cloned().unwrap_or_default();
    let mut todo: Vec<u32> = decls
        .iter_mut()
        .flat_map(roots)
        .map(|root| root.0)
        .collect();
    let mut seen = BTreeSet::new();
    while let Some(next) = todo.pop() {
        let Ok(at) = usize::try_from(next) else {
            continue;
        };
        if !seen.insert(at) {
            continue;
        }
        match script.shapes.get(at) {
            Some(Shape::App(a, b) | Shape::Lam(a, b) | Shape::Pi(a, b)) => todo.extend([*a, *b]),
            Some(Shape::Let(a, b, c)) => todo.extend([*a, *b, *c]),
            Some(Shape::Proj(_, _, a)) => todo.push(*a),
            _ => {}
        }
    }
    seen.into_iter().collect()
}

const ALIKE: [&[&str]; 5] = [
    &["Bool.true", "Bool.false"],
    &[
        "Nat.add", "Nat.mul", "Nat.sub", "Nat.pow", "Nat.div", "Nat.mod",
    ],
    &["Nat.beq", "Nat.ble"],
    &["Nat.succ", "Nat.pred"],
    &["Nat", "Bool", "U", "Ord"],
];

fn mutate_term(script: &mut Script, random: &mut Random, item: usize) -> Made<()> {
    let nodes = reachable(script, item);
    for _ in 0..40 {
        let at = random.pick(&nodes)?;
        let old = script.shapes.get(at).cloned().ok_or("no shape")?;
        let near = u32::try_from(random.pick(&nodes)?).map_err(|_| "far")?;
        let below = usize::try_from(near).is_ok_and(|near| near < at);
        let new = match (old.clone(), random.below(4)) {
            (Shape::Var(idx), 0 | 1) => Shape::Var(idx.saturating_add(1)),
            (Shape::Var(idx), _) => Shape::Var(idx.saturating_sub(1)),
            (Shape::Const(name, levels), _) => {
                let alike = ALIKE.iter().find(|names| names.contains(&name.as_str()));
                match alike {
                    Some(names) => Shape::Const(random.pick(names)?.into(), levels),
                    None if levels.is_empty() => continue,
                    None => {
                        let level = random.below(script.levels.len());
                        Shape::Const(name, levels.iter().map(|_| level).collect())
                    }
                }
            }
            (Shape::Sort(_), _) => Shape::Sort(random.below(script.levels.len())),
            (Shape::App(a, b), 0) => Shape::App(b, a),
            (Shape::App(_, b), 1) if below => Shape::App(near, b),
            (Shape::App(a, _), _) if below => Shape::App(a, near),
            (Shape::Lam(_, b), 0) if below => Shape::Lam(near, b),
            (Shape::Lam(a, _), 1) if below => Shape::Lam(a, near),
            (Shape::Pi(_, b), 0) if below => Shape::Pi(near, b),
            (Shape::Pi(a, _), 1) if below => Shape::Pi(a, near),
            (Shape::Proj(name, idx, value), _) => Shape::Proj(name, idx ^ 1, value),
            (Shape::Nat(value), _) => Shape::Nat(value.succ()),
            _ => continue,
        };
        if new != old {
            *script.shapes.get_mut(at).ok_or("no shape")? = new;
            return Ok(());
        }
    }
    Ok(())
}

fn mutate_facts(script: &mut Script, random: &mut Random, item: usize) -> Made<()> {
    let decls = script.items.get_mut(item).ok_or("no item")?;
    let at = random.below(decls.len());
    let choice = random.below(7);
    let shift = |value: &mut u32| *value ^= 1;
    match decls.get_mut(at).ok_or("no declaration")? {
        Declaration::Inductive {
            header,
            num_params,
            num_indices,
            num_nested,
            ctors,
            is_rec,
            is_reflexive,
            ..
        } => match choice {
            0 => shift(num_params),
            1 => shift(num_indices),
            2 => shift(num_nested),
            3 => ctors.reverse(),
            4 => *is_rec ^= true,
            5 => *is_reflexive ^= true,
            _ => header.level_params.push("w".into()),
        },
        Declaration::Constructor {
            header,
            cidx,
            num_params,
            num_fields,
            ..
        } => match choice {
            0 | 1 => shift(cidx),
            2 | 3 => shift(num_params),
            4 | 5 => shift(num_fields),
            _ => header.level_params.push("w".into()),
        },
        Declaration::Recursor {
            header,
            num_params,
            num_motives,
            num_minors,
            rules,
            k,
            ..
        } => match choice {
            0 => shift(num_params),
            1 => shift(num_motives),
            2 => shift(num_minors),
            3 => rules.reverse(),
            4 => *k ^= true,
            5 => rules.truncate(rules.len().saturating_sub(1)),
            _ => header.level_params.reverse(),
        },
        decl => {
            let name = String::from(decl.name());
            if let Some(header) = script.header_of(item) {
                header.level_params.push(name);
            }
        }
    }
    Ok(())
}

fn mutants(seeds: core::ops::Range<u64>) -> Made<(usize, usize)> {
    let mut base = library(STYLES[1])?;
    base.read(TEXT)?;
    let (mut accepted, mut rejected) = (0, 0);
    let setups = setups();
    for seed in seeds {
        let mut random = Random::new(seed);
        let mut script = base.clone();
        let item = random.below(script.items.len());
        if random.below(4) == 0 {
            mutate_facts(&mut script, &mut random, item)?;
        } else {
            for _ in 0..=random.below(2) {
                mutate_term(&mut script, &mut random, item)?;
            }
        }
        let other = random.pick(&setups)?;
        match agreed(&format!("mutant {seed}"), &script, &[Setup::PLAIN, other])? {
            Verdict::Accept => count(&mut accepted),
            Verdict::Reject => count(&mut rejected),
            Verdict::Limit => {}
        }
    }
    Ok((accepted, rejected))
}

#[test]
fn mutated_libraries_get_the_same_verdict_from_both_cores() -> Made<()> {
    let (accepted, rejected) = mutants(0..700)?;
    assert!(accepted > 20 && rejected > 400, "{accepted} {rejected}");
    Ok(())
}

#[test]
fn more_mutated_libraries_get_the_same_verdict_from_both_cores() -> Made<()> {
    let (accepted, rejected) = mutants(700..1400)?;
    assert!(accepted > 20 && rejected > 400, "{accepted} {rejected}");
    Ok(())
}

fn copied(script: &mut Script, from: usize, first: u32) -> Made<()> {
    let count = u32::try_from(script.shapes.len()).map_err(|_| "large")?;
    let count = count.saturating_sub(first);
    let start = usize::try_from(first).map_err(|_| "large")?;
    let shapes: Vec<Shape> = script.shapes.iter().skip(start).cloned().collect();
    for shape in shapes {
        let to = |at: u32| at.saturating_add(count);
        let shape = match shape {
            Shape::Const(name, levels) => Shape::Const(raw(&name), levels),
            Shape::App(a, b) => Shape::App(to(a), to(b)),
            Shape::Lam(a, b) => Shape::Lam(to(a), to(b)),
            Shape::Pi(a, b) => Shape::Pi(to(a), to(b)),
            Shape::Let(a, b, c) => Shape::Let(to(a), to(b), to(c)),
            Shape::Proj(name, idx, value) => Shape::Proj(name, idx, to(value)),
            shape => shape,
        };
        script.shape(shape)?;
    }
    for item in from..script.items.len() {
        let mut item = script.items.get(item).cloned().ok_or("no item")?;
        for decl in &mut item {
            for root in roots(decl) {
                root.0 = root.0.saturating_add(count);
            }
        }
        script.items.push(item);
        let header = script.header().ok_or("no header")?;
        let raw_name = raw(&header.name);
        header.name = if raw_name == header.name {
            format!("Raw.{raw_name}")
        } else {
            raw_name
        };
    }
    Ok(())
}

fn table(functions: &[&str], most: u32) -> String {
    let mut text = String::new();
    for name in functions {
        let ty = if ["beq", "ble"].contains(name) {
            "Bool"
        } else {
            "Nat"
        };
        for (a, b) in (0..=most).flat_map(|a| (0..=most).map(move |b| (a, b))) {
            let _ = write!(
                text,
                "(thm {name}{a}.{b} () ((@ Eq 1) {ty} (Nat.{name} {a} {b}) (Raw.{name} {a} {b})) ((@ Eq.refl 1) {ty} (Nat.{name} {a} {b})))"
            );
        }
    }
    text
}

#[test]
fn a_changed_definition_still_computes_what_it_unfolds_to() -> Made<()> {
    let functions: Vec<&str> =
        "add sub mul pow beq ble div mod gcd land lor xor shiftLeft shiftRight"
            .split_whitespace()
            .collect();
    let families = Script::parse(FAMILIES)?;
    let (from, first) = (
        families.items.len(),
        u32::try_from(families.shapes.len()).map_err(|_| "large")?,
    );
    let templates: Vec<Script> = STYLES.iter().map(|s| library(s)).collect::<Made<_>>()?;
    let checks = table(&functions, 3);
    let (mut changed, mut lost, mut whole) = (0, 0, 0);
    for seed in 0..900 {
        let mut random = Random::new(seed);
        let style_idx = random.below(STYLES.len());
        let mut script = templates.get(style_idx).ok_or("no template")?.clone();
        let item = from + random.below(script.items.len() - from);
        mutate_term(&mut script, &mut random, item)?;
        if verdict(&script, Setup::PLAIN) != Verdict::Accept {
            continue;
        }
        changed += 1;
        let known = certified(&script, Setup::PLAIN)?;
        lost += usize::from(known.contains(&false));
        copied(&mut script, from, first)?;
        script.read(&checks)?;
        let found = renewed(&script, Setup::PLAIN);
        assert!(
            Verdict::from(&found) != Verdict::Reject,
            "{seed} {item}: {found:?}"
        );
        whole += usize::from(found.is_ok());
    }
    assert!(whole > 40 && lost > 20, "{changed} {lost} {whole}");
    Ok(())
}

const CHEAT: &str = "(axiom cheat () (! (p Prop) p))";
const DIVIDERS: [(&str, &str); 14] = [
    ("(choose y x Nat.zero", "(choose y x (Nat.succ Nat.zero)"),
    ("(choose y x x (", "(choose y x y ("),
    ("(choose 1 y Nat.zero", "(choose 1 y x"),
    ("(choose 1 y x", "(choose 1 y Nat.zero"),
    (
        "(Nat.succ (i (Nat.sub x y) (Nat.div_rec_fuel_lemma x y f p h b)))",
        "(i (Nat.sub x y) (Nat.div_rec_fuel_lemma x y f p h b))",
    ),
    (
        "(i (Nat.sub x y) (Nat.div_rec_fuel_lemma x y f p h b))",
        "(i (Nat.sub y x) (cheat (lt (Nat.sub y x) f)))",
    ),
    (
        "(Nat.succ x) x (Nat.lt_succ_self x)",
        "x x (cheat (lt x x))",
    ),
    (
        "(Decidable.isFalse (le a b) (refuted a b h))",
        "(Decidable.isTrue (le a b) (cheat (le a b)))",
    ),
    (
        "(Decidable.isTrue (le a b) h)",
        "(Decidable.isFalse (le a b) (cheat (-> (le a b) False)))",
    ),
    (
        "(Nat.succ a)) (shrinks (Nat.succ a) (. Pair 1 p) f b)",
        "a) (cheat (lt (Nat.mod (. Pair 1 p) (Nat.succ a)) f))",
    ),
    (
        "(Nat.mod (. Pair 1 p) (Nat.succ a)) (Nat.succ a)) (shrinks (Nat.succ a) (. Pair 1 p) f b)",
        "(Nat.sub (. Pair 1 p) (Nat.succ a)) (Nat.succ a)) (cheat (lt (Nat.sub (. Pair 1 p) (Nat.succ a)) f))",
    ),
    (
        "(Nat.div (Nat.succ a) 2) (Nat.div (Nat.succ c) 2)) (halves (Nat.succ a) f b)",
        "(Nat.div (Nat.succ c) 2) (Nat.div (Nat.succ a) 2)) (cheat (lt (Nat.div (Nat.succ c) 2) f))",
    ),
    (
        "(Nat.div (Nat.succ a) 2) (Nat.div (Nat.succ c) 2)) (halves (Nat.succ a) f b)",
        "(Nat.div (Nat.succ a) 2) (Nat.div (Nat.succ c) 3)) (halves (Nat.succ a) f b)",
    ),
    (
        "(Nat.add (Nat.add r r)",
        "(Nat.add (Nat.add r (Nat.succ r))",
    ),
];

#[test]
fn a_changed_recursive_operation_is_never_certified() -> Made<()> {
    for (own, style) in STYLES.into_iter().enumerate() {
        for (from, to) in DIVIDERS {
            let text = arithmetic(style);
            assert!(text.contains(from), "{from}");
            if own == 0 && from.contains("Decidable") {
                continue;
            }
            let text = [FAMILIES, CHEAT, &text.replace(from, to)].concat();
            let mut script = Script::parse(&text)?;
            let known = certified(&script, Setup::PLAIN)?;
            assert!(known.contains(&false), "{own} {to}");
            let start = Script::parse(&[FAMILIES, CHEAT].concat())?;
            let first = u32::try_from(start.shapes.len()).map_err(|_| "large")?;
            copied(&mut script, start.items.len(), first)?;
            script.read(&table(&["div", "mod", "gcd", "land", "lor", "xor"], 5))?;
            let found = renewed(&script, Setup::PLAIN);
            assert!(found.is_ok(), "{own} {to}: {found:?}");
        }
    }
    Ok(())
}

#[test]
fn raising_a_limit_never_turns_an_acceptance_into_a_refusal() -> Made<()> {
    let mut right = library(STYLES[2])?;
    right.read("(thm t () ((@ Eq 1) Nat (Nat.div 100 7) 14) ((@ Eq.refl 1) Nat 14))")?;
    let mut wrong = library(STYLES[2])?;
    wrong.read("(thm t () ((@ Eq 1) Nat (Nat.div 100 7) 15) ((@ Eq.refl 1) Nat 15))")?;
    let mut limits = Vec::new();
    for power in 0..22_u32 {
        for extra in [0, 1, 3] {
            let s = (1 << power) + extra * ((1 << power) >> 2);
            let mut push = |f: fn(&mut Limits, u32)| {
                let mut l = LIMITS;
                f(&mut l, s);
                limits.push(l);
            };
            push(|l, v| l.max_steps = u64::from(v));
            push(|l, v| l.max_nodes = v);
            push(|l, v| l.max_depth = v.min(LIMITS.max_depth));
        }
    }
    let mut seen_limits = BTreeSet::new();
    limits.retain(|l| seen_limits.insert((l.max_steps, l.max_depth, l.max_nodes)));
    for bits in [0, 1 << KEPT_ARENAS, u32::MAX] {
        let (mut accepted, mut limited) = (0, 0);
        for &limits in &limits {
            let setup = Setup {
                limits,
                switches: Switches(bits),
                ..Setup::PLAIN
            };
            let found = verdict(&right, setup);
            assert_ne!(found, Verdict::Reject, "{limits:?} {bits:#x}");
            assert_ne!(verdict(&wrong, setup), Verdict::Accept, "{limits:?}");
            count(if found == Verdict::Accept {
                &mut accepted
            } else {
                &mut limited
            });
        }
        assert!(accepted > 20 && limited > 20, "{accepted} {limited}");
    }
    Ok(())
}

#[test]
fn flags_are_judged_the_same_way_by_both_cores() -> Made<()> {
    let base = based()?;
    let mut script = Script {
        items: Vec::new(),
        ..base.clone()
    };
    let (mut accepted, mut rejected) = (0, 0);
    for item in &base.items {
        let Some(Declaration::Inductive { header, .. }) = item.first() else {
            script.items.push(item.clone());
            continue;
        };
        if header.name == "Rose" {
            continue;
        }
        let mut kept = None;
        for bits in 0..64_u32 {
            let has = |bit: u32| bits & (1 << bit) != 0;
            let mut item = item.clone();
            for decl in &mut item {
                match decl {
                    Declaration::Inductive { flags, .. } => {
                        *flags = InductiveFlags::V320 {
                            is_impredicative: has(0),
                            is_k: has(1),
                            has_projections: has(2),
                            has_eta: has(3),
                            has_large_elim: has(4),
                        }
                    }
                    Declaration::Recursor { rules, .. } if has(5) => rules.clear(),
                    _ => {}
                }
            }
            let mut script = script.clone();
            script.items.push(item.clone());
            let setup = Setup {
                v320: true,
                ..Setup::PLAIN
            };
            match agreed(&format!("flags {bits:#b}"), &script, &[setup])? {
                Verdict::Accept => {
                    accepted += 1;
                    kept = Some(item);
                }
                _ => rejected += 1,
            }
        }
        script.items.extend(kept);
    }
    assert!(accepted > 20 && rejected > 500, "{accepted} {rejected}");
    Ok(())
}

fn chain(length: usize) -> Made<Script> {
    let mut script = Script::parse(
        "(axiom A () Type) (axiom a () A) (axiom b () A) (axiom f () (-> A A)) (axiom P () (-> A Prop))
        (def first () (-> A A A) (\\ (x A) (y A) x))",
    )?;
    let mut ends = Vec::new();
    for end in ["a", "b"] {
        let [first, start, end, f, p] = ["first", "a", end, "f", "P"]
            .map(|name| script.shape(Shape::Const(name.into(), Vec::new())));
        let ignored = script.shape(Shape::App(f?, end?))?;
        let (first, mut chain) = (first?, start?);
        for _ in 0..length {
            let partial = script.shape(Shape::App(first, chain))?;
            chain = script.shape(Shape::App(partial, ignored))?;
        }
        ends.push(script.shape(Shape::App(p?, chain))?);
    }
    implication(script, &ends)
}

fn implication(mut script: Script, ends: &[u32]) -> Made<Script> {
    let &[from, to] = ends else {
        return Err("two ends".into());
    };
    let ty = script.shape(Shape::Pi(from, to))?;
    let var = script.shape(Shape::Var(0))?;
    let value = script.shape(Shape::Lam(from, var))?;
    script.read("(thm t () Prop Prop)")?;
    let mut last = script.items.pop().ok_or("no theorem")?;
    for (root, at) in last.iter_mut().flat_map(roots).zip([value, ty]) {
        root.0 = at;
    }
    script.items.push(last);
    Ok(script)
}

fn on_stack<T: Send + 'static>(size: usize, work: impl FnOnce() -> T + Send + 'static) -> Made<T> {
    let handle = std::thread::Builder::new().stack_size(size).spawn(work);
    handle
        .map_err(|e| format!("{e}"))?
        .join()
        .map_err(|_| "panic".into())
}

fn plain(limits: Limits) -> Setup {
    Setup {
        limits,
        ..Setup::PLAIN
    }
}

#[test]
fn chains_that_differ_in_ignored_arguments_are_compared_in_bounded_steps() -> Made<()> {
    let setup = plain(Limits {
        max_steps: 1 << 24,
        max_depth: 1 << 15,
        ..LIMITS
    });
    for length in [1, 7, 60, 300, 5_000, 10_000] {
        let script = chain(length)?;
        let found = on_stack(1 << 30, move || renewed(&script, setup))?;
        assert!(found.is_ok(), "{length} {found:?}");
    }
    Ok(())
}

fn trees(height: usize, length: usize, end: &str) -> Made<Script> {
    let mut text = String::from(
        "(axiom N () Type) (axiom O () N) (axiom left () (-> N N)) (axiom right () (-> N N))
        (axiom R () Type) (axiom leaf () (-> N R)) (axiom node () (-> R R R)) (axiom P () (-> R Prop))
        (def same () N O) (def other () N (right O)) (def grow0 () (-> N R) (\\ (p N) (leaf p)))",
    );
    for (at, next) in (0..height).zip(1_usize..) {
        write!(
            text,
            "(def grow{next} () (-> N R) (\\ (p N) (node (grow{at} (left p)) (grow{at} (right p)))))"
        )
        .map_err(|err| format!("{err}"))?;
    }
    let mut script = Script::parse(&text)?;
    let grow = format!("grow{height}");
    let mut ends = Vec::new();
    for end in ["O", end] {
        let [step, start, grow, holds] = ["left", end, &grow, "P"]
            .map(|name| script.shape(Shape::Const(name.into(), Vec::new())));
        let (step, mut chain) = (step?, start?);
        for _ in 0..length {
            chain = script.shape(Shape::App(step, chain))?;
        }
        let tree = script.shape(Shape::App(grow?, chain))?;
        ends.push(script.shape(Shape::App(holds?, tree))?);
    }
    implication(script, &ends)
}

#[test]
fn long_equal_arguments_are_found_before_a_tree_is_unfolded() -> Made<()> {
    let setup = plain(Limits {
        max_steps: 1 << 20,
        max_depth: 1 << 15,
        ..LIMITS
    });
    for (height, length) in [(0, 3), (3, 40), (12, 600), (12, 5_000)] {
        for (end, wanted) in [("same", Verdict::Accept), ("other", Verdict::Reject)] {
            let script = trees(height, length, end)?;
            let found = on_stack(1 << 30, move || verdict(&script, setup))?;
            assert_eq!(found, wanted, "{height} {length} {end}");
        }
    }
    Ok(())
}

fn aliases(length: usize, count: usize) -> Made<Script> {
    let spine = " O".repeat(length);
    let mut text = format!(
        "(axiom N () Type) (axiom O () N) (axiom R () Type) (axiom P () (-> R Prop))
        (axiom wide () (->{} R)) (def low () (->{} R) wide) (axiom end () R) (def high0 () R end)",
        " N".repeat(length),
        " N".repeat(length)
    );
    for (at, next) in (0..count).zip(1_usize..) {
        write!(text, "(def high{next} () R high{at})").map_err(|err| format!("{err}"))?;
    }
    write!(
        text,
        "(thm t () (-> (P (low{spine})) (P high{count})) (\\ (h (P (low{spine}))) h))"
    )
    .map_err(|err| format!("{err}"))?;
    Script::parse(&text)
}

#[test]
fn every_argument_inspected_while_aliases_unfold_is_paid_for() -> Made<()> {
    for (length, count) in [(250, 100), (300, 200)] {
        let script = aliases(length, count)?;
        let inspected = u64::try_from(length * count).map_err(|err| format!("{err}"))?;
        for (max_steps, wanted) in [
            (inspected, Verdict::Limit),
            (inspected * 3, Verdict::Reject),
        ] {
            let limits = Limits {
                max_steps,
                ..LIMITS
            };
            let setup = Setup {
                limits,
                ..Setup::PLAIN
            };
            assert_eq!(verdict(&script, setup), wanted, "{length} {count}");
        }
    }
    Ok(())
}

#[test]
fn falling_back_to_unfolding_is_capped_until_the_next_declaration() -> Made<()> {
    let mut script = library(STYLES[0])?;
    script.read(DOUBLING)?;
    let mut session = opened(&script)?;
    let names = ["Nat.add", "twice"].map(|name| session.own.store.intern_name(name));
    let [Some(add), Some(twice)] = names else {
        return Err("no names".into());
    };
    let mut result = Ok(());
    let work = |core: &mut Core<'_>| {
        result = (|| {
            for _ in 0..2 {
                super::decl::begin(core);
                core.reset();
                assert_eq!(core.retreats, 0);
                let [add, twice] =
                    [add, twice].map(|name| core.heap.make(Cell::Const { name, levels: 0 }));
                let (add, twice) = (add?, twice?);
                let mut deep = twice;
                for value in [10, 0] {
                    let value = core.nat_value(Nat::from_u64(value))?;
                    deep = core.heap.app(deep, value)?;
                }
                let partial = core.heap.app(add, deep)?;
                let mut failed = false;
                for extra in 1..=8_u64 {
                    let before = core.retreats;
                    let extra = core.nat_value(Nat::from_u64(extra))?;
                    let sum = core.heap.app(partial, extra)?;
                    let found = core.whnf(sum, Mode::Full);
                    assert!(core.retreats <= 4);
                    if before == 4 {
                        assert_eq!(found, Err(Code::DEPTH));
                        failed = true;
                        break;
                    }
                    assert!(found.is_ok() && core.retreats > before);
                }
                assert!(failed);
            }
            Ok::<(), Code>(())
        })();
    };
    let done = session.checker.inside(&mut session.own.store, work);
    done.map_err(|err| format!("{err:?}"))?;
    result.map_err(|err| format!("{err:?}"))
}

const DOUBLING: &str = "(def twice () (-> Nat Nat Nat) (\\ (n Nat) ((@ Nat.rec 1) (\\ (_ Nat) (-> Nat Nat)) (\\ (a Nat) (Nat.add a 1)) (\\ (_ Nat) (i (-> Nat Nat)) (a Nat) (i (i a))) n)))";

#[test]
fn counts_beyond_the_depth_limit_are_judged_by_unfolding() -> Made<()> {
    let mut base = library(STYLES[0])?;
    base.read(DOUBLING)?;
    let deep = usize::try_from(LIMITS.max_depth).map_err(|err| format!("{err}"))?;
    let mut beyond = 0;
    let laws = [
        ("(Nat.add (twice $n x) 3)", "(Nat.add (twice $n x) 3)", true),
        (
            "(Nat.add (twice $n x) 3)",
            "(Nat.add (twice $n x) 4)",
            false,
        ),
        (
            "(Nat.add (twice $n 0) 1)",
            "(Nat.add (twice $n 0) 2)",
            false,
        ),
        (
            "((@ Bool.rec 1) (\\ (_ Bool) Nat) x x (Nat.beq (twice $n 0) x))",
            "x",
            false,
        ),
    ];
    for power in 0..11_u32 {
        for (left, right, holds) in laws {
            let text = law(&format!(
                "(thm t () (! (x Nat) ($eq Nat {left} {right})) (\\ (x Nat) ($refl Nat {right})))"
            ))
            .replace("$n", &format!("{power}"));
            let mut script = base.clone();
            script.read(&text)?;
            let wanted = want(holds);
            for (idx, setup) in setups().into_iter().enumerate() {
                let found = verdict(&script, setup);
                assert!(wanted.agrees(found), "{setup:?} {text}");
                if idx == 0 {
                    assert_eq!(found, wanted, "{text}");
                }
            }
            if 1_usize << power > deep {
                beyond += 1;
            }
        }
    }
    assert!(beyond >= 8, "{beyond}");
    Ok(())
}

fn outgrown(core: &mut Core<'_>, radix: u64, exponent: Nat, literal: u64) -> Result<bool, Code> {
    let name = core.word(Word::Pow);
    let kind = core.constant(name).ok_or(Fail::Invalid)?.kind;
    let mut power = core.named(Word::Pow)?;
    for value in [Nat::from_u64(radix), exponent] {
        let value = core.nat_value(value)?;
        power = core.heap.app(power, value)?;
    }
    let literal = core.nat_value(Nat::from_u64(literal))?;
    core.outgrows(power, kind, literal)
}

#[test]
fn powers_outgrow_only_literals_they_exceed() -> Made<()> {
    let base = library(STYLES[0])?;
    let mut session = opened(&base)?;
    let mut result = Ok(0_usize);
    let work = |core: &mut Core<'_>| {
        result = (|| {
            let mut count = 0_usize;
            for radix in 0..5_u64 {
                for literal in 0..140_u64 {
                    for exponent in 0..12_u32 {
                        let found = outgrown(core, radix, Nat::from_u64(exponent.into()), literal)?;
                        let bits = u64::BITS.saturating_sub(literal.leading_zeros());
                        assert_eq!(found, radix >= 2 && exponent >= bits);
                        assert!(!found || radix.pow(exponent) > literal);
                        count = count.saturating_add(usize::from(found));
                    }
                    let found = outgrown(core, radix, Nat::ONE.shl(64), literal)?;
                    assert_eq!(found, radix >= 2, "{radix} {literal}");
                }
            }
            Ok::<usize, Code>(count)
        })();
    };
    let opened = session.checker.inside(&mut session.own.store, work);
    opened.map_err(|err| format!("{err:?}"))?;
    assert!(result.map_err(|err| format!("{err:?}"))? > 1000);
    for (radix, claim, wanted) in [
        (2, 0, Verdict::Reject),
        (3, 9, Verdict::Reject),
        (1, 1, Verdict::Accept),
        (1, 0, Verdict::Reject),
        (0, 0, Verdict::Accept),
    ] {
        let mut script = base.clone();
        script.read(&law(&format!(
            "(thm t () ($eq Nat (Nat.pow {radix} 18446744073709551616) {claim}) ($refl Nat {claim}))"
        )))?;
        assert_eq!(verdict(&script, Setup::PLAIN), wanted, "{radix} {claim}");
    }
    Ok(())
}

#[test]
fn ladders_of_redexes_have_the_sum_of_their_arguments() -> Made<()> {
    let mut random = Random::new(41);
    let base = based()?;
    for length in [1_usize, 2, 9, 40, 100] {
        let values: Vec<usize> = (0..length).map(|_| random.below(9)).collect();
        let body = (0..length).fold(String::from("0"), |sum, at| {
            format!("(Nat.add x{at} {sum})")
        });
        let ladder = values
            .iter()
            .enumerate()
            .rev()
            .fold(body, |body, (at, value)| {
                format!("((\\ (x{at} Nat) {body}) {value})")
            });
        let total: usize = values.iter().sum();
        for (claim, wanted) in [(total, Verdict::Accept), (total + 1, Verdict::Reject)] {
            let mut script = base.clone();
            script.read(&law(&format!(
                "(thm t () ($eq Nat {ladder} {claim}) ($refl Nat {claim}))"
            )))?;
            for setup in setups() {
                let found = verdict(&script, setup);
                assert!(wanted.agrees(found), "{setup:?} {length}");
            }
            assert_eq!(verdict(&script, Setup::PLAIN), wanted, "{length} {claim}");
        }
    }
    Ok(())
}

fn tables(names: &[usize], levels: &[Known]) -> Option<Tables> {
    let mut made = Tables::new(LIMITS, LIMITS.max_nodes);
    for name in names {
        made.intern_name(&format!("n{name}"))?;
    }
    for &level in levels {
        let len = u32::try_from(made.levels_len()).ok()?;
        let near = |id: LevelId| Some(LevelId(id.0.checked_rem(len)?));
        made.push_level(match level {
            Known::Succ(inner) => Known::Succ(near(inner)?),
            Known::Max(a, b) => Known::Max(near(a)?, near(b)?),
            level => level,
        })?;
    }
    Some(made)
}

fn entry(tables: &mut Tables, name: NameId, level: u32) -> Option<Vec<Declaration>> {
    let inner = LevelId(level);
    let outer = tables.push_level(Known::Succ(inner))?;
    let [value, ty] = [inner, outer].map(|level| tables.push_export(ExportNode::Sort(level)));
    let header = DeclarationHeader {
        name: tables.name(name)?.into(),
        level_params: Vec::new(),
        ty: tables.resolve_export(ty?)?,
    };
    Some(Vec::from([Declaration::Definition {
        header,
        value: tables.resolve_export(value?)?,
        hints: ReducibilityHint::Abbrev,
        safety: Safety::Safe,
        all: Vec::new(),
    }]))
}

#[test]
fn a_checker_refuses_tables_altered_anywhere_inside() -> Made<()> {
    for seed in 0..400 {
        let mut random = Random::new(seed);
        let count = 3 + random.below(12);
        let mut names: Vec<usize> = (0..count).collect();
        let mut levels = Vec::from([Known::Zero]);
        for at in 0..3 + random.below(12) {
            let near = u32::try_from(random.below(at.saturating_add(1))).unwrap_or(0);
            levels.push(match random.below(3) {
                0 => Known::Succ(LevelId(near)),
                1 => Known::Max(LevelId(near), LevelId(0)),
                _ => Known::Param(NameId(near.saturating_add(1) % 3 + 1)),
            });
        }
        let make = |names: &[usize], levels: &[Known]| tables(names, levels).ok_or("no tables");
        let mut own = make(&names, &levels)?;
        let opened = Checker::new(
            &mut own,
            AxiomPolicy::strict(),
            LIMITS,
            Switches::ALL,
            false,
        );
        let mut checker = opened.map_err(|err| format!("{err:?}"))?;
        let first = entry(&mut own, NameId(1), 0).ok_or("no entry")?;
        assert_eq!(checker.admit(&mut own, &first), Ok(()));
        let change = random.below(4);
        match change {
            0 => {}
            1 => names.swap(0, 1 + random.below(count - 2)),
            2 => {
                let at = 1 + random.below(levels.len() - 2);
                let fresh = Known::Param(NameId(3));
                if let Some(level) = levels.get_mut(at) {
                    *level = fresh;
                }
            }
            _ => {
                names.truncate(1);
                names.extend((1..count).rev());
            }
        }
        let mut other = make(&names, &levels)?;
        let second = entry(&mut other, NameId(2), 0).ok_or("no entry")?;
        assert!(
            checker.admit(&mut other, &second).is_err(),
            "{seed} {change}"
        );
        assert!(checker.admit(&mut own, &first).is_err(), "{seed} {change}");
    }
    Ok(())
}

#[test]
fn tables_serve_only_the_first_checker_opened_on_them() -> Made<()> {
    let mut script = library(STYLES[0])?;
    script.read(
        "(thm t () ((@ Eq 1) Nat (Nat.mul 123456789 987654321) 121932631112635269) ((@ Eq.refl 1) Nat 121932631112635269))",
    )?;
    for seed in 0..60 {
        let mut random = Random::new(seed);
        let mut drawn = || Switches(u32::try_from(random.below(1 << 11)).unwrap_or(0));
        let [first, second] = if seed == 0 {
            [Switches::ALL, Switches::NONE]
        } else {
            [drawn(), drawn()]
        };
        let setup = Setup {
            switches: first,
            ..Setup::PLAIN
        };
        let mut session = Session::open(&script, setup).map_err(|err| format!("{err:?}"))?;
        let mut others = Vec::new();
        for item in &script.items {
            if random.below(4) == 0 {
                let own = &mut session.own.store;
                let sizes = [own.names_len(), own.levels_len(), own.export_len()];
                let policy = if random.below(2) == 0 {
                    AxiomPolicy::strict()
                } else {
                    AxiomPolicy::standard()
                };
                let other = Checker::new(own, policy, LIMITS, second, random.below(2) == 0);
                assert_eq!(other.err(), Some(KernelError::InvalidExpr), "{seed}");
                assert_eq!(sizes, [own.names_len(), own.levels_len(), own.export_len()]);
                let mut apart = Tables::new(LIMITS, LIMITS.max_nodes);
                let other = Checker::new(&mut apart, AxiomPolicy::strict(), LIMITS, second, false);
                others.push(other.map_err(|err| format!("{err:?}"))?);
            }
            let known = session.own.declarations(item).ok_or("no item")?;
            for other in &mut others {
                let found = other.admit(&mut session.own.store, &known);
                assert_eq!(found, Err(KernelError::InvalidExpr));
            }
            assert_eq!(session.admit(item), Ok(()), "{seed}");
        }
    }
    Ok(())
}

#[test]
fn issued_names_and_levels_never_change_meaning() -> Made<()> {
    for seed in 0..120 {
        let mut random = Random::new(seed);
        let mut session = Session::open(&Script::parse(FAMILIES)?, Setup::PLAIN)
            .map_err(|err| format!("{err:?}"))?;
        let script = Script::parse(FAMILIES)?;
        let own = &mut session.own.store;
        let mut names: Vec<(NameId, String)> = Vec::new();
        let mut levels: Vec<(LevelId, Known)> = Vec::from([(LevelId(0), Known::Zero)]);
        for at in 0..own.names_len() {
            let id = NameId(u32::try_from(at).unwrap_or(u32::MAX));
            names.push((id, own.name(id).ok_or("no name")?.into()));
        }
        for at in 0..own.levels_len() {
            let id = LevelId(u32::try_from(at).unwrap_or(u32::MAX));
            levels.push((id, own.level(id).ok_or("no level")?));
        }
        for item in &script.items {
            for _ in 0..4 {
                let own = &mut session.own.store;
                let text = format!("n{}", random.below(40));
                let id = own.intern_name(&text).ok_or("no name")?;
                names.push((id, text));
                let (a, b) = (random.pick(&levels)?.0, random.pick(&levels)?.0);
                let level = match random.below(4) {
                    0 => Known::Succ(a),
                    1 => Known::Max(a, b),
                    2 => Known::IMax(a, b),
                    _ => Known::Param(id),
                };
                levels.push((own.push_level(level).ok_or("no level")?, level));
            }
            session.admit(item).map_err(|err| format!("{err:?}"))?;
            let own = &session.own.store;
            for (id, text) in &names {
                assert_eq!(own.name(*id), Some(text.as_str()));
            }
            for &(id, level) in &levels {
                assert_eq!(own.level(id), Some(level));
            }
        }
    }
    Ok(())
}

#[test]
fn a_level_number_means_what_its_own_tables_say() -> Made<()> {
    let (mut plain, mut open) = (0, 0);
    for seed in 0..300 {
        let mut random = Random::new(seed);
        let mut own = tables(&[1, 2, 3], &[]).ok_or("no tables")?;
        let made = Checker::new(
            &mut own,
            AxiomPolicy::strict(),
            LIMITS,
            Switches::ALL,
            false,
        );
        let mut checker = made.map_err(|err| format!("{err:?}"))?;
        let mut closed = Vec::from([true]);
        for _ in 0..=random.below(8) {
            let at = random.below(closed.len());
            let near = LevelId(u32::try_from(at).unwrap_or(u32::MAX));
            let param = random.below(3) == 0;
            let level = if param {
                Known::Param(NameId(2))
            } else {
                Known::Succ(near)
            };
            let before = own.levels_len();
            own.push_level(level).ok_or("no level")?;
            if own.levels_len() > before {
                closed.push(!param && closed.get(at) == Some(&true));
            }
        }
        for past in [0, 1, 1 << 20] {
            let bad = u32::try_from(own.levels_len() + past).unwrap_or(u32::MAX);
            for bad in [bad, u32::MAX - bad] {
                assert!(own.push_level(Known::Succ(LevelId(bad))).is_none());
                assert!(own.push_export(ExportNode::Sort(LevelId(bad))).is_none());
                assert!(own.intern_levels(&[LevelId(0), LevelId(bad)]).is_none());
                assert!(
                    own.push_level(Known::Param(NameId(u32::MAX - (bad >> 1))))
                        .is_none()
                );
            }
        }
        let at = random.below(closed.len());
        let level = u32::try_from(at).unwrap_or(u32::MAX);
        let item = entry(&mut own, NameId(1), level).ok_or("no entry")?;
        let found = checker.admit(&mut own, &item);
        let good = closed.get(at) == Some(&true);
        count(if good { &mut plain } else { &mut open });
        assert_eq!(found.is_ok(), good, "{seed} {found:?}");
    }
    assert!(plain > 60 && open > 60, "{plain} {open}");
    Ok(())
}

#[test]
fn constants_with_missing_levels_are_refused() -> Made<()> {
    let mut session = opened(&Script::parse(FAMILIES)?)?;
    session
        .checker
        .inside(&mut session.own.store, |core| {
            for seed in 0..300 {
                let mut random = Random::new(seed);
                let (word, arity) = if random.below(2) == 0 {
                    (Word::Eq, 1)
                } else {
                    (Word::QuotLift, 2)
                };
                let name = core.word(word);
                let mut levels: Vec<LevelId> = (0..arity).map(|_| LevelId(0)).collect();
                let known = u32::try_from(core.levels.len()).unwrap_or(u32::MAX);
                let past = u32::try_from(random.below(1 << 20)).unwrap_or(0);
                let at = random.below(arity);
                let bad = seed % 3 != 0;
                if bad && let Some(level) = levels.get_mut(at) {
                    *level = LevelId(known.saturating_add(past));
                }
                let list = core.heap.terms.level_list(&levels);
                let found = list.and_then(|list| core.const_root(name, list));
                assert_eq!(found.is_err(), bad, "{seed} {found:?}");
            }
        })
        .map_err(|err| format!("{err:?}"))
}

#[test]
fn instances_of_a_known_name_stay_apart() -> Made<()> {
    let setups = [
        Setup::PLAIN,
        Setup {
            switches: Switches::NONE,
            ..Setup::PLAIN
        },
    ];
    let (mut same, mut apart) = (0, 0);
    for (seed, word) in (0..).zip(WORDS.iter().flat_map(|word| [word; 6])) {
        let mut random = Random::new(seed);
        let (left, right) = (universe(&mut random, 2), universe(&mut random, 2));
        let right = if random.below(3) == 0 {
            left.clone()
        } else {
            right
        };
        let mut script = Script::parse(&format!(
            "(opaque {word} (u) (S (s (s u))) (S (s u))) (axiom x (u v) (@ {word} {left}))"
        ))?;
        script.read(&format!("(def t (u v) (@ {word} {right}) (@ x u v))"))?;
        let mut equal = true;
        let last = sorts(&script, 2);
        let first = sorts(&script, 1);
        let (Some(&a), Some(&b)) = (first.first(), last.last()) else {
            return Err("expected levels".into());
        };
        for (u, v) in (0..5).flat_map(|u| (0..5).map(move |v| (u, v))) {
            equal &= at(&script, a, u, v)? == at(&script, b, u, v)?;
        }
        count(if equal { &mut same } else { &mut apart });
        let wanted = if equal {
            Verdict::Accept
        } else {
            Verdict::Reject
        };
        assert_eq!(
            agreed(word, &script, &setups)?,
            wanted,
            "{word} {left} {right}"
        );
    }
    assert!(same > 80 && apart > 100, "{same} {apart}");
    Ok(())
}

#[test]
fn families_keep_to_the_format_of_the_checker_and_of_their_members() -> Made<()> {
    let older = Script::parse(FAMILIES)?;
    let mut newer = older.clone();
    renew_items(&mut newer.items);
    let place = |name: &str| {
        older
            .items
            .iter()
            .position(|item| item.first().is_some_and(|d| d.name() == name))
            .ok_or("no family")
    };
    for (list, rose, v320) in (0..8_u32).map(|bits| (bits & 1 != 0, bits & 2 != 0, bits & 4 != 0)) {
        let mut script = older.clone();
        script.items.clear();
        for (name, new) in [("List", list), ("Rose", rose)] {
            let from = if new { &newer } else { &older };
            let item = from.items.get(place(name)?).ok_or("no item")?;
            script.items.push(item.clone());
        }
        let setup = Setup {
            v320,
            ..Setup::PLAIN
        };
        let found = verdict(&script, setup);
        let old = current(&script, v320);
        let kept = list == v320 && rose == v320;
        assert_eq!(found == Verdict::Accept, kept, "{list} {rose} {v320}");
        assert!(!kept || old == Some(Verdict::Accept), "{old:?}");
        if rose && !list {
            assert_eq!(old, Some(Verdict::Reject));
        }
        let mut session = Session::open(&script, setup).map_err(|err| format!("{err:?}"))?;
        let mut last = Ok(());
        for (item, own) in script.items.iter().zip([list, rose]) {
            assert_eq!(last, Ok(()));
            session.checker.v320 = own;
            last = session.admit(item);
        }
        assert_eq!(last.is_ok(), list == rose, "{list} {rose} {last:?}");
    }
    for (from, own) in [(&older, false), (&newer, true)] {
        for item in &from.items {
            if !matches!(item.first(), Some(Declaration::Inductive { .. })) {
                continue;
            }
            let mut script = from.clone();
            script.items.clear();
            script.items.push(item.clone());
            let setup = Setup {
                v320: !own,
                ..Setup::PLAIN
            };
            assert_eq!(verdict(&script, setup), Verdict::Reject);
        }
    }
    Ok(())
}

#[test]
fn spending_agrees_with_wide_integers_up_to_the_last_step() -> Made<()> {
    let mut session = opened(&Script::parse(FAMILIES)?)?;
    let own = &mut session.own.store;
    session
        .checker
        .inside(own, spend_randomly)
        .map_err(|err| format!("{err:?}"))
}

fn spend_randomly(core: &mut Core<'_>) {
    let (mut paid, mut refused) = (0, 0);
    for seed in 0..4_000 {
        let mut random = Random::new(seed);
        let mut wide = || {
            let value = u64::try_from(random.below(usize::MAX)).unwrap_or(0) >> random.below(63);
            if random.below(2) == 0 { value } else { !value }
        };
        let (steps, limit) = (wide(), if seed % 2 == 0 { u64::MAX } else { wide() });
        core.steps = steps;
        core.limits.max_steps = limit;
        core.ceiling = limit;
        for cost in [wide(), 1, 0, wide()] {
            let sum = u128::from(core.steps).saturating_add(cost.into());
            let fits = sum <= u128::from(limit);
            let found = if cost == 1 {
                core.tick()
            } else {
                core.spend(cost)
            };
            assert_eq!(found, if fits { Ok(()) } else { Err(Code::STEPS) });
            count(if fits { &mut paid } else { &mut refused });
            if !fits {
                break;
            }
            assert_eq!(u128::from(core.steps), sum);
        }
    }
    assert!(paid > 1_000 && refused > 1_000, "{paid} {refused}");
}

fn oversized(random: &mut Random, size: usize) -> Made<Vec<Declaration>> {
    let kind = random.below(6);
    let mut item = if kind == 5 {
        Script::parse("(def t () (S 2) (S 1))")?.items.concat()
    } else {
        random.pick(&Script::parse(FAMILIES)?.items)?
    };
    let long: Vec<String> = (0..size).map(|at| format!("long{at}")).collect();
    let count = item.len();
    let decl = item.get_mut(random.below(count)).ok_or("no declaration")?;
    match decl {
        decl if kind == 4 => return Ok(alloc::vec![decl.clone(); size]),
        Declaration::Inductive { all, .. } | Declaration::Recursor { all, .. } if kind == 1 => {
            *all = long;
        }
        Declaration::Inductive { ctors, .. } if kind == 2 => *ctors = long,
        Declaration::Recursor { rules, .. } if kind == 2 => {
            let rule = |ctor| RecursorRule {
                ctor,
                nfields: 0,
                rhs: ExprId(0),
            };
            *rules = long.into_iter().map(rule).collect();
        }
        _ if kind == 3 => {
            for (at, decl) in item.iter_mut().enumerate() {
                header(decl).level_params = long.iter().skip(at).step_by(count).cloned().collect();
            }
        }
        decl => header(decl).level_params = long,
    }
    Ok(item)
}

#[test]
fn long_lists_are_refused_before_any_name_is_read() -> Made<()> {
    for seed in 0..400 {
        let mut random = Random::new(seed);
        let size = if seed % 40 == 0 {
            65_536
        } else {
            2 + random.below(300)
        };
        let most = if seed % 2 == 0 {
            1
        } else {
            1 + random.below(size - 1)
        };
        let limits = Limits {
            max_steps: u64::try_from(most).unwrap_or(1),
            ..LIMITS
        };
        let setup = Setup {
            limits,
            ..Setup::PLAIN
        };
        let mut session =
            Session::open(&Script::default(), setup).map_err(|err| format!("{err:?}"))?;
        let own = &mut session.own.store;
        let before = own.names_len();
        let found = if random.below(3) == 0 {
            let id = own.push_export(ExportNode::BVar(0)).ok_or("no term")?;
            let missing = NameId(u32::MAX);
            let entry = Entry {
                name: missing,
                params: &alloc::vec![missing; size],
                ty: id,
                value: id,
                hints: None,
            };
            session.checker.admit_entry(own, &entry)
        } else {
            let item = oversized(&mut random, size)?;
            session.checker.admit(own, &item)
        };
        assert_eq!(found, Err(KernelError::StepLimitExceeded), "{seed} {size}");
        assert_eq!(own.names_len(), before, "{seed} {size}");
    }
    Ok(())
}

#[test]
fn parameter_lists_are_paid_for_before_they_are_compared() -> Made<()> {
    let base = Script::parse("(def t () (S 2) (S 1))")?;
    for (seed, size) in (0..).zip([0, 1, 2, 9, 200, 3_000, 65_536]) {
        for repeated in [false, true] {
            if repeated && size < 2 {
                continue;
            }
            let mut random = Random::new(seed);
            let mut script = base.clone();
            let mut params: Vec<String> = (0..size).map(|at| format!("p{at}")).collect();
            if repeated {
                let from = random.below(size - 1);
                let name = params.get(from).cloned().ok_or("no name")?;
                *params.last_mut().ok_or("no name")? = name;
            }
            script.header().ok_or("no header")?.level_params = params;
            for max_steps in [1, 50, u64::try_from(size).unwrap_or(0) * 8 + 200, u64::MAX] {
                let limits = Limits {
                    max_steps,
                    ..LIMITS
                };
                let setup = Setup {
                    limits,
                    ..Setup::PLAIN
                };
                let opened = Session::open(&script, setup);
                let mut session = opened.map_err(|err| format!("{err:?}"))?;
                let found = session.run(&script);
                let spent = session.checker.steps;
                let paid = u64::try_from(size).is_ok_and(|size| size <= max_steps);
                if !paid {
                    assert_eq!(found, Err(KernelError::StepLimitExceeded), "{size}");
                } else if repeated {
                    assert_eq!(Verdict::from(&found), Verdict::Reject, "{size} {found:?}");
                } else if max_steps > 50 {
                    assert_eq!(found, Ok(()), "{size} {max_steps}");
                    assert!(usize::try_from(spent).is_ok_and(|spent| spent >= size));
                }
            }
        }
    }
    Ok(())
}

fn opened(script: &Script) -> Made<Session> {
    let mut session = Session::open(script, Setup::PLAIN).map_err(|err| format!("{err:?}"))?;
    session.run(script).map_err(|err| format!("{err:?}"))?;
    Ok(session)
}

fn filled(core: &mut Core<'_>, random: &mut Random) -> Result<bool, Code> {
    let nat = core.named(Word::Nat)?;
    let name = core.word(Word::Eq);
    let mut found = Vec::new();
    let mut level = core.levels.zero();
    let mut rooted = false;
    for _ in 0..=random.below(5) {
        for _ in 0..random.below(3) {
            level = core.levels.succ(level).ok_or(Fail::Nodes)?;
        }
        let levels = core.heap.terms.level_list(&[level])?;
        found.push(core.heap.make(Cell::Const { name, levels })?);
    }
    for &at in &found {
        for step in 0..random.below(5) {
            let ty = core.infer(at)?;
            rooted = true;
            match step {
                0 => core.whnf(ty, Mode::Full).map(|_| ())?,
                1 => core.infer(ty).map(|_| ())?,
                2 => core.quote(ty).map(|_| ())?,
                3 => {
                    if let Some(constant) = core.constant(name) {
                        core.imported(constant.ty).map(|_| ())?;
                    }
                }
                _ => assert!(!core.conv(at, nat)?),
            }
        }
    }
    Ok(rooted)
}

#[test]
fn clearing_the_heap_empties_every_cache_whatever_filled_it() -> Made<()> {
    let mut session = opened(&library(STYLES[0])?)?;
    let work = |core: &mut Core<'_>| {
        let mut used = 0_usize;
        for seed in 0..400 {
            let mut random = Random::new(seed);
            core.steps = 0;
            let mut rooted = false;
            let pending = random.below(2) == 0;
            for before in [true, false] {
                if before || random.below(3) != 0 {
                    let found = filled(core, &mut random);
                    assert!(found.is_ok(), "{seed} {found:?}");
                    rooted |= found == Ok(true);
                }
                if before && pending {
                    core.caches.begin_pending();
                }
            }
            let held: usize = core.caches.held().iter().sum();
            assert_eq!(core.heap.root_parts(1).is_some(), rooted, "{seed}");
            assert!(held > 0 || !rooted, "{seed}");
            used += usize::from(rooted);
            core.reset();
            for ended in [false, true] {
                if ended && pending {
                    core.caches.end_pending();
                }
                assert_eq!(core.caches.held().iter().sum::<usize>(), 0, "{seed}");
                assert_eq!(core.quote_map.held(), 0, "{seed}");
                assert_eq!(core.import_cache.held(), 0, "{seed}");
                assert_eq!(core.heap.root_parts(1), None);
            }
        }
        assert!(used > 200, "{used}");
    };
    let own = &mut session.own.store;
    let result = session.checker.inside(own, work);
    result.map_err(|err| format!("{err:?}"))
}

#[test]
fn handles_are_stored_exactly_when_their_table_has_them() -> Made<()> {
    let mut session = opened(&library(STYLES[0])?)?;
    let work = |core: &mut Core<'_>| {
        let invalid = Code::from(Fail::Invalid);
        let (mut kept, mut refused) = (0, 0);
        for seed in 0..2_000 {
            let mut random = Random::new(seed);
            core.steps = 0;
            let sizes = [
                core.levels.len(),
                core.library.params_len(),
                core.heap.size(),
                core.heap.size(),
            ];
            let kind = random.below(sizes.len());
            let len = sizes.get(kind).copied().unwrap_or(0);
            let past = random.below(3) != 0;
            let id = match (past, random.below(2)) {
                (false, _) => u32::try_from(random.below(len)).unwrap_or(0),
                (true, 0) => u32::try_from(len + random.below(1 << 20)).unwrap_or(0),
                _ => u32::MAX - u32::try_from(random.below(1 << 20)).unwrap_or(0),
            };
            let size = core.heap.size();
            let cell = core.heap.cell(Val(id));
            let (found, known) = match kind {
                0 => (core.sort(LevelId(id)).map(|_| ()), !past),
                1 => (core.root(id, 0).map(|_| ()), !past),
                2 => {
                    let term = core.make(Node::FVar { id, level: 1 });
                    let found = term.and_then(|term| core.eval(term, &Scope::empty()));
                    (found.map(|_| ()), matches!(cell, Cell::Local { .. }))
                }
                _ => {
                    if cell != Cell::Void {
                        continue;
                    }
                    assert_eq!(core.whnf(Val(id), Mode::Full), Err(invalid));
                    (core.infer(Val(id)).map(|_| ()), false)
                }
            };
            assert_eq!(found, if known { Ok(()) } else { Err(invalid) }, "{seed}");
            if !known && kind < 2 {
                assert_eq!(core.heap.size(), size, "{seed}");
            }
            count(if known { &mut kept } else { &mut refused });
        }
        assert!(kept > 200 && refused > 800, "{kept} {refused}");
    };
    let own = &mut session.own.store;
    let result = session.checker.inside(own, work);
    result.map_err(|err| format!("{err:?}"))
}

#[test]
fn a_failed_checker_stays_failed() -> Made<()> {
    let base = library(STYLES[0])?;
    for item in 0..base.items.len() {
        let mut script = base.clone();
        script.items.truncate(item);
        let mut session = opened(&script)?;
        let next = base.items.get(item).cloned().unwrap_or_default();
        let twice = [next.as_slice(), &next].concat();
        assert!(session.admit(&twice).is_err());
        assert_eq!(session.admit(&next), Err(KernelError::InvalidExpr));
    }
    Ok(())
}

#[test]
fn deep_lambdas_in_empty_and_nested_scopes_agree_with_the_tree_checker() -> Made<()> {
    let all = setups();
    for depth in [130_usize, 160] {
        for nested in [false, true] {
            for broken in [false, true] {
                let mut ty = format!("#{depth}");
                let mut body = if broken {
                    format!("#{depth}")
                } else {
                    String::from("#0")
                };
                for idx in (0..depth).rev() {
                    ty = format!("(! (_ #{idx}) {ty})");
                    body = format!("(\\ (_ #{idx}) {body})");
                }
                ty = format!("(! (_ Prop) {ty})");
                body = format!("(\\ (_ Prop) {body})");
                let text = if nested {
                    format!(
                        "(def deepTy () Prop {ty})\n(def deep () (! (_ Prop) (_ Prop) (_ Prop) (_ Prop) deepTy) (\\ (_ Prop) (_ Prop) (_ Prop) (_ Prop) {body}))\n"
                    )
                } else {
                    format!("(def deep () {ty} {body})\n")
                };
                let script = Script::parse(&text)?;
                let found = agreed("deep_lambda", &script, &all)?;
                let expected = if broken {
                    Verdict::Reject
                } else {
                    Verdict::Accept
                };
                assert_eq!(
                    found, expected,
                    "depth={depth} nested={nested} broken={broken}"
                );
            }
        }
    }
    Ok(())
}

#[test]
fn work_on_an_application_costs_a_step_for_each_argument() -> Made<()> {
    let mut session = opened(&library(STYLES[0])?)?;
    session
        .checker
        .inside(&mut session.own.store, |c| {
            for count in [1_usize, 2, 3, 7, 64, 1_000, 20_000] {
                let ty = c.named(Word::Nat).unwrap_or(Val::NONE);
                let [h, o] = [0, 1].map(|l| c.heap.local(l, ty).unwrap_or(Val::NONE));
                let at = c.heap.apply(h, &vec![o; count]).unwrap_or(Val::NONE);
                let (least, before) = (u64::try_from(count).unwrap_or(u64::MAX), c.heap.size());
                c.steps = 0;
                let ok = c
                    .applied(at, o)
                    .is_ok_and(|v| c.arity(v) == count.saturating_add(1));
                assert!(
                    ok && if count <= FLAT_APP_LIMIT {
                        c.steps >= least
                    } else {
                        c.steps == 0 && c.heap.size().saturating_sub(before) <= 1
                    }
                );
                c.steps = 0;
                assert!(
                    c.run(at, c.args.len(), Mode::Full, None)
                        .is_ok_and(|n| n.value() == at)
                        && c.steps >= least
                );
                c.steps = 0;
                assert!(c.quote(at).is_ok() && c.steps >= least);
            }
        })
        .map_err(|err| format!("{err:?}"))
}

#[derive(Clone, Copy, Debug)]
enum Walk {
    Evaluate,
    Extend,
    Infer,
    Check,
    Fit,
    SharedPrefix,
    SkippedPrefix,
    Unfold,
    StructEta,
    RecursorEta,
    Descend,
    Pick,
    Search,
    Family,
}

const WALKS: [Walk; 14] = [
    Walk::Evaluate,
    Walk::Extend,
    Walk::Infer,
    Walk::Check,
    Walk::Fit,
    Walk::SharedPrefix,
    Walk::SkippedPrefix,
    Walk::Unfold,
    Walk::StructEta,
    Walk::RecursorEta,
    Walk::Descend,
    Walk::Pick,
    Walk::Search,
    Walk::Family,
];

fn wide(count: usize) -> Made<Script> {
    let many = |text: &str| format!("{text} ").repeat(count);
    let numbered = |make: &dyn Fn(usize) -> String| (0..count).map(make).collect::<String>();
    let fields = numbered(&|at| format!("(x{at} N) "));
    let names = numbered(&|at| format!("x{at} "));
    Script::parse(&format!(
        "(axiom N () Type) (axiom o () N) (axiom P () (-> N Prop)) (axiom Q () Prop)
        (axiom c () (-> {ns} N)) (def d () (-> {ns} N) c) (axiom q () (-> {qs} N))
        (def w () (-> N N) (\\ (x N) (c {xs})))
        (data T () 0 0 0 - Type ((T.mk {count} (-> {ns} T)))
          ((T.rec (u) n 1 1 ((m (-> T (S u))) (f (! {fields} (m (T.mk {names}))))) (! (t T) (m t))
            ((T.mk {count} (\\ {fields} (f {names})))))))
        (def e () (-> N T) (\\ (x N) (T.mk {xs})))
        (data K () {count} 1 0 - (! {fields} (z N) Prop) ((K.mk 0 (! {fields} (K {names} o))))
          ((K.rec (u) k 1 1 ({fields} (m (! (z N) (h (K {names} z)) (S u))) (f (m o (K.mk {names}))))
            (! (z N) (h (K {names} z)) (m z h)) ((K.mk 0 f)))))",
        ns = many("N"),
        qs = many("Q"),
        xs = many("x"),
    ))
}

struct Spine {
    ty: Val,
    head: Val,
    locals: [Val; 3],
    args: Vec<Val>,
    whole: Val,
    function: super::term::TermId,
    arg: super::term::TermId,
}

fn named(core: &Core<'_>, text: &str) -> Result<NameId, Code> {
    core.names
        .lookup(text)
        .ok_or_else(|| Code::from(Fail::Invalid))
}

fn constant(core: &mut Core<'_>, text: &str) -> Result<Val, Code> {
    let name = named(core, text)?;
    core.heap.make(Cell::Const { name, levels: 0 })
}

fn spine(core: &mut Core<'_>, count: usize) -> Result<Spine, Code> {
    let ty = constant(core, "N")?;
    let domain = core.quote(ty)?;
    let mut arrows = domain;
    for _ in 0..=count {
        arrows = core.make(Node::Pi(domain, arrows))?;
    }
    let arrows = core.open_term(arrows)?;
    let head = core.heap.local(0, arrows)?;
    let [first, second, third] = [1, 2, 3].map(|level| core.heap.local(level, ty));
    let locals = [first?, second?, third?];
    let args = vec![locals[0]; count];
    Ok(Spine {
        ty,
        head,
        locals,
        whole: core.heap.apply(head, &args)?,
        args,
        function: core.make(Node::BVar(1))?,
        arg: core.make(Node::BVar(0))?,
    })
}

fn typed(core: &mut Core<'_>, left: Val, right: Val) -> Result<(Val, Val), Code> {
    core.infer(left)?;
    core.infer(right)?;
    Ok((left, right))
}

fn fitting(core: &mut Core<'_>, own: &Spine) -> Result<(Val, Val), Code> {
    let (family, last) = (constant(core, "P")?, constant(core, "o")?);
    let subject = core.heap.app(own.whole, last)?;
    let claim = core.heap.app(family, subject)?;
    let proof = core.heap.local(4, claim)?;
    let (family, last, result) = (core.quote(family)?, core.quote(last)?, core.quote(own.ty)?);
    let subject = core.heap.terms.app(own.arg, last)?;
    let claim = core.heap.terms.app(family, subject)?;
    let arrow = core.make(Node::Pi(claim, result))?;
    let scope = core.heap.bind(&Scope::empty(), own.whole)?;
    let arrow = core.eval(arrow, &scope)?;
    Ok((core.heap.local(5, arrow)?, proof))
}

fn expanded(core: &mut Core<'_>, own: &Spine, recursor: bool) -> Result<(Val, Val), Code> {
    let ty = constant(core, "T")?;
    let subject = core.heap.local(8, ty)?;
    if recursor {
        let one = core.levels.succ(core.levels.zero()).ok_or(Fail::Nodes)?;
        let levels = core.heap.terms.level_list(&[one])?;
        let name = named(core, "T.rec")?;
        let head = core.heap.make(Cell::Const { name, levels })?;
        let args = [subject, own.head, own.locals[1]];
        return Ok((core.heap.apply(head, &args)?, subject));
    }
    let (name, maker) = (named(core, "T")?, constant(core, "T.mk")?);
    let mut fields = Vec::new();
    for idx in (0..own.args.len()).rev() {
        let idx = u32::try_from(idx).map_err(|_| Fail::Nodes)?;
        fields.push(core.projection(name, idx, subject)?);
    }
    let built = core.heap.apply(maker, &fields)?;
    typed(core, built, subject)
}

fn goal(core: &mut Core<'_>, walk: Walk, own: &Spine) -> Result<(Val, Val), Code> {
    let [first, second, third] = own.locals;
    Ok(match walk {
        Walk::Evaluate | Walk::Extend | Walk::Check => (own.head, first),
        Walk::Infer => {
            let head = constant(core, "c")?;
            core.infer(head)?;
            (core.heap.apply(head, &own.args)?, first)
        }
        Walk::Fit => fitting(core, own)?,
        Walk::SharedPrefix => {
            let left = core.heap.app(own.whole, second)?;
            let right = core.heap.app(own.whole, third)?;
            let key = super::table::pair(second.0, third.0);
            core.caches.conv.set(key, 1);
            typed(core, left, right)?
        }
        Walk::SkippedPrefix => {
            let (head, claim) = (constant(core, "q")?, constant(core, "Q")?);
            let proofs = [core.heap.local(6, claim)?, core.heap.local(7, claim)?];
            let [left, right] = proofs.map(|proof| vec![proof; own.args.len()]);
            let left = core.heap.apply(head, &left)?;
            let right = core.heap.apply(head, &right)?;
            typed(core, left, right)?
        }
        Walk::Unfold => {
            let (defined, head) = (constant(core, "d")?, constant(core, "c")?);
            let left = core.heap.apply(defined, &own.args)?;
            let right = core.heap.apply(head, &own.args)?;
            typed(core, left, right)?
        }
        Walk::StructEta | Walk::RecursorEta => {
            expanded(core, own, matches!(walk, Walk::RecursorEta))?
        }
        Walk::Descend => {
            let head = constant(core, "w")?;
            (core.heap.app(head, first)?, first)
        }
        Walk::Search => {
            let head = constant(core, "d")?;
            (core.heap.apply(head, &own.args)?, third)
        }
        Walk::Family => {
            let (head, last) = (constant(core, "K")?, constant(core, "o")?);
            let whole = [&[last], own.args.as_slice()].concat();
            let claim = core.heap.apply(head, &whole)?;
            (core.heap.local(4, claim)?, first)
        }
        Walk::Pick => {
            let head = constant(core, "e")?;
            let subject = core.heap.app(head, first)?;
            let name = named(core, "T")?;
            (core.projection(name, 0, subject)?, first)
        }
    })
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct Walked {
    found: Result<(), Code>,
    steps: u64,
    built: usize,
}

fn walked(
    core: &mut Core<'_>,
    walk: Walk,
    count: usize,
    budget: Option<u64>,
) -> Result<Walked, Code> {
    (core.steps, core.ceiling) = (0, core.limits.max_steps);
    core.reset();
    let own = spine(core, count)?;
    let (left, right) = goal(core, walk, &own)?;
    let times = if matches!(walk, Walk::Fit) { 1 } else { count };
    let mut term = own.function;
    for _ in 0..times {
        term = core.heap.terms.app(term, own.arg)?;
    }
    let outer = core.heap.bind(&Scope::empty(), left)?;
    let scope = core.heap.bind(&outer, right)?;
    let look = core.look(left)?;
    let size = core.heap.size();
    (core.steps, core.ceiling) = (0, budget.unwrap_or(core.limits.max_steps));
    let found = match walk {
        Walk::Evaluate => core.eval(term, &scope).map(|found| found == own.whole),
        Walk::Extend => core
            .applied(own.whole, right)
            .map(|f| core.arity(f) == count.saturating_add(1)),
        Walk::Infer => core.infer(left).map(|found| found == own.ty),
        Walk::Check | Walk::Fit => core.check(term, &scope, false).map(|_| true),
        Walk::RecursorEta | Walk::Descend => {
            core.whnf(left, Mode::Full).map(|f| core.arity(f) == count)
        }
        Walk::Pick => core.whnf(left, Mode::Full).map(|found| found == right),
        Walk::Search => core.returns(left, &look, right).map(|found| !found),
        Walk::Family => core.k_applies(left, named(core, "K")?, named(core, "K.mk")?, count),
        _ => core.conv(left, right),
    };
    Ok(Walked {
        found: found.map(|right| assert!(right, "{walk:?} {count}")),
        steps: core.steps,
        built: core.heap.size().saturating_sub(size),
    })
}

#[test]
fn no_path_walks_arguments_it_has_not_paid_for() -> Made<()> {
    for count in [8_usize, 9, 63, 64, 120] {
        let mut session = opened(&wide(count)?)?;
        session
            .checker
            .inside(&mut session.own.store, |core| {
                let least = u64::try_from(count.wrapping_shr(STRIDE_BITS)).unwrap_or(u64::MAX);
                for walk in WALKS {
                    let free = walked(core, walk, count, None);
                    if matches!(walk, Walk::Extend) && count > FLAT_APP_LIMIT {
                        assert!(
                            free.is_ok_and(|f| f.found.is_ok() && f.steps == 0 && f.built <= 1)
                        );
                        continue;
                    }
                    let whole = free.map_or(0, |f| f.steps);
                    let floor = if matches!(walk, Walk::Fit) && count >= FLAT_APP_LIMIT {
                        1
                    } else {
                        least
                    };
                    assert!(
                        free.is_ok_and(|f| f.found.is_ok()) && whole >= floor,
                        "{walk:?} {count}"
                    );
                    assert_eq!(walked(core, walk, count, Some(whole)), free);
                    for b in (0..floor).chain([whole >> 1, whole - 1]) {
                        let (r, cap) = (
                            walked(core, walk, count, Some(b)),
                            usize::try_from(b + 1).unwrap_or(0) << STRIDE_BITS,
                        );
                        assert!(r.is_ok_and(|r| r.found == Err(Code::BUDGET)
                            && r.built <= cap
                            && (!matches!(walk, Walk::Search) || r.steps == b + 1)));
                    }
                }
                (core.steps, core.ceiling) = (0, core.limits.max_steps);
                let far = spine(core, 50_000).and_then(|own| {
                    let look = core.look(own.whole)?;
                    core.steps = 0;
                    Ok((core.returns(own.whole, &look, own.locals[2])?, core.steps))
                });
                assert_eq!(far, Ok((false, ALIGN_BUDGET + 1)));
            })
            .map_err(|err| format!("{err:?}"))?;
    }
    Ok(())
}

fn deep_telescope(first: &str, depth: usize, uses: usize) -> String {
    let var = |at: usize, under: usize| {
        let outer = depth.saturating_sub(1).saturating_sub(at);
        format!("(P #{})", outer.saturating_add(under))
    };
    let mut text = format!(
        "(! (_ (-> {} {})) {})",
        var(uses, 0),
        var(uses, 1),
        var(0, 1)
    );
    for at in (0..depth).rev() {
        let domain = if at == 0 { first } else { "N" };
        text = format!("(! (_ {domain}) {text})");
    }
    text
}

#[test]
fn convertible_telescopes_agree_with_the_tree_checker_at_every_depth() -> Made<()> {
    let all = setups();
    for depth in [2_usize, 31, 32, 33, 127, 128, 129, 130, 161] {
        for (own, other) in [("N", "I"), ("I", "N")] {
            for (uses, claimed) in [(0, 0), (1, 1), (0, 1), (1, 0)] {
                let known = deep_telescope(own, depth, uses);
                let goal = deep_telescope(other, depth, claimed);
                let text = format!(
                    "(axiom N () Type) (axiom P () (-> N Prop)) (def I () Type N)
                    (axiom t () {known}) (thm h () {goal} t)"
                );
                let found = agreed("deep_telescope", &Script::parse(&text)?, &all)?;
                let expected = if uses == claimed {
                    Verdict::Accept
                } else {
                    Verdict::Reject
                };
                assert_eq!(found, expected, "{depth} {own} {uses} {claimed}");
            }
        }
    }
    Ok(())
}

#[test]
fn batched_binder_quoting_and_min_level_pruning_preserve_open_and_shadowed_binders() -> Made<()> {
    let mut text = String::from(FAMILIES);
    text.push_str(
        "(def mixed () (! (n Nat) (_ (Vec n)) (_ Nat) (_ Nat) (-> Nat (Vec n))) (\\ (n Nat) (v (Vec n)) (_ Nat) (_ Nat) (_ Nat) v))\n",
    );
    text.push_str(
        "(def shadow () (! (_ Nat) (_ Nat) (_ Nat) (_ Nat) Nat) (\\ (_ Nat) (_ Nat) (_ Nat) (w Nat) w))\n",
    );
    text.push_str(
        "(def shadow_outer () (! (n Nat) (_ (Vec n)) (_ Nat) (_ Nat) Nat) (\\ (n Nat) (_ (Vec n)) (_ Nat) (_ Nat) n))\n",
    );
    let script = Script::parse(&text)?;
    let all = setups();
    assert_eq!(agreed("batched_quote", &script, &all)?, Verdict::Accept);

    let broken = Script::parse(&format!(
        "{text}(def bad () (! (_ Nat) (_ Nat) (n Nat) (_ (Vec n)) (Vec n)) (\\ (a Nat) (_ Nat) (n Nat) (v (Vec n)) (Vec.cons a n v)))\n"
    ))?;
    assert_eq!(agreed("batched_quote_bad", &broken, &all)?, Verdict::Reject);

    for switches in [Switches::ALL, without(7), without(8), Switches::NONE] {
        let setup = Setup {
            switches,
            ..Setup::PLAIN
        };
        let mut session = Session::open(&script, setup).map_err(|err| format!("{err:?}"))?;
        session.run(&script).map_err(|err| format!("{err:?}"))?;
        let own = &mut session.own.store;
        session
            .checker
            .inside(own, |core| {
                let defs: Vec<_> = core
                    .library
                    .constants
                    .iter()
                    .rev()
                    .take(3)
                    .copied()
                    .collect();
                for constant in defs {
                    let imported_a = core.imported(constant.ty);
                    let imported_b = core.imported(constant.ty);
                    assert_eq!(imported_a, imported_b, "{switches:?}");
                    let ty_term = imported_a.unwrap_or(constant.ty);
                    if let Ok(val) = core.open_term(ty_term)
                        && let Ok(quoted_term) = core.quote(val)
                    {
                        assert_eq!(core.equal(ty_term, quoted_term), Ok(true), "{switches:?}");
                    }
                    if let super::constant::Kind::Definition { value, .. } = constant.kind {
                        let val_term = core.imported(value).unwrap_or(value);
                        if let Ok(val) = core.open_term(val_term) {
                            let quoted_val = core.quote(val);
                            assert!(quoted_val.is_ok(), "{switches:?}");
                            if let Ok(quoted_val) = quoted_val {
                                assert_eq!(
                                    core.equal(val_term, quoted_val),
                                    Ok(true),
                                    "{switches:?}"
                                );
                            }
                            if let Ok(domain) = core.domain(val)
                                && let Ok(outer) = core.open_with(&[val], domain)
                                && let Ok(partial) = core.codomain(val, outer)
                                && let Ok(quoted_open) = core.quote(partial)
                                && let Ok(reopened) = core.open_term(quoted_open)
                            {
                                assert_eq!(core.conv(partial, reopened), Ok(true), "{switches:?}");
                                let closed = core.abstracted(quoted_open, &[outer.0]);
                                assert!(closed.is_ok(), "{switches:?}");
                            }
                        }
                    }
                    core.reset();
                    assert_eq!(core.quote_map.held(), 0);
                    assert_eq!(core.import_cache.held(), 0);
                }
            })
            .map_err(|err| format!("{err:?}"))?;
    }
    Ok(())
}

fn assert_depends_ceilings(core: &mut Core<'_>, switches: Switches) -> Made<()> {
    let nat = core
        .word_app(Word::Nat, &[])
        .map_err(|e| format!("{e:?}"))?;
    let zero = core
        .word_app(Word::Zero, &[])
        .map_err(|e| format!("{e:?}"))?;
    let x = core.var(nat).map_err(|e| format!("{e:?}"))?;
    let y = core.var(nat).map_err(|e| format!("{e:?}"))?;
    let closed_app = core
        .word_app(Word::Succ, &[zero])
        .map_err(|e| format!("{e:?}"))?;
    let open_hit = core
        .word_app(Word::Add, &[x, nat])
        .map_err(|e| format!("{e:?}"))?;
    let open_miss = core
        .word_app(Word::Add, &[y, nat])
        .map_err(|e| format!("{e:?}"))?;
    let dag_closed = core
        .word_app(Word::Add, &[nat, nat])
        .map_err(|e| format!("{e:?}"))?;
    let single_x = [x];
    let single_y = [y];
    let empty: [super::term::TermId; 0] = [];
    let cases: [(
        &str,
        super::term::TermId,
        &[super::term::TermId],
        bool,
        bool,
    ); 8] = [
        ("closed_nat", nat, &single_x, false, true),
        ("direct_var_hit", x, &single_x, true, true),
        ("direct_var_below_min", x, &single_y, false, true),
        ("empty_vars", nat, &empty, false, true),
        ("closed_app", closed_app, &single_x, false, true),
        ("open_hit", open_hit, &single_x, true, false),
        ("open_miss", open_miss, &single_x, false, false),
        ("dag_closed", dag_closed, &single_x, false, true),
    ];
    let saved_max = core.limits.max_steps;
    let saved_ceiling = core.ceiling;
    for (label, term, vars, expected, exact_one) in cases {
        core.limits.max_steps = core.steps.saturating_add(10_000);
        core.ceiling = core.steps;
        assert_eq!(
            super::fuel::depends(core, term, vars),
            Err(Code::BUDGET),
            "{label} {switches:?} budget=0"
        );
        core.limits.max_steps = core.steps;
        core.ceiling = core.steps;
        assert_eq!(
            super::fuel::depends(core, term, vars),
            Err(Code::STEPS),
            "{label} {switches:?} max_steps=0"
        );
        core.limits.max_steps = core.steps.saturating_add(10_000);
        core.ceiling = core.limits.max_steps;
        let start = core.steps;
        let found = super::fuel::depends(core, term, vars);
        let needed = core.steps.saturating_sub(start);
        assert_eq!(found, Ok(expected), "{label} {switches:?}");
        assert!(needed >= 1, "{label} {switches:?} charged {needed}");
        if exact_one {
            assert_eq!(needed, 1, "{label} {switches:?}");
        }
        for budget in 0..needed {
            core.limits.max_steps = core.steps.saturating_add(10_000);
            core.ceiling = core.steps.saturating_add(budget);
            assert_eq!(
                super::fuel::depends(core, term, vars),
                Err(Code::BUDGET),
                "{label} {switches:?} budget={budget}/{needed}"
            );
        }
        core.limits.max_steps = core.steps.saturating_add(10_000);
        core.ceiling = core.steps.saturating_add(needed);
        assert_eq!(
            super::fuel::depends(core, term, vars),
            Ok(expected),
            "{label} {switches:?} exact budget={needed}"
        );
    }
    core.limits.max_steps = saved_max;
    core.ceiling = saved_ceiling;
    Ok(())
}

fn assert_closed_bit_step(
    core: &mut Core<'_>,
    switches: Switches,
    word: Word,
    found_loop: &super::fuel::Loop,
    closed_step: super::term::TermId,
    vars: [super::term::TermId; 3],
) {
    let [k, sx, sy] = vars;
    let before_max = core.limits.max_steps;
    let before_ceiling = core.ceiling;
    core.limits.max_steps = core.steps.saturating_add(10_000);
    core.ceiling = core.steps;
    assert_eq!(
        super::fuel::bit_step(core, word, found_loop, closed_step, k, sx, sy),
        Err(Code::BUDGET),
        "closed bit_step {word:?} {switches:?} budget=0"
    );
    core.limits.max_steps = core.steps;
    core.ceiling = core.steps;
    assert_eq!(
        super::fuel::bit_step(core, word, found_loop, closed_step, k, sx, sy),
        Err(Code::STEPS),
        "closed bit_step {word:?} {switches:?} max_steps=0"
    );
    core.limits.max_steps = core.steps.saturating_add(10_000);
    core.ceiling = core.steps.saturating_add(1);
    assert_eq!(
        super::fuel::bit_step(core, word, found_loop, closed_step, k, sx, sy),
        Err(Code::BUDGET),
        "closed bit_step {word:?} {switches:?} budget=1"
    );
    core.limits.max_steps = core.steps.saturating_add(10_000);
    core.ceiling = core.limits.max_steps;
    let start = core.steps;
    assert_eq!(
        super::fuel::bit_step(core, word, found_loop, closed_step, k, sx, sy),
        Ok(false),
        "closed bit_step {word:?} {switches:?}"
    );
    assert!(
        core.steps.saturating_sub(start) >= 2,
        "closed bit_step {word:?} {switches:?} undercharged"
    );
    core.limits.max_steps = before_max;
    core.ceiling = before_ceiling;
}

fn assert_real_bit_step(
    core: &mut Core<'_>,
    switches: Switches,
    word: Word,
    found_loop: &super::fuel::Loop,
    step: super::term::TermId,
    vars: [super::term::TermId; 3],
) {
    let [k, sx, sy] = vars;
    let before_max = core.limits.max_steps;
    let before_ceiling = core.ceiling;
    core.limits.max_steps = core.steps.saturating_add(500_000);
    core.ceiling = core.steps;
    assert_eq!(
        super::fuel::bit_step(core, word, found_loop, step, k, sx, sy),
        Err(Code::BUDGET),
        "real bit_step {word:?} {switches:?} budget=0"
    );
    core.limits.max_steps = core.steps;
    core.ceiling = core.steps;
    assert_eq!(
        super::fuel::bit_step(core, word, found_loop, step, k, sx, sy),
        Err(Code::STEPS),
        "real bit_step {word:?} {switches:?} max_steps=0"
    );
    core.limits.max_steps = core.steps.saturating_add(500_000);
    core.ceiling = core.limits.max_steps;
    let start = core.steps;
    assert_eq!(
        super::fuel::bit_step(core, word, found_loop, step, k, sx, sy),
        Ok(true),
        "real bit_step {word:?} {switches:?}"
    );
    let needed = core.steps.saturating_sub(start);
    assert!(needed > 0, "real bit_step {word:?} charged 0");
    if switches == Switches::NONE {
        let probes = [
            0_u64,
            1,
            2,
            3,
            7,
            15,
            needed.wrapping_shr(1),
            needed.saturating_sub(1),
        ];
        for budget in probes {
            if budget >= needed {
                continue;
            }
            core.limits.max_steps = core.steps.saturating_add(500_000);
            core.ceiling = core.steps.saturating_add(budget);
            assert_eq!(
                super::fuel::bit_step(core, word, found_loop, step, k, sx, sy),
                Err(Code::BUDGET),
                "real bit_step {word:?} budget={budget}/{needed}"
            );
        }
        core.limits.max_steps = core.steps.saturating_add(500_000);
        core.ceiling = core.steps.saturating_add(needed);
        assert_eq!(
            super::fuel::bit_step(core, word, found_loop, step, k, sx, sy),
            Ok(true),
            "real bit_step {word:?} exact budget={needed}"
        );
    }
    core.limits.max_steps = before_max;
    core.ceiling = before_ceiling;
}

fn assert_bit_step_ceilings(core: &mut Core<'_>, switches: Switches) -> Made<()> {
    let nat = core
        .word_app(Word::Nat, &[])
        .map_err(|e| format!("{e:?}"))?;
    let zero = core
        .word_app(Word::Zero, &[])
        .map_err(|e| format!("{e:?}"))?;
    let x = core.var(nat).map_err(|e| format!("{e:?}"))?;
    let y = core.var(nat).map_err(|e| format!("{e:?}"))?;
    let k = core.var(nat).map_err(|e| format!("{e:?}"))?;
    let sx = core
        .word_app(Word::Succ, &[x])
        .map_err(|e| format!("{e:?}"))?;
    let sy = core
        .word_app(Word::Succ, &[y])
        .map_err(|e| format!("{e:?}"))?;
    let sk = core
        .word_app(Word::Succ, &[k])
        .map_err(|e| format!("{e:?}"))?;
    let closed_lam = core
        .make(Node::Lam(nat, zero))
        .map_err(|e| format!("{e:?}"))?;
    core.open_term(nat).map_err(|e| format!("{e:?}"))?;
    core.reduce(zero).map_err(|e| format!("{e:?}"))?;

    for word in [Word::Land, Word::Lor, Word::Xor] {
        let constant = core
            .constant(core.word(word))
            .ok_or_else(|| format!("missing {word:?}"))?;
        let super::constant::Kind::Definition { value, .. } = constant.kind else {
            return Err(format!("not def {word:?}"));
        };
        let imported = core.imported(value).map_err(|e| format!("{e:?}"))?;
        let found_loop = super::fuel::find_loop(core, imported, x, y, sx)
            .map_err(|e| format!("{e:?}"))?
            .ok_or_else(|| format!("missing loop {word:?}"))?;
        let step =
            super::fuel::enter_loop(core, &found_loop, sk, sx, sy).map_err(|e| format!("{e:?}"))?;
        for closed_step in [zero, closed_lam] {
            assert_closed_bit_step(core, switches, word, &found_loop, closed_step, [k, sx, sy]);
        }
        assert_real_bit_step(core, switches, word, &found_loop, step, [k, sx, sy]);
    }
    Ok(())
}

#[test]
fn fuel_depends_and_bit_step_fail_closed_at_exhausted_step_ceilings() -> Made<()> {
    let script = library(STYLES.first().copied().ok_or("missing style")?)?;
    for switches in [Switches::ALL, Switches::NONE] {
        let setup = Setup {
            switches,
            ..Setup::PLAIN
        };
        let mut session = Session::open(&script, setup).map_err(|err| format!("{err:?}"))?;
        session.run(&script).map_err(|err| format!("{err:?}"))?;
        let own = &mut session.own.store;
        let mut outcome: Made<()> = Ok(());
        session
            .checker
            .inside(own, |core| {
                outcome = assert_depends_ceilings(core, switches)
                    .and_then(|()| assert_bit_step_ceilings(core, switches));
            })
            .map_err(|err| format!("{err:?}"))?;
        outcome?;
    }
    Ok(())
}

fn single_binder_quote(core: &mut Core<'_>, at: Val) -> super::fail::Res<super::term::TermId> {
    match core.heap.cell(at) {
        cell @ (Cell::Lam { .. } | Cell::Pi { .. } | Cell::PiOf(_)) => {
            let domain = core.domain(at)?;
            let local = core.open_with(&[at], domain)?;
            let body = core.codomain(at, local)?;
            let body = single_binder_quote(core, body)?;
            let body = core.abstracted(body, &[local.0])?;
            let ty = single_binder_quote(core, domain)?;
            if matches!(cell, Cell::Lam { .. }) {
                core.make(Node::Lam(ty, body))
            } else {
                core.make(Node::Pi(ty, body))
            }
        }
        _ => core.quote(at),
    }
}

fn assert_random_telescope_equivalence(
    core: &mut Core<'_>,
    vec_name: NameId,
    switches: Switches,
) -> Made<()> {
    let mut random = Random::new(0x282b_2000_u64.wrapping_add(u64::from(switches.0)));
    for len in [1_usize, 2, 15, 16, 17, 18, 32, 48] {
        core.reset();
        let nat = core
            .word_app(Word::Nat, &[])
            .map_err(|e| format!("{e:?}"))?;
        let vec_const = core.con(vec_name, &[]).map_err(|e| format!("{e:?}"))?;
        let outer_n = core.var(nat).map_err(|e| format!("{e:?}"))?;
        let outer_vec = core.app(vec_const, outer_n).map_err(|e| format!("{e:?}"))?;
        let mut kinds = Vec::with_capacity(len);
        let mut nat_positions = Vec::new();
        let mut domains = Vec::with_capacity(len);
        for idx in 0..len {
            let is_lam = random.below(2) == 0;
            kinds.push(is_lam);
            let choice = random.below(3);
            let domain = if choice == 0 || nat_positions.is_empty() {
                if random.below(2) == 0 {
                    nat_positions.push(idx);
                    nat
                } else {
                    outer_vec
                }
            } else if choice == 1 {
                outer_vec
            } else {
                let target = nat_positions
                    .get(random.below(nat_positions.len()))
                    .copied()
                    .unwrap_or(0);
                let dist = u32::try_from(idx.saturating_sub(target).saturating_sub(1)).unwrap_or(0);
                let bvar = core.make(Node::BVar(dist)).map_err(|e| format!("{e:?}"))?;
                core.app(vec_const, bvar).map_err(|e| format!("{e:?}"))?
            };
            domains.push(domain);
        }
        let mut term = if let Some(&target) = nat_positions.first() {
            let dist = u32::try_from(len.saturating_sub(target).saturating_sub(1)).unwrap_or(0);
            let bvar = core.make(Node::BVar(dist)).map_err(|e| format!("{e:?}"))?;
            core.app(vec_const, bvar).map_err(|e| format!("{e:?}"))?
        } else {
            outer_vec
        };
        for (&is_lam, &domain) in kinds.iter().zip(domains.iter()).rev() {
            term = core
                .make(if is_lam {
                    Node::Lam(domain, term)
                } else {
                    Node::Pi(domain, term)
                })
                .map_err(|e| format!("{e:?}"))?;
        }
        let val = core.open_term(term).map_err(|e| format!("{e:?}"))?;
        let batched = core.quote(val);
        let reference = single_binder_quote(core, val);
        assert_eq!(batched, Ok(term), "len={len} {switches:?}");
        assert_eq!(
            batched, reference,
            "single vs batched len={len} {switches:?}"
        );
    }
    Ok(())
}

fn assert_deep_closed_and_outer_telescopes(
    core: &mut Core<'_>,
    vec_name: NameId,
    switches: Switches,
    depth: usize,
) -> Made<()> {
    core.reset();
    let nat = core
        .word_app(Word::Nat, &[])
        .map_err(|e| format!("{e:?}"))?;
    let mut closed_term = nat;
    for _ in 0..depth {
        closed_term = core
            .make(Node::Pi(nat, closed_term))
            .map_err(|e| format!("{e:?}"))?;
    }
    let closed_val = core.open_term(closed_term).map_err(|e| format!("{e:?}"))?;
    let start = core.steps;
    let closed_quoted = core.quote(closed_val);
    let closed_steps = core.steps.saturating_sub(start);
    assert_eq!(closed_quoted, Ok(closed_term), "30k closed {switches:?}");
    assert!(
        closed_steps <= 600_000,
        "30k closed steps={closed_steps} {switches:?}"
    );

    core.reset();
    let nat = core
        .word_app(Word::Nat, &[])
        .map_err(|e| format!("{e:?}"))?;
    let vec_const = core.con(vec_name, &[]).map_err(|e| format!("{e:?}"))?;
    let outer_n = core.var(nat).map_err(|e| format!("{e:?}"))?;
    let outer_vec = core.app(vec_const, outer_n).map_err(|e| format!("{e:?}"))?;
    let mut open_outer_term = outer_vec;
    for _ in 0..depth {
        open_outer_term = core
            .make(Node::Pi(outer_vec, open_outer_term))
            .map_err(|e| format!("{e:?}"))?;
    }
    let open_outer_val = core
        .open_term(open_outer_term)
        .map_err(|e| format!("{e:?}"))?;
    let start = core.steps;
    let open_outer_quoted = core.quote(open_outer_val);
    let open_outer_steps = core.steps.saturating_sub(start);
    assert_eq!(
        open_outer_quoted,
        Ok(open_outer_term),
        "30k open-outer {switches:?}"
    );
    assert!(
        open_outer_steps <= 600_000,
        "30k open-outer steps={open_outer_steps} {switches:?}"
    );
    Ok(())
}

fn assert_deep_inner_telescope(
    core: &mut Core<'_>,
    vec_name: NameId,
    switches: Switches,
    depth: usize,
) -> Made<()> {
    core.reset();
    let nat = core
        .word_app(Word::Nat, &[])
        .map_err(|e| format!("{e:?}"))?;
    let vec_const = core.con(vec_name, &[]).map_err(|e| format!("{e:?}"))?;
    let last_dist = u32::try_from(depth.saturating_sub(1)).unwrap_or(0);
    let body_bvar = core
        .make(Node::BVar(last_dist))
        .map_err(|e| format!("{e:?}"))?;
    let mut open_inner_term = core
        .app(vec_const, body_bvar)
        .map_err(|e| format!("{e:?}"))?;
    for idx in (1..depth).rev() {
        let dist = u32::try_from(idx.saturating_sub(1)).unwrap_or(0);
        let bvar = core.make(Node::BVar(dist)).map_err(|e| format!("{e:?}"))?;
        let domain = core.app(vec_const, bvar).map_err(|e| format!("{e:?}"))?;
        open_inner_term = core
            .make(Node::Pi(domain, open_inner_term))
            .map_err(|e| format!("{e:?}"))?;
    }
    open_inner_term = core
        .make(Node::Pi(nat, open_inner_term))
        .map_err(|e| format!("{e:?}"))?;
    let open_inner_val = core
        .open_term(open_inner_term)
        .map_err(|e| format!("{e:?}"))?;
    let start = core.steps;
    let open_inner_quoted = core.quote(open_inner_val);
    let open_inner_steps = core.steps.saturating_sub(start);
    assert_eq!(
        open_inner_quoted,
        Ok(open_inner_term),
        "30k open-inner {switches:?}"
    );
    assert!(
        open_inner_steps <= 1_200_000,
        "30k open-inner steps={open_inner_steps} {switches:?}"
    );
    Ok(())
}

fn assert_bound_matches_single(
    core: &mut Core<'_>,
    vec_name: NameId,
    switches: Switches,
) -> Made<()> {
    core.reset();
    let nat = core
        .word_app(Word::Nat, &[])
        .map_err(|e| format!("{e:?}"))?;
    let vec_const = core.con(vec_name, &[]).map_err(|e| format!("{e:?}"))?;
    let bound_depth = 512_usize;
    let mut vars = Vec::with_capacity(bound_depth);
    let first = core.var(nat).map_err(|e| format!("{e:?}"))?;
    vars.push(first);
    let dep_dom = core.app(vec_const, first).map_err(|e| format!("{e:?}"))?;
    for idx in 1..bound_depth {
        let ty = if idx & 1 == 0 { nat } else { dep_dom };
        let next = core.var(ty).map_err(|e| format!("{e:?}"))?;
        vars.push(next);
    }
    let bound_batched = core.bound(&vars, dep_dom, false);
    let mut bound_single = dep_dom;
    for &var in vars.iter().rev() {
        let Node::FVar { id, .. } = core.node(var) else {
            return Err(String::from("expected fvar"));
        };
        let abstracted_body = core
            .abstracted(bound_single, &[id])
            .map_err(|e| format!("{e:?}"))?;
        let ty = core.var_type(var).map_err(|e| format!("{e:?}"))?;
        bound_single = core
            .make(Node::Pi(ty, abstracted_body))
            .map_err(|e| format!("{e:?}"))?;
    }
    assert_eq!(bound_batched, Ok(bound_single), "bound 512 {switches:?}");
    Ok(())
}

#[test]
fn deep_telescope_quoting_is_linear_and_matches_single_binder_abstraction() -> Made<()> {
    let script = Script::parse(FAMILIES)?;
    let limits = Limits {
        max_steps: 20_000_000,
        max_depth: 40_000,
        max_nodes: 1 << 22,
    };

    for switches in [Switches::ALL, without(8)] {
        let setup = Setup {
            switches,
            limits,
            ..Setup::PLAIN
        };
        let mut session = Session::open(&script, setup).map_err(|err| format!("{err:?}"))?;
        session.run(&script).map_err(|err| format!("{err:?}"))?;
        let vec_name = session.own.store.intern_name("Vec").ok_or("missing Vec")?;
        let own = &mut session.own.store;
        let mut outcome: Made<()> = Ok(());
        session
            .checker
            .inside(own, |core| {
                outcome = assert_random_telescope_equivalence(core, vec_name, switches)
                    .and_then(|()| {
                        assert_deep_closed_and_outer_telescopes(core, vec_name, switches, 30_000)
                    })
                    .and_then(|()| assert_deep_inner_telescope(core, vec_name, switches, 30_000))
                    .and_then(|()| assert_bound_matches_single(core, vec_name, switches));
            })
            .map_err(|err| format!("{err:?}"))?;
        outcome?;
    }
    Ok(())
}

fn enlisted(script: &Script, setup: Setup) -> Result<Session, KernelError> {
    let mut session = Session::open(script, setup)?;
    session.enlist(script)?;
    Ok(session)
}

fn sharing(script: &mut Script) {
    let mut first: Vec<u32> = Vec::new();
    for at in 0..script.shapes.len() {
        let (before, rest) = script.shapes.split_at_mut(at);
        let Some(shape) = rest.first_mut() else {
            continue;
        };
        if let Shape::App(a, b) | Shape::Lam(a, b) | Shape::Pi(a, b) = shape {
            for child in [a, b] {
                *child = first.get(index(*child)).copied().unwrap_or(*child);
            }
        }
        let known = before.iter().position(|own| own == shape);
        first.push(u32::try_from(known.unwrap_or(at)).unwrap_or(0));
    }
}

fn grove(heights: &[usize]) -> Made<String> {
    let mut text = String::new();
    for (tree, &height) in heights.iter().enumerate() {
        write!(
            text,
            "(axiom N{tree} () Type) (axiom R{tree} () Type) (axiom O{tree} () N{tree})
            (axiom l{tree} () (-> N{tree} N{tree})) (axiom r{tree} () (-> N{tree} N{tree}))
            (axiom leaf{tree} () (-> N{tree} R{tree})) (axiom node{tree} () (-> R{tree} R{tree} R{tree}))
            (axiom P{tree} () (-> R{tree} Prop))"
        )
        .map_err(|err| format!("{err}"))?;
        let far = format!(
            "(leaf{tree} {}p{})",
            format!("(l{tree} ").repeat(9),
            ")".repeat(9)
        );
        let goal = |name: &str| {
            let grow = format!("{name}{tree}x{height}");
            format!(
                "(P{tree} (node{tree} ({grow} O{tree} O{tree}) ({grow} (l{tree} O{tree}) O{tree})))"
            )
        };
        for name in ["a", "b"] {
            write!(
                text,
                "(def {name}{tree}x0 () (-> N{tree} N{tree} R{tree})
                (\\ (q N{tree}) (p N{tree}) (node{tree} (leaf{tree} q) (leaf{tree} p))))"
            )
            .map_err(|err| format!("{err}"))?;
            for (at, next) in (0..height).zip(1_usize..) {
                let grow = format!("{name}{tree}x{at} q");
                write!(
                    text,
                    "(def {name}{tree}x{next} () (-> N{tree} N{tree} R{tree})
                    (\\ (q N{tree}) (p N{tree}) (node{tree} (node{tree} {far} {far})
                    (node{tree} ({grow} (l{tree} p)) ({grow} (r{tree} p))))))"
                )
                .map_err(|err| format!("{err}"))?;
            }
        }
        write!(
            text,
            "(thm t{tree} () (-> {} {}) (\\ (h {}) h))",
            goal("a"),
            goal("b"),
            goal("a")
        )
        .map_err(|err| format!("{err}"))?;
    }
    Ok(text)
}

fn orchard(heights: &[usize]) -> Made<Script> {
    Script::parse(&grove(heights)?)
}

fn grafted(height: usize, trees: usize) -> Made<Script> {
    let goal = |name: &str, tree: usize| {
        let grow = format!("{name}{tree}x{height}");
        format!(
            "(P{tree} (node{tree} ({grow} O{tree} O{tree}) ({grow} (l{tree} O{tree}) O{tree})))"
        )
    };
    let (first, second) = (trees.saturating_sub(2), trees.saturating_sub(1));
    let mut text = grove(&alloc::vec![height; trees])?;
    write!(
        text,
        "(axiom Q () Prop) (axiom both () (-> {} {} Q))
        (thm last () (-> {} {} Q) (\\ (h {}) (\\ (k {}) (both h k))))",
        goal("b", first),
        goal("b", second),
        goal("a", first),
        goal("a", second),
        goal("a", first),
        goal("a", second)
    )
    .map_err(|err| format!("{err}"))?;
    Script::parse(&text)
}

fn judged_keeping(
    script: &Script,
    limits: Limits,
    kept: (usize, usize),
) -> Made<Result<(), KernelError>> {
    let setup = Setup {
        limits,
        ..Setup::PLAIN
    };
    let session = match enlisted(script, setup) {
        Ok(session) => session,
        Err(err) => return Ok(Err(err)),
    };
    let fail = |err: KernelError| format!("{err:?}");
    let mut worker = session.checker.worker(&session.own.store).map_err(fail)?;
    worker.keep(kept.0, kept.1);
    let found = worker.verify(0..session.checker.len());
    Ok(found.map(|_| ()).map_err(|(_, err)| err))
}

fn least_accepted<T: Copy>(
    (mut low, mut high): (u32, u32),
    accepts: impl Fn(u32) -> Made<Result<T, KernelError>>,
) -> Made<u32> {
    while low < high {
        let middle = low.midpoint(high);
        if accepts(middle)?.is_ok() {
            high = middle;
        } else {
            low = middle.saturating_add(1);
        }
    }
    Ok(low)
}

#[test]
fn a_limit_met_on_kept_values_is_judged_with_the_warmth_an_earlier_reset_left() -> Made<()> {
    let mut script = grafted(2, 5)?;
    sharing(&mut script);
    let work = move || {
        let wide = Limits {
            max_steps: 1 << 30,
            max_depth: 1 << 15,
            ..LIMITS
        };
        let steps = |kept: (usize, usize)| {
            least_accepted((1, 1 << 20), |max_steps| {
                let max_steps = u64::from(max_steps);
                judged_keeping(&script, Limits { max_steps, ..wide }, kept)
            })
        };
        let (cold, warm) = (steps((0, 0))?, steps((usize::MAX, usize::MAX))?);
        assert!(warm < cold, "{warm} {cold}");
        let tight = Limits {
            max_steps: u64::from(cold.saturating_sub(1)),
            ..wide
        };
        let most = least_accepted((1, 1 << 20), |max_nodes| {
            let limits = Limits { max_nodes, ..tight };
            judged_keeping(&script, limits, (usize::MAX, usize::MAX))
        })?;
        let mut saved = 0_usize;
        for max_nodes in most.saturating_sub(4)..most {
            let limits = Limits { max_nodes, ..tight };
            for least in (0..index(most)).step_by(8) {
                if judged_keeping(&script, limits, (least, least))?.is_ok() {
                    let keeping = judged_keeping(&script, limits, (least, usize::MAX))?;
                    assert_eq!(keeping, Ok(()), "{least} {limits:?}");
                    saved += 1;
                }
            }
        }
        assert!(saved > 0, "{most} {warm} {cold}");
        Ok(())
    };
    on_stack(1 << 28, work)?
}

#[test]
fn a_worker_that_keeps_values_accepts_under_every_limit_a_forgetful_one_does() -> Made<()> {
    let mut script = orchard(&[2, 3, 1])?;
    sharing(&mut script);
    let work = move || {
        let wide = Limits {
            max_steps: 1 << 30,
            max_depth: 1 << 15,
            ..LIMITS
        };
        let (mut accepted, mut refused) = (0_usize, 0_usize);
        let mut compare = |limits: Limits| -> Made<()> {
            for least in [0, 40, 80, 160, 320, 640] {
                let forgetful = judged_keeping(&script, limits, (least, least))?;
                let keeping = judged_keeping(&script, limits, (least, usize::MAX))?;
                assert!(keeping.is_ok() || forgetful.is_err(), "{least} {limits:?}");
                if forgetful.is_ok() {
                    accepted += 1;
                } else {
                    refused += 1;
                }
            }
            Ok(())
        };
        for max_nodes in (8..4_096).step_by(8) {
            compare(Limits { max_nodes, ..wide })?;
        }
        for max_steps in (8..4_096).step_by(8) {
            compare(Limits { max_steps, ..wide })?;
        }
        for max_depth in 1..64 {
            compare(Limits { max_depth, ..wide })?;
        }
        assert!(accepted > 100 && refused > 100, "{accepted} {refused}");
        Ok(())
    };
    std::thread::Builder::new()
        .stack_size(1 << 28)
        .spawn(work)
        .map_err(|err| format!("{err}"))?
        .join()
        .map_err(|_| String::from("worker panicked"))?
}

#[test]
fn a_worker_spends_the_same_steps_whatever_it_checked_before() -> Made<()> {
    let mut script = orchard(&[3, 11, 8, 10])?;
    sharing(&mut script);
    let fail = |err: KernelError| format!("{err:?}");
    let work = move || {
        let plain = Setup {
            limits: Limits {
                max_steps: 1 << 30,
                max_depth: 1 << 15,
                ..LIMITS
            },
            ..Setup::PLAIN
        };
        let session = enlisted(&script, plain).map_err(fail)?;
        let batches = session.checker.batches(0, 5, u32::MAX);
        let store = &session.own.store;
        let mut costs = Vec::new();
        for batch in &batches {
            let mut fresh = session.checker.worker(store).map_err(fail)?;
            let alone = fresh.spent(batch.clone());
            costs.push(alone.iter().map(|(steps, _)| *steps).max().unwrap_or(0));
        }
        let mut heavy: Vec<_> = batches.iter().zip(costs).collect();
        heavy.retain(|&(_, most)| most >= 10_000);
        let mut edges = 0;
        for &(before, _) in &heavy {
            for &(target, most) in &heavy {
                let mut fresh = session.checker.worker(store).map_err(fail)?;
                let mut used = session.checker.worker(store).map_err(fail)?;
                used.verify(before.clone()).map_err(|(_, err)| fail(err))?;
                let alone = fresh.spent(target.clone());
                assert_eq!(used.spent(target.clone()), alone, "{before:?} {target:?}");
                for max_steps in [most - 1, most, most + 1] {
                    let limits = Limits {
                        max_steps,
                        ..plain.limits
                    };
                    let tight = enlisted(&script, Setup { limits, ..plain }).map_err(fail)?;
                    let store = &tight.own.store;
                    let mut used = tight.checker.worker(store).map_err(fail)?;
                    let _ = used.verify(before.clone());
                    let found = used.verify(target.clone()).map(|_| ());
                    let mut fresh = tight.checker.worker(store).map_err(fail)?;
                    assert_eq!(found, fresh.verify(target.clone()).map(|_| ()));
                    assert_eq!(found.is_ok(), max_steps >= most, "{target:?} {max_steps}");
                }
                edges += 1;
            }
        }
        assert!(edges >= 9, "{edges}");
        Ok(())
    };
    on_stack(1 << 29, work)?
}

#[test]
fn admission_never_rests_on_an_unchecked_item() -> Made<()> {
    let fail = |err: KernelError| format!("{err:?}");
    for bad in [
        "(thm bad () P (S 0))",
        "(thm bad () P bad)",
        "(def bad () P (S 0))",
        "(thm bad () P later)",
    ] {
        let text = format!("(axiom P () Prop) {bad} (thm good () P bad) (thm later () P good)");
        let script = Script::parse(&text)?;
        for speculative in 0..script.items.len() {
            let mut session = Session::open(&script, Setup::PLAIN).map_err(fail)?;
            let (first, rest) = script.items.split_at(speculative);
            for item in first {
                let item = session.own.declarations(item).ok_or("no item")?;
                let enlisted = session.checker.enlist(&mut session.own.store, &item);
                enlisted.map_err(fail)?;
            }
            assert_eq!(session.checker.checked(), 0);
            let mut refused = false;
            for (at, item) in (speculative..).zip(rest) {
                let found = session.admit(item);
                assert_eq!(
                    found.is_err(),
                    at >= 1,
                    "{bad} {speculative} {at} {found:?}"
                );
                refused |= found.is_err();
                assert!(!refused || session.checker.checked() <= 1);
            }
            assert!(refused);
        }
    }
    let script = Script::parse("(axiom P () Prop) (thm bad () P (S 0)) (axiom good () P)")?;
    let mut session = enlisted(&script, Setup::PLAIN).map_err(fail)?;
    let store = &mut session.own.store;
    let name = store.intern_name("entry").ok_or("no name")?;
    let names = ["P", "bad"].map(|name| store.intern_name(name));
    let levels = store.intern_levels(&[]).ok_or("no levels")?;
    let [Some(ty), Some(value)] =
        names.map(|name| store.push_export(ExportNode::Const(name?, levels)))
    else {
        return Err("no terms".into());
    };
    let entry = Entry {
        name,
        params: &[],
        ty,
        value,
        hints: None,
    };
    assert!(session.checker.admit_entry(store, &entry).is_err());
    Ok(())
}

#[test]
fn only_a_whole_prefix_verified_by_the_same_checker_is_confirmed() -> Made<()> {
    let fail = |err: KernelError| format!("{err:?}");
    let mut text = String::from("(axiom P () Prop) (axiom p0 () P)");
    for (at, next) in (0..11).zip(1..) {
        write!(text, "(thm p{next} () P p{at})").map_err(|err| format!("{err}"))?;
    }
    let script = Script::parse(&text)?;
    let mut random = Random::new(7);
    let (mut whole, mut partial) = (0, 0);
    for _ in 0..400 {
        let mut session = enlisted(&script, Setup::PLAIN).map_err(fail)?;
        let other = enlisted(&script, Setup::PLAIN).map_err(fail)?;
        let len = session.checker.len();
        let mut covered = alloc::vec![false; len];
        let mut worker = session.checker.worker(&session.own.store).map_err(fail)?;
        let mut stranger = other.checker.worker(&other.own.store).map_err(fail)?;
        let mut found = Vec::new();
        for _ in 0..random.below(9) {
            let start = random.below(len);
            let end = start + random.below(len - start) + 1;
            found.push(worker.verify(start..end).map_err(|(_, err)| fail(err))?);
            covered
                .iter_mut()
                .take(end)
                .skip(start)
                .for_each(|at| *at = true);
        }
        let foreign = random.below(4) == 0;
        if foreign {
            found.push(stranger.verify(0..len).map_err(|(_, err)| fail(err))?);
        }
        let complete = covered.iter().all(|&at| at);
        let prefix = covered.iter().take_while(|&&at| at).count();
        let confirmed = session.checker.confirm(found);
        assert!(session.checker.checked() <= prefix);
        if foreign {
            assert!(confirmed.is_err());
        } else {
            assert_eq!(confirmed.is_ok(), complete);
            assert_eq!(session.checker.checked(), prefix);
        }
        *if complete { &mut whole } else { &mut partial } += 1;
        assert!(worker_refuses(&other, len));
    }
    assert!(whole > 20 && partial > 20, "{whole} {partial}");
    Ok(())
}

fn worker_refuses(session: &Session, len: usize) -> bool {
    let worker = session.checker.worker(&session.own.store);
    worker.is_ok_and(|mut worker| worker.verify(0..len.saturating_add(1)).is_err())
}

#[test]
fn items_checked_in_any_order_never_see_a_later_one() -> Made<()> {
    let fail = |err: KernelError| format!("{err:?}");
    let mut random = Random::new(53);
    let (mut accepted, mut refused) = (0, 0);
    for _ in 0..300 {
        let count = 2 + random.below(9);
        let mut text = String::from("(axiom P () Prop) (axiom Q () (-> P Prop)) (axiom p0 () P)");
        for at in 1..count {
            let used = random.below(count);
            let same = format!("(-> (Q p{used}) (Q p{at}))");
            let end = if random.below(3) == 0 {
                format!("(thm q{at} () {same} (\\ (h (Q p{used})) h))")
            } else {
                String::new()
            };
            write!(text, "(def p{at} () P p{used}) {end}").map_err(|err| format!("{err}"))?;
        }
        let script = Script::parse(&text)?;
        let session = enlisted(&script, Setup::PLAIN).map_err(fail)?;
        let store = &session.own.store;
        let mut wanted = Vec::new();
        for at in 0..session.checker.len() {
            let mut fresh = session.checker.worker(store).map_err(fail)?;
            let found = fresh.verify(at..at + 1).is_ok();
            *if found { &mut accepted } else { &mut refused } += 1;
            wanted.push(found);
        }
        let mut worker = session.checker.worker(store).map_err(fail)?;
        let mut order: Vec<usize> = (0..wanted.len()).rev().collect();
        for _ in 0..random.below(20) {
            order.push(random.below(wanted.len()));
        }
        let found = worker.spent(order.iter().copied());
        for (&at, (_, found)) in order.iter().zip(&found) {
            assert_eq!(
                Some(&found.is_ok()),
                wanted.get(at),
                "{at} {order:?} {text}"
            );
        }
    }
    assert!(accepted > 300 && refused > 100, "{accepted} {refused}");
    Ok(())
}

#[test]
fn preparing_a_declaration_is_paid_for_at_every_length() -> Made<()> {
    for length in [1, 40, 700] {
        let nested = format!(
            "(def t () (S 1) (->{} (->{} Prop) Prop))",
            " Prop".repeat(length),
            " Prop".repeat(length)
        );
        let axiom = format!("(axiom t () (->{} Prop))", " Prop".repeat(length));
        let method = format!(
            "(def t () Prop {} Prop{})",
            "(\\ (x Prop) ".repeat(length.min(300)),
            ")".repeat(length.min(300))
        );
        for (text, size) in [(nested, 1), (axiom, length), (method, length.min(300))] {
            let script = Script::parse(&text)?;
            let most = u64::try_from(size).unwrap_or(0);
            for (max_steps, paid) in [(1, false), (most >> 1, false), (most * 8 + 64, true)] {
                let limits = Limits {
                    max_steps,
                    max_depth: 1 << 15,
                    ..LIMITS
                };
                let setup = Setup {
                    limits,
                    ..Setup::PLAIN
                };
                let found = enlisted(&script, setup).map(|_| ());
                if paid {
                    assert_eq!(found, Ok(()), "{length} {max_steps}");
                } else if size > 1 {
                    assert_eq!(
                        found,
                        Err(KernelError::StepLimitExceeded),
                        "{length} {max_steps}"
                    );
                }
            }
        }
    }
    Ok(())
}

#[test]
fn a_limit_met_while_certifying_is_reported_and_never_read_as_a_refutation() -> Made<()> {
    let script = library(STYLES[0])?;
    let words = |session: &Session| {
        let words = [
            Word::Add,
            Word::Sub,
            Word::Mul,
            Word::Beq,
            Word::Ble,
            Word::Div,
            Word::ModCore,
            Word::Mod,
            Word::Pow,
            Word::Gcd,
            Word::Land,
            Word::ShiftRight,
        ];
        words.map(|word| session.checker.certified(word))
    };
    let whole = enlisted(&script, Setup::PLAIN).map_err(|err| format!("{err:?}"))?;
    let whole = words(&whole);
    assert!(
        whole.iter().filter(|&&found| found).count() > 8,
        "{whole:?}"
    );
    let (mut limited, mut complete) = (0, 0);
    let steps = (4..18).flat_map(|bits| [1_u64 << bits, 3 << (bits - 1)]);
    let steps = steps.map(|max_steps| Limits {
        max_steps,
        ..LIMITS
    });
    let depths = (1..60).map(|max_depth| Limits {
        max_depth,
        ..LIMITS
    });
    for limits in steps.chain(depths) {
        let setup = Setup {
            limits,
            ..Setup::PLAIN
        };
        match enlisted(&script, setup) {
            Ok(session) => {
                assert_eq!(words(&session), whole, "{limits:?}");
                complete += 1;
            }
            Err(
                KernelError::StepLimitExceeded
                | KernelError::DepthLimitExceeded
                | KernelError::ArenaExhausted,
            ) => limited += 1,
            Err(other) => return Err(format!("{limits:?} {other:?}")),
        }
    }
    assert!(limited > 10 && complete > 5, "{limited} {complete}");
    Ok(())
}

#[test]
fn admission_spends_the_same_steps_over_kept_or_new_buffers() -> Made<()> {
    let mut scripts = Vec::from([orchard(&[2, 5])?]);
    for style in STYLES {
        scripts.push(library(style)?);
    }
    let (mut kept, mut refused) = (0, 0);
    for script in &scripts {
        for switches in [Switches::ALL, Switches::NONE, Switches(0x2a5)] {
            for max_steps in [LIMITS.max_steps, 3_000, 200] {
                let limits = Limits {
                    max_steps,
                    ..LIMITS
                };
                let setup = Setup {
                    switches,
                    limits,
                    ..Setup::PLAIN
                };
                let open = || Session::open(script, setup).map_err(|err| format!("{err:?}"));
                let (mut own, mut other) = (open()?, open()?);
                for item in &script.items {
                    kept += usize::from(other.checker.take_spare());
                    let found = own.admit(item);
                    assert_eq!(found, other.admit(item), "{switches:?} {max_steps}");
                    assert_eq!(own.checker.steps, other.checker.steps);
                    if found.is_err() {
                        refused += 1;
                        break;
                    }
                }
            }
        }
    }
    assert!(kept > 1_000 && refused > 5, "{kept} {refused}");
    Ok(())
}

fn uses(session: &mut Session, held: Vec<Verified>) -> Made<[Result<(), KernelError>; 7]> {
    let fail = |err: KernelError| format!("{err:?}");
    let store = &mut session.own.store;
    let zero = store.push_level(Known::Zero).ok_or("no level")?;
    let one = store.push_level(Known::Succ(zero)).ok_or("no level")?;
    let mut fresh = |text: &str| store.intern_name(text).ok_or("no name");
    let names = [fresh("u0")?, fresh("u1")?, fresh("u2")?, fresh("u3")?];
    let [value, ty] = [zero, one].map(|level| store.push_export(ExportNode::Sort(level)));
    let (value, ty) = (value.ok_or("no value")?, ty.ok_or("no type")?);
    let entries = [names[0], names[1]].map(|name| Entry {
        name,
        params: &[],
        ty,
        value,
        hints: Some(ReducibilityHint::Abbrev),
    });
    let whole = entry(store, names[2], zero.0).ok_or("no item")?;
    let later = entry(store, names[3], zero.0).ok_or("no item")?;
    let checker = &mut session.checker;
    let confirmed = checker.confirm(held);
    let nothing = checker.confirm(Vec::new());
    let worker = checker.worker(store).map(|_| ());
    let mut inspector = checker.inspector(store).map_err(fail)?;
    assert!(inspector.inspect(0..0).is_ok());
    Ok([
        confirmed,
        nothing,
        worker,
        checker.enlist_entry(store, &entries[0]),
        checker.admit_entry(store, &entries[1]),
        checker.enlist(store, &whole),
        checker.admit(store, &later),
    ])
}

const REFUSED: [Result<(), KernelError>; 7] = [const { Err(KernelError::InvalidExpr) }; 7];

fn holding(script: &Script) -> Made<(Session, Vec<Verified>)> {
    let fail = |err: KernelError| format!("{err:?}");
    let session = enlisted(script, Setup::PLAIN).map_err(fail)?;
    let mut worker = session.checker.worker(&session.own.store).map_err(fail)?;
    let held = worker.verify(0..session.checker.len());
    let held = Vec::from([held.map_err(|(_, err)| fail(err))?]);
    Ok((session, held))
}

#[test]
fn a_limit_met_while_certifying_leaves_nothing_to_verify_or_confirm() -> Made<()> {
    let fail = |err: KernelError| format!("{err:?}");
    let script = library(STYLES[0])?;
    let (mut stopped, mut sound) = (0, 0);
    let budgets = (5..18).flat_map(|bits| (16..32).map(move |part| part << (bits - 4)));
    for max_steps in budgets {
        let limits = Limits {
            max_steps,
            ..LIMITS
        };
        let setup = Setup {
            limits,
            ..Setup::PLAIN
        };
        let mut session = Session::open(&script, setup).map_err(fail)?;
        let mut held = Vec::new();
        for item in &script.items {
            let item = session.own.declarations(item).ok_or("no item")?;
            let before = session.checker.len();
            let store = &mut session.own.store;
            let found = session.checker.enlist(store, &item);
            assert_eq!(session.checker.failed(), found.is_err());
            let len = session.checker.len();
            if found.is_ok() {
                if before == 0 {
                    let mut worker = session.checker.worker(store).map_err(fail)?;
                    held.extend(worker.verify(0..len).ok());
                }
                continue;
            }
            if found == Err(KernelError::StepLimitExceeded) && len > before {
                let mut inspector = session.checker.inspector(store).map_err(fail)?;
                sound += usize::from(inspector.inspect(0..len).is_ok());
                stopped += 1;
                assert_eq!(uses(&mut session, held)?, REFUSED, "{max_steps}");
            }
            break;
        }
    }
    assert!(stopped > 10 && sound > 0, "{stopped} {sound}");
    Ok(())
}

#[test]
fn a_failed_checker_confirms_nothing_even_when_every_item_was_verified() -> Made<()> {
    let fail = |err: KernelError| format!("{err:?}");
    let script = Script::parse("(axiom P () Prop) (axiom p () P) (thm q () P p)")?;
    let empty = Script::parse("")?;
    for script in [&script, &empty] {
        let (mut session, held) = holding(script)?;
        assert_eq!(uses(&mut session, held)?, [const { Ok(()) }; 7]);
        for fault in 0..4 {
            let (mut session, held) = holding(script)?;
            let len = session.checker.len();
            let mut other = Session::open(script, Setup::PLAIN).map_err(fail)?;
            let store = &mut session.own.store;
            let zero = store.push_level(Known::Zero).ok_or("no level")?;
            let name = store.intern_name("twice").ok_or("no name")?;
            let sort = store.push_export(ExportNode::Sort(zero)).ok_or("no term")?;
            let unknown = Entry {
                name: NameId(u32::MAX),
                params: &[],
                ty: sort,
                value: sort,
                hints: None,
            };
            let item = entry(store, name, zero.0).ok_or("no item")?;
            let twice = [item.as_slice(), &item].concat();
            let checker = &mut session.checker;
            let found = match fault {
                0 => checker.enlist_entry(store, &unknown),
                1 => checker.admit_entry(store, &unknown),
                2 => checker.enlist(&mut other.own.store, &[]),
                _ => checker.enlist(store, &twice),
            };
            assert!(found.is_err() && checker.failed(), "{fault}");
            assert!(checker.len() == len || fault == 3, "{fault}");
            assert_eq!(uses(&mut session, held)?, REFUSED, "{fault}");
            assert_eq!(session.checker.checked(), 0);
        }
    }
    Ok(())
}
