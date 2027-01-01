use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;
use core::fmt::Write as _;

use super::super::fail::{Code, Fail};
use super::super::state::{Core, Mode, Switches};
use super::super::value::Cell;
use super::super::words::{WORDS, Word};
use super::super::{Checker, Entry, Tables};
use super::script::{
    LIMITS, Made, Random, Script, Session, Setup, Shape, Verdict, current, header, renewed, roots,
};
use super::tapes::FAMILIES;
use super::{
    STYLES, agreed, at, based, count, law, library, on_stack, opened, plain, renew_items, setups,
    sorts, universe, verdict, want,
};
use crate::check::KernelError;
use crate::env::{
    Declaration, DeclarationHeader, InductiveFlags, RecursorRule, ReducibilityHint, Safety,
};
use crate::expr::{ExportNode, ExprId};
use crate::level::{Level as Known, LevelId, NameId};
use crate::limits::Limits;
use crate::nat::Nat;
use crate::policy::AxiomPolicy;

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
                super::super::decl::begin(core, true);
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

pub(super) fn entry(tables: &mut Tables, name: NameId, level: u32) -> Option<Vec<Declaration>> {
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
        let mut drawn = || Switches(u32::try_from(random.below(1 << 12)).unwrap_or(0));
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
