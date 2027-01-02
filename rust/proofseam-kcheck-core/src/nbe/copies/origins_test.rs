use alloc::collections::{BTreeMap, BTreeSet};
use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;

use super::super::super::fail::Fail;
use super::super::super::source::{Binding, Records, Source};
use super::super::super::table::{Kept, index};
use super::super::super::term::{Node, Spare, Term, TermId, Terms, refusal};
use super::super::FAR;
use super::super::copies_test::spread_test::{Free, free_of};
use super::super::copies_test::{ReferenceCopies, next_rand, renaming};
use crate::expr::{ExportId, ExportNode, Literal};
use crate::level::{LevelArena, LevelId, NameId};
use crate::nat::Nat;

#[derive(Clone, Copy, Debug)]
pub(super) enum Step {
    Pair(u32, u32),
    Bind(bool, u32, u32),
    Var(u32),
    Let(u32, u32, u32),
    Proj(u32, u32, u32),
    Nat(u64),
    Text(u32),
    Const(u32),
}

struct One(Option<Step>);

impl Records for One {
    fn application(&mut self, _: usize) -> Option<(u32, u32)> {
        let Some(Step::Pair(f, x)) = self.0 else {
            return None;
        };
        self.0 = None;
        Some((f, x))
    }

    fn binding(&mut self, _: usize) -> Option<Binding> {
        let Some(Step::Bind(is_forall, ty, body)) = self.0.take() else {
            return None;
        };
        Some(Binding {
            is_forall,
            ty,
            body,
        })
    }
}

pub(super) fn script(state: &mut u64, len: u32, widest: usize) -> Vec<Step> {
    let mut steps = Vec::new();
    for at in 0..len {
        let bound = index(at.max(1));
        let recent = |state: &mut u64| {
            let back = next_rand(state, bound.min(12)).saturating_add(1);
            at.saturating_sub(back)
        };
        let (a, b) = (recent(state), next_rand(state, bound));
        let (a, b) = if next_rand(state, 2) == 0 {
            (a, b)
        } else {
            (b, a)
        };
        let kind = if at < 3 { 0 } else { next_rand(state, 20) };
        steps.push(match kind {
            0..=3 => Step::Var(next_rand(state, widest)),
            4..=7 => Step::Pair(a, b),
            8 => Step::Bind(false, a, b),
            9 => Step::Bind(true, a, b),
            10 => Step::Proj(
                next_rand(state, 3).saturating_add(1),
                next_rand(state, 2),
                a,
            ),
            11 => Step::Let(a, b, recent(state)),
            _ => retold(state, &steps).unwrap_or(Step::Pair(a, b)),
        });
    }
    steps
}

fn retold(state: &mut u64, steps: &[Step]) -> Option<Step> {
    let &old = steps.get(index(next_rand(state, steps.len())))?;
    let mut alike = |at: u32| {
        let same = |step: &Step| match (steps.get(index(at)), step) {
            (Some(Step::Var(_)), Step::Var(_)) => true,
            (Some(Step::Pair(f, _)), Step::Pair(other, _)) => f == other,
            _ => false,
        };
        let from = next_rand(state, steps.len());
        let found = (from..).zip(steps.iter().skip(index(from)));
        found
            .filter(|(_, step)| same(step))
            .map(|(id, _)| id)
            .next()
            .unwrap_or(at)
    };
    Some(match old {
        Step::Pair(f, x) => Step::Pair(alike(f), alike(x)),
        Step::Bind(forall, ty, body) => Step::Bind(forall, alike(ty), alike(body)),
        Step::Proj(name, idx, value) => Step::Proj(name, idx, alike(value)),
        other => other,
    })
}

pub(super) fn towers(state: &mut u64, steps: &mut Vec<Step>) {
    let last = |steps: &[Step]| u32::try_from(steps.len().saturating_sub(1)).unwrap_or(0);
    for _ in 0..4 {
        let bound = steps.len();
        let (head, from) = (
            next_rand(state, bound),
            next_rand(state, 6).saturating_add(29),
        );
        let binders: Vec<(bool, u32)> = (0..next_rand(state, 12))
            .map(|_| (next_rand(state, 4) == 0, next_rand(state, 3)))
            .collect();
        for _ in 0..4 {
            let mut body = head;
            for _ in 0..2 {
                steps.push(Step::Var(from.saturating_add(next_rand(state, 5))));
                steps.push(Step::Pair(body, last(steps)));
                body = last(steps);
            }
            for &(forall, ty) in &binders {
                steps.push(Step::Bind(forall, ty, body));
                body = last(steps);
            }
            steps.push(Step::Pair(head, body));
        }
    }
}

struct Run<'s>(&'s [Step]);

impl Run<'_> {
    fn next(&mut self) -> Option<Step> {
        let (&step, rest) = self.0.split_first()?;
        self.0 = rest;
        Some(step)
    }
}

impl Records for Run<'_> {
    fn application(&mut self, _: usize) -> Option<(u32, u32)> {
        let Some(&Step::Pair(f, x)) = self.0.first() else {
            return None;
        };
        self.next().map(|_| (f, x))
    }

    fn binding(&mut self, at: usize) -> Option<Binding> {
        One(self.next()).binding(at)
    }
}

fn add(source: &mut Source, levels: &LevelArena, step: Step) -> bool {
    let id = ExportId;
    match step {
        Step::Pair(f, x) => source.push_app(id(f), id(x)).is_some(),
        Step::Bind(true, ty, body) => source.push_forall(id(ty), id(body)).is_some(),
        Step::Bind(false, ty, body) => source.push_lam(id(ty), id(body)).is_some(),
        Step::Var(idx) => source.push_export(levels, ExportNode::BVar(idx)).is_some(),
        Step::Let(ty, value, body) => {
            let node = ExportNode::Let(id(ty), id(value), id(body));
            source.push_export(levels, node).is_some()
        }
        Step::Proj(name, idx, value) => {
            let node = ExportNode::Proj(NameId(name), idx, id(value));
            source.push_export(levels, node).is_some()
        }
        Step::Nat(value) => source
            .intern_nat(Nat::from(value))
            .and_then(|nat| source.push_export(levels, ExportNode::Lit(nat)))
            .is_some(),
        Step::Text(seed) => source
            .intern_text(&format!("text {seed}"))
            .and_then(|text| source.push_export(levels, ExportNode::Lit(Literal::Str(text))))
            .is_some(),
        Step::Const(picks) => {
            let args: Vec<LevelId> = (1..8)
                .filter(|&at| picks.wrapping_shr(at) & 1 != 0)
                .map(LevelId)
                .collect();
            source
                .intern_levels(&args)
                .and_then(|args| source.push_export(levels, ExportNode::Const(NameId(1), args)))
                .is_some()
        }
    }
}

pub(super) fn built(steps: &[Step], fused: bool) -> Source {
    let (levels, mut source) = (LevelArena::new(), Source::new(1 << 20));
    for &step in steps {
        let made = match step {
            Step::Pair(..) | Step::Bind(..) if fused => {
                source.append_run(1, &mut One(Some(step))) == Some(1)
            }
            _ => add(&mut source, &levels, step),
        };
        assert!(made, "{step:?}");
    }
    source.seal();
    source
}

fn named_levels() -> LevelArena {
    let mut levels = LevelArena::new();
    for name in 1..8 {
        assert!(levels.param(NameId(name)).is_some());
    }
    levels
}

fn loaded(steps: &[Step], fused: bool, outlined: bool, refused: Option<u32>) -> (String, bool) {
    let (levels, mut source) = (named_levels(), Source::new(1 << 20));
    if !outlined {
        source.forgo_outlines();
    }
    if let Some(after) = refused {
        refusal::arm(after);
    }
    let (mut left, mut failures) = (steps, 0_u32);
    while let Some((&step, rest)) = left.split_first() {
        let before = source.export_len();
        let most = left
            .iter()
            .take_while(|step| matches!(step, Step::Pair(..) | Step::Bind(..)))
            .count();
        let made = if fused && most > 0 {
            let mut run = Run(left);
            let made = source.append_run(most, &mut run).is_some();
            let added = source.export_len().saturating_sub(before);
            assert_eq!(left.len().saturating_sub(run.0.len()), added, "{refused:?}");
            left = run.0;
            made
        } else {
            let made = add(&mut source, &levels, step);
            assert_eq!(
                source.export_len().saturating_sub(before),
                usize::from(made)
            );
            left = if made { rest } else { left };
            made
        };
        failures = failures.saturating_add(u32::from(!made));
    }
    assert!(failures <= 1, "{refused:?}: {failures}");
    let armed = refusal::disarm();
    assert_eq!(failures == 1, refused.is_some() && !armed, "{refused:?}");
    source.seal();
    (format!("{source:?}"), failures == 1)
}

#[test]
fn a_refused_reservation_fails_one_load_step_and_changes_nothing() {
    let mut refusals = 0_usize;
    for seed in 1..=4_u64 {
        let mut state = seed.wrapping_mul(0x9e37_79b9_7f4a_7c15);
        let mut steps = script(&mut state, 300, 60);
        towers(&mut state, &mut steps);
        let bound = steps.len();
        for _ in 0..600 {
            let (a, b) = (next_rand(&mut state, bound), next_rand(&mut state, bound));
            steps.push(if next_rand(&mut state, 4) == 0 {
                Step::Bind(next_rand(&mut state, 2) == 0, a, b)
            } else {
                Step::Pair(a, b)
            });
        }
        for at in 0..150 {
            steps.push(Step::Nat(u64::from(at)));
            steps.push(Step::Text(at));
            steps.push(Step::Const(next_rand(&mut state, 256)));
        }
        for (fused, outlined) in [(false, true), (true, true), (true, false)] {
            let (whole, _) = loaded(&steps, fused, outlined, None);
            let mut after = 0;
            loop {
                let (found, refused) = loaded(&steps, fused, outlined, Some(after));
                assert!(found == whole, "seed {seed} {fused} {outlined} {after}");
                if !refused {
                    break;
                }
                refusals = refusals.saturating_add(1);
                after = after.saturating_add(1);
            }
            assert!(after > 8, "seed {seed} {fused} {outlined} {after}");
        }
    }
    assert!(refusals > 150, "{refusals}");
}

pub(super) fn captures(source: &Source, id: TermId) -> Vec<u32> {
    let mask = source.base().get(id.0).map_or(0, |term| {
        if term.uses_far() {
            let own = source.origins().spread(source.base(), id);
            own.map_or(0, |own| own.mask)
        } else {
            u128::from(term.mask)
        }
    });
    (0..128)
        .filter(|&at| mask.wrapping_shr(at) & 1 != 0)
        .collect()
}

fn ids(terms: &[Term]) -> impl Iterator<Item = (TermId, &Term)> {
    (0..).map(TermId).zip(terms)
}

#[test]
fn every_origin_is_an_order_preserving_renaming_and_both_builders_agree() {
    let (mut moved, mut far) = (0_usize, 0_usize);
    for seed in 1..=160_u64 {
        let mut state = seed.wrapping_mul(0x9e37_79b9_7f4a_7c15);
        let widest = match next_rand(&mut state, 3) {
            0 => 5,
            1 => 33,
            _ => 90,
        };
        let mut steps = script(&mut state, 400, widest);
        towers(&mut state, &mut steps);
        let (slow, fast) = (built(&steps, false), built(&steps, true));
        let terms = slow.base().all();
        assert!(slow.origins().whole() && fast.origins().whole());
        let mut known = BTreeMap::new();
        for ((id, term), other) in ids(terms).zip(fast.base().all()) {
            let first = slow.origins().first(id, term);
            assert_eq!(first, fast.origins().first(id, other), "seed {seed} {id:?}");
            assert_eq!(
                (term.mask, term.copied(), term.shared(), term.size()),
                (other.mask, other.copied(), other.shared(), other.size()),
                "seed {seed} {id:?}"
            );
            if first == id {
                continue;
            }
            assert!(term.copied(), "seed {seed} {id:?}");
            let marked = terms.get(index(first.0)).is_some_and(Term::copied);
            assert!(marked, "seed {seed} {id:?}");
            let renamed = renaming(terms, id, first, &mut known);
            assert!(
                renamed.is_some(),
                "seed {seed}: {id:?} is not a copy of {first:?}"
            );
            let (own, other) = (captures(&slow, id), captures(&slow, first));
            assert_eq!(own.len(), other.len(), "seed {seed} {id:?}");
            for (from, to) in renamed.into_iter().flatten() {
                let places = (own.binary_search(&from), other.binary_search(&to));
                assert!(
                    places.0.is_ok() && places.0 == places.1,
                    "seed {seed} {id:?} {first:?}: {from} {to}"
                );
            }
            let origin = terms
                .get(index(first.0))
                .map(|own| slow.origins().first(first, own));
            assert_eq!(origin, Some(first), "seed {seed} {id:?}");
            moved = moved.saturating_add(1);
            far = far.saturating_add(usize::from(term.uses_far()));
        }
    }
    assert!(moved > 4_000 && far > 50, "{moved} {far}");
}

#[test]
fn origins_find_every_copy_the_reference_finds_near_the_root() {
    let mut compared = 0_usize;
    for seed in 1..=160_u64 {
        let mut state = seed.wrapping_mul(0xd6e8_feb8_6659_fd93);
        let source = built(&script(&mut state, 300, 4), true);
        let terms = source.base().all();
        let mut reference = ReferenceCopies::default();
        reference.fit(terms.len());
        reference.note(terms, 0..terms.len(), Kept::Every);
        let mut groups = BTreeMap::new();
        let operands: BTreeSet<TermId> = terms
            .iter()
            .flat_map(|term| match term.node() {
                Node::App(_, x, _) => [Some(x), None, None],
                Node::Lam(a, b, _) | Node::Pi(a, b, _) => [Some(a), Some(b), None],
                Node::Let(a, b, c) => [Some(a), Some(b), Some(c)],
                Node::Proj { value, .. } => [Some(value), None, None],
                _ => [None; 3],
            })
            .flatten()
            .collect();
        for (id, term) in ids(terms) {
            let (found, wanted) = (source.origins().first(id, term), reference.first(terms, id));
            if !operands.contains(&id) {
                continue;
            }
            let group: &mut Option<TermId> = groups.entry(wanted).or_default();
            assert_eq!(*group.get_or_insert(found), found, "seed {seed} {id:?}");
            compared = compared.saturating_add(usize::from(found != id));
        }
    }
    assert!(compared > 3_000, "{compared}");
}

#[test]
fn an_origin_mask_lists_exactly_the_variables_a_far_term_uses() {
    let (mut listed, mut wide) = (0_usize, 0_usize);
    for seed in 1..=60_u64 {
        let mut state = seed.wrapping_mul(0x9e37_79b9_7f4a_7c15);
        let source = built(&script(&mut state, 300, 150), seed.is_multiple_of(2));
        let (terms, mut known) = (source.base().all(), Free::new());
        let mut beyond = BTreeSet::new();
        for (id, term) in ids(terms) {
            let free = free_of(terms, id, &mut known);
            let sides = match term.node() {
                Node::App(a, b, _) | Node::Lam(a, b, _) | Node::Pi(a, b, _) => [a, b, b],
                Node::Let(a, b, c) => [a, b, c],
                Node::Proj { value, .. } => [value; 3],
                _ => [id; 3],
            };
            let under = sides.iter().any(|side| beyond.contains(side));
            if under || free.iter().any(|&idx| idx >= 128) {
                beyond.insert(id);
            }
            let Some(found) = source.origins().spread(source.base(), id) else {
                let known = term.mask & FAR == 0 || beyond.contains(&id);
                assert!(known, "seed {seed} {id:?}");
                wide = wide.saturating_add(usize::from(beyond.contains(&id)));
                continue;
            };
            let bits = (0..128).filter(|&at| found.mask.wrapping_shr(at) & 1 != 0);
            assert!(bits.eq(free.iter().copied()), "seed {seed} {id:?}");
            assert_eq!(source.origins().spread_at(found.at), found.mask);
            listed = listed.saturating_add(1);
        }
    }
    assert!(listed > 1_000 && wide > 100, "{listed} {wide}");
}

fn scratched(source: &Source, levels: &LevelArena, refused: Option<u32>) -> (String, bool) {
    let mut terms = Terms::new(source, 1 << 20, true, Spare::default());
    let mut state = 0x9e37_79b9_7f4a_7c15_u64;
    let mut made: Vec<TermId> = (0..source.base_len().min(40))
        .filter_map(|at| u32::try_from(at).ok().map(TermId))
        .collect();
    if let Some(after) = refused {
        refusal::arm(after);
    }
    let mut failures = 0_u32;
    for round in 0..900_u32 {
        let bound = made.len();
        let mut pick = || made.get(index(next_rand(&mut state, bound))).copied();
        let (Some(a), Some(b)) = (pick(), pick()) else {
            continue;
        };
        let mut build = || match round % 5 {
            0 => terms.app(a, b),
            1 => terms.make(levels, Node::lam(a, b)),
            2 => {
                let nat = terms.nat(Nat::from(u64::from(round)))?;
                terms.make(levels, Node::Nat(nat))
            }
            3 => {
                let args: Vec<LevelId> = (1..8)
                    .filter(|&at| round.wrapping_shr(at) & 1 != 0)
                    .map(LevelId)
                    .collect();
                let args = terms.level_list(&args)?;
                let name = NameId(round);
                terms.make(levels, Node::Const { name, levels: args })
            }
            _ => terms.make(levels, Node::BVar(round)),
        };
        let first = build();
        let found = if let Err(code) = first {
            assert_eq!(code.fail(0), Fail::Nodes, "{refused:?} {round}");
            failures = failures.saturating_add(1);
            build()
        } else {
            first
        };
        let id = found.map_err(|code| code.fail(0));
        assert!(id.is_ok(), "{refused:?} {round} {id:?}");
        made.extend(id);
    }
    assert!(failures <= 1, "{refused:?}: {failures}");
    let armed = refusal::disarm();
    assert_eq!(failures == 1, refused.is_some() && !armed, "{refused:?}");
    (format!("{made:?} {terms:?}"), failures == 1)
}

#[test]
fn a_refused_reservation_fails_one_scratch_term_and_changes_nothing() {
    let levels = named_levels();
    let mut state = 0x9e37_79b9_7f4a_7c15_u64;
    let source = built(&script(&mut state, 200, 60), true);
    let (whole, _) = scratched(&source, &levels, None);
    let mut after = 0;
    loop {
        let (found, refused) = scratched(&source, &levels, Some(after));
        assert!(found == whole, "{after}");
        if !refused {
            break;
        }
        after = after.saturating_add(1);
    }
    assert!(after > 20, "{after}");
}
