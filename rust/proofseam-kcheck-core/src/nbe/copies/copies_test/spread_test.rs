use alloc::collections::BTreeMap;
use alloc::vec::Vec;

use super::super::super::table::{Kept, index};
use super::super::super::term::{Node, Term, TermId};
use super::super::{Copies, FAR, spread_probe};
use super::{RANGES, build_random_terms, first_of, mask_of, renaming};

pub(in crate::nbe) type Free = BTreeMap<u32, Vec<u32>>;

pub(in crate::nbe) fn free_of<'f>(terms: &[Term], at: TermId, known: &'f mut Free) -> &'f [u32] {
    if !known.contains_key(&at.0) {
        let node = terms.get(index(at.0)).map(Term::node);
        let sides = match node {
            Some(Node::App(a, b, _)) => Vec::from([(a, 0), (b, 0)]),
            Some(Node::Lam(a, b, _) | Node::Pi(a, b, _)) => Vec::from([(a, 0), (b, 1)]),
            Some(Node::Let(a, b, c)) => Vec::from([(a, 0), (b, 0), (c, 1)]),
            Some(Node::Proj { value, .. }) => Vec::from([(value, 0)]),
            _ => Vec::new(),
        };
        let mut free: Vec<u32> = match node {
            Some(Node::BVar(idx)) => Vec::from([idx]),
            _ => Vec::new(),
        };
        for (side, binds) in sides {
            let own = free_of(terms, side, known);
            free.extend(own.iter().filter_map(|&idx| idx.checked_sub(binds)));
        }
        free.sort_unstable();
        free.dedup();
        known.insert(at.0, free);
    }
    known.get(&at.0).map_or(&[], Vec::as_slice)
}

fn widened(mut terms: Vec<Term>) -> Vec<Term> {
    let mut known = Free::new();
    for at in 0..terms.len() {
        let id = TermId(u32::try_from(at).unwrap_or(0));
        let free = free_of(&terms, id, &mut known);
        let far = free.last().is_some_and(|&idx| idx > 30);
        let near = free.iter().filter(|&&idx| idx <= 30);
        let near = near.fold(0, |mask, &idx| mask | 1_u32.wrapping_shl(idx));
        if let Some(term) = terms.get_mut(at) {
            term.mask = if far { near | FAR } else { near };
        }
    }
    terms
}

fn cautious(mut terms: Vec<Term>) -> Vec<Term> {
    let mut known = Free::new();
    for at in 0..terms.len() {
        let id = TermId(u32::try_from(at).unwrap_or(0));
        let far = free_of(&terms, id, &mut known)
            .last()
            .is_some_and(|&idx| idx > 30);
        let side = |at: TermId, binds| mask_of(&terms, at.0, binds);
        let node = terms.get(at).map(Term::node);
        let mask = match node {
            Some(Node::App(a, b, _)) => side(a, 0) | side(b, 0),
            Some(Node::Lam(a, b, _) | Node::Pi(a, b, _)) => side(a, 0) | side(b, 1),
            Some(Node::Let(a, b, c)) => side(a, 0) | side(b, 0) | side(c, 1),
            Some(Node::Proj { value, .. }) => side(value, 0),
            Some(Node::BVar(idx)) => 1_u32.wrapping_shl(idx.min(31)),
            _ => 0,
        };
        if let Some(term) = terms.get_mut(at) {
            term.mask = if far { mask } else { mask & !FAR };
        }
    }
    terms
}

#[test]
fn a_spread_lists_exactly_the_variables_a_far_term_uses() {
    let (mut listed, mut refused) = (0_usize, 0_usize);
    for seed in 1..=24_u64 {
        let mut state = seed.wrapping_mul(0x9e37_79b9_7f4a_7c15);
        let terms = widened(build_random_terms(&mut state));
        let (mut copies, mut known) = (Copies::default(), Free::new());
        copies.fit(terms.len());
        for range in RANGES {
            copies.note(&terms, range.clone(), Kept::Every, true);
            for id in 0..u32::try_from(terms.len()).unwrap_or(0) {
                let own = terms.get(index(id)).map_or(0, |term| term.mask);
                let free = free_of(&terms, TermId(id), &mut known);
                let Some(found) = copies.spread(TermId(id)) else {
                    let small = free.iter().all(|&idx| idx < 128);
                    refused += usize::from(own & FAR != 0 && small && range.contains(&index(id)));
                    continue;
                };
                let listed_bits = (0..128).filter(|&at| found.mask.wrapping_shr(at) & 1 != 0);
                assert!(
                    listed_bits.eq(free.iter().copied()),
                    "seed {seed} {range:?} term {id}"
                );
                assert!(own & FAR != 0 && range.contains(&index(id)));
                listed += 1;
            }
            for id in (0..u32::try_from(terms.len()).unwrap_or(0)).map(TermId) {
                let first = first_of(&mut copies, &terms, id);
                let count = |at| free_of(&terms, at, &mut Free::new()).len();
                assert_eq!(
                    count(first),
                    count(id),
                    "seed {seed} {range:?} {id:?} {first:?}"
                );
            }
        }
    }
    assert!(listed > 1_000, "{listed}");
    assert_eq!(refused, 0, "{listed}");
}

#[test]
fn a_spread_over_cautious_masks_never_misses_a_variable() {
    let (mut listed, mut extra) = (0_usize, 0_usize);
    for seed in 1..=24_u64 {
        let mut state = seed.wrapping_mul(0xd6e8_feb8_6659_fd93);
        let terms = cautious(build_random_terms(&mut state));
        let (mut copies, mut known) = (Copies::default(), Free::new());
        copies.fit(terms.len());
        for range in RANGES {
            copies.note(&terms, range.clone(), Kept::Every, true);
            for id in (0..u32::try_from(terms.len()).unwrap_or(0)).map(TermId) {
                let free = free_of(&terms, id, &mut known);
                if let Some(found) = copies.spread(id) {
                    let missed = free
                        .iter()
                        .find(|&&idx| idx >= 128 || found.mask.wrapping_shr(idx) & 1 == 0);
                    assert_eq!(missed, None, "seed {seed} {range:?} {id:?}");
                    extra += usize::from(index(found.mask.count_ones()) > free.len());
                    listed += 1;
                }
            }
        }
    }
    assert!(listed > 1_000 && extra > 0, "{listed} {extra}");
}

#[test]
fn every_copy_of_a_far_term_renames_its_variables_in_order() {
    let (mut near, mut far) = (0_usize, 0_usize);
    for seed in 1..=10_u64 {
        let mut state = seed.wrapping_mul(0x517c_c1b7_2722_0a95);
        let random = build_random_terms(&mut state);
        for terms in [widened(random.clone()), cautious(random)] {
            let (mut copies, mut known) = (Copies::default(), BTreeMap::new());
            copies.fit(terms.len());
            for range in RANGES {
                copies.note(&terms, range.clone(), Kept::Every, true);
                for id in (0..u32::try_from(terms.len()).unwrap_or(0)).map(TermId) {
                    let first = first_of(&mut copies, &terms, id);
                    if first == id {
                        continue;
                    }
                    assert!(
                        renaming(&terms, id, first, &mut known).is_some(),
                        "seed {seed} {range:?}: {id:?} is not {first:?}"
                    );
                    let wide = |at: TermId| terms.get(index(at.0)).is_some_and(Term::uses_far);
                    let both = [id, first].map(wide);
                    far += usize::from(both.contains(&true));
                    near += usize::from(both == [true, false]);
                }
            }
        }
    }
    assert!(far > 200 && near > 20, "{far} {near}");
}

#[test]
fn a_term_whose_spread_was_refused_stands_only_for_itself() {
    let (mut lost, mut moved) = (0_usize, 0_usize);
    for seed in 1..=40_u64 {
        let mut state = seed.wrapping_mul(0x9e37_79b9_7f4a_7c15);
        let terms = widened(build_random_terms(&mut state));
        let mut known = Free::new();
        for refusal in 1..=8 {
            let mut copies = Copies::default();
            copies.fit(terms.len());
            spread_probe::refuse_at(refusal);
            copies.note(&terms, 0..terms.len(), Kept::Every, true);
            spread_probe::refuse_at(0);
            for id in (0..u32::try_from(terms.len()).unwrap_or(0)).map(TermId) {
                let first = first_of(&mut copies, &terms, id);
                let listed = [id, first].map(|at| {
                    let info = terms.get(index(at.0));
                    let far = info.is_some_and(Term::uses_far);
                    !far || copies.spread(at).is_some()
                });
                if first != id {
                    assert_eq!(listed, [true; 2], "seed {seed} {refusal} {id:?} {first:?}");
                    moved += 1;
                }
                let free = free_of(&terms, id, &mut known);
                lost += usize::from(!listed[0] && free.iter().all(|&idx| idx < 128));
            }
        }
    }
    assert!(lost > 20 && moved > 1_000, "{lost} {moved}");
}
