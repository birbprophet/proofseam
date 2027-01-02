use alloc::collections::BTreeMap;

use super::super::super::super::table::index;
use super::super::super::super::term::{Node, TermId};
use super::super::super::copies_test::{next_rand, renaming};
use super::super::origins_test::{built, captures, script, towers};

#[test]
fn a_forged_outline_passes_only_when_the_reference_finds_the_same_renaming() {
    let (mut held, mut refused, mut agreed) = (0_u64, 0_usize, 0_usize);
    for seed in 1..=60_u64 {
        let mut state = seed.wrapping_mul(0x9e37_79b9_7f4a_7c15);
        let widest = if seed.is_multiple_of(2) { 5 } else { 60 };
        let mut steps = script(&mut state, 300, widest);
        towers(&mut state, &mut steps);
        let source = built(&steps, seed.is_multiple_of(3));
        let (base, origins) = (source.base(), source.origins());
        let sound = origins.confirm(base);
        assert!(sound.is_ok(), "seed {seed}: {sound:?}");
        held = held.saturating_add(sound.map_or(0, |found| found.outlines));
        let mut known = BTreeMap::new();
        for _ in 0..200 {
            let id = TermId(next_rand(&mut state, base.len()));
            let other = TermId(next_rand(&mut state, index(id.0)));
            let Some(term) = base.get(id.0).filter(|term| !term.closed()) else {
                continue;
            };
            let (Node::App(..) | Node::Lam(..) | Node::Pi(..)) = term.node() else {
                continue;
            };
            if other.0 == 0 || origins.first(id, term) == other {
                continue;
            }
            let mut forged = base.clone();
            forged.assign(id.0, other.0);
            if origins.confirm(&forged).is_err() {
                refused = refused.saturating_add(1);
                continue;
            }
            let found = renaming(base.all(), id, other, &mut known);
            assert!(found.is_some(), "seed {seed}: {id:?} is not {other:?}");
            let (own, far) = (captures(&source, id), captures(&source, other));
            assert_eq!(own.len(), far.len(), "seed {seed} {id:?} {other:?}");
            for (from, to) in found.into_iter().flatten() {
                let places = (own.binary_search(&from), far.binary_search(&to));
                assert!(
                    places.0.is_ok() && places.0 == places.1,
                    "seed {seed} {id:?} {other:?}: {from} {to}"
                );
            }
            agreed = agreed.saturating_add(1);
        }
    }
    assert!(held > 2_000 && refused > 2_000, "{held} {refused} {agreed}");
}

#[test]
fn a_far_mask_with_one_wrong_variable_is_always_refused() {
    let mut refused = 0_usize;
    for seed in 1..=40_u64 {
        let mut state = seed.wrapping_mul(0xd6e8_feb8_6659_fd93);
        let source = built(&script(&mut state, 300, 90), seed.is_multiple_of(2));
        let (base, origins) = (source.base(), source.origins());
        let sound = origins.confirm(base);
        assert!(sound.is_ok_and(|found| found.spreads > 0), "seed {seed}");
        for _ in 0..40 {
            let mut forged = origins.clone();
            let at = index(next_rand(&mut state, forged.spreads.len()));
            let Some(mask) = forged.spreads.get_mut(at).filter(|mask| **mask != 0) else {
                continue;
            };
            *mask ^= 1_u128.wrapping_shl(next_rand(&mut state, 128));
            if *mask == 0 {
                continue;
            }
            assert!(forged.confirm(base).is_err(), "seed {seed} {at}");
            refused = refused.saturating_add(1);
        }
    }
    assert!(refused > 400, "{refused}");
}

#[test]
fn a_wrong_mask_on_a_loaded_term_is_refused() {
    let mut refused = 0_usize;
    for seed in 1..=40_u64 {
        let mut state = seed.wrapping_mul(0x9e37_79b9_7f4a_7c15);
        let source = built(&script(&mut state, 300, 40), seed.is_multiple_of(2));
        for _ in 0..40 {
            let mut forged = source.base().clone();
            let at = next_rand(&mut state, forged.len());
            let Some(term) = forged.refer(at) else {
                continue;
            };
            term.mask ^= 1_u32.wrapping_shl(next_rand(&mut state, 32));
            assert!(
                source.origins().confirm(&forged).is_err(),
                "seed {seed} {at}"
            );
            refused = refused.saturating_add(1);
        }
    }
    assert!(refused > 1_000, "{refused}");
}
