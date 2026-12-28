use alloc::collections::BTreeMap;

use super::super::super::model::script::Random;
use super::super::super::table::Val;
use super::super::super::term::TermId;
use super::{Found, PLACES, Placed};

#[derive(Clone, Copy)]
struct Noted {
    evictions: u64,
    value: u32,
    ty: u32,
}

fn small(random: &mut Random, limit: usize) -> u32 {
    u32::try_from(random.below(limit)).unwrap_or(0)
}

#[test]
fn placed_answers_are_the_last_note_since_the_last_forget() {
    let (mut hits, mut stale, mut bare, mut refused) = (0_usize, 0_usize, 0_usize, 0_usize);
    for seed in 1..160 {
        let mut random = Random::new(seed);
        let mut placed = Placed::new();
        let mut model: BTreeMap<(u32, u32), Noted> = BTreeMap::new();
        let (mut on, mut carried, mut evictions) = (false, false, 1_u64);
        for _ in 0..4_096 {
            let term = small(&mut random, 24);
            let context = small(&mut random, 12);
            match random.below(64) {
                0 => {
                    evictions = evictions.saturating_add(1);
                    placed.forget(evictions);
                    model.clear();
                }
                1 => {
                    (on, carried) = (random.below(4) != 0, false);
                    placed.begin(on);
                }
                2..=5 => evictions = evictions.saturating_add(1),
                6..=30 => {
                    let value = small(&mut random, 3);
                    let ty = small(&mut random, 1_000).saturating_add(1);
                    let found = Found {
                        value: Val(value),
                        ty: Val(ty),
                    };
                    placed.note(TermId(term), context, evictions, found);
                    if on {
                        let noted = Noted {
                            evictions,
                            value,
                            ty,
                        };
                        model.insert((term, context), noted);
                    }
                }
                _ => {
                    let want = random.below(2) == 0;
                    let known = model.get(&(term, context)).copied();
                    let Some(found) = placed.find(TermId(term), context, evictions, want) else {
                        refused = refused.saturating_add(usize::from(
                            want && known.is_some_and(|noted| noted.value == 0),
                        ));
                        assert_eq!(placed.carried(), carried, "seed {seed}");
                        continue;
                    };
                    let noted = known.map(|noted| (noted.value, noted.ty));
                    assert_eq!(noted, Some((found.value.0, found.ty.0)), "seed {seed}");
                    assert!(!want || found.value != Val::NONE, "seed {seed}");
                    let moved = known.is_some_and(|noted| noted.evictions != evictions);
                    let empty = found.value == Val::NONE;
                    carried |= moved || empty;
                    assert_eq!(placed.carried(), carried, "seed {seed}");
                    hits = hits.saturating_add(1);
                    stale = stale.saturating_add(usize::from(moved));
                    bare = bare.saturating_add(usize::from(empty));
                }
            }
        }
    }
    assert!(
        hits > 10_000 && stale > 1_000 && bare > 1_000 && refused > 1_000,
        "{hits} {stale} {bare} {refused}"
    );
}

#[test]
fn placed_keys_that_share_a_slot_never_answer_for_each_other() {
    let mut owners: BTreeMap<usize, (u32, u32)> = BTreeMap::new();
    let mut shared = 0_usize;
    for term in 0..256_u32 {
        for context in 0..64_u32 {
            let slot = Placed::slot(TermId(term), context);
            assert!(slot < PLACES);
            let Some((other, place)) = owners.insert(slot, (term, context)) else {
                continue;
            };
            let mut placed = Placed::new();
            placed.begin(true);
            let found = Found {
                value: Val(7),
                ty: Val(9),
            };
            placed.note(TermId(other), place, 1, found);
            assert!(placed.find(TermId(other), place, 1, true).is_some());
            assert!(placed.find(TermId(term), context, 1, false).is_none());
            shared = shared.saturating_add(1);
        }
    }
    assert!(shared > 1_000, "{shared}");
}
