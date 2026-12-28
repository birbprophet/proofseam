use alloc::collections::BTreeMap;

use super::super::model::script::Random;
use super::super::recall::Key;
use super::super::term::TermId;
use super::{Caches, Switches, Val};

fn small(random: &mut Random, limit: usize) -> u32 {
    u32::try_from(random.below(limit)).unwrap_or(0)
}

const fn key(term: u32) -> Key {
    let mut key = Key::EMPTY;
    key.words[0] = term.wrapping_add(1);
    key.used = 2;
    key.hash = term;
    key
}

#[test]
fn placed_answers_never_outlive_a_provisional_window_or_a_clear() {
    let (mut kept, mut dropped) = (0_usize, 0_usize);
    for seed in 1..128 {
        let mut random = Random::new(seed);
        let mut caches = Caches::new(Switches::ALL);
        caches.placed.begin(true);
        let mut model: BTreeMap<u32, (u32, bool)> = BTreeMap::new();
        let mut provisional = false;
        for _ in 0..1_024 {
            let term = small(&mut random, 32);
            match random.below(32) {
                0 if provisional => {
                    caches.end_pending();
                    provisional = false;
                    let before = model.len();
                    model.retain(|_, (_, inside)| !*inside);
                    dropped = dropped.saturating_add(before.saturating_sub(model.len()));
                }
                0 => {
                    caches.begin_pending();
                    provisional = true;
                }
                1 if !provisional => {
                    caches.clear();
                    model.clear();
                }
                2..=12 => {
                    let ty = small(&mut random, 1_000).saturating_add(1);
                    caches.recall(&key(term), Val(term.saturating_add(1)), Val(ty));
                    caches.place(TermId(term), Some(0), Val(term.saturating_add(1)), Val(ty));
                    model.insert(term, (ty, provisional));
                }
                _ => {
                    let found = caches.placed(TermId(term), Some(0), true);
                    if let Some(found) = found {
                        let known = model.get(&term).map(|&(ty, _)| ty);
                        assert_eq!(known, Some(found.ty.0), "seed {seed}");
                        assert_eq!(caches.recalled(&key(term)).ty, found.ty, "seed {seed}");
                        kept = kept.saturating_add(1);
                    }
                    assert!(caches.placed(TermId(term), None, true).is_none());
                }
            }
        }
    }
    assert!(kept > 10_000 && dropped > 1_000, "{kept} {dropped}");
}
