use alloc::collections::BTreeMap;

use super::super::model::script::Random;
use super::super::table::Val;
use super::super::term::TermId;
use super::{Found, SEEN_SLOTS, Sights};

fn small(random: &mut Random, bound: usize) -> u32 {
    u32::try_from(random.below(bound)).unwrap_or(0)
}

#[test]
fn a_sight_is_the_last_one_noted_for_its_term_and_context() {
    let mut random = Random::new(41);
    let mut sights = Sights::new();
    let mut model: BTreeMap<(u32, u32), (Val, Val)> = BTreeMap::new();
    let (mut seen, mut lost) = (0_usize, 0_usize);
    for round in 0..6 {
        let (terms, contexts) = match round % 3 {
            0 => (64, 24),
            1 => (SEEN_SLOTS * 2, 24),
            _ => (2, SEEN_SLOTS),
        };
        for _ in 0..40_000 {
            let (term, context) = (small(&mut random, terms), small(&mut random, contexts));
            let found = sights.find(TermId(term), context);
            let found = (found.value, found.ty);
            match model.get(&(term, context)) {
                Some(&wanted) if found == wanted => seen += 1,
                Some(_) => {
                    assert_eq!(found, (Val::NONE, Val::NONE), "{term} {context}");
                    lost += 1;
                }
                None => assert_eq!(found, (Val::NONE, Val::NONE), "{term} {context}"),
            }
            if random.below(3) == 0 {
                let [value, ty] = [0, 1].map(|least| Val(small(&mut random, 1 << 20) + least));
                sights.note(TermId(term), context, Found { value, ty });
                model.insert((term, context), (value, ty));
            }
        }
        sights.clear();
        model.clear();
    }
    assert!(seen > 10_000 && lost > 100, "{seen} {lost}");
}
