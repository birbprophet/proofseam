use alloc::collections::BTreeMap;

use super::{
    CompactInterner, Memo, PairL1, PairMap, TaggedPairL1, hash_pair, hash_tagged_pair, index, pair,
};
use crate::nbe::model::script::Random;

const WORDS: [u32; 6] = [0, 1, 2, 255, 1 << 31, u32::MAX];
const KEPT: usize = 1 << 16;

fn word(random: &mut Random) -> u32 {
    u32::try_from(random.below(48)).unwrap_or(0)
}

#[test]
fn unfilled_tables_miss_at_the_home_of_the_hash() {
    for a in WORDS {
        assert_eq!(CompactInterner::new().seek(a, |_| true), Err(index(a)));
        assert_eq!(Memo::new(64, true).get(u64::from(a)), None);
        assert_eq!(Memo::new(64, true).find(u64::from(a)), None);
        for b in WORDS {
            let home = index(hash_pair(a, b));
            assert_eq!(PairMap::<KEPT>::new().seek(a, b), Err(home));
            assert_eq!(PairL1::<8>::new().get(b, a, b), None);
            assert_eq!(TaggedPairL1::<8>::new().get(b, 1, a, b), None);
        }
    }
}

#[test]
fn cleared_tables_forget_every_entry_across_stamp_wrap() {
    for seed in 1..=6 {
        let mut random = Random::new(seed);
        let (mut interner, mut map) = (CompactInterner::new(), PairMap::<KEPT>::new());
        let (mut plain, mut tagged) = (PairL1::<64>::new(), TaggedPairL1::<64>::new());
        let mut memo = Memo::new(1 << 12, true);
        interner.epoch = u8::MAX - 2;
        (map.stamp, plain.stamp, memo.stamp) = (u32::MAX - 2, u32::MAX - 2, u32::MAX - 2);
        tagged.tag_base = u32::MAX - 47;
        let mut model = BTreeMap::new();
        let mut kept = 0_u32;
        for step in 0..12_000_u32 {
            let (a, b) = (word(&mut random), word(&mut random));
            let hash = hash_pair(a, b);
            let mixed = hash_tagged_pair(3, a, b);
            let known = model.get(&(a, b)).copied();
            if random.below(900) == 0 {
                interner.clear::<KEPT>();
                map.clear();
                plain.clear();
                tagged.clear();
                memo.clear();
                model.clear();
                continue;
            }
            let stored = interner.seek(hash, |id| known == Some(id));
            let mapped = map.seek(a, b);
            assert_eq!((stored.ok(), mapped.ok()), (known, known), "{step}");
            assert_eq!(memo.find(pair(a, b)), known.filter(|_| a | b != 0));
            assert_eq!(
                memo.get(pair(a, b)).is_some(),
                known.is_some() && a | b != 0
            );
            for near in [plain.get(hash, a, b), tagged.get(mixed, 3, a, b)] {
                assert!(near.is_none() || near == known, "{step}");
                kept = kept.saturating_add(u32::from(near.is_some()));
            }
            if let (Err(free), Err(at)) = (stored, mapped) {
                interner.put(free, hash, step);
                assert!(map.try_put(at, a, b, step));
                plain.set(hash, a, b, step);
                tagged.set(mixed, 3, a, b, step);
                memo.set(pair(a, b), u64::from(step));
                model.insert((a, b), step);
            }
        }
        assert!(kept > 100);
        assert!(interner.epoch < 32 && map.stamp < 32 && plain.stamp < 32 && memo.stamp < 32);
    }
}
