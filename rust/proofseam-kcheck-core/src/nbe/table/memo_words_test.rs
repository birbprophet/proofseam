use super::{Memo, MemoSlot, pair, split};

fn xorshift(state: &mut u64) -> u32 {
    *state ^= *state << 13;
    *state ^= *state >> 7;
    *state ^= *state << 17;
    u32::try_from(*state >> 32).unwrap_or(0)
}

fn assert_same(left: &Memo, right: &Memo) {
    let entry = |slot: &MemoSlot| (slot.key, slot.value, slot.stamp);
    assert!(
        left.slots
            .iter()
            .map(entry)
            .eq(right.slots.iter().map(entry))
    );
    assert_eq!(left.high, right.high);
    assert_eq!((left.len, left.stamp), (right.len, right.stamp));
}

#[test]
fn single_word_entries_leave_the_same_table_as_pairs() {
    for (limit, enabled) in [(1_usize << 17, true), (100, true), (64, true), (64, false)] {
        for wide in [false, true] {
            let mut state = 0x51_7cc1_b727_220a_u64 ^ u64::from(wide);
            let mut pairs = Memo::new(limit, enabled);
            let mut words = Memo::new(limit, enabled);
            (pairs.stamp, words.stamp) = (u32::MAX - 3, u32::MAX - 3);
            for step in 0..6000_u32 {
                let key = pair(xorshift(&mut state) % 40, xorshift(&mut state) % 30);
                let value = xorshift(&mut state) % 7;
                match xorshift(&mut state) % 200 {
                    0 => {
                        pairs.clear();
                        words.clear();
                    }
                    1..=4 if wide => {
                        pairs.set(key, pair(value, value));
                        words.set(key, pair(value, value));
                    }
                    1..=120 => {
                        pairs.set(key, pair(0, value));
                        words.keep(key, value);
                    }
                    _ => {
                        let known = pairs.get(key).map(|found| split(found).1);
                        assert_eq!(words.find(key), known, "{step}");
                    }
                }
                if step % 16 == 0 {
                    assert_same(&words, &pairs);
                }
            }
            assert_eq!(words.held() > 0, enabled);
        }
    }
}
