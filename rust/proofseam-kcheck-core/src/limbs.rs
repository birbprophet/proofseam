use alloc::vec;
use alloc::vec::Vec;

const SMALL: usize = 40;
const SMALL_COST: u64 = 40;

pub fn product(a: &[u64], b: &[u64]) -> Vec<u64> {
    let (long, short) = if a.len() >= b.len() { (a, b) } else { (b, a) };
    if short.len() < SMALL {
        return schoolbook(long, short);
    }
    let half = long.len().div_ceil(2);
    if short.len() <= half {
        let mut out = vec![0; long.len().saturating_add(short.len())];
        for (at, chunk) in long.chunks(short.len()).enumerate() {
            let offset = at.saturating_mul(short.len());
            add_at(&mut out, offset, &product(chunk, short));
        }
        return out;
    }
    let (low, high) = long.split_at(half);
    let (other_low, other_high) = short.split_at(half);
    let bottom = product(low, other_low);
    let top = product(high, other_high);
    let mut middle = product(&sum(low, high), &sum(other_low, other_high));
    subtract(&mut middle, &bottom);
    subtract(&mut middle, &top);
    let mut out = vec![0; long.len().saturating_add(short.len())];
    add_at(&mut out, 0, &bottom);
    add_at(&mut out, half, &middle);
    add_at(&mut out, half.saturating_mul(2), &top);
    out
}

pub const fn product_cost(a: u64, b: u64) -> Option<u64> {
    let (long, short) = if a >= b { (a, b) } else { (b, a) };
    if short < SMALL_COST {
        return long.checked_mul(short);
    }
    let half = long.div_ceil(2);
    let (parts, inner) = if short <= half {
        (long.div_ceil(short), product_cost(short, short))
    } else {
        let size = half.saturating_add(1);
        (3, product_cost(size, size))
    };
    let (Some(inner), Some(linear)) = (inner, long.checked_mul(8)) else {
        return None;
    };
    let Some(work) = inner.checked_mul(parts) else {
        return None;
    };
    work.checked_add(linear)
}

fn schoolbook(a: &[u64], b: &[u64]) -> Vec<u64> {
    let mut out = vec![0; a.len().saturating_add(b.len())];
    for (offset, &factor) in b.iter().enumerate() {
        let mut carry = 0;
        let mut slots = out.iter_mut().skip(offset);
        for (&limb, slot) in a.iter().zip(slots.by_ref()) {
            (*slot, carry) = factor.carrying_mul_add(limb, *slot, carry);
        }
        if let Some(slot) = slots.next() {
            *slot = carry;
        }
    }
    out
}

fn sum(a: &[u64], b: &[u64]) -> Vec<u64> {
    let mut out = Vec::with_capacity(a.len().saturating_add(1));
    out.extend_from_slice(a);
    out.push(0);
    add_at(&mut out, 0, b);
    out
}

fn add_at(out: &mut [u64], offset: usize, value: &[u64]) {
    let mut carry = false;
    let mut slots = out.iter_mut().skip(offset);
    for (&limb, slot) in value.iter().zip(slots.by_ref()) {
        (*slot, carry) = slot.carrying_add(limb, carry);
    }
    for slot in slots {
        if !carry {
            break;
        }
        (*slot, carry) = slot.carrying_add(0, true);
    }
}

fn subtract(out: &mut [u64], value: &[u64]) {
    let mut borrow = false;
    let mut slots = out.iter_mut();
    for (&limb, slot) in value.iter().zip(slots.by_ref()) {
        (*slot, borrow) = slot.borrowing_sub(limb, borrow);
    }
    for slot in slots {
        if !borrow {
            break;
        }
        (*slot, borrow) = slot.borrowing_sub(0, true);
    }
}

#[cfg(test)]
mod tests {
    use alloc::vec;
    use alloc::vec::Vec;

    use super::{product, product_cost};

    fn remainder(limbs: &[u64], prime: u128) -> u128 {
        limbs.iter().rev().fold(0, |rest, &limb| {
            ((rest << 64) | u128::from(limb))
                .checked_rem(prime)
                .unwrap_or(0)
        })
    }

    fn check(left: &[u64], right: &[u64]) {
        let out = product(left, right);
        assert_eq!(out.len(), left.len().saturating_add(right.len()));
        for prime in [
            0xffff_ffff_ffff_ffc5_u128,
            0x1fff_ffff_ffff_ffff,
            1_000_000_007,
        ] {
            let expected = remainder(left, prime).wrapping_mul(remainder(right, prime));
            assert_eq!(
                remainder(&out, prime),
                expected.checked_rem(prime).unwrap_or(0),
                "{} {}",
                left.len(),
                right.len()
            );
        }
    }

    #[test]
    fn products_have_the_right_remainders_at_every_split() {
        let mut state = 1_u64;
        let mut next = || {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            match state % 5 {
                0 => 0,
                1 | 2 => u64::MAX,
                _ => state,
            }
        };
        let sizes = [0, 1, 2, 39, 40, 41, 79, 80, 81, 82, 121, 160, 163, 257, 400];
        for a in sizes {
            for b in sizes {
                for _ in 0..3 {
                    let left: Vec<u64> = (0..a).map(|_| next()).collect();
                    let right: Vec<u64> = (0..b).map(|_| next()).collect();
                    check(&left, &right);
                }
                check(&vec![u64::MAX; a], &vec![u64::MAX; b]);
            }
        }
    }

    #[test]
    fn costs_cover_every_limb_product_and_fail_closed() {
        fn work(a: u64, b: u64) -> u64 {
            let (long, short) = (a.max(b), a.min(b));
            let half = long.div_ceil(2);
            if short < 40 {
                long * short
            } else if short <= half {
                long.div_euclid(short) * work(short, short) + work(long % short, short)
            } else {
                work(half, half) + work(long - half, short - half) + work(half + 1, half + 1)
            }
        }
        for a in (1..700).step_by(23) {
            for b in (1..700).step_by(19) {
                assert!(product_cost(a, b).is_some_and(|cost| cost >= work(a, b)));
                assert_eq!(product_cost(a, b), product_cost(b, a));
            }
        }
        assert_eq!(product_cost(u64::MAX, u64::MAX), None);
        assert_eq!(product_cost(u64::MAX, 2), None);
    }
}
