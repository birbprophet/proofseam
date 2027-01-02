use alloc::vec;
use alloc::vec::Vec;

use crate::nat::{Nat, NatError};

const LANES: usize = 4;
const SMALL: usize = 40;
const SMALL_COST: u64 = 40;
const SPARSE: usize = 160;
const DECIMAL_CHUNK_BASE: u64 = 1_000_000_000;
const DECIMAL_CHUNK_DIGITS: usize = 9;
const PARSE_LEAF_DIGITS: usize = 288;

#[must_use]
pub fn product(a: &[u64], b: &[u64]) -> Vec<u64> {
    let (long, short) = if a.len() >= b.len() { (a, b) } else { (b, a) };
    if short.len() < SMALL {
        return match rows(long, short) {
            Some((by_long, by_short)) if by_long < by_short => schoolbook(short, long),
            _ => schoolbook(long, short),
        };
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

fn rows(long: &[u64], short: &[u64]) -> Option<(usize, usize)> {
    if long.len() < SPARSE || short.len() >= SMALL {
        return None;
    }
    let used = |limbs: &[u64]| limbs.iter().filter(|&&limb| limb != 0).count();
    Some((
        used(long).checked_mul(short.len())?,
        used(short).checked_mul(long.len())?,
    ))
}

#[must_use]
pub fn cost_of(a: &[u64], b: &[u64]) -> Option<u64> {
    let (long, short) = if a.len() >= b.len() { (a, b) } else { (b, a) };
    let size = |limbs: usize| u64::try_from(limbs).ok();
    let whole = product_cost(size(long.len())?, size(short.len())?)?;
    let Some((by_long, by_short)) = rows(long, short) else {
        return Some(whole);
    };
    let used = by_long.min(by_short).checked_add(long.len())?;
    Some(size(used)?.min(whole))
}

const fn product_cost(a: u64, b: u64) -> Option<u64> {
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

pub fn merged(a: &[u64], b: &[u64], op: impl Fn(u64, u64) -> u64) -> Vec<u64> {
    let limb = |limbs: &[u64], at| limbs.get(at).copied().unwrap_or(0);
    (0..a.len().max(b.len()))
        .map(|at| op(limb(a, at), limb(b, at)))
        .collect()
}

fn schoolbook(a: &[u64], b: &[u64]) -> Vec<u64> {
    let mut out = vec![0; a.len().saturating_add(b.len())];
    for (offset, &factor) in b.iter().enumerate() {
        if factor == 0 {
            continue;
        }
        add_row(out.get_mut(offset..).unwrap_or_default(), a, factor);
    }
    out
}

#[inline]
fn add_row(out: &mut [u64], a: &[u64], factor: u64) {
    let (blocks, rest) = a.as_chunks::<LANES>();
    let (slots, _) = out.as_chunks_mut::<LANES>();
    let mut carry = 0;
    for (block, own) in blocks.iter().zip(slots) {
        for (&limb, slot) in block.iter().zip(own) {
            (*slot, carry) = factor.carrying_mul_add(limb, *slot, carry);
        }
    }
    let done = a.len().wrapping_sub(rest.len());
    let mut slots = out.iter_mut().skip(done);
    for (&limb, slot) in rest.iter().zip(slots.by_ref()) {
        (*slot, carry) = factor.carrying_mul_add(limb, *slot, carry);
    }
    if let Some(slot) = slots.next() {
        *slot = carry;
    }
}

fn sum(a: &[u64], b: &[u64]) -> Vec<u64> {
    let mut out = Vec::with_capacity(a.len().saturating_add(1));
    out.extend_from_slice(a);
    out.push(0);
    add_at(&mut out, 0, b);
    out
}

fn add_at(out: &mut [u64], offset: usize, value: &[u64]) {
    let out = out.get_mut(offset..).unwrap_or_default();
    let (blocks, rest) = value.as_chunks::<LANES>();
    let mut carry = false;
    for (block, own) in blocks.iter().zip(out.as_chunks_mut::<LANES>().0) {
        for (&limb, slot) in block.iter().zip(own) {
            (*slot, carry) = slot.carrying_add(limb, carry);
        }
    }
    let done = value.len().wrapping_sub(rest.len());
    let mut slots = out.iter_mut().skip(done);
    for (&limb, slot) in rest.iter().zip(slots.by_ref()) {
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
    let (blocks, rest) = value.as_chunks::<LANES>();
    let mut borrow = false;
    for (block, own) in blocks.iter().zip(out.as_chunks_mut::<LANES>().0) {
        for (&limb, slot) in block.iter().zip(own) {
            (*slot, borrow) = slot.borrowing_sub(limb, borrow);
        }
    }
    let done = value.len().wrapping_sub(rest.len());
    let mut slots = out.iter_mut().skip(done);
    for (&limb, slot) in rest.iter().zip(slots.by_ref()) {
        (*slot, borrow) = slot.borrowing_sub(limb, borrow);
    }
    for slot in slots {
        if !borrow {
            break;
        }
        (*slot, borrow) = slot.borrowing_sub(0, true);
    }
}

const fn split_u128(value: u128) -> (u64, u64) {
    let [
        b0,
        b1,
        b2,
        b3,
        b4,
        b5,
        b6,
        b7,
        b8,
        b9,
        b10,
        b11,
        b12,
        b13,
        b14,
        b15,
    ] = value.to_le_bytes();
    (
        u64::from_le_bytes([b0, b1, b2, b3, b4, b5, b6, b7]),
        u64::from_le_bytes([b8, b9, b10, b11, b12, b13, b14, b15]),
    )
}

fn trim(limbs: &mut Vec<u64>) {
    while limbs.last() == Some(&0) {
        limbs.pop();
    }
}

fn shl_limbs(limbs: &[u64], shift: u32, extra: bool) -> Vec<u64> {
    let mut out = Vec::with_capacity(limbs.len().saturating_add(usize::from(extra)));
    if shift == 0 {
        out.extend_from_slice(limbs);
        if extra {
            out.push(0);
        }
        return out;
    }
    let inv = 64_u32.wrapping_sub(shift);
    let mut carry = 0_u64;
    for &limb in limbs {
        out.push(limb.wrapping_shl(shift) | carry);
        carry = limb.wrapping_shr(inv);
    }
    if extra {
        out.push(carry);
    }
    out
}

fn shr_limbs(limbs: &[u64], shift: u32) -> Vec<u64> {
    if shift == 0 {
        return limbs.to_vec();
    }
    let inv = 64_u32.wrapping_sub(shift);
    let mut out = Vec::with_capacity(limbs.len());
    for (idx, &limb) in limbs.iter().enumerate() {
        let next = limbs.get(idx.saturating_add(1)).copied().unwrap_or(0);
        out.push(limb.wrapping_shr(shift) | next.wrapping_shl(inv));
    }
    out
}

#[must_use]
pub fn div_rem(dividend: &Nat, divisor: &Nat) -> (Nat, Nat) {
    if divisor.is_zero() || dividend < divisor || divisor.as_limbs().len() <= 1 {
        return dividend.div_rem(divisor);
    }
    let u = dividend.as_limbs();
    let v = divisor.as_limbs();
    let n = v.len();
    let q_len = u.len().saturating_sub(n).saturating_add(1);
    let m = q_len.saturating_sub(1);
    let shift = v.last().map_or(0, |&top| top.leading_zeros());
    let vn = shl_limbs(v, shift, false);
    let mut un = shl_limbs(u, shift, true);
    let mut quot = vec![0_u64; q_len];
    let vn1 = u128::from(vn.get(n.saturating_sub(1)).copied().unwrap_or(0));
    let vn2 = u128::from(vn.get(n.saturating_sub(2)).copied().unwrap_or(0));
    let base = 1_u128.wrapping_shl(64);
    for j in (0..=m).rev() {
        let top_idx = j.wrapping_add(n);
        let u_hi = u128::from(un.get(top_idx).copied().unwrap_or(0));
        let u_mid = u128::from(un.get(top_idx.wrapping_sub(1)).copied().unwrap_or(0));
        let u_lo = u128::from(un.get(top_idx.wrapping_sub(2)).copied().unwrap_or(0));
        let (mut qhat, mut rhat) = if u_hi >= vn1 {
            (u128::from(u64::MAX), u_mid.wrapping_add(vn1))
        } else {
            let num = u_hi.wrapping_shl(64) | u_mid;
            (
                num.checked_div(vn1).unwrap_or(0),
                num.checked_rem(vn1).unwrap_or(0),
            )
        };
        while rhat < base && qhat.wrapping_mul(vn2) > (rhat.wrapping_shl(64) | u_lo) {
            qhat = qhat.wrapping_sub(1);
            rhat = rhat.wrapping_add(vn1);
        }
        let q64 = split_u128(qhat).0;
        let mut mul_carry = 0_u64;
        let mut borrow = false;
        for i in 0..n {
            let vi = vn.get(i).copied().unwrap_or(0);
            let wide = u128::from(q64)
                .wrapping_mul(u128::from(vi))
                .wrapping_add(u128::from(mul_carry));
            let (prod_lo, prod_hi) = split_u128(wide);
            mul_carry = prod_hi;
            let idx = j.wrapping_add(i);
            if let Some(slot) = un.get_mut(idx) {
                let (diff, next_borrow) = slot.borrowing_sub(prod_lo, borrow);
                *slot = diff;
                borrow = next_borrow;
            }
        }
        let (top_diff, underflow) = un
            .get(top_idx)
            .copied()
            .unwrap_or(0)
            .borrowing_sub(mul_carry, borrow);
        if let Some(slot) = un.get_mut(top_idx) {
            *slot = top_diff;
        }
        let mut q_digit = q64;
        if underflow {
            q_digit = q_digit.wrapping_sub(1);
            let mut add_carry = false;
            for i in 0..n {
                let vi = vn.get(i).copied().unwrap_or(0);
                let idx = j.wrapping_add(i);
                if let Some(slot) = un.get_mut(idx) {
                    let (sum, next_carry) = slot.carrying_add(vi, add_carry);
                    *slot = sum;
                    add_carry = next_carry;
                }
            }
            if let Some(slot) = un.get_mut(top_idx) {
                let (sum, _) = slot.carrying_add(0, add_carry);
                *slot = sum;
            }
        }
        if let Some(slot) = quot.get_mut(j) {
            *slot = q_digit;
        }
    }
    let rem = shr_limbs(un.get(..n).unwrap_or_default(), shift);
    (Nat::from_limbs(quot), Nat::from_limbs(rem))
}

fn mul_add_u64(limbs: &mut Vec<u64>, factor: u64, addend: u64) {
    let f = u128::from(factor);
    let mut carry = u128::from(addend);
    for slot in limbs.iter_mut() {
        let wide = u128::from(*slot).wrapping_mul(f).wrapping_add(carry);
        let (lo, hi) = split_u128(wide);
        *slot = lo;
        carry = u128::from(hi);
    }
    if carry != 0 {
        limbs.push(split_u128(carry).0);
    }
}

fn add_limbs_in_place(out: &mut Vec<u64>, addend: &[u64]) {
    if out.len() < addend.len() {
        out.resize(addend.len(), 0);
    }
    let mut carry = false;
    for (idx, &limb) in addend.iter().enumerate() {
        if let Some(slot) = out.get_mut(idx) {
            (*slot, carry) = slot.carrying_add(limb, carry);
        }
    }
    let mut idx = addend.len();
    while carry {
        if let Some(slot) = out.get_mut(idx) {
            (*slot, carry) = slot.carrying_add(0, true);
        } else {
            out.push(1);
            break;
        }
        idx = idx.saturating_add(1);
    }
}

fn parse_small_limbs(bytes: &[u8]) -> Vec<u64> {
    let mut limbs = Vec::new();
    let mut idx = 0_usize;
    while idx < bytes.len() {
        let remaining = bytes.len().saturating_sub(idx);
        let chunk_len = remaining.min(DECIMAL_CHUNK_DIGITS);
        let end = idx.saturating_add(chunk_len);
        let mut factor = 1_u64;
        let mut chunk_val = 0_u64;
        if let Some(chunk) = bytes.get(idx..end) {
            for &b in chunk {
                let digit = u64::from(b.wrapping_sub(b'0'));
                factor = factor.wrapping_mul(10);
                chunk_val = chunk_val.wrapping_mul(10).wrapping_add(digit);
            }
        }
        mul_add_u64(&mut limbs, factor, chunk_val);
        idx = end;
    }
    trim(&mut limbs);
    limbs
}

fn pow10_leaf() -> Vec<u64> {
    let mut limbs = vec![1_u64];
    for _ in 0..32_u32 {
        mul_add_u64(&mut limbs, DECIMAL_CHUNK_BASE, 0);
    }
    trim(&mut limbs);
    limbs
}

fn parse_split(bytes: &[u8], powers: &[Vec<u64>], level: u32) -> Vec<u64> {
    if bytes.len() <= PARSE_LEAF_DIGITS {
        return parse_small_limbs(bytes);
    }
    let mut k = level;
    while k > 0 && PARSE_LEAF_DIGITS.wrapping_shl(k) >= bytes.len() {
        k = k.wrapping_sub(1);
    }
    let span = PARSE_LEAF_DIGITS.wrapping_shl(k);
    let cut = bytes.len().saturating_sub(span);
    let hi_bytes = bytes.get(..cut).unwrap_or_default();
    let lo_bytes = bytes.get(cut..).unwrap_or_default();
    let next = k.saturating_sub(1);
    let hi = parse_split(hi_bytes, powers, next);
    let lo = parse_split(lo_bytes, powers, next);
    if hi.is_empty() {
        return lo;
    }
    let scale = powers
        .get(usize::try_from(k).unwrap_or(0))
        .map_or(&[][..], Vec::as_slice);
    let mut out = product(&hi, scale);
    add_limbs_in_place(&mut out, &lo);
    trim(&mut out);
    out
}

pub fn parse_decimal_canonical(input: &str) -> Result<Nat, NatError> {
    let bytes = input.as_bytes();
    if bytes.is_empty() {
        return Err(NatError::EmptyInput);
    }
    if bytes.len() > 1 && bytes.first() == Some(&b'0') {
        return Err(NatError::LeadingZero);
    }
    for &byte in bytes {
        if !byte.is_ascii_digit() {
            return Err(NatError::InvalidDigit { byte });
        }
    }
    if bytes.len() <= 19 {
        let mut val = 0_u64;
        for &b in bytes {
            val = val
                .wrapping_mul(10)
                .wrapping_add(u64::from(b.wrapping_sub(b'0')));
        }
        return Ok(Nat::from_u64(val));
    }
    if bytes.len() <= PARSE_LEAF_DIGITS {
        return Ok(Nat::from_limbs(parse_small_limbs(bytes)));
    }
    let mut powers = vec![pow10_leaf()];
    let mut level = 0_u32;
    while PARSE_LEAF_DIGITS.wrapping_shl(level.saturating_add(1)) < bytes.len() {
        let mut next_pow = powers
            .last()
            .map_or_else(Vec::new, |prev| product(prev, prev));
        trim(&mut next_pow);
        powers.push(next_pow);
        level = level.saturating_add(1);
    }
    Ok(Nat::from_limbs(parse_split(bytes, &powers, level)))
}

#[cfg(test)]
mod tests {
    use alloc::string::String;
    use alloc::vec;
    use alloc::vec::Vec;

    use super::{cost_of, div_rem, parse_decimal_canonical, product, product_cost};
    use crate::nat::{Nat, NatError};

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
    fn sparse_operands_cost_only_the_rows_they_fill() {
        let mut state = 7_u64;
        let mut next = |gap: u64| {
            state = state.wrapping_mul(0x5851_f42d_4c95_7f2d).wrapping_add(1);
            if (state >> 33).is_multiple_of(gap) {
                state
            } else {
                0
            }
        };
        for gap in [1, 2, 12, 100] {
            for a in [1, 39, 159, 160, 161, 400] {
                for b in [1, 13, 39, 40, 200] {
                    let left: Vec<u64> = (0..a).map(|_| next(gap)).collect();
                    let right: Vec<u64> = (0..b).map(|_| next(3)).collect();
                    check(&left, &right);
                    check(&right, &left);
                    let cost = cost_of(&left, &right);
                    assert_eq!(cost, cost_of(&right, &left));
                    let used = |limbs: &[u64]| limbs.iter().filter(|&&limb| limb != 0).count();
                    let least = used(&left) * used(&right);
                    let whole = product_cost(a, b);
                    assert!(cost <= whole);
                    if a.min(b) < 40 {
                        assert!(cost >= u64::try_from(least).ok());
                    } else {
                        assert_eq!(cost, whole);
                    }
                }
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

    #[test]
    fn div_rem_matches_reference_nat_division() {
        let mut state = 0x9e37_79b9_7f4a_7c15_u64;
        let mut next = || {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            match state % 6 {
                0 => 0,
                1 => 1,
                2 => u64::MAX,
                3 => 1_u64 << 63,
                4 => u64::MAX - 1,
                _ => state,
            }
        };
        let cases = [
            (vec![], vec![]),
            (vec![123], vec![]),
            (vec![], vec![7]),
            (
                vec![0, 0, u64::MAX - 1, u64::MAX - 1],
                vec![u64::MAX, u64::MAX - 1, u64::MAX],
            ),
            (
                vec![0, u64::MAX, u64::MAX, 1_u64 << 63],
                vec![u64::MAX, 1_u64 << 63],
            ),
            (vec![u64::MAX; 6], vec![1, 0, 1]),
            (vec![0, 0, 0, 1], vec![1, 1]),
        ];
        for (a_limbs, b_limbs) in cases {
            let a = Nat::from_limbs(a_limbs);
            let b = Nat::from_limbs(b_limbs);
            assert_eq!(div_rem(&a, &b), a.div_rem(&b));
        }
        for a_len in [0, 1, 2, 3, 4, 6, 9, 13] {
            for b_len in [0, 1, 2, 3, 5, 8] {
                for _ in 0..8 {
                    let a = Nat::from_limbs((0..a_len).map(|_| next()).collect());
                    let b = Nat::from_limbs((0..b_len).map(|_| next()).collect());
                    assert_eq!(div_rem(&a, &b), a.div_rem(&b));
                }
            }
        }
    }

    #[test]
    fn parse_decimal_matches_reference_nat_parser() {
        for invalid in ["", "00", "01", "12a3", "-1", "+1", " 1"] {
            assert_eq!(
                parse_decimal_canonical(invalid),
                Nat::parse_decimal_canonical(invalid)
            );
        }
        assert_eq!(parse_decimal_canonical("0"), Ok(Nat::from_u64(0)));
        assert_eq!(parse_decimal_canonical("00"), Err(NatError::LeadingZero));
        let mut state = 0x243f_6a88_85a3_08d3_u64;
        let mut next_digit = |allow_zero: bool| -> char {
            state = state.wrapping_mul(0x5851_f42d_4c95_7f2d).wrapping_add(1);
            let span = if allow_zero { 10_u64 } else { 9_u64 };
            let offset = u8::from(!allow_zero);
            let d = u8::try_from((state >> 32) % span).unwrap_or(0);
            char::from(b'0' + offset + d)
        };
        let lengths = [
            1, 2, 9, 10, 18, 19, 20, 21, 38, 100, 287, 288, 289, 575, 576, 577, 1152, 1500,
        ];
        for len in lengths {
            for _ in 0..3 {
                let mut s = String::with_capacity(len);
                s.push(next_digit(false));
                for _ in 1..len {
                    s.push(next_digit(true));
                }
                assert_eq!(
                    parse_decimal_canonical(&s),
                    Nat::parse_decimal_canonical(&s),
                    "len={len}"
                );
            }
            let nines: String = (0..len).map(|_| '9').collect();
            assert_eq!(
                parse_decimal_canonical(&nines),
                Nat::parse_decimal_canonical(&nines),
                "nines len={len}"
            );
        }
    }
}
