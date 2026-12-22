use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;
use core::cmp::Ordering;
use core::fmt::{self, Write};

const DECIMAL_CHUNK_BASE: u64 = 1_000_000_000;
const DECIMAL_CHUNK_DIGITS: usize = 9;

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum NatError {
    EmptyInput,
    InvalidDigit { byte: u8 },
    LeadingZero,
}

impl fmt::Display for NatError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::EmptyInput => f.write_str("empty natural literal"),
            Self::InvalidDigit { byte } => write!(f, "invalid decimal digit byte: {byte}"),
            Self::LeadingZero => f.write_str("leading zero in canonical natural literal"),
        }
    }
}

impl core::error::Error for NatError {}

#[derive(Clone, Debug, Eq, PartialEq, Hash)]
enum Repr {
    Small(u64),
    Big(Vec<u64>),
}

#[derive(Clone, Debug, Eq, PartialEq, Hash)]
pub struct Nat(Repr);

impl Default for Nat {
    fn default() -> Self {
        Self::ZERO
    }
}

impl From<u64> for Nat {
    fn from(value: u64) -> Self {
        Self(Repr::Small(value))
    }
}

impl Nat {
    pub const ZERO: Self = Self(Repr::Small(0));
    pub const ONE: Self = Self(Repr::Small(1));

    #[must_use]
    pub const fn from_u64(value: u64) -> Self {
        Self(Repr::Small(value))
    }

    #[must_use]
    pub fn from_limbs(mut limbs: Vec<u64>) -> Self {
        trim_leading_zeros(&mut limbs);
        match limbs.as_slice() {
            [] => Self(Repr::Small(0)),
            [single] => Self(Repr::Small(*single)),
            _ => Self(Repr::Big(limbs)),
        }
    }

    #[must_use]
    pub const fn is_zero(&self) -> bool {
        matches!(self.0, Repr::Small(0))
    }

    #[must_use]
    pub const fn to_u64(&self) -> Option<u64> {
        match &self.0 {
            Repr::Small(v) => Some(*v),
            Repr::Big(_) => None,
        }
    }

    #[must_use]
    pub const fn as_limbs(&self) -> &[u64] {
        match &self.0 {
            Repr::Small(v) => core::slice::from_ref(v),
            Repr::Big(limbs) => limbs.as_slice(),
        }
    }

    #[must_use]
    pub fn succ(&self) -> Self {
        self.add(&Self::ONE)
    }

    #[must_use]
    pub fn pred(&self) -> Option<Self> {
        if self.is_zero() {
            None
        } else {
            Some(self.sub(&Self::ONE))
        }
    }

    #[must_use]
    pub fn sub(&self, other: &Self) -> Self {
        if let (Repr::Small(a), Repr::Small(b)) = (&self.0, &other.0) {
            return Self(Repr::Small(a.saturating_sub(*b)));
        }
        if self <= other {
            return Self::ZERO;
        }
        let lhs = self.as_limbs();
        let rhs = other.as_limbs();
        let mut out = Vec::with_capacity(lhs.len());
        let mut borrow = 0_u64;
        for (idx, &a) in lhs.iter().enumerate() {
            let b = rhs.get(idx).copied().unwrap_or(0);
            let (d1, c1) = a.overflowing_sub(b);
            let (d2, c2) = d1.overflowing_sub(borrow);
            out.push(d2);
            borrow = u64::from(c1 || c2);
        }
        Self::from_limbs(out)
    }

    #[must_use]
    pub fn div_rem(&self, divisor: &Self) -> (Self, Self) {
        if divisor.is_zero() {
            return (Self::ZERO, self.clone());
        }
        if let (Repr::Small(a), Repr::Small(b)) = (&self.0, &divisor.0) {
            let q = a.checked_div(*b).unwrap_or(0);
            let r = a.checked_rem(*b).unwrap_or(0);
            return (Self(Repr::Small(q)), Self(Repr::Small(r)));
        }
        if self < divisor {
            return (Self::ZERO, self.clone());
        }
        if let Repr::Small(d) = &divisor.0 {
            let (q, r) = self.div_rem_u64(*d);
            return (q, Self(Repr::Small(r)));
        }
        let limbs = self.as_limbs();
        let low = quotient_limbs(limbs.len(), divisor.as_limbs().len());
        let mut rem = Self::from_limbs(limbs.iter().skip(low).copied().collect());
        let mut quot = Vec::with_capacity(low);
        for &limb in limbs.iter().take(low).rev() {
            let mut digit = 0_u64;
            for bit in (0..64_u32).rev() {
                rem = rem.shl1_with_bit(limb.wrapping_shr(bit) & 1 == 1);
                let fits = rem >= *divisor;
                if fits {
                    rem = rem.sub(divisor);
                }
                digit = digit.wrapping_shl(1) | u64::from(fits);
            }
            quot.push(digit);
        }
        quot.reverse();
        (Self::from_limbs(quot), rem)
    }

    #[must_use]
    pub fn bit_len(&self) -> usize {
        let limbs = self.as_limbs();
        let Some(&top) = limbs.last() else {
            return 0;
        };
        if top == 0 {
            return 0;
        }
        let full_limbs = limbs.len().saturating_sub(1);
        let top_bits = usize::try_from(64_u32.saturating_sub(top.leading_zeros())).unwrap_or(0);
        full_limbs.saturating_mul(64).saturating_add(top_bits)
    }

    fn shl1_with_bit(&self, low_bit: bool) -> Self {
        let low = u64::from(low_bit);
        if let Repr::Small(v) = &self.0
            && (v & 1_u64.wrapping_shl(63)) == 0
        {
            return Self(Repr::Small(v.wrapping_shl(1) | low));
        }
        let limbs = self.as_limbs();
        let mut out = Vec::with_capacity(limbs.len().saturating_add(1));
        let mut carry = low;
        for &limb in limbs {
            let next_carry = limb.wrapping_shr(63);
            out.push(limb.wrapping_shl(1) | carry);
            carry = next_carry;
        }
        if carry != 0 {
            out.push(carry);
        }
        Self::from_limbs(out)
    }

    #[must_use]
    pub fn add(&self, other: &Self) -> Self {
        if let (Repr::Small(a), Repr::Small(b)) = (&self.0, &other.0)
            && let Some(sum) = a.checked_add(*b)
        {
            return Self(Repr::Small(sum));
        }
        let lhs = self.as_limbs();
        let rhs = other.as_limbs();
        let max_len = lhs.len().max(rhs.len());
        let mut out = Vec::with_capacity(max_len.saturating_add(1));
        let mut carry = 0_u128;
        let mut idx = 0_usize;
        while idx < max_len || carry != 0 {
            let a = u128::from(lhs.get(idx).copied().unwrap_or(0));
            let b = u128::from(rhs.get(idx).copied().unwrap_or(0));
            let sum = a.wrapping_add(b).wrapping_add(carry);
            let (lo, hi) = split_u128(sum);
            out.push(lo);
            carry = u128::from(hi);
            idx = idx.saturating_add(1);
        }
        Self::from_limbs(out)
    }

    #[must_use]
    pub fn mul(&self, other: &Self) -> Self {
        if self.is_zero() || other.is_zero() {
            return Self::ZERO;
        }
        if let (Repr::Small(a), Repr::Small(b)) = (&self.0, &other.0)
            && let Some(prod) = a.checked_mul(*b)
        {
            return Self(Repr::Small(prod));
        }
        let lhs = self.as_limbs();
        let rhs = other.as_limbs();
        let out_len = lhs.len().saturating_add(rhs.len());
        let mut out = vec![0_u64; out_len];
        for (i, &a_limb) in lhs.iter().enumerate() {
            let a = u128::from(a_limb);
            let mut carry = 0_u128;
            for (j, &b_limb) in rhs.iter().enumerate() {
                let target_idx = i.saturating_add(j);
                let cur = u128::from(out.get(target_idx).copied().unwrap_or(0));
                let prod = a.wrapping_mul(u128::from(b_limb));
                let sum = prod.wrapping_add(cur).wrapping_add(carry);
                let (lo, hi) = split_u128(sum);
                if let Some(slot) = out.get_mut(target_idx) {
                    *slot = lo;
                }
                carry = u128::from(hi);
            }
            let mut k = i.saturating_add(rhs.len());
            while carry != 0 {
                let cur = u128::from(out.get(k).copied().unwrap_or(0));
                let sum = cur.wrapping_add(carry);
                let (lo, hi) = split_u128(sum);
                if let Some(slot) = out.get_mut(k) {
                    *slot = lo;
                } else {
                    out.push(lo);
                }
                carry = u128::from(hi);
                k = k.saturating_add(1);
            }
        }
        Self::from_limbs(out)
    }

    #[must_use]
    pub fn shl(&self, bits: usize) -> Self {
        let shift = u32::try_from(bits & 63).unwrap_or(0);
        let mut out = alloc::vec![0_u64; bits.wrapping_shr(6)];
        let mut carry = 0_u64;
        for &limb in self.as_limbs() {
            let wide = u128::from(limb).wrapping_shl(shift) | u128::from(carry);
            let (low, high) = split_u128(wide);
            out.push(low);
            carry = high;
        }
        out.push(carry);
        Self::from_limbs(out)
    }

    #[must_use]
    pub fn bitwise(&self, other: &Self, op: impl Fn(u64, u64) -> u64) -> Self {
        let (a, b) = (self.as_limbs(), other.as_limbs());
        let limb = |limbs: &[u64], at| limbs.get(at).copied().unwrap_or(0);
        Self::from_limbs(
            (0..a.len().max(b.len()))
                .map(|at| op(limb(a, at), limb(b, at)))
                .collect(),
        )
    }

    #[must_use]
    pub fn shr(&self, bits: usize) -> Self {
        let shift = u32::try_from(bits & 63).unwrap_or(0);
        let kept = self.as_limbs().get(bits.wrapping_shr(6)..).unwrap_or(&[]);
        let mut out = Vec::with_capacity(kept.len());
        for (idx, &limb) in kept.iter().enumerate() {
            let next = kept.get(idx.saturating_add(1)).copied().unwrap_or(0);
            let wide = u128::from(next).wrapping_shl(64) | u128::from(limb);
            out.push(split_u128(wide.wrapping_shr(shift)).0);
        }
        Self::from_limbs(out)
    }

    #[must_use]
    pub fn div_rem_u64(&self, divisor: u64) -> (Self, u64) {
        if divisor == 0 {
            return (Self::ZERO, 0);
        }
        if let Repr::Small(v) = &self.0 {
            let q = v.checked_div(divisor).unwrap_or(0);
            let r = v.checked_rem(divisor).unwrap_or(0);
            return (Self(Repr::Small(q)), r);
        }
        let d = u128::from(divisor);
        let limbs = self.as_limbs();
        let mut quot = vec![0_u64; limbs.len()];
        let mut rem = 0_u128;
        let mut idx = limbs.len();
        while idx > 0 {
            idx = idx.saturating_sub(1);
            let cur_limb = u128::from(limbs.get(idx).copied().unwrap_or(0));
            let dividend = rem.wrapping_shl(64) | cur_limb;
            let q = dividend.checked_div(d).unwrap_or(0);
            rem = dividend.checked_rem(d).unwrap_or(0);
            let (q_lo, _) = split_u128(q);
            if let Some(slot) = quot.get_mut(idx) {
                *slot = q_lo;
            }
        }
        let (r_lo, _) = split_u128(rem);
        (Self::from_limbs(quot), r_lo)
    }

    pub fn parse_decimal(input: &str) -> Result<Self, NatError> {
        let bytes = input.as_bytes();
        if bytes.is_empty() {
            return Err(NatError::EmptyInput);
        }
        for &byte in bytes {
            if !byte.is_ascii_digit() {
                return Err(NatError::InvalidDigit { byte });
            }
        }
        Ok(parse_validated_digits(bytes))
    }

    pub fn parse_decimal_canonical(input: &str) -> Result<Self, NatError> {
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
        Ok(parse_validated_digits(bytes))
    }
}

const fn quotient_limbs(dividend: usize, divisor: usize) -> usize {
    dividend.saturating_sub(divisor).saturating_add(1)
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum NatOp {
    Add,
    Sub,
    Mul,
    Div,
    Mod,
    Beq,
    Ble,
    ShiftLeft,
    ShiftRight,
    Pow,
}

impl NatOp {
    #[must_use]
    pub fn named(name: &str) -> Option<Self> {
        Some(match name {
            "Nat.add" => Self::Add,
            "Nat.sub" => Self::Sub,
            "Nat.mul" => Self::Mul,
            "Nat.div" => Self::Div,
            "Nat.mod" => Self::Mod,
            "Nat.beq" => Self::Beq,
            "Nat.ble" => Self::Ble,
            "Nat.shiftLeft" => Self::ShiftLeft,
            "Nat.shiftRight" => Self::ShiftRight,
            "Nat.pow" => Self::Pow,
            _ => return None,
        })
    }

    #[must_use]
    pub const fn cost(self, lhs: u64, rhs: u64) -> Option<u64> {
        match self {
            Self::Mul => lhs.checked_mul(rhs),
            Self::Div | Self::Mod => division_cost(lhs, rhs),
            _ => lhs.checked_add(rhs),
        }
    }
}

const fn division_cost(dividend: u64, divisor: u64) -> Option<u64> {
    if dividend < divisor {
        return Some(dividend);
    }
    if divisor <= 1 {
        return dividend.checked_mul(8);
    }
    let Some(quotient) = dividend.saturating_sub(divisor).checked_add(1) else {
        return None;
    };
    let (Some(bits), Some(width)) = (quotient.checked_mul(64), divisor.checked_add(8)) else {
        return None;
    };
    bits.checked_mul(width)
}

#[must_use]
pub fn decimal_parse_cost(digits: usize) -> u64 {
    let chunks = u64::try_from(digits.div_ceil(DECIMAL_CHUNK_DIGITS)).unwrap_or(u64::MAX);
    chunks.saturating_mul(chunks.div_euclid(4).saturating_add(1))
}

fn parse_validated_digits(bytes: &[u8]) -> Nat {
    let mut acc = Nat::ZERO;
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
                factor = factor.saturating_mul(10);
                chunk_val = chunk_val.saturating_mul(10).saturating_add(digit);
            }
        }
        acc = acc
            .mul(&Nat(Repr::Small(factor)))
            .add(&Nat(Repr::Small(chunk_val)));
        idx = end;
    }
    acc
}

impl Ord for Nat {
    fn cmp(&self, other: &Self) -> Ordering {
        if let (Repr::Small(a), Repr::Small(b)) = (&self.0, &other.0) {
            return a.cmp(b);
        }
        let lhs = self.as_limbs();
        let rhs = other.as_limbs();
        let len_ord = lhs.len().cmp(&rhs.len());
        if len_ord != Ordering::Equal {
            return len_ord;
        }
        let mut idx = lhs.len();
        while idx > 0 {
            idx = idx.saturating_sub(1);
            let a = lhs.get(idx).copied().unwrap_or(0);
            let b = rhs.get(idx).copied().unwrap_or(0);
            let ord = a.cmp(&b);
            if ord != Ordering::Equal {
                return ord;
            }
        }
        Ordering::Equal
    }
}

impl PartialOrd for Nat {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl fmt::Display for Nat {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match &self.0 {
            Repr::Small(v) => write!(f, "{v}"),
            Repr::Big(_) => {
                let mut cur = self.clone();
                let mut chunks: Vec<u64> = Vec::new();
                while !cur.is_zero() {
                    let (q, r) = cur.div_rem_u64(DECIMAL_CHUNK_BASE);
                    chunks.push(r);
                    cur = q;
                }
                let Some((&most_sig, rest)) = chunks.split_last() else {
                    return f.write_str("0");
                };
                let mut out = String::new();
                let _ = write!(out, "{most_sig}");
                for &chunk in rest.iter().rev() {
                    let _ = write!(out, "{chunk:09}");
                }
                f.write_str(&out)
            }
        }
    }
}

fn trim_leading_zeros(limbs: &mut Vec<u64>) {
    while limbs.last() == Some(&0) {
        limbs.pop();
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

#[cfg(test)]
mod tests {
    use super::{Nat, NatError};
    use alloc::string::ToString;
    use alloc::vec;
    use core::cmp::Ordering;

    #[test]
    fn small_and_big_add_mul_roundtrip() {
        let zero = Nat::ZERO;
        let max = Nat::from_u64(u64::MAX);
        let one = Nat::ONE;
        let two_pow_64 = max.add(&one);
        assert_eq!(two_pow_64, Nat::from_limbs(vec![0, 1]));
        assert_eq!(two_pow_64.to_string(), "18446744073709551616");
        assert_eq!(zero.add(&max), max);
        assert_eq!(zero.mul(&two_pow_64), zero);
        assert_eq!(one.mul(&two_pow_64), two_pow_64);
        let squared = two_pow_64.mul(&two_pow_64);
        assert_eq!(squared, Nat::from_limbs(vec![0, 0, 1]));
        assert_eq!(
            squared.to_string(),
            "340282366920938463463374607431768211456"
        );
    }

    #[test]
    fn decimal_parsing_and_canonical_errors() -> Result<(), NatError> {
        assert_eq!(Nat::parse_decimal("0")?, Nat::ZERO);
        assert_eq!(Nat::parse_decimal("0007")?, Nat::from_u64(7));
        assert_eq!(Nat::parse_decimal_canonical("0")?, Nat::ZERO);
        assert_eq!(
            Nat::parse_decimal_canonical("01"),
            Err(NatError::LeadingZero)
        );
        assert_eq!(Nat::parse_decimal(""), Err(NatError::EmptyInput));
        assert_eq!(
            Nat::parse_decimal("12a3"),
            Err(NatError::InvalidDigit { byte: b'a' })
        );
        let huge = "12345678901234567890123456789012345678901234567890";
        let parsed = Nat::parse_decimal_canonical(huge)?;
        assert_eq!(parsed.to_string(), huge);
        Ok(())
    }

    #[test]
    fn ordering_and_div_zero_semantics() {
        let small = Nat::from_u64(u64::MAX);
        let big = small.add(&Nat::ONE);
        let bigger = big.add(&Nat::from_u64(5));
        assert_eq!(small.cmp(&big), Ordering::Less);
        assert_eq!(big.cmp(&bigger), Ordering::Less);
        assert_eq!(bigger.cmp(&small), Ordering::Greater);
        assert_eq!(bigger.cmp(&bigger), Ordering::Equal);
        assert_eq!(big.div_rem_u64(0), (Nat::ZERO, 0));
        assert_eq!(Nat::from_u64(42).div_rem_u64(0), (Nat::ZERO, 0));
        assert_eq!(Nat::from_limbs(vec![7, 0, 0]), Nat::from_u64(7));
        assert_eq!(Nat::from_limbs(vec![]), Nat::ZERO);
    }

    #[test]
    fn sub_and_big_div_rem_exactness() -> Result<(), NatError> {
        let zero = Nat::ZERO;
        let max = Nat::from_u64(u64::MAX);
        let two_pow_64 = max.add(&Nat::ONE);
        assert_eq!(zero.sub(&Nat::ONE), zero);
        assert_eq!(max.sub(&two_pow_64), zero);
        assert_eq!(two_pow_64.sub(&Nat::ONE), max);
        assert_eq!(two_pow_64.pred(), Some(max.clone()));
        assert_eq!(zero.pred(), None);
        assert_eq!(max.succ(), two_pow_64);

        assert_eq!(two_pow_64.div_rem(&zero), (zero, two_pow_64));
        let a = Nat::parse_decimal_canonical("10000000000000000000000000000000000000007")?;
        let b = Nat::parse_decimal_canonical("100000000000000000000")?;
        let (q, r) = a.div_rem(&b);
        assert_eq!(q.to_string(), "100000000000000000000");
        assert_eq!(r, Nat::from_u64(7));
        assert_eq!(q.mul(&b).add(&r), a);
        Ok(())
    }
}
