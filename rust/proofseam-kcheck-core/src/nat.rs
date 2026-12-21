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
pub enum Nat {
    Small(u64),
    Big(Vec<u64>),
}

impl Default for Nat {
    fn default() -> Self {
        Self::ZERO
    }
}

impl From<u64> for Nat {
    fn from(value: u64) -> Self {
        Self::Small(value)
    }
}

impl Nat {
    pub const ZERO: Self = Self::Small(0);
    pub const ONE: Self = Self::Small(1);

    #[must_use]
    pub const fn from_u64(value: u64) -> Self {
        Self::Small(value)
    }

    #[must_use]
    pub fn from_limbs(mut limbs: Vec<u64>) -> Self {
        trim_leading_zeros(&mut limbs);
        match limbs.as_slice() {
            [] => Self::Small(0),
            [single] => Self::Small(*single),
            _ => Self::Big(limbs),
        }
    }

    #[must_use]
    pub const fn is_zero(&self) -> bool {
        matches!(self, Self::Small(0))
    }

    #[must_use]
    pub const fn to_u64(&self) -> Option<u64> {
        match self {
            Self::Small(v) => Some(*v),
            Self::Big(_) => None,
        }
    }

    #[must_use]
    pub const fn as_limbs(&self) -> &[u64] {
        match self {
            Self::Small(v) => core::slice::from_ref(v),
            Self::Big(limbs) => limbs.as_slice(),
        }
    }

    #[must_use]
    pub fn add(&self, other: &Self) -> Self {
        if let (Self::Small(a), Self::Small(b)) = (self, other)
            && let Some(sum) = a.checked_add(*b)
        {
            return Self::Small(sum);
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
        if let (Self::Small(a), Self::Small(b)) = (self, other)
            && let Some(prod) = a.checked_mul(*b)
        {
            return Self::Small(prod);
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
    pub fn div_rem_u64(&self, divisor: u64) -> (Self, u64) {
        if divisor == 0 {
            return (Self::ZERO, 0);
        }
        if let Self::Small(v) = self {
            let q = v.checked_div(divisor).unwrap_or(0);
            let r = v.checked_rem(divisor).unwrap_or(0);
            return (Self::Small(q), r);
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
        acc = acc.mul(&Nat::Small(factor)).add(&Nat::Small(chunk_val));
        idx = end;
    }
    acc
}

impl Ord for Nat {
    fn cmp(&self, other: &Self) -> Ordering {
        if let (Self::Small(a), Self::Small(b)) = (self, other) {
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
        match self {
            Self::Small(v) => write!(f, "{v}"),
            Self::Big(_) => {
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
        assert_eq!(two_pow_64, Nat::Big(vec![0, 1]));
        assert_eq!(two_pow_64.to_string(), "18446744073709551616");
        assert_eq!(zero.add(&max), max);
        assert_eq!(zero.mul(&two_pow_64), zero);
        assert_eq!(one.mul(&two_pow_64), two_pow_64);
        let squared = two_pow_64.mul(&two_pow_64);
        assert_eq!(squared, Nat::Big(vec![0, 0, 1]));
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
        assert_eq!(Nat::from_limbs(vec![7, 0, 0]), Nat::Small(7));
        assert_eq!(Nat::from_limbs(vec![]), Nat::ZERO);
    }
}
