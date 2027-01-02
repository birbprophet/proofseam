#![no_std]
#![forbid(unsafe_code)]

pub mod sdf;

pub const BPS_SCALE: u64 = 10_000;

#[must_use]
pub const fn ceil_div_u64(numerator: u64, denominator: u64) -> Option<u64> {
    if denominator == 0 {
        return None;
    }
    let Some(quotient) = numerator.checked_div(denominator) else {
        return None;
    };
    let Some(remainder) = numerator.checked_rem(denominator) else {
        return None;
    };
    if remainder == 0 {
        Some(quotient)
    } else {
        quotient.checked_add(1)
    }
}

#[must_use]
pub fn bps_mul_floor_u64(amount: u64, bps: u64) -> Option<u64> {
    let product = u128::from(amount).checked_mul(u128::from(bps))?;
    let scaled = product.checked_div(u128::from(BPS_SCALE))?;
    u64::try_from(scaled).ok()
}

#[must_use]
pub const fn within_tolerance_u64(bound: u64, a: u64, b: u64) -> bool {
    a.abs_diff(b) <= bound
}

#[must_use]
pub fn bps_mul_ceil_u64(amount: u64, bps: u64) -> Option<u64> {
    let scale = u128::from(BPS_SCALE);
    let product = u128::from(amount).checked_mul(u128::from(bps))?;
    let quotient = product.checked_div(scale)?;
    let remainder = product.checked_rem(scale)?;
    let rounded = if remainder == 0 {
        quotient
    } else {
        quotient.checked_add(1)?
    };
    u64::try_from(rounded).ok()
}

#[must_use]
pub fn bps_mul_round_u64(amount: u64, bps: u64) -> Option<u64> {
    let scale = u128::from(BPS_SCALE);
    let half = scale.checked_div(2)?;
    let product = u128::from(amount).checked_mul(u128::from(bps))?;
    let rounded = product.checked_add(half)?.checked_div(scale)?;
    u64::try_from(rounded).ok()
}

#[cfg(test)]
mod tests {
    use super::{
        BPS_SCALE, bps_mul_ceil_u64, bps_mul_floor_u64, bps_mul_round_u64, ceil_div_u64,
        within_tolerance_u64,
    };

    const fn xorshift64(mut x: u64) -> u64 {
        x ^= x.wrapping_shl(13);
        x ^= x.wrapping_shr(7);
        x ^= x.wrapping_shl(17);
        x
    }

    const fn next_u64(state: &mut u64) -> u64 {
        *state = xorshift64(*state);
        *state
    }

    const HALF_MAX: u64 = u64::MAX >> 1;

    const EDGES: [u64; 10] = [
        0,
        1,
        2,
        BPS_SCALE.saturating_sub(1),
        BPS_SCALE,
        BPS_SCALE.saturating_add(1),
        HALF_MAX,
        HALF_MAX.saturating_add(1),
        u64::MAX.saturating_sub(1),
        u64::MAX,
    ];

    fn check_ceil_div_bracket(n: u64, d: u64) -> Result<(), &'static str> {
        let out = ceil_div_u64(n, d);
        if d == 0 {
            assert_eq!(out, None);
            return Ok(());
        }
        let q = out.ok_or("nonzero divisor must produce quotient")?;
        let n_w = u128::from(n);
        let d_w = u128::from(d);
        let hi = u128::from(q).checked_mul(d_w).ok_or("hi overflow")?;
        assert!(hi >= n_w);
        if q == 0 {
            assert_eq!(n, 0);
        } else {
            let lo = u128::from(q.saturating_sub(1))
                .checked_mul(d_w)
                .ok_or("lo overflow")?;
            assert!(lo < n_w);
        }
        Ok(())
    }

    fn check_bps_mul_bracket(amount: u64, bps: u64) -> Result<(), &'static str> {
        let forward = bps_mul_floor_u64(amount, bps);
        let reverse = bps_mul_floor_u64(bps, amount);
        assert_eq!(forward, reverse);
        let scale = u128::from(BPS_SCALE);
        let product = u128::from(amount)
            .checked_mul(u128::from(bps))
            .ok_or("product overflow")?;
        let exact = product.checked_div(scale).ok_or("scale div")?;
        match forward {
            Some(q) => {
                assert_eq!(u128::from(q), exact);
                let lo = u128::from(q).checked_mul(scale).ok_or("lo overflow")?;
                let hi = u128::from(q)
                    .checked_add(1)
                    .ok_or("q+1 overflow")?
                    .checked_mul(scale)
                    .ok_or("hi overflow")?;
                assert!(lo <= product && product < hi);
            }
            None => assert!(exact > u128::from(u64::MAX)),
        }
        let rounded = bps_mul_round_u64(amount, bps);
        let ceiled = bps_mul_ceil_u64(amount, bps);
        if let (Some(f), Some(r)) = (forward, rounded) {
            assert!(f <= r && within_tolerance_u64(1, f, r));
        }
        if let (Some(r), Some(c)) = (rounded, ceiled) {
            assert!(r <= c && within_tolerance_u64(1, r, c));
        }
        if let (Some(f), Some(c)) = (forward, ceiled) {
            assert!(f <= c && within_tolerance_u64(1, f, c));
        }
        Ok(())
    }

    #[test]
    fn ceil_div_u64_property_sweep() -> Result<(), &'static str> {
        for (n, d, expected) in [
            (10, 0, None),
            (0, 5, Some(0)),
            (10, 5, Some(2)),
            (11, 5, Some(3)),
            (u64::MAX, 1, Some(u64::MAX)),
        ] {
            check_ceil_div_bracket(n, d)?;
            assert_eq!(ceil_div_u64(n, d), expected);
        }
        for n in EDGES {
            for d in EDGES {
                check_ceil_div_bracket(n, d)?;
            }
        }
        let mut state = 0x243f_6a88_85a3_08d3_u64;
        for step in 0_u32..512 {
            let mask = if (step & 1) == 0 { 0xFFFF } else { u64::MAX };
            let n = next_u64(&mut state) & mask;
            let d = if step.trailing_zeros() >= 4 {
                0
            } else {
                next_u64(&mut state) & mask
            };
            check_ceil_div_bracket(n, d)?;
        }
        Ok(())
    }

    #[test]
    fn bps_mul_floor_u64_property_sweep() -> Result<(), &'static str> {
        for (amount, bps, expected) in [
            (1_000, 2_500, Some(250)),
            (999, 5_000, Some(499)),
            (u64::MAX, BPS_SCALE, Some(u64::MAX)),
            (u64::MAX, BPS_SCALE.saturating_add(1), None),
        ] {
            check_bps_mul_bracket(amount, bps)?;
            assert_eq!(bps_mul_floor_u64(amount, bps), expected);
        }
        assert_eq!(bps_mul_round_u64(999, 5_000), Some(500));
        assert_eq!(bps_mul_ceil_u64(999, 5_000), Some(500));
        assert_eq!(bps_mul_round_u64(999, 4_999), Some(499));
        assert_eq!(bps_mul_ceil_u64(999, 4_999), Some(500));
        for a in EDGES {
            for b in EDGES {
                check_bps_mul_bracket(a, b)?;
            }
        }
        let mut state = 0x1319_8a2e_0370_7344_u64;
        for step in 0_u32..512 {
            let mask = if (step & 1) == 0 { 0xFFFF } else { u64::MAX };
            let amount = next_u64(&mut state) & mask;
            let bps = if step.trailing_zeros() >= 2 {
                next_u64(&mut state) % BPS_SCALE.saturating_add(2)
            } else {
                next_u64(&mut state) & mask
            };
            check_bps_mul_bracket(amount, bps)?;
        }
        Ok(())
    }
}
