#![no_std]
#![forbid(unsafe_code)]

pub mod rigid6dof;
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

#[cfg(test)]
mod tests {
    use super::{BPS_SCALE, bps_mul_floor_u64, ceil_div_u64};

    #[test]
    fn ceil_div_handles_zero_exact_and_remainder() {
        assert_eq!(ceil_div_u64(10, 0), None);
        assert_eq!(ceil_div_u64(0, 5), Some(0));
        assert_eq!(ceil_div_u64(10, 5), Some(2));
        assert_eq!(ceil_div_u64(11, 5), Some(3));
        assert_eq!(ceil_div_u64(u64::MAX, 1), Some(u64::MAX));
    }

    #[test]
    fn bps_mul_floor_rounds_down_without_overflow() {
        assert_eq!(bps_mul_floor_u64(1_000, 2_500), Some(250));
        assert_eq!(bps_mul_floor_u64(999, 5_000), Some(499));
        assert_eq!(bps_mul_floor_u64(u64::MAX, BPS_SCALE), Some(u64::MAX));
        assert_eq!(
            bps_mul_floor_u64(u64::MAX, BPS_SCALE.saturating_add(1)),
            None
        );
    }
}
