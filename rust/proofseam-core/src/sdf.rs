#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Vec3 {
    pub x: i64,
    pub y: i64,
    pub z: i64,
}

impl Vec3 {
    #[must_use]
    pub const fn new(x: i64, y: i64, z: i64) -> Self {
        Self { x, y, z }
    }

    #[must_use]
    pub const fn checked_neg(self) -> Option<Self> {
        let Some(x) = self.x.checked_neg() else {
            return None;
        };
        let Some(y) = self.y.checked_neg() else {
            return None;
        };
        let Some(z) = self.z.checked_neg() else {
            return None;
        };
        Some(Self { x, y, z })
    }
}

#[must_use]
pub const fn abs_i64(x: i64) -> Option<i64> {
    x.checked_abs()
}

#[must_use]
pub const fn translate(p: Vec3, offset: Vec3) -> Option<Vec3> {
    let Some(x) = p.x.checked_sub(offset.x) else {
        return None;
    };
    let Some(y) = p.y.checked_sub(offset.y) else {
        return None;
    };
    let Some(z) = p.z.checked_sub(offset.z) else {
        return None;
    };
    Some(Vec3 { x, y, z })
}

#[must_use]
pub const fn isqrt_u64(n: u64) -> u64 {
    n.isqrt()
}

#[must_use]
pub const fn norm_sq_u64(p: Vec3) -> Option<u64> {
    let ax = p.x.unsigned_abs();
    let ay = p.y.unsigned_abs();
    let az = p.z.unsigned_abs();
    let Some(x2) = ax.checked_mul(ax) else {
        return None;
    };
    let Some(y2) = ay.checked_mul(ay) else {
        return None;
    };
    let Some(z2) = az.checked_mul(az) else {
        return None;
    };
    let Some(xy) = x2.checked_add(y2) else {
        return None;
    };
    xy.checked_add(z2)
}

#[must_use]
pub fn sd_sphere_sq(p: Vec3, radius: u64) -> Option<i64> {
    let dist_sq = i128::from(norm_sq_u64(p)?);
    let rad_sq = i128::from(radius.checked_mul(radius)?);
    let diff = dist_sq.checked_sub(rad_sq)?;
    i64::try_from(diff).ok()
}

#[must_use]
pub fn sd_sphere(p: Vec3, radius: u64) -> Option<i64> {
    let dist = i128::from(isqrt_u64(norm_sq_u64(p)?));
    let diff = dist.checked_sub(i128::from(radius))?;
    i64::try_from(diff).ok()
}

#[must_use]
pub fn sd_box(p: Vec3, half_extents: Vec3) -> Option<i64> {
    let qx = abs_i64(p.x)?.checked_sub(half_extents.x)?;
    let qy = abs_i64(p.y)?.checked_sub(half_extents.y)?;
    let qz = abs_i64(p.z)?.checked_sub(half_extents.z)?;
    let ox = qx.max(0).unsigned_abs();
    let oy = qy.max(0).unsigned_abs();
    let oz = qz.max(0).unsigned_abs();
    let out_sq = ox
        .checked_mul(ox)?
        .checked_add(oy.checked_mul(oy)?)?
        .checked_add(oz.checked_mul(oz)?)?;
    let outside = i64::try_from(isqrt_u64(out_sq)).ok()?;
    let inside = qx.max(qy).max(qz).min(0);
    outside.checked_add(inside)
}

#[must_use]
pub const fn sd_plane(p: Vec3, normal: Vec3, offset: i64) -> Option<i64> {
    let Some(px) = p.x.checked_mul(normal.x) else {
        return None;
    };
    let Some(py) = p.y.checked_mul(normal.y) else {
        return None;
    };
    let Some(pz) = p.z.checked_mul(normal.z) else {
        return None;
    };
    let Some(xy) = px.checked_add(py) else {
        return None;
    };
    let Some(dot) = xy.checked_add(pz) else {
        return None;
    };
    dot.checked_add(offset)
}

#[must_use]
pub const fn op_union(a: i64, b: i64) -> i64 {
    if a <= b { a } else { b }
}

#[must_use]
pub const fn op_intersect(a: i64, b: i64) -> i64 {
    if a >= b { a } else { b }
}

#[must_use]
pub const fn op_subtract(a: i64, b: i64) -> Option<i64> {
    let Some(neg_b) = b.checked_neg() else {
        return None;
    };
    Some(op_intersect(a, neg_b))
}

#[must_use]
pub fn op_smooth_union_approx(a: i64, b: i64, k: i64) -> Option<i64> {
    let base = op_union(a, b);
    if k <= 0 {
        return Some(base);
    }
    let diff = a.abs_diff(b);
    let ku = k.unsigned_abs();
    let Some(h) = ku.checked_sub(diff) else {
        return Some(base);
    };
    if h == 0 {
        return Some(base);
    }
    let blend = if let (Some(num), Some(den)) = (h.checked_mul(h), ku.checked_mul(4)) {
        i64::try_from(num.checked_div(den)?).ok()?
    } else {
        let num = u128::from(h).checked_mul(u128::from(h))?;
        let den = u128::from(ku).checked_mul(4)?;
        i64::try_from(num.checked_div(den)?).ok()?
    };
    base.checked_sub(blend)
}

#[cfg(test)]
mod tests {
    use super::{
        Vec3, abs_i64, isqrt_u64, norm_sq_u64, op_intersect, op_smooth_union_approx, op_subtract,
        op_union, sd_box, sd_plane, sd_sphere, sd_sphere_sq, translate,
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

    const fn next_i64(state: &mut u64, full: bool) -> i64 {
        let u = next_u64(state);
        if full {
            i64::from_le_bytes(u.to_le_bytes())
        } else {
            let masked = i64::from_le_bytes((u & 0x000F_FFFF).to_le_bytes());
            masked.saturating_sub(524_288)
        }
    }

    const fn next_vec3(state: &mut u64, full: bool) -> Vec3 {
        Vec3::new(
            next_i64(state, full),
            next_i64(state, full),
            next_i64(state, full),
        )
    }

    #[test]
    fn symmetry_and_translation_invariance() {
        let p = Vec3::new(3, -4, 12);
        let b = Vec3::new(2, 2, 2);
        let t = Vec3::new(10, -5, 7);
        let shifted = Vec3::new(13, -9, 19);
        assert_eq!(abs_i64(-42), Some(42));
        assert_eq!(abs_i64(i64::MIN), None);
        assert_eq!(Vec3::new(i64::MIN, 0, 0).checked_neg(), None);
        assert_eq!(
            sd_box(Vec3::new(i64::MIN, 0, 0), Vec3::new(i64::MAX, 0, 0)),
            None
        );
        assert_eq!(p.checked_neg().and_then(|neg| sd_box(neg, b)), sd_box(p, b));
        assert_eq!(
            p.checked_neg().and_then(|neg| sd_sphere_sq(neg, 10)),
            sd_sphere_sq(p, 10)
        );
        assert_eq!(
            p.checked_neg().and_then(|neg| sd_sphere(neg, 10)),
            sd_sphere(p, 10)
        );
        assert_eq!(translate(shifted, t), Some(p));
        assert_eq!(
            translate(shifted, t).and_then(|tr| sd_box(tr, b)),
            sd_box(p, b)
        );
        assert_eq!(
            translate(Vec3::new(i64::MIN, 0, 0), Vec3::new(1, 0, 0)),
            None
        );
    }

    #[test]
    fn primitives_and_isqrt_exactness() {
        assert_eq!(isqrt_u64(0), 0);
        assert_eq!(isqrt_u64(15), 3);
        assert_eq!(isqrt_u64(16), 4);
        assert_eq!(isqrt_u64(u64::MAX), 4_294_967_295);
        assert_eq!(sd_sphere_sq(Vec3::new(3, 4, 0), 5), Some(0));
        assert_eq!(sd_sphere(Vec3::new(3, 4, 0), 5), Some(0));
        assert_eq!(sd_sphere(Vec3::new(3, 4, 12), 10), Some(3));
        assert_eq!(sd_box(Vec3::new(1, 1, 1), Vec3::new(2, 3, 4)), Some(-1));
        assert_eq!(sd_box(Vec3::new(5, 6, 2), Vec3::new(2, 2, 2)), Some(5));
        assert_eq!(
            sd_plane(Vec3::new(2, 3, 4), Vec3::new(0, 1, 0), -1),
            Some(2)
        );
        assert_eq!(sd_sphere_sq(Vec3::new(i64::MAX, 0, 0), 1), None);
    }

    #[test]
    fn csg_operations_and_smooth_union_bounds() {
        assert_eq!(op_union(5, -2), -2);
        assert_eq!(op_union(-2, 5), -2);
        assert_eq!(op_intersect(5, -2), 5);
        assert_eq!(op_subtract(3, 1), Some(3));
        assert_eq!(op_subtract(3, -5), Some(5));
        assert_eq!(op_subtract(3, i64::MIN), None);
        assert_eq!(op_smooth_union_approx(10, 10, 0), Some(10));
        assert_eq!(op_smooth_union_approx(10, 10, 8), Some(8));
        assert_eq!(op_smooth_union_approx(10, 14, 16), Some(8));
        assert_eq!(op_smooth_union_approx(14, 10, 16), Some(8));
        assert_eq!(op_smooth_union_approx(10, 20, 8), Some(10));
        assert_eq!(op_smooth_union_approx(i64::MIN, i64::MIN, 8), None);
    }

    #[test]
    fn xorshift64_prng_boundary_sweep() -> Result<(), &'static str> {
        let edges = [
            i64::MIN,
            i64::MIN.saturating_add(1),
            -3_037_000_500,
            -3_037_000_499,
            -1,
            0,
            1,
            3_037_000_499,
            3_037_000_500,
            i64::MAX.saturating_sub(1),
            i64::MAX,
        ];
        for x in edges {
            let p = Vec3::new(x, 0, 0);
            if let Some(neg) = p.checked_neg() {
                assert_eq!(norm_sq_u64(neg), norm_sq_u64(p));
                assert_eq!(sd_sphere(neg, 7), sd_sphere(p, 7));
                assert_eq!(
                    sd_box(neg, Vec3::new(3, 3, 3)),
                    sd_box(p, Vec3::new(3, 3, 3))
                );
            }
            assert_eq!(translate(p, Vec3::new(0, 0, 0)), Some(p));
            assert_eq!(sd_plane(p, Vec3::new(0, 0, 0), x), Some(x));
        }

        let mut state = 0x9e37_79b9_7f4a_7c15_u64;
        for step in 0_u32..256 {
            let full = (step & 1) == 1;
            let p = next_vec3(&mut state, full);
            let half = next_vec3(&mut state, full);
            let a = next_i64(&mut state, full);
            let b = next_i64(&mut state, full);
            let k = next_i64(&mut state, full);
            let raw_u = next_u64(&mut state);
            let radius = if full { raw_u } else { raw_u & 0x000F_FFFF };

            let root = isqrt_u64(raw_u);
            let root_w = u128::from(root);
            let sq = root_w.checked_mul(root_w).ok_or("sq overflow")?;
            let next_r = root_w.checked_add(1).ok_or("next_r overflow")?;
            let next_sq = next_r.checked_mul(next_r).ok_or("next_sq overflow")?;
            assert!(sq <= u128::from(raw_u));
            assert!(u128::from(raw_u) < next_sq);

            if let Some(neg) = p.checked_neg() {
                assert_eq!(norm_sq_u64(neg), norm_sq_u64(p));
                assert_eq!(sd_sphere_sq(neg, radius), sd_sphere_sq(p, radius));
                assert_eq!(sd_sphere(neg, radius), sd_sphere(p, radius));
                assert_eq!(sd_box(neg, half), sd_box(p, half));
            }
            assert_eq!(op_union(a, b), op_union(b, a));
            assert_eq!(op_intersect(a, b), op_intersect(b, a));
            assert!(op_union(a, b) <= op_intersect(a, b));
            assert_eq!(
                op_smooth_union_approx(a, b, k),
                op_smooth_union_approx(b, a, k)
            );
            if let Some(smooth) = op_smooth_union_approx(a, b, k) {
                assert!(smooth <= op_union(a, b));
            }
            assert_eq!(
                op_subtract(a, b),
                b.checked_neg().map(|nb| op_intersect(a, nb))
            );
        }
        Ok(())
    }
}
