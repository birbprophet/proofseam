#![forbid(unsafe_code)]

use proofseam_core::sdf::{
    Vec3 as SdfVec3, abs_i64, isqrt_u64, norm_sq_u64, op_intersect, op_smooth_union_approx,
    op_subtract, op_union, sd_box, sd_plane, sd_sphere, sd_sphere_sq, translate,
};
use proofseam_core::{BPS_SCALE, bps_mul_floor_u64, ceil_div_u64};

#[test]
fn ceil_div_u64_refusal_and_ceiling_bracket_matrix() -> Result<(), &'static str> {
    let edges = [
        0_u64,
        1,
        2,
        3,
        9_999,
        BPS_SCALE,
        10_001,
        u64::from(u32::MAX),
        9_223_372_036_854_775_807_u64,
        9_223_372_036_854_775_808_u64,
        u64::MAX.saturating_sub(1),
        u64::MAX,
    ];
    for &n in &edges {
        assert_eq!(ceil_div_u64(n, 0), None);
        for &d in &edges {
            if d == 0 {
                continue;
            }
            let q = ceil_div_u64(n, d).ok_or("valid nonzero divisor must not overflow")?;
            let lhs = u128::from(q).checked_mul(u128::from(d)).ok_or("u128 mul")?;
            assert!(lhs >= u128::from(n));
            if q > 0 {
                let prev = u128::from(q.saturating_sub(1))
                    .checked_mul(u128::from(d))
                    .ok_or("u128 prev mul")?;
                assert!(prev < u128::from(n));
            }
        }
    }
    assert_eq!(
        ceil_div_u64(u64::MAX, 2),
        Some(9_223_372_036_854_775_808_u64)
    );
    assert_eq!(ceil_div_u64(1, u64::MAX), Some(1));
    assert_eq!(ceil_div_u64(u64::MAX, u64::MAX), Some(1));
    Ok(())
}

#[test]
fn bps_mul_floor_u64_overflow_cliff_and_commutativity_matrix() -> Result<(), &'static str> {
    let half_max = u64::MAX.checked_div(2).ok_or("half max")?;
    let double_bps = BPS_SCALE.checked_mul(2).ok_or("double bps")?;
    assert_eq!(bps_mul_floor_u64(0, u64::MAX), Some(0));
    assert_eq!(bps_mul_floor_u64(u64::MAX, 0), Some(0));
    assert_eq!(bps_mul_floor_u64(u64::MAX, BPS_SCALE), Some(u64::MAX));
    assert_eq!(
        bps_mul_floor_u64(u64::MAX, BPS_SCALE.saturating_add(1)),
        None
    );
    assert_eq!(bps_mul_floor_u64(u64::MAX, u64::MAX), None);
    assert_eq!(
        bps_mul_floor_u64(half_max, double_bps),
        Some(u64::MAX.saturating_sub(1))
    );
    assert_eq!(
        bps_mul_floor_u64(half_max.saturating_add(1), double_bps),
        None
    );

    let grid = [
        0_u64,
        1,
        7,
        9_999,
        BPS_SCALE,
        10_001,
        25_000,
        u64::from(u32::MAX),
        half_max,
        u64::MAX,
    ];
    for &a in &grid {
        for &b in &grid {
            let forward = bps_mul_floor_u64(a, b);
            let reverse = bps_mul_floor_u64(b, a);
            assert_eq!(forward, reverse);
            let prod = u128::from(a).checked_mul(u128::from(b)).ok_or("prod")?;
            let exact = prod.checked_div(u128::from(BPS_SCALE)).ok_or("div")?;
            if let Some(res) = forward {
                assert_eq!(u128::from(res), exact);
                let lo = u128::from(res)
                    .checked_mul(u128::from(BPS_SCALE))
                    .ok_or("lo")?;
                let hi = u128::from(res)
                    .checked_add(1)
                    .ok_or("hi add")?
                    .checked_mul(u128::from(BPS_SCALE))
                    .ok_or("hi mul")?;
                assert!(lo <= prod && prod < hi);
            } else {
                assert!(exact > u128::from(u64::MAX));
            }
        }
    }
    Ok(())
}

#[test]
fn sdf_neg_translate_and_isqrt_boundary_matrix() -> Result<(), &'static str> {
    assert_eq!(abs_i64(i64::MIN), None);
    assert_eq!(abs_i64(i64::MIN.saturating_add(1)), Some(i64::MAX));
    assert_eq!(abs_i64(i64::MAX), Some(i64::MAX));
    assert_eq!(abs_i64(0), Some(0));

    let neg_overflows = [
        SdfVec3::new(i64::MIN, 0, 0),
        SdfVec3::new(0, i64::MIN, 0),
        SdfVec3::new(0, 0, i64::MIN),
        SdfVec3::new(i64::MIN, i64::MIN, i64::MIN),
    ];
    for v in neg_overflows {
        assert_eq!(v.checked_neg(), None);
        assert_eq!(sd_box(v, SdfVec3::new(1, 1, 1)), None);
        assert_eq!(norm_sq_u64(v), None);
    }

    let min_plus_one = SdfVec3::new(
        i64::MIN.saturating_add(1),
        i64::MAX,
        i64::MIN.saturating_add(1),
    );
    assert_eq!(
        min_plus_one.checked_neg().and_then(SdfVec3::checked_neg),
        Some(min_plus_one)
    );

    let translate_overflows = [
        (SdfVec3::new(i64::MAX, 0, 0), SdfVec3::new(-1, 0, 0)),
        (SdfVec3::new(0, i64::MAX, 0), SdfVec3::new(0, -1, 0)),
        (SdfVec3::new(0, 0, i64::MAX), SdfVec3::new(0, 0, -1)),
        (SdfVec3::new(i64::MIN, 0, 0), SdfVec3::new(1, 0, 0)),
        (SdfVec3::new(0, i64::MIN, 0), SdfVec3::new(0, 1, 0)),
        (SdfVec3::new(0, 0, i64::MIN), SdfVec3::new(0, 0, 1)),
    ];
    for (p, off) in translate_overflows {
        assert_eq!(translate(p, off), None);
    }
    let extreme = SdfVec3::new(i64::MIN, i64::MAX, i64::MIN);
    assert_eq!(translate(extreme, extreme), Some(SdfVec3::new(0, 0, 0)));

    let sqrt_probes = [
        0_u64,
        1,
        2,
        3,
        4,
        15,
        16,
        17,
        u64::from(u32::MAX),
        u64::from(u32::MAX)
            .checked_mul(u64::from(u32::MAX))
            .ok_or("u32 sq")?
            .saturating_sub(1),
        u64::from(u32::MAX)
            .checked_mul(u64::from(u32::MAX))
            .ok_or("u32 sq exact")?,
        u64::from(u32::MAX)
            .checked_mul(u64::from(u32::MAX))
            .ok_or("u32 sq plus")?
            .saturating_add(1),
        u64::MAX,
    ];
    for n in sqrt_probes {
        let r = isqrt_u64(n);
        let lo = u128::from(r).checked_mul(u128::from(r)).ok_or("r sq")?;
        let next = u128::from(r).checked_add(1).ok_or("r plus 1")?;
        let hi = next.checked_mul(next).ok_or("next sq")?;
        assert!(lo <= u128::from(n) && u128::from(n) < hi);
    }
    Ok(())
}

#[test]
fn sdf_norm_sphere_box_and_plane_overflow_matrix() -> Result<(), &'static str> {
    let u32_max_i64 = i64::from(u32::MAX);
    let u32_over_i64 = u32_max_i64.checked_add(1).ok_or("u32 over")?;
    assert!(norm_sq_u64(SdfVec3::new(u32_max_i64, 0, 0)).is_some());
    assert!(norm_sq_u64(SdfVec3::new(-u32_max_i64, 0, 0)).is_some());
    for bad in [
        SdfVec3::new(u32_over_i64, 0, 0),
        SdfVec3::new(0, u32_over_i64, 0),
        SdfVec3::new(0, 0, u32_over_i64),
        SdfVec3::new(-u32_over_i64, 0, 0),
        SdfVec3::new(u32_max_i64, u32_max_i64, 0),
        SdfVec3::new(3_037_000_499, 3_037_000_499, 3_037_000_499),
    ] {
        assert_eq!(norm_sq_u64(bad), None);
        assert_eq!(sd_sphere(bad, 0), None);
        assert_eq!(sd_sphere_sq(bad, 0), None);
    }

    assert_eq!(
        sd_sphere_sq(SdfVec3::new(0, 0, 0), u64::from(u32::MAX).saturating_add(1)),
        None
    );
    assert_eq!(sd_sphere_sq(SdfVec3::new(3_037_000_500, 0, 0), 0), None);
    assert_eq!(sd_sphere_sq(SdfVec3::new(0, 0, 0), 3_037_000_500), None);
    assert_eq!(
        sd_sphere(SdfVec3::new(0, 0, 0), 9_223_372_036_854_775_808_u64),
        Some(i64::MIN)
    );
    assert_eq!(
        sd_sphere(SdfVec3::new(0, 0, 0), 9_223_372_036_854_775_809_u64),
        None
    );
    assert_eq!(sd_sphere(SdfVec3::new(0, 0, 0), u64::MAX), None);

    for (p, half) in [
        (SdfVec3::new(i64::MAX, 0, 0), SdfVec3::new(-1, 0, 0)),
        (SdfVec3::new(0, i64::MAX, 0), SdfVec3::new(0, -1, 0)),
        (SdfVec3::new(0, 0, i64::MAX), SdfVec3::new(0, 0, -1)),
        (SdfVec3::new(u32_over_i64, 0, 0), SdfVec3::new(0, 0, 0)),
        (
            SdfVec3::new(u32_max_i64, u32_max_i64, 0),
            SdfVec3::new(0, 0, 0),
        ),
    ] {
        assert_eq!(sd_box(p, half), None);
    }

    for (p, n, off) in [
        (SdfVec3::new(i64::MIN, 0, 0), SdfVec3::new(-1, 0, 0), 0),
        (SdfVec3::new(0, i64::MAX, 0), SdfVec3::new(0, 2, 0), 0),
        (SdfVec3::new(0, 0, i64::MIN), SdfVec3::new(0, 0, -1), 0),
        (
            SdfVec3::new(i64::MAX, i64::MAX, 0),
            SdfVec3::new(1, 1, 0),
            0,
        ),
        (
            SdfVec3::new(i64::MAX, 0, i64::MAX),
            SdfVec3::new(1, 0, 1),
            0,
        ),
        (SdfVec3::new(i64::MAX, 0, 0), SdfVec3::new(1, 0, 0), 1),
        (SdfVec3::new(i64::MIN, 0, 0), SdfVec3::new(1, 0, 0), -1),
    ] {
        assert_eq!(sd_plane(p, n, off), None);
    }
    Ok(())
}

#[test]
fn sdf_csg_and_smooth_union_adversarial_bounds() -> Result<(), &'static str> {
    let vals = [i64::MIN, -100, -1, 0, 1, 100, i64::MAX];
    for &a in &vals {
        assert_eq!(op_subtract(a, i64::MIN), None);
        assert_eq!(op_union(a, a), a);
        assert_eq!(op_intersect(a, a), a);
        for &b in &vals {
            assert_eq!(op_union(a, b), op_union(b, a));
            assert_eq!(op_intersect(a, b), op_intersect(b, a));
            assert!(op_union(a, b) <= op_intersect(a, b));
            assert_eq!(op_smooth_union_approx(a, b, 0), Some(op_union(a, b)));
            assert_eq!(op_smooth_union_approx(a, b, -1), Some(op_union(a, b)));
            assert_eq!(op_smooth_union_approx(a, b, i64::MIN), Some(op_union(a, b)));
        }
    }

    assert_eq!(
        op_smooth_union_approx(i64::MIN, i64::MAX, i64::MAX),
        Some(i64::MIN)
    );
    assert_eq!(
        op_smooth_union_approx(i64::MIN, i64::MIN, 3),
        Some(i64::MIN)
    );
    assert_eq!(op_smooth_union_approx(i64::MIN, i64::MIN, 4), None);

    let smooth_vals = [-50_i64, -10, 0, 4, 10, 50];
    let ks = [1_i64, 4, 8, 15, 32, 100];
    for &a in &smooth_vals {
        for &b in &smooth_vals {
            for &k in &ks {
                let fwd = op_smooth_union_approx(a, b, k).ok_or("fwd smooth")?;
                let rev = op_smooth_union_approx(b, a, k).ok_or("rev smooth")?;
                assert_eq!(fwd, rev);
                let base = op_union(a, b);
                assert!(fwd <= base);
                let drop = base.checked_sub(fwd).ok_or("drop")?;
                let max_drop = k.checked_div(4).ok_or("max drop")?;
                assert!(drop <= max_drop);
            }
        }
    }
    Ok(())
}

const fn xorshift64(mut x: u64) -> u64 {
    x ^= x.wrapping_shl(13);
    x ^= x.wrapping_shr(7);
    x ^= x.wrapping_shl(17);
    x
}

fn smooth_union_u128_ref(a: i64, b: i64, k: i64) -> Option<i64> {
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
    let num = u128::from(h).checked_mul(u128::from(h))?;
    let den = u128::from(ku).checked_mul(4)?;
    let blend = i64::try_from(num.checked_div(den)?).ok()?;
    base.checked_sub(blend)
}

fn check_smooth_union_equiv(
    a: i64,
    b: i64,
    k: i64,
    branch_hits: &mut [u64; 4],
) -> Result<(), &'static str> {
    let actual = op_smooth_union_approx(a, b, k);
    let expected = smooth_union_u128_ref(a, b, k);
    assert_eq!(actual, expected);
    assert_eq!(op_smooth_union_approx(b, a, k), expected);
    if k > 0 {
        let diff = a.abs_diff(b);
        let ku = k.unsigned_abs();
        if let Some(h) = ku.checked_sub(diff)
            && h > 0
        {
            let h_fits = h.checked_mul(h).is_some();
            let k_fits = ku.checked_mul(4).is_some();
            let slot = match (h_fits, k_fits) {
                (true, true) => 0,
                (true, false) => 1,
                (false, true) => 2,
                (false, false) => 3,
            };
            if let Some(c) = branch_hits.get_mut(slot) {
                *c = c.saturating_add(1);
            }
        }
        let base = op_union(a, b);
        if let Some(res) = actual {
            assert!(res <= base);
            let drop = base.checked_sub(res).ok_or("drop underflow")?;
            let max_drop = k.checked_div(4).ok_or("max drop")?;
            assert!(drop <= max_drop);
        }
    }
    Ok(())
}

const fn sample_smooth_union_triple(
    step: u32,
    r1: u64,
    r2: u64,
    r3: u64,
    u32_max: i64,
    ku_cliff: i64,
) -> (i64, i64, i64) {
    match step & 3 {
        0 => {
            let a = i64::from_le_bytes((r1 & 0xFFFF).to_le_bytes()).saturating_sub(32_768);
            let b = i64::from_le_bytes((r2 & 0xFFFF).to_le_bytes()).saturating_sub(32_768);
            let k = i64::from_le_bytes((r3 & 0xFFFF).to_le_bytes());
            (a, b, k)
        }
        1 => {
            let a =
                i64::from_le_bytes((r1 & 0x0001_FFFF_FFFF).to_le_bytes()).saturating_sub(u32_max);
            let b =
                i64::from_le_bytes((r2 & 0x0001_FFFF_FFFF).to_le_bytes()).saturating_sub(u32_max);
            let k = i64::from_le_bytes((r3 & 0x0001_FFFF_FFFF).to_le_bytes()).saturating_add(1);
            (a, b, k)
        }
        2 => {
            let a = i64::from_le_bytes(r1.to_le_bytes());
            let delta =
                i64::from_le_bytes((r2 & 0x0003_FFFF_FFFF).to_le_bytes()).saturating_sub(u32_max);
            let b = a.saturating_add(delta);
            let k = ku_cliff
                .saturating_sub(1_000)
                .saturating_add(i64::from_le_bytes((r3 & 0x0FFF).to_le_bytes()));
            (a, b, k)
        }
        _ => {
            let a = i64::from_le_bytes(r1.to_le_bytes());
            let b = i64::from_le_bytes(r2.to_le_bytes());
            let k = i64::from_le_bytes(r3.to_le_bytes());
            (a, b, k)
        }
    }
}

#[test]
fn op_smooth_union_approx_u64_fast_path_equiv_u128_property() -> Result<(), &'static str> {
    let u32_max = i64::from(u32::MAX);
    let ku_cliff = i64::MAX.checked_div(2).ok_or("ku cliff")?;
    let ks = [
        i64::MIN,
        -1,
        0,
        1,
        2,
        3,
        4,
        5,
        u32_max.saturating_sub(1),
        u32_max,
        u32_max.saturating_add(1),
        ku_cliff.saturating_sub(1),
        ku_cliff,
        ku_cliff.saturating_add(1),
        i64::MAX.saturating_sub(1),
        i64::MAX,
    ];
    let hs = [
        0_i64,
        1,
        2,
        u32_max.saturating_sub(1),
        u32_max,
        u32_max.saturating_add(1),
        ku_cliff.saturating_sub(1),
        ku_cliff,
        ku_cliff.saturating_add(1),
        i64::MAX.saturating_sub(1),
        i64::MAX,
    ];
    let anchors = [
        i64::MIN,
        i64::MIN.saturating_add(1),
        -ku_cliff,
        -u32_max,
        -1,
        0,
        1,
        u32_max,
        ku_cliff,
        i64::MAX.saturating_sub(1),
        i64::MAX,
    ];

    let mut branch_hits = [0_u64; 4];

    for &k in &ks {
        for &a in &anchors {
            for &b in &anchors {
                check_smooth_union_equiv(a, b, k, &mut branch_hits)?;
            }
            if k > 0 {
                for &h in &hs {
                    if let Some(diff) = k.checked_sub(h)
                        && diff >= 0
                    {
                        if let Some(b) = a.checked_add(diff) {
                            check_smooth_union_equiv(a, b, k, &mut branch_hits)?;
                        }
                        if let Some(b) = a.checked_sub(diff) {
                            check_smooth_union_equiv(a, b, k, &mut branch_hits)?;
                        }
                    }
                }
            }
        }
    }

    let mut state = 0x517c_c1b7_2722_0a95_u64;
    for step in 0_u32..20_000 {
        state = xorshift64(state);
        let r1 = state;
        state = xorshift64(state);
        let r2 = state;
        state = xorshift64(state);
        let r3 = state;
        let (a, b, k) = sample_smooth_union_triple(step, r1, r2, r3, u32_max, ku_cliff);
        check_smooth_union_equiv(a, b, k, &mut branch_hits)?;
    }

    for hits in branch_hits {
        assert!(hits > 0);
    }
    Ok(())
}
