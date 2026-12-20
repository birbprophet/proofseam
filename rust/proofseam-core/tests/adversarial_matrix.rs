#![forbid(unsafe_code)]

use proofseam_core::rigid6dof::{
    Body6Dof, SCALE, Vec3 as RigidVec3, apply_angular_impulse, apply_contact_impulse_6dof,
    apply_linear_impulse, clamp_friction_impulse, kinetic_energy_weighted, normal_impulse,
    step_rigid_body_6dof, trajectory_digest,
};
use proofseam_core::sdf::{
    Vec3 as SdfVec3, abs_i64, isqrt_u64, norm_sq_u64, op_intersect, op_smooth_union_approx,
    op_subtract, op_union, sd_box, sd_plane, sd_sphere, sd_sphere_sq, translate,
};
use proofseam_core::{BPS_SCALE, bps_mul_floor_u64, ceil_div_u64};

const BASE_BODY: Body6Dof = Body6Dof {
    pos: RigidVec3::new(12, -7, 19),
    vel: RigidVec3::new(-120, 340, -55),
    ang_vel: RigidVec3::new(5, -11, 13),
    inv_mass: 500,
    inv_inertia: RigidVec3::new(17, 29, 43),
};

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

#[test]
fn rigid6dof_cross_norm_and_impulse_per_axis_overflow_matrix() -> Result<(), &'static str> {
    let cross_overflows = [
        (
            RigidVec3::new(0, i64::MAX, 0),
            RigidVec3::new(0, 0, i64::MAX),
        ),
        (
            RigidVec3::new(i64::MAX, 0, 0),
            RigidVec3::new(0, 0, i64::MAX),
        ),
        (
            RigidVec3::new(i64::MAX, 0, 0),
            RigidVec3::new(0, i64::MAX, 0),
        ),
        (
            RigidVec3::new(0, i64::MIN, 0),
            RigidVec3::new(0, 0, i64::MIN),
        ),
    ];
    for (a, b) in cross_overflows {
        assert_eq!(a.cross(b), None);
    }

    let a = RigidVec3::new(7, -13, 29);
    let b = RigidVec3::new(-5, 11, -3);
    let ab = a.cross(b).ok_or("a x b")?;
    let ba = b.cross(a).ok_or("b x a")?;
    assert_eq!(ab.x.checked_add(ba.x), Some(0));
    assert_eq!(ab.y.checked_add(ba.y), Some(0));
    assert_eq!(ab.z.checked_add(ba.z), Some(0));

    assert!(RigidVec3::new(i64::MIN, 0, 0).norm_sq().is_some());
    assert_eq!(RigidVec3::new(i64::MIN, i64::MIN, 0).norm_sq(), None);
    assert_eq!(RigidVec3::new(i64::MAX, i64::MAX, i64::MAX).norm_sq(), None);

    let unit_mass_body = Body6Dof {
        pos: RigidVec3::new(1, 1, 1),
        vel: RigidVec3::new(1, 1, 1),
        ang_vel: RigidVec3::new(1, 1, 1),
        inv_mass: SCALE,
        inv_inertia: RigidVec3::new(SCALE, SCALE, SCALE),
    };
    let axis_overflows = [
        RigidVec3::new(i64::MAX, 0, 0),
        RigidVec3::new(0, i64::MAX, 0),
        RigidVec3::new(0, 0, i64::MAX),
    ];
    for vec in axis_overflows {
        assert_eq!(apply_linear_impulse(unit_mass_body, vec), None);
        assert_eq!(apply_angular_impulse(unit_mass_body, vec), None);
        assert_eq!(
            step_rigid_body_6dof(
                Body6Dof {
                    pos: vec,
                    ..unit_mass_body
                },
                SCALE
            ),
            None
        );
        assert_eq!(
            apply_contact_impulse_6dof(unit_mass_body, RigidVec3::new(0, 0, 0), vec),
            None
        );
    }

    let neg_body = Body6Dof {
        pos: RigidVec3::new(-1, -1, -1),
        vel: RigidVec3::new(-1, -1, -1),
        ang_vel: RigidVec3::new(-1, -1, -1),
        inv_mass: SCALE,
        inv_inertia: RigidVec3::new(SCALE, SCALE, SCALE),
    };
    for vec in [
        RigidVec3::new(i64::MIN, 0, 0),
        RigidVec3::new(0, i64::MIN, 0),
        RigidVec3::new(0, 0, i64::MIN),
    ] {
        assert_eq!(apply_linear_impulse(neg_body, vec), None);
        assert_eq!(apply_angular_impulse(neg_body, vec), None);
        assert_eq!(
            step_rigid_body_6dof(
                Body6Dof {
                    pos: vec,
                    ..neg_body
                },
                SCALE
            ),
            None
        );
    }

    assert_eq!(
        apply_contact_impulse_6dof(
            Body6Dof {
                inv_mass: 0,
                inv_inertia: RigidVec3::new(SCALE, SCALE, SCALE),
                ..BASE_BODY
            },
            RigidVec3::new(0, i64::MAX, 0),
            RigidVec3::new(0, 0, i64::MAX),
        ),
        None
    );
    Ok(())
}

#[test]
fn rigid6dof_contact_and_friction_refusal_matrix() -> Result<(), &'static str> {
    for vn in [0_i64, 1, 500, i64::MAX] {
        assert_eq!(normal_impulse(vn, SCALE, 500), Some(0));
    }
    for inv_mass in [0_i64, -1, -SCALE, i64::MIN] {
        assert_eq!(normal_impulse(-500, inv_mass, 500), Some(0));
    }
    for e in [i64::MIN, -1, SCALE.saturating_add(1), i64::MAX] {
        assert_eq!(normal_impulse(-500, SCALE, e), Some(0));
    }
    assert_eq!(
        normal_impulse(i64::MAX.checked_neg().ok_or("neg max")?, SCALE, 0),
        Some(i64::MAX)
    );
    assert_eq!(normal_impulse(i64::MIN, SCALE, 0), None);
    assert_eq!(normal_impulse(i64::MIN, 1, 0), None);
    assert_eq!(normal_impulse(-1, 1, SCALE), Some(2_000));

    for &(mu, jn) in &[
        (-1_i64, 1_000_i64),
        (i64::MIN, 1_000),
        (500, -1),
        (500, i64::MIN),
        (-1, -1),
    ] {
        assert_eq!(clamp_friction_impulse(999, mu, jn), Some(0));
    }
    assert_eq!(
        clamp_friction_impulse(i64::MAX, i64::MAX, i64::MAX),
        Some(i64::MAX)
    );
    assert_eq!(
        clamp_friction_impulse(i64::MIN, i64::MAX, i64::MAX),
        Some(i64::MIN)
    );

    let max_vec = RigidVec3::new(i64::MAX, 0, 0);
    assert_eq!(
        kinetic_energy_weighted(
            1,
            RigidVec3::new(1, 1, 1),
            Body6Dof {
                vel: RigidVec3::new(i64::MIN, i64::MIN, 0),
                ..BASE_BODY
            }
        ),
        None
    );
    assert_eq!(
        kinetic_energy_weighted(
            i64::MAX,
            RigidVec3::new(1, 1, 1),
            Body6Dof {
                vel: max_vec,
                ..BASE_BODY
            }
        ),
        None
    );
    for ang in [
        RigidVec3::new(i64::MAX, 0, 0),
        RigidVec3::new(0, i64::MAX, 0),
        RigidVec3::new(0, 0, i64::MAX),
    ] {
        assert_eq!(
            kinetic_energy_weighted(
                1,
                RigidVec3::new(i64::MAX, i64::MAX, i64::MAX),
                Body6Dof {
                    vel: RigidVec3::new(0, 0, 0),
                    ang_vel: ang,
                    ..BASE_BODY
                }
            ),
            None
        );
    }
    let ke = kinetic_energy_weighted(5, RigidVec3::new(2, 3, 7), BASE_BODY).ok_or("ke")?;
    assert!(ke >= 0);
    Ok(())
}

#[test]
fn rigid6dof_digest_extreme_and_single_bit_sensitivity_matrix() -> Result<(), &'static str> {
    assert_eq!(trajectory_digest(&[]), Some(14_695_981_039_346_656_037_u64));
    let extreme_body = Body6Dof {
        pos: RigidVec3::new(i64::MIN, i64::MAX, i64::MIN),
        vel: RigidVec3::new(i64::MAX, i64::MIN, i64::MAX),
        ang_vel: RigidVec3::new(i64::MIN, i64::MAX, 0),
        inv_mass: i64::MAX,
        inv_inertia: RigidVec3::new(i64::MIN, 0, i64::MAX),
    };
    let ext_digest = trajectory_digest(&[extreme_body]).ok_or("extreme digest")?;
    assert_eq!(trajectory_digest(&[extreme_body]), Some(ext_digest));

    let base_digest = trajectory_digest(&[BASE_BODY]).ok_or("base digest")?;
    let mutated = [
        Body6Dof {
            pos: RigidVec3::new(BASE_BODY.pos.x ^ 1, BASE_BODY.pos.y, BASE_BODY.pos.z),
            ..BASE_BODY
        },
        Body6Dof {
            pos: RigidVec3::new(BASE_BODY.pos.x, BASE_BODY.pos.y ^ 1, BASE_BODY.pos.z),
            ..BASE_BODY
        },
        Body6Dof {
            pos: RigidVec3::new(BASE_BODY.pos.x, BASE_BODY.pos.y, BASE_BODY.pos.z ^ 1),
            ..BASE_BODY
        },
        Body6Dof {
            vel: RigidVec3::new(BASE_BODY.vel.x ^ 1, BASE_BODY.vel.y, BASE_BODY.vel.z),
            ..BASE_BODY
        },
        Body6Dof {
            vel: RigidVec3::new(BASE_BODY.vel.x, BASE_BODY.vel.y ^ 1, BASE_BODY.vel.z),
            ..BASE_BODY
        },
        Body6Dof {
            vel: RigidVec3::new(BASE_BODY.vel.x, BASE_BODY.vel.y, BASE_BODY.vel.z ^ 1),
            ..BASE_BODY
        },
        Body6Dof {
            ang_vel: RigidVec3::new(
                BASE_BODY.ang_vel.x ^ 1,
                BASE_BODY.ang_vel.y,
                BASE_BODY.ang_vel.z,
            ),
            ..BASE_BODY
        },
        Body6Dof {
            ang_vel: RigidVec3::new(
                BASE_BODY.ang_vel.x,
                BASE_BODY.ang_vel.y ^ 1,
                BASE_BODY.ang_vel.z,
            ),
            ..BASE_BODY
        },
        Body6Dof {
            ang_vel: RigidVec3::new(
                BASE_BODY.ang_vel.x,
                BASE_BODY.ang_vel.y,
                BASE_BODY.ang_vel.z ^ 1,
            ),
            ..BASE_BODY
        },
        Body6Dof {
            inv_mass: BASE_BODY.inv_mass ^ 1,
            ..BASE_BODY
        },
        Body6Dof {
            inv_inertia: RigidVec3::new(
                BASE_BODY.inv_inertia.x ^ 1,
                BASE_BODY.inv_inertia.y,
                BASE_BODY.inv_inertia.z,
            ),
            ..BASE_BODY
        },
        Body6Dof {
            inv_inertia: RigidVec3::new(
                BASE_BODY.inv_inertia.x,
                BASE_BODY.inv_inertia.y ^ 1,
                BASE_BODY.inv_inertia.z,
            ),
            ..BASE_BODY
        },
        Body6Dof {
            inv_inertia: RigidVec3::new(
                BASE_BODY.inv_inertia.x,
                BASE_BODY.inv_inertia.y,
                BASE_BODY.inv_inertia.z ^ 1,
            ),
            ..BASE_BODY
        },
    ];
    for candidate in mutated {
        let d = trajectory_digest(&[candidate]).ok_or("mutated digest")?;
        assert_ne!(d, base_digest);
    }
    Ok(())
}
