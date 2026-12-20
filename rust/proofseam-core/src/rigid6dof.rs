pub const SCALE: i64 = 1_000;

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct Vec3 {
    pub x: i64,
    pub y: i64,
    pub z: i64,
}

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct Body6Dof {
    pub pos: Vec3,
    pub vel: Vec3,
    pub ang_vel: Vec3,
    pub inv_mass: i64,
    pub inv_inertia: Vec3,
}

fn product(a: i64, b: i64) -> Option<i128> {
    i128::from(a).checked_mul(i128::from(b))
}

fn scaled_axis(v: i64, a: i64, b: i64) -> Option<i64> {
    let delta = product(a, b)?.checked_div(i128::from(SCALE))?;
    i64::try_from(i128::from(v).checked_add(delta)?).ok()
}

fn determinant(a: i64, b: i64, c: i64, d: i64) -> Option<i64> {
    i64::try_from(product(a, b)?.checked_sub(product(c, d)?)?).ok()
}

impl Vec3 {
    #[must_use]
    pub const fn new(x: i64, y: i64, z: i64) -> Self {
        Self { x, y, z }
    }

    const fn splat(s: i64) -> Self {
        Self::new(s, s, s)
    }

    fn scaled_add(self, a: Self, b: Self) -> Option<Self> {
        Some(Self::new(
            scaled_axis(self.x, a.x, b.x)?,
            scaled_axis(self.y, a.y, b.y)?,
            scaled_axis(self.z, a.z, b.z)?,
        ))
    }

    #[must_use]
    pub fn cross(self, b: Self) -> Option<Self> {
        Some(Self::new(
            determinant(self.y, b.z, self.z, b.y)?,
            determinant(self.z, b.x, self.x, b.z)?,
            determinant(self.x, b.y, self.y, b.x)?,
        ))
    }

    #[must_use]
    pub fn norm_sq(self) -> Option<i128> {
        product(self.x, self.x)?
            .checked_add(product(self.y, self.y)?)?
            .checked_add(product(self.z, self.z)?)
    }
}

#[must_use]
pub fn apply_linear_impulse(b: Body6Dof, j: Vec3) -> Option<Body6Dof> {
    Some(Body6Dof {
        vel: b.vel.scaled_add(Vec3::splat(b.inv_mass), j)?,
        ..b
    })
}

#[must_use]
pub fn apply_angular_impulse(b: Body6Dof, tau: Vec3) -> Option<Body6Dof> {
    Some(Body6Dof {
        ang_vel: b.ang_vel.scaled_add(b.inv_inertia, tau)?,
        ..b
    })
}

#[must_use]
pub fn apply_contact_impulse_6dof(b: Body6Dof, r: Vec3, j: Vec3) -> Option<Body6Dof> {
    apply_angular_impulse(apply_linear_impulse(b, j)?, r.cross(j)?)
}

#[must_use]
pub fn step_rigid_body_6dof(b: Body6Dof, dt: i64) -> Option<Body6Dof> {
    Some(Body6Dof {
        pos: b.pos.scaled_add(b.vel, Vec3::splat(dt))?,
        ..b
    })
}

#[must_use]
pub fn normal_impulse(vn: i64, inv_mass_sum: i64, restitution: i64) -> Option<i64> {
    if vn >= 0 || inv_mass_sum <= 0 || !(0..=SCALE).contains(&restitution) {
        return Some(0);
    }
    let factor = i128::from(SCALE).checked_add(i128::from(restitution))?;
    let numerator = factor.checked_mul(i128::from(vn).checked_neg()?)?;
    i64::try_from(numerator.checked_div(i128::from(inv_mass_sum))?).ok()
}

#[must_use]
pub fn clamp_friction_impulse(jt: i64, mu: i64, jn: i64) -> Option<i64> {
    if mu < 0 || jn < 0 {
        return Some(0);
    }
    let limit = product(mu, jn)?.checked_div(i128::from(SCALE))?;
    i64::try_from(i128::from(jt).clamp(limit.checked_neg()?, limit)).ok()
}

fn weighted_square(weight: i64, value: i64) -> Option<i128> {
    i128::from(weight).checked_mul(product(value, value)?)
}

#[must_use]
pub fn kinetic_energy_weighted(mass: i64, inertia: Vec3, b: Body6Dof) -> Option<i128> {
    let linear = i128::from(mass).checked_mul(b.vel.norm_sq()?)?;
    let w = b.ang_vel;
    linear
        .checked_add(weighted_square(inertia.x, w.x)?)?
        .checked_add(weighted_square(inertia.y, w.y)?)?
        .checked_add(weighted_square(inertia.z, w.z)?)
}

fn mix_body(seed: u64, b: &Body6Dof) -> Option<u64> {
    let mut hash = seed;
    for value in [
        b.pos.x,
        b.pos.y,
        b.pos.z,
        b.vel.x,
        b.vel.y,
        b.vel.z,
        b.ang_vel.x,
        b.ang_vel.y,
        b.ang_vel.z,
        b.inv_mass,
        b.inv_inertia.x,
        b.inv_inertia.y,
        b.inv_inertia.z,
    ] {
        let word = u64::from_le_bytes(value.to_le_bytes());
        let mixed = i128::from(hash ^ word).checked_mul(1_099_511_628_211)?;
        hash = u64::try_from(mixed.checked_rem(18_446_744_073_709_551_616)?).ok()?;
    }
    Some(hash)
}

#[must_use]
pub fn trajectory_digest(states: &[Body6Dof]) -> Option<u64> {
    let mut hash = 14_695_981_039_346_656_037_u64;
    for b in states {
        hash = mix_body(hash, b)?;
    }
    Some(hash)
}

#[cfg(test)]
mod tests {
    use super::{
        Body6Dof, SCALE, Vec3, apply_angular_impulse, apply_contact_impulse_6dof,
        apply_linear_impulse, clamp_friction_impulse, kinetic_energy_weighted, normal_impulse,
        product, step_rigid_body_6dof, trajectory_digest,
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
            let masked = i64::from_le_bytes((u & 0x0000_FFFF).to_le_bytes());
            masked.saturating_sub(32_768)
        }
    }

    const fn next_vec3(state: &mut u64, full: bool) -> Vec3 {
        Vec3::new(
            next_i64(state, full),
            next_i64(state, full),
            next_i64(state, full),
        )
    }

    const BODY: Body6Dof = Body6Dof {
        pos: Vec3::new(-11, 5, 8),
        vel: Vec3::new(-250, 501, 900),
        ang_vel: Vec3::new(7, -9, 3),
        inv_mass: 731,
        inv_inertia: Vec3::new(13, 31, 59),
    };
    const R: Vec3 = Vec3::new(3, -2, 5);
    const J: Vec3 = Vec3::new(-129, 47, 301);

    #[test]
    fn opposite_impulses_conserve_equal_mass_momentum() -> Result<(), &'static str> {
        let other = Body6Dof { vel: R, ..BODY };
        let a = apply_linear_impulse(BODY, J).ok_or("first impulse")?;
        let b = apply_linear_impulse(other, Vec3::new(129, -47, -301)).ok_or("second impulse")?;
        assert_eq!(a.vel, Vec3::new(-344, 535, 1120));
        assert_eq!(
            a.vel.x.checked_add(b.vel.x),
            BODY.vel.x.checked_add(other.vel.x)
        );
        assert_eq!(
            a.vel.y.checked_add(b.vel.y),
            BODY.vel.y.checked_add(other.vel.y)
        );
        assert_eq!(
            a.vel.z.checked_add(b.vel.z),
            BODY.vel.z.checked_add(other.vel.z)
        );
        Ok(())
    }

    #[test]
    fn zero_step_zero_impulse_and_static_contact_preserve_state() {
        assert_eq!(step_rigid_body_6dof(BODY, 0), Some(BODY));
        assert_eq!(
            apply_contact_impulse_6dof(BODY, R, Vec3::default()),
            Some(BODY)
        );
        let fixed = Body6Dof {
            inv_mass: 0,
            inv_inertia: Vec3::default(),
            ..BODY
        };
        assert_eq!(apply_contact_impulse_6dof(fixed, R, J), Some(fixed));
    }

    #[test]
    fn passive_bounces_bound_rounded_speed_and_energy() -> Result<(), &'static str> {
        for vn in [-3001, -1000, -1, 0] {
            for inv_mass in [1, 731, SCALE, 2001, i64::MAX] {
                for e in [0, 1, 500, 999, SCALE] {
                    let b = Body6Dof {
                        inv_mass,
                        vel: Vec3::new(vn, 0, 0),
                        ..BODY
                    };
                    let j = normal_impulse(vn, inv_mass, e).ok_or("normal impulse")?;
                    let after = apply_linear_impulse(b, Vec3::new(j, 0, 0)).ok_or("bounce")?;
                    assert!(after.vel.x.unsigned_abs() <= vn.unsigned_abs());
                    let before_energy = kinetic_energy_weighted(3, Vec3::new(2, 3, 7), b)
                        .ok_or("initial energy")?;
                    let after_energy = kinetic_energy_weighted(3, Vec3::new(2, 3, 7), after)
                        .ok_or("final energy")?;
                    assert!(after_energy <= before_energy);
                }
            }
        }
        Ok(())
    }

    #[test]
    fn friction_cone_includes_both_endpoints() {
        for (jt, expected) in [
            (i64::MIN, -333),
            (-333, -333),
            (7, 7),
            (333, 333),
            (i64::MAX, 333),
        ] {
            assert_eq!(clamp_friction_impulse(jt, 333, 1001), Some(expected));
        }
        assert_eq!(
            clamp_friction_impulse(i64::MIN, i64::MAX, i64::MAX),
            Some(i64::MIN)
        );
        assert_eq!(clamp_friction_impulse(1, -1, 1000), Some(0));
    }

    #[test]
    fn eight_contact_steps_match_digest_and_energy() -> Result<(), &'static str> {
        let mut states = [BODY; 8];
        let mut b = BODY;
        for state in &mut states {
            let contact = apply_contact_impulse_6dof(b, R, J).ok_or("contact")?;
            b = step_rigid_body_6dof(contact, 17).ok_or("step")?;
            *state = b;
        }
        assert_eq!(b.pos, Vec3::new(-99, 90, 262));
        assert_eq!(b.ang_vel, Vec3::new(-73, -385, -45));
        assert_eq!(trajectory_digest(&states), Some(17_220_797_788_748_684_575));
        assert_eq!(
            kinetic_energy_weighted(4, Vec3::new(2, 3, 7), b),
            Some(35_178_040)
        );
        Ok(())
    }

    #[test]
    fn overflow_mutants_are_rejected() {
        let huge = Vec3::new(i64::MAX, 0, 0);
        let b = Body6Dof {
            vel: Vec3::new(1, 0, 0),
            inv_mass: SCALE,
            ..BODY
        };
        assert_eq!(apply_contact_impulse_6dof(b, Vec3::default(), huge), None);
        assert_eq!(apply_contact_impulse_6dof(BODY, R, huge), None);
        assert_eq!(
            apply_angular_impulse(
                Body6Dof {
                    inv_inertia: huge,
                    ..b
                },
                huge
            ),
            None
        );
        assert_eq!(
            step_rigid_body_6dof(Body6Dof { pos: huge, ..b }, SCALE),
            None
        );
        assert_eq!(normal_impulse(i64::MIN, SCALE, 0), None);
        assert_eq!(
            kinetic_energy_weighted(3, Vec3::new(2, 3, 7), Body6Dof { vel: huge, ..b }),
            None
        );
    }

    #[test]
    fn super_elastic_mutant_gains_energy_and_is_blocked() -> Result<(), &'static str> {
        let vn = -1000_i64;
        let e = 1500;
        assert_eq!(normal_impulse(vn, SCALE, e), Some(0));
        let unguarded = SCALE.checked_add(e).ok_or("factor")?;
        let speed = vn.checked_add(unguarded).ok_or("speed")?;
        assert!(product(speed, speed).ok_or("after")? > product(vn, vn).ok_or("before")?);
        Ok(())
    }

    #[test]
    fn xorshift64_prng_boundary_sweep() {
        let edges = [
            i64::MIN,
            i64::MIN.saturating_add(1),
            -SCALE,
            -1,
            0,
            1,
            SCALE,
            i64::MAX.saturating_sub(1),
            i64::MAX,
        ];
        for vn in edges {
            for inv_mass in [i64::MIN, -1, 0, 1, SCALE, i64::MAX] {
                for e in [-1, 0, 500, SCALE, 1_500] {
                    if vn >= 0 || inv_mass <= 0 || !(0..=SCALE).contains(&e) {
                        assert_eq!(normal_impulse(vn, inv_mass, e), Some(0));
                    } else if let Some(j) = normal_impulse(vn, inv_mass, e) {
                        assert!(j >= 0);
                    }
                }
            }
        }

        let mut state = 0x9e37_79b9_7f4a_7c15_u64;
        for step in 0_u32..256 {
            let full = (step & 1) == 1;
            let a = next_vec3(&mut state, full);
            let b = next_vec3(&mut state, full);
            if let (Some(ab), Some(ba)) = (a.cross(b), b.cross(a))
                && let (Some(nx), Some(ny), Some(nz)) =
                    (ba.x.checked_neg(), ba.y.checked_neg(), ba.z.checked_neg())
            {
                assert_eq!(ab, Vec3::new(nx, ny, nz));
            }
            if let Some(aa) = a.cross(a) {
                assert_eq!(aa, Vec3::default());
            }
            if let Some(nsq) = a.norm_sq() {
                assert!(nsq >= 0);
            }

            let jt = next_i64(&mut state, full);
            let mu = next_i64(&mut state, full);
            let jn = next_i64(&mut state, full);
            if mu < 0 || jn < 0 {
                assert_eq!(clamp_friction_impulse(jt, mu, jn), Some(0));
            } else if let Some(clamped) = clamp_friction_impulse(jt, mu, jn) {
                assert!(clamped.unsigned_abs() <= jt.unsigned_abs());
                assert!((jt >= 0 && clamped >= 0) || (jt <= 0 && clamped <= 0));
            }

            let vn = next_i64(&mut state, false).min(0);
            let inv_mass = next_i64(&mut state, false).abs().max(1);
            let e = next_i64(&mut state, false).abs().min(SCALE);
            let body = Body6Dof {
                pos: a,
                vel: Vec3::new(vn, 0, 0),
                ang_vel: b,
                inv_mass,
                inv_inertia: Vec3::new(13, 31, 59),
            };
            if let Some(j) = normal_impulse(vn, inv_mass, e)
                && let Some(after) = apply_linear_impulse(body, Vec3::new(j, 0, 0))
            {
                assert!(after.vel.x.unsigned_abs() <= vn.unsigned_abs());
            }
            let mass = next_i64(&mut state, false).abs();
            let inertia = Vec3::new(
                next_i64(&mut state, false).abs(),
                next_i64(&mut state, false).abs(),
                next_i64(&mut state, false).abs(),
            );
            if let Some(energy) = kinetic_energy_weighted(mass, inertia, body) {
                assert!(energy >= 0);
            }
            assert_eq!(trajectory_digest(&[body]), trajectory_digest(&[body]));
        }
    }
}
