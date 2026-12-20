import { execFileSync, spawnSync } from "node:child_process";
import { existsSync, mkdtempSync, rmSync } from "node:fs";
import { homedir, tmpdir } from "node:os";
import { join } from "node:path";

import { describe, expect, it } from "@effect/vitest";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Str from "effect/String";

const root = join(import.meta.dirname, "../../..");
const leanDir = join(root, "lean");
const target = "wasm32-unknown-unknown";
const elanLake = join(homedir(), ".elan", "bin", "lake");
const lake = existsSync(elanLake) ? elanLake : "lake";

const steps = [
  "(-129, 47, 301, 17)",
  "(500, -333, 77, 9)",
  "(0, 0, 0, -11)",
  "(-1, 2, -3, 0)",
  "(997, -1001, -71, 33)",
  "(-817, 317, -1401, 1000)",
  "(32, 9, 89, 3)",
  "(-200, -53, 101, 19)",
];
const boundaries = [
  "(-9223372036854775808, 1000, 0)",
  "(-9223372036854775808, 2000, 999)",
  "(-9223372036854775808, 9223372036854775807, 9223372036854775807)",
  "(-9223372036854775807, 1000, 0)",
  "(9223372036854775807, 1000, 1000)",
  "(-3001, 731, 999)",
  "(-1000, 1000, 1000)",
  "(-1000, 1000, 1500)",
  "(-1, 2001, 1)",
  "(-7, 0, 500)",
  "(-10, -1, 300)",
  "(-500, 700, -1)",
  "(0, 1000, 500)",
  "(9, 333, 1000)",
];

const leanProbe = `import proofseam.rigid6dof
open Proofseam.Rigid6Dof

def display (n : Option Int) : String :=
  match n with
  | some x => s!"Some({x})"
  | none => "None"

def vec (v : Vec3) : String := s!"{v.x} {v.y} {v.z}"

def requireValue {α : Type} : Option α → IO α
  | some a => pure a
  | none => throw (IO.userError "unexpected overflow")

#eval show IO Unit from do
  let r : Vec3 := ⟨3, -2, 5⟩
  let weights : Vec3 := ⟨2, 3, 7⟩
  for m in ([731, 1000] : List Int) do
    let mut b : Body6Dof := ⟨⟨-11, 5, 8⟩, ⟨-250, 501, 900⟩, ⟨7, -9, 3⟩, m, ⟨13, 31, 59⟩⟩
    let mut states := []
    for (x, y, z, dt) in ([${Arr.join(steps, ",")}] : List (Int × Int × Int × Int)) do
      let contact ← requireValue (checkedApplyContactImpulse6Dof b r ⟨x, y, z⟩)
      b ← requireValue (checkedStepRigidBody6Dof contact dt)
      states := b :: states
      let energy ← requireValue (checkedKineticEnergyWeighted 4 weights b)
      IO.println s!"state {vec b.pos} {vec b.vel} {vec b.angVel} {b.invMass} {vec b.invInertia} {energy}"
    IO.println s!"digest {trajectoryDigest states.reverse}"
  for (a, b, c) in ([${Arr.join(boundaries, ",")}] : List (Int × Int × Int)) do
    IO.println s!"scalar {display (checkedNormalImpulse a b c)} {display (checkedClampFrictionImpulse a b c)}"
  let huge : Vec3 := ⟨9223372036854775807, 0, 0⟩
  let edge : Body6Dof := ⟨huge, ⟨1, 0, 0⟩, .zero, SCALE, huge⟩
  let a := checkedApplyContactImpulse6Dof edge .zero huge
  let b := checkedApplyContactImpulse6Dof { edge with vel := .zero } r huge
  let c := checkedApplyAngularImpulse edge huge
  let d := checkedStepRigidBody6Dof edge SCALE
  IO.println s!"overflow {a.isNone} {b.isNone} {c.isNone} {d.isNone}"
  let fast := { edge with vel := huge }
  IO.println s!"wide {display (checkedKineticEnergyWeighted 1 weights fast)} {display (checkedKineticEnergyWeighted 3 weights fast)}"
  let incoming := { edge with vel := ⟨-1000, 0, 0⟩ }
  let guarded ← requireValue (checkedNormalImpulse incoming.vel.x SCALE 1500)
  let mutant ← requireValue (checkedApplyLinearImpulse incoming ⟨SCALE + 1500, 0, 0⟩)
  let before ← requireValue (checkedKineticEnergyWeighted 1 weights incoming)
  let after ← requireValue (checkedKineticEnergyWeighted 1 weights mutant)
  IO.println s!"mutant {guarded} {before} {after}"
`;

const rustProbe = `#[path = "rust/proofseam-core/src/rigid6dof.rs"]
mod rigid6dof;
use rigid6dof::*;
use std::io::Write;

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let mut out = std::io::stdout().lock();
    let r = Vec3::new(3, -2, 5);
    let weights = Vec3::new(2, 3, 7);
    for inv_mass in [731, 1000] {
        let mut b = Body6Dof {
            pos: Vec3::new(-11, 5, 8), vel: Vec3::new(-250, 501, 900),
            ang_vel: Vec3::new(7, -9, 3), inv_mass, inv_inertia: Vec3::new(13, 31, 59),
        };
        let mut states = Vec::new();
        for (x, y, z, dt) in [${Arr.join(steps, ",")}] {
            let contact = apply_contact_impulse_6dof(b, r, Vec3::new(x, y, z)).ok_or("contact")?;
            b = step_rigid_body_6dof(contact, dt).ok_or("step")?;
            states.push(b);
            let energy = kinetic_energy_weighted(4, weights, b).ok_or("energy")?;
            writeln!(out, "state {} {} {} {} {} {} {} {} {} {} {} {} {} {energy}",
                b.pos.x, b.pos.y, b.pos.z, b.vel.x, b.vel.y, b.vel.z,
                b.ang_vel.x, b.ang_vel.y, b.ang_vel.z, b.inv_mass,
                b.inv_inertia.x, b.inv_inertia.y, b.inv_inertia.z)?;
        }
        writeln!(out, "digest {}", trajectory_digest(&states).ok_or("digest")?)?;
    }
    for (a, b, c) in [${Arr.join(boundaries, ",")}] {
        writeln!(out, "scalar {:?} {:?}", normal_impulse(a, b, c), clamp_friction_impulse(a, b, c))?;
    }
    let huge = Vec3::new(i64::MAX, 0, 0);
    let edge = Body6Dof { pos: huge, vel: Vec3::new(1, 0, 0), ang_vel: Vec3::default(),
        inv_mass: SCALE, inv_inertia: huge };
    let a = apply_contact_impulse_6dof(edge, Vec3::default(), huge);
    let b = apply_contact_impulse_6dof(Body6Dof { vel: Vec3::default(), ..edge }, r, huge);
    let c = apply_angular_impulse(edge, huge);
    let d = step_rigid_body_6dof(edge, SCALE);
    writeln!(out, "overflow {} {} {} {}", a.is_none(), b.is_none(), c.is_none(), d.is_none())?;
    let fast = Body6Dof { vel: huge, ..edge };
    writeln!(out, "wide {:?} {:?}", kinetic_energy_weighted(1, weights, fast),
        kinetic_energy_weighted(3, weights, fast))?;
    let incoming = Body6Dof { vel: Vec3::new(-1000, 0, 0), ..edge };
    let guarded = normal_impulse(incoming.vel.x, SCALE, 1500).ok_or("guard")?;
    let j = SCALE.checked_add(1500).ok_or("factor")?;
    let mutant = apply_linear_impulse(incoming, Vec3::new(j, 0, 0)).ok_or("mutant")?;
    let before = kinetic_energy_weighted(1, weights, incoming).ok_or("before")?;
    let after = kinetic_energy_weighted(1, weights, mutant).ok_or("after")?;
    writeln!(out, "mutant {guarded} {before} {after}")?;
    Ok(())
}
`;

const run = (command: string, args: string[], cwd = root, input = "") =>
  Str.split(
    Str.trim(execFileSync(command, args, { cwd, input, encoding: "utf8" })),
    /\r?\n/u
  );

const installedTargets = (): ReadonlyArray<string> => {
  try {
    return run("rustup", ["target", "list", "--installed"]);
  } catch {
    return [];
  }
};

const isWasm32Required = (env: NodeJS.ProcessEnv = process.env): boolean =>
  env["CI"] === "true" || env["PROOFSEAM_REQUIRE_WASM32"] === "1";

const ensureWasm32Available = (
  targets: ReadonlyArray<string>,
  env: NodeJS.ProcessEnv = process.env
): boolean => {
  if (targets.includes(target)) return true;
  if (isWasm32Required(env)) {
    throw new Error(
      `Required Rust target ${target} is not installed (CI=true or PROOFSEAM_REQUIRE_WASM32=1)`
    );
  }
  return false;
};

describe("rigid6dof parity", () => {
  it.effect(
    "matches every native state, energy, digest and boundary result against Lean",
    () =>
      Effect.gen(function* () {
        const dir = yield* Effect.acquireRelease(
          Effect.sync(() => mkdtempSync(join(tmpdir(), "rigid6dof-"))),
          (path) =>
            Effect.sync(() => rmSync(path, { recursive: true, force: true }))
        );
        const binary = join(dir, "probe");
        run(lake, ["build", "proofseam.rigid6dof"], leanDir);
        const lean = run(lake, ["env", "lean", "--stdin"], leanDir, leanProbe);
        run("rustc", ["--edition=2024", "-", "-o", binary], root, rustProbe);
        const native = run(binary, []);
        expect(native).toStrictEqual(lean);
        expect(native).toHaveLength(
          2 * (steps.length + 1) + boundaries.length + 3
        );
        expect(native).toContain("overflow true true true true");
        expect(native).toContain(
          "wide Some(85070591730234615847396907784232501249) None"
        );
        expect(native).toContain("mutant 0 1000000 2250000");
      }).pipe(Effect.scoped)
  );

  it.skipIf(!installedTargets().includes(target) && !isWasm32Required())(
    "checks the no_std crate for wasm32",
    () => {
      ensureWasm32Available(installedTargets());
      const check = spawnSync(
        "cargo",
        ["check", "--target", target, "--manifest-path", "rust/Cargo.toml"],
        { cwd: root, encoding: "utf8" }
      );
      expect(check.status, check.stderr).toBe(0);
    }
  );
});
