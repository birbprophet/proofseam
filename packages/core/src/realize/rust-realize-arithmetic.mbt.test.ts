import { spawnSync } from "node:child_process";
import { fileURLToPath } from "node:url";

import { assert, it } from "@effect/vitest";
import * as Effect from "effect/Effect";

it.live(
  "checks ceiling and basis point brackets over fixed and generated Rust operands",
  () =>
    Effect.sync(() => {
      const run = spawnSync(
        "cargo",
        ["test", "-p", "proofseam-core", "--lib", "property_sweep"],
        {
          cwd: fileURLToPath(new URL("../../../../rust/", import.meta.url)),
          encoding: "utf8",
          timeout: 25000,
        }
      );
      assert.strictEqual(run.status, 0, run.stdout + run.stderr);
      for (const property of ["ceil_div_u64", "bps_mul_floor_u64"]) {
        assert.include(
          run.stdout,
          `test tests::${property}_property_sweep ... ok`
        );
      }
    })
);
