import { spawnSync } from "node:child_process";
import { join } from "node:path";
import { fileURLToPath } from "node:url";

import { assert, it } from "@effect/vitest";
import * as Effect from "effect/Effect";

it.live(
  "kernel replay checks binder freshness, warm rejection and stored arguments",
  () =>
    Effect.sync(() => {
      const cwd = fileURLToPath(new URL("../../../../rust/", import.meta.url));
      const target = join(cwd, "target", "kcheck-replay");
      const run = spawnSync(
        "cargo",
        [
          "test",
          "--locked",
          "--offline",
          "-p",
          "proofseam-kcheck-core",
          "--lib",
          "replay_invariant_",
        ],
        {
          cwd,
          encoding: "utf8",
          timeout: 100_000,
          env: {
            ...process.env,
            CARGO_TARGET_DIR: target,
            CARGO_BUILD_BUILD_DIR: target,
            CARGO_PROFILE_DEV_OPT_LEVEL: "0",
            CARGO_PROFILE_DEV_DEBUG: "0",
          },
        }
      );
      assert.strictEqual(run.status, 0, run.stdout + run.stderr);
      for (const name of [
        "value::keys_test::replay_invariant_application_arguments_exclude_the_missing_sentinel",
        "value::local_reuse_test::replay_invariant_fresh_locals_are_absent_from_every_captured_value",
        "value::local_reuse_test::replay_invariant_simultaneous_locals_fall_back_to_unique_numbers",
        "value::local_reuse_test::replay_invariant_inductive_tokens_are_unique_beside_reused_slots",
        "check::inner_memo::inner_memo_test::replay_invariant_used_binder_is_fresh_for_its_evaluated_domain",
        "infer::projected_type_test::replay_invariant_cached_strict_failure_matches_warm_lookup_without_rechecking",
      ]) {
        assert.include(run.stdout, `test nbe::${name} ... ok`);
      }
    }),
  110_000
);
