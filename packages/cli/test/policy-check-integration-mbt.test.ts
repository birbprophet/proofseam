import { assert, it } from "@effect/vitest";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";

import { exhaustive } from "../../core/test/exhaustive.ts";
import * as LeanServices from "../../core/test/verifier/lean-services.ts";
import { runCli } from "../src/index.ts";
import { BINDING, plantLive } from "./anti-theater-harness.ts";
import { withConsumer } from "./consumer-harness.ts";

const TIMEOUT = 180_000;

const CONFIGS = {
  golden: BINDING,
  drifted: { ...BINDING, artifactPath: "drifted.txt" },
} as const;
const CONFIG_KEYS = ["golden", "drifted"] as const satisfies ReadonlyArray<
  keyof typeof CONFIGS
>;

it.live(
  "fails check when a configured anti-theater binding cannot be minted",
  () =>
    withConsumer((dir) =>
      Effect.gen(function* () {
        const put = plantLive(dir);
        const verdict = yield* exhaustive({
          axes: { kind: CONFIG_KEYS },
          prop: ({ kind }) =>
            Effect.gen(function* () {
              put(
                "proofseam.json",
                JSON.stringify({
                  version: 1,
                  verifier: { antiTheater: [CONFIGS[kind]] },
                })
              );
              const { check, exitCode, output } = yield* runCli([
                "check",
                "--cwd",
                dir,
              ]);
              const golden = kind === "golden";
              assert.strictEqual(exitCode, golden ? 0 : 2, output);
              assert.include(
                output,
                golden ? "anti-theater verdict pinned by" : "callgraph-binding"
              );
              const [tier] = check?.tiers ?? [];
              assert.deepStrictEqual(
                Arr.map(tier?.antiTheater ?? [], (e) => e.minted.target),
                golden ? ["verdict"] : []
              );
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      })
    ).pipe(Effect.provide(LeanServices.layer)),
  TIMEOUT
);
