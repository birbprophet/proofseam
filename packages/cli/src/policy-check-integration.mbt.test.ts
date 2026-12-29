import { assert } from "@effect/vitest";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";

import { exhaustive } from "../../core/src/exhaustive.fake.ts";
import { casesOf, it } from "../../core/src/split-suite.fake.ts";
import * as LeanServices from "../../core/src/verifier/lean-services.fake.ts";
import { BINDING, plantLive } from "./anti-theater-harness.fake.ts";
import { withConsumer } from "./consumer-harness.fake.ts";
import { runCli } from "./index.ts";

const TIMEOUT = 180_000;

const CONFIGS = {
  golden: BINDING,
  drifted: { ...BINDING, artifactPath: "drifted.txt" },
} as const;
const CONFIG_KEYS = ["golden", "drifted"] as const satisfies ReadonlyArray<
  keyof typeof CONFIGS
>;
const KEPT_CONFIGS = casesOf(CONFIG_KEYS);

it.live(
  "fails check when a configured anti-theater binding cannot be minted",
  () =>
    Effect.gen(function* () {
      const outcomes = new Map(
        yield* Effect.forEach(
          KEPT_CONFIGS,
          (kind) =>
            withConsumer((dir) =>
              Effect.gen(function* () {
                const put = plantLive(dir);
                put(
                  "proofseam.json",
                  JSON.stringify({
                    version: 1,
                    verifier: { antiTheater: [CONFIGS[kind]] },
                  })
                );
                const result = yield* runCli(["check", "--cwd", dir]);
                return [kind, result] as const;
              })
            ),
          { concurrency: 2 }
        )
      );
      const checkKind = (kind: (typeof CONFIG_KEYS)[number]) =>
        Effect.sync(() => {
          const outcome = outcomes.get(kind);
          assert.isDefined(outcome, kind);
          const { check, exitCode, output } = outcome;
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
        });
      if (KEPT_CONFIGS.length === 1) {
        yield* checkKind(KEPT_CONFIGS[0]);
        return;
      }
      const verdict = yield* exhaustive({
        axes: { kind: KEPT_CONFIGS },
        prop: ({ kind }) => checkKind(kind),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }).pipe(Effect.provide(LeanServices.layer)),
  TIMEOUT
);
