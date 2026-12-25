import { join } from "node:path";
import { fileURLToPath } from "node:url";

import { assert, it } from "@effect/vitest";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";

import { exhaustive } from "../../core/src/exhaustive.fake.ts";
import * as B from "./kcheck-optimize-gate/boundaries.ts";
import * as M from "./kcheck-optimize-gate/realize.ts";

const ROOT = fileURLToPath(new URL("../../../", import.meta.url));
const CONTRACT = M.KCHECK_REALIZE_CONTRACT;
const UNTRANSLATABLE = "policy::AxiomPolicy::is_allowed";
const REQUIRED = (process.env["PROOFSEAM_AENEAS_CACHE"] ?? "") !== "";
if (!REQUIRED)
  process.env["PROOFSEAM_AENEAS_CACHE"] = join(ROOT, "absent-aeneas-cache");

it.effect(
  "realizes the pure kcheck-core modules and refuses an untranslatable claim",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: { claim: ["contract", "untranslatable"] },
        prop: ({ claim }) =>
          Effect.gen(function* () {
            if (claim === "contract") {
              const result = yield* Effect.promise(() =>
                B.runRealizeCheck(ROOT)
              );
              assert.strictEqual(
                result.status,
                REQUIRED ? "verified" : "unavailable",
                JSON.stringify(result)
              );
              assert.strictEqual(result.ok, REQUIRED);
              return;
            }
            const report = yield* M.extractPureModules({
              rootDir: ROOT,
              contract: {
                ...CONTRACT,
                translated: [...CONTRACT.translated, UNTRANSLATABLE],
              },
            });
            assert.isFalse(report.ok);
            assert.deepStrictEqual(
              Arr.map(
                Arr.filter(report.checks, (c) => !c.ok),
                (c) => c.name
              ),
              [REQUIRED ? "aeneas-translation" : "toolchain"]
            );
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  240_000
);
