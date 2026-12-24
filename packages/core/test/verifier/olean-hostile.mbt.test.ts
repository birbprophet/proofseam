import * as fs from "node:fs";
import * as path from "node:path";

import { assert, it } from "@effect/vitest";
import { exhaustive } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import type * as V from "@proofseam/core/verifier";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";

import { COMPANIONS } from "../../src/verifier/olean-deps.ts";
import {
  audit,
  type Dep,
  DEP_KEYS,
  project,
  refused,
  TIMEOUT,
  withFixture,
} from "./olean-harness.ts";

const digestIn = (message: string) =>
  C.Sha256Digest.make(/sha256:[0-9a-f]{64}/u.exec(message)?.[0] ?? "");
const MAIN = "import Dep\ntheorem Main.ok : 1 = 1 := rfl\n";

const HOSTILE = {
  axiomatic: ["unexpected-axiom", /Dep\.gift/],
  opaque: ["opaque-declaration", /Dep\.sealed/],
  vacuous: ["vacuous-theorem", /Dep\.hollow/],
  choosing: ["definition-choice", /Dep\.ghost/],
  initializer: ["olean-extension", /olean-extension Dep/],
  moduleSystem: ["olean-extension", /module-system/],
  stowaway: ["unaudited-import", /Unaudited external import: Other/],
  forged: ["process-failed", /leanchecker failed: (?!Exited$)/],
} as const satisfies Partial<
  Record<Dep, readonly [V.VerifierDiagnosticCode, RegExp]>
>;

it.live(
  "refuses every hostile prebuilt olean even when its digest is the pinned one",
  () =>
    withFixture({
      deps: DEP_KEYS.slice(2),
      run: (root, cache) =>
        Effect.gen(function* () {
          const dir = project({ root, name: "hostile", files: { Main: MAIN } });
          for (const suffix of COMPANIONS)
            fs.rmSync(path.join(root, "deps", "moduleSystem", `Dep${suffix}`));
          const verdict = yield* exhaustive({
            axes: {
              dep: [
                "axiomatic",
                "opaque",
                "vacuous",
                "choosing",
                "initializer",
                "moduleSystem",
                "stowaway",
                "forged",
              ] as const,
            },
            prop: ({ dep }) =>
              Effect.gen(function* () {
                const config = {
                  leanPaths: [path.join(root, "deps", dep)],
                  leanDeps: [{ root: "Dep" }],
                };
                const [code, message] = HOSTILE[dep];
                const first = yield* audit({ dir, cache, config });
                const unpinned =
                  Result.isFailure(first) &&
                  /Unpinned external root/u.test(first.failure.message)
                    ? digestIn(first.failure.message)
                    : undefined;
                const final =
                  unpinned === undefined
                    ? first
                    : yield* audit({
                        dir,
                        cache,
                        config: {
                          ...config,
                          leanDeps: [{ root: "Dep", sha256: unpinned }],
                        },
                      });
                refused({ result: final, code, message, label: dep });
              }),
          });
          assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
        }),
    }),
  TIMEOUT
);
