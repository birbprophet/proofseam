import * as path from "node:path";

import { assert, it } from "@effect/vitest";
import * as C from "@proofseam/core/contract";
import type * as V from "@proofseam/core/verifier";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";

import { exhaustive } from "../exhaustive.fake.ts";
import {
  accepted,
  audit,
  type Dep,
  project,
  refused,
  TIMEOUT,
  withFixture,
} from "./olean-harness.fake.ts";

const REFUSED = {
  inlined: ["definition-choice", /Dep\.run depends on Classical\.choice/],
  misindexed: ["olean-extension", /simpExtension entry for Dep\.fact differs/],
  misnamed: ["olean-extension", /forbidden name/],
  notation: ["olean-extension", /Lean\.Parser\.parserExtension/],
  tactic: ["olean-extension", /Lean\.Elab\.macroAttribute/],
  metaprogram: ["unaudited-import", /Lean\.Elab\.Term/],
  simpDefinition: ["olean-extension", /Lean\.Meta\.simpExtension/],
} as const satisfies Partial<
  Record<Dep, readonly [V.VerifierDiagnosticCode, RegExp]>
>;
const DEPS = [
  "specification",
  "hygienic",
  "inlined",
  "misnamed",
  "misindexed",
  "notation",
  "tactic",
  "metaprogram",
  "simpDefinition",
] as const satisfies ReadonlyArray<Dep>;

it.live(
  "pinned dependencies may carry simp lemmas and specifications but never code the build would run",
  () =>
    withFixture({
      deps: DEPS,
      run: (root, cache) =>
        Effect.gen(function* () {
          const dir = project({
            root,
            name: "boundary",
            files: { Main: "import Dep\ntheorem Main.ok : 1 = 1 := rfl\n" },
          });
          const verdict = yield* exhaustive({
            axes: { dep: DEPS },
            prop: ({ dep }) =>
              Effect.gen(function* () {
                const attempt = (sha256?: C.Sha256Digest) =>
                  audit({
                    dir,
                    cache,
                    config: {
                      leanPaths: [path.join(root, "deps", dep)],
                      leanDeps: [
                        { root: "Dep", ...(sha256 ? { sha256 } : {}) },
                      ],
                    },
                  });
                const first = yield* attempt();
                assert.isTrue(Result.isFailure(first), dep);
                if (Result.isSuccess(first)) return;
                const pin =
                  /Unpinned external root.*(sha256:[0-9a-f]{64})/u.exec(
                    first.failure.message
                  )?.[1];
                const result =
                  pin === undefined
                    ? first
                    : yield* attempt(C.Sha256Digest.make(pin));
                if (dep !== "specification" && dep !== "hygienic") {
                  const [code, message] = REFUSED[dep];
                  refused({ result, code, message, label: dep });
                  return;
                }
                const receipt = yield* accepted({ result, label: dep });
                assert.deepStrictEqual(
                  Arr.map(receipt.claims, (c) => [c.name, c.status]),
                  [
                    ...(dep === "hygienic"
                      ? []
                      : [
                          ["Dep.add_zero", "proven"],
                          ["Dep.safe_iff", "proven"],
                        ]),
                    ["Main.ok", "proven"],
                  ]
                );
              }),
          });
          assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
        }),
    }),
  TIMEOUT
);
