import * as path from "node:path";

import { assert, it } from "@effect/vitest";
import { exhaustive } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import type * as V from "@proofseam/core/verifier";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Str from "effect/String";

import {
  accepted,
  audit,
  type Dep,
  project,
  refused,
  TIMEOUT,
  withFixture,
} from "./olean-harness.ts";

const SOURCES = {
  elaborator: [
    "theorem Main.bad : 1 = 1 := by_elab return default",
    "forbidden-syntax",
    /forbidden token by_elab/,
  ],
  toolchain: ["import Lean", "unaudited-import", /Unaudited import: Lean/],
  axiomatic: ["axiom Main.gift : 1 = 2", "unexpected-axiom", /Main\.gift/],
  opaque: ["opaque Main.sealed : Nat", "opaque-declaration", /opaque/],
  vacuous: [
    "theorem Main.hollow (h : Dep.twice 1 = 5) : 1 = 2 := by simp at h",
    "vacuous-theorem",
    /Main\.hollow/,
  ],
  notation: [
    'notation "two" => 2\ntheorem Main.bad : two = 2 := rfl',
    "forbidden-syntax",
    /forbidden command/,
  ],
  gap: ["theorem Main.gap : 1 = 2 := sorry", "forbidden-syntax", /sorry/],
} as const satisfies Record<
  string,
  readonly [string, V.VerifierDiagnosticCode, RegExp]
>;
const SOURCE_KEYS = [
  "elaborator",
  "toolchain",
  "axiomatic",
  "opaque",
  "vacuous",
  "notation",
  "gap",
] as const satisfies ReadonlyArray<keyof typeof SOURCES>;
const pinIn = (message: string) =>
  C.Sha256Digest.make(/sha256:[0-9a-f]{64}/u.exec(message)?.[0] ?? "");

it.live(
  "keeps every source, axiom, and vacuity rule on project modules that use a meta library",
  () =>
    withFixture({
      deps: ["tactics", "gifted"],
      run: (root, cache) =>
        Effect.gen(function* () {
          const fixture = (name: string, body: string) =>
            project({ root, name, files: { Main: `import Dep\n${body}\n` } });
          const pinOf = (dep: Dep) =>
            Effect.map(
              audit({
                dir: fixture("probe", "theorem Main.ok : 1 = 1 := rfl"),
                cache,
                config: {
                  leanPaths: [path.join(root, "deps", dep)],
                  leanDeps: [{ root: "Dep", meta: true }],
                },
              }),
              (result) =>
                pinIn(
                  refused({
                    result,
                    code: "unaudited-import",
                    message: /Unpinned external root/,
                    label: dep,
                  })
                )
            );
          const configOf = (
            dep: Dep,
            sha256: C.Sha256Digest,
            meta: boolean
          ): V.LeanPolicyConfig => ({
            leanPaths: [path.join(root, "deps", dep)],
            leanDeps: [{ root: "Dep", sha256, ...(meta ? { meta } : {}) }],
          });
          const tactics = configOf("tactics", yield* pinOf("tactics"), true);
          const runs = new Map(
            yield* Effect.forEach(
              SOURCE_KEYS,
              (source) =>
                Effect.map(
                  audit({
                    dir: fixture(source, SOURCES[source][0]),
                    cache,
                    config: tactics,
                  }),
                  (result) => [source, result] as const
                ),
              { concurrency: 3 }
            )
          );
          const verdict = yield* exhaustive({
            axes: { source: SOURCE_KEYS },
            prop: ({ source }) =>
              Effect.sync(() => {
                const [, code, message] = SOURCES[source];
                const result = runs.get(source);
                assert.isDefined(result, source);
                refused({ result, code, message, label: source });
              }),
          });
          assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));

          const gifted = yield* accepted({
            result: yield* audit({
              dir: fixture(
                "witness",
                "theorem Main.near (n : Nat) (h : 3 < n) : 2 < n := Nat.lt_of_succ_lt h\ntheorem Main.near_nonvacuous : ∃ n : Nat, 3 < n := Dep.far"
              ),
              cache,
              config: configOf("gifted", yield* pinOf("gifted"), true),
              expectedAxioms: ["Dep.gift"],
            }),
            label: "witness",
          });
          assert.deepStrictEqual(
            Arr.map(gifted.claims, (c) => [
              c.name,
              c.status,
              Str.includes("non-vacuity=unwitnessed")(c.evidence),
            ]),
            [
              ["Dep.gift", "assumed", false],
              ["Main.near", "proven", true],
              ["Main.near_nonvacuous", "assumed", false],
            ]
          );
        }),
    }),
  TIMEOUT
);
