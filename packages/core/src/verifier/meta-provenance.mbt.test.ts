import * as path from "node:path";

import { assert } from "@effect/vitest";
import * as C from "@proofseam/core/contract";
import * as V from "@proofseam/core/verifier";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";

import { exhaustive } from "../exhaustive.fake.ts";
import { it } from "../split-suite.fake.ts";
import {
  accepted,
  audit,
  type Dep,
  project,
  refused,
  withFixture,
} from "./olean-harness.fake.ts";

const TIMEOUT = 120_000;
const BODIES = {
  definitions: "def Main.value : Nat := Dep.twice 2",
  axiom: "axiom Main.gift : Dep.twice 2 = 5",
} as const;
const SHAPES = ["definitions", "axiom"] as const;
const SIDES = ["honest", "swapped", "relabelled"] as const;
const digestIn = (message: string) =>
  C.Sha256Digest.make(/sha256:[0-9a-f]{64}/u.exec(message)?.[0] ?? "");

it.live(
  "refuses a real plain library that reaches Lean through a pinned meta library",
  () =>
    withFixture({
      deps: ["layered"],
      run: (root, cache) =>
        Effect.gen(function* () {
          const importedList = ["Plain", "Upper"] as const;
          const plainList = [false, true] as const;
          const dirs = new Map(
            Arr.map(importedList, (imported) => [
              imported,
              project({
                root,
                name: imported,
                files: {
                  Main: `import ${imported}\ntheorem Main.ok : 1 = 1 := rfl\n`,
                },
              }),
            ])
          );
          const pairs = Arr.flatMap(importedList, (imported) =>
            Arr.map(plainList, (plain) => ({ imported, plain }))
          );
          const outcomes = new Map(
            yield* Effect.forEach(
              pairs,
              ({ imported, plain }) => {
                const label = `${imported} ${String(plain)}`;
                return Effect.map(
                  audit({
                    dir: dirs.get(imported) ?? root,
                    cache,
                    config: {
                      leanPaths: [path.join(root, "deps", "layered")],
                      leanDeps: [
                        { root: "Dep", meta: true },
                        { root: "Plain", meta: !plain },
                        { root: "Upper", meta: !plain },
                      ],
                    },
                  }),
                  (result) => [label, result] as const
                );
              },
              {
                concurrency:
                  process.env["FORMAL_MUTANT_PLAN"] !== undefined ? 2 : 4,
              }
            )
          );
          const verdict = yield* exhaustive({
            axes: {
              imported: importedList,
              plain: plainList,
            },
            prop: ({ imported, plain }) =>
              Effect.sync(() => {
                const label = `${imported} ${String(plain)}`;
                const result = outcomes.get(label);
                assert.isDefined(result, label);
                refused({
                  result,
                  code: "unaudited-import",
                  message: plain
                    ? /Plain external module Plain imports Dep/
                    : /Unpinned external root/,
                  label,
                });
              }),
          });
          assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
        }),
    }),
  TIMEOUT
);

it.live(
  "records a changed or relabelled library in receipts that claim no theorem",
  () =>
    withFixture({
      deps: ["honest", "swapped"],
      run: (root, cache) =>
        Effect.gen(function* () {
          const dirs = new Map(
            Arr.map(SHAPES, (shape) => [
              shape,
              project({
                root,
                name: shape,
                files: { Main: `import Dep\n${BODIES[shape]}\n` },
              }),
            ])
          );
          const attempt = (
            shape: (typeof SHAPES)[number],
            dep: Dep,
            pin: Omit<V.LeanDependency, "root">
          ) =>
            audit({
              dir: dirs.get(shape) ?? root,
              cache,
              expectedAxioms: ["Main.gift"],
              config: {
                leanPaths: [path.join(root, "deps", dep)],
                leanDeps: [{ root: "Dep", ...pin }],
              },
            });
          const pins = new Map(
            yield* Effect.forEach(
              ["honest", "swapped"] as const,
              (dep) =>
                Effect.map(
                  attempt("definitions", dep, { meta: true }),
                  (result) =>
                    [
                      dep,
                      digestIn(
                        refused({
                          result,
                          code: "unaudited-import",
                          message: /Unpinned external root/,
                          label: dep,
                        })
                      ),
                    ] as const
                ),
              { concurrency: 2 }
            )
          );
          const receipts = new Map<string, C.VerificationReceipt>(
            yield* Effect.forEach(
              Arr.flatMap(SHAPES, (shape) =>
                Arr.map(SIDES, (side) => ({ shape, side }))
              ),
              ({ shape, side }) =>
                Effect.gen(function* () {
                  const label = `${shape} ${side}`;
                  const dep = side === "swapped" ? "swapped" : "honest";
                  const receipt = yield* accepted({
                    result: yield* attempt(shape, dep, {
                      sha256: pins.get(dep),
                      meta: side !== "relabelled",
                    }),
                    label,
                  });
                  return [label, receipt] as const;
                }),
              {
                concurrency:
                  process.env["FORMAL_MUTANT_PLAN"] !== undefined ? 3 : 4,
              }
            )
          );
          const verdict = yield* exhaustive({
            axes: {
              shape: SHAPES,
              base: ["honest", "swapped"] as const,
              head: ["honest", "swapped"] as const,
            },
            prop: ({ shape, base, head }) =>
              Effect.gen(function* () {
                const label = `${shape} ${base} ${head}`;
                const [before, after] = [
                  receipts.get(`${shape} ${base}`),
                  receipts.get(`${shape} ${head}`),
                ];
                if (before === undefined || after === undefined)
                  return yield* Effect.die(label);
                assert.strictEqual(before.theoremCount, 0, label);
                assert.deepStrictEqual(
                  Arr.map(before.claims, (c) => c.evidence),
                  shape === "axiom" ? ["expected axiom"] : [],
                  label
                );
                const sha256 = pins.get(base);
                assert.deepStrictEqual(
                  before.reusedOleans,
                  sha256 === undefined
                    ? undefined
                    : {
                        modules: 2,
                        sha256,
                        metaRoots: [{ root: "Dep", sha256 }],
                      },
                  label
                );
                const result = V.compareStatementImmutability({
                  baseReceipt: before,
                  headReceipt: after,
                });
                assert.strictEqual(
                  Arr.some(
                    result.violations,
                    (v) => v.code === "dependency-altered"
                  ),
                  base !== head,
                  `${label} ${JSON.stringify(result)}`
                );
              }),
          });
          assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
          const relabelled = yield* exhaustive({
            axes: { shape: SHAPES },
            prop: ({ shape }) =>
              Effect.sync(() => {
                const [plain, meta] = [
                  receipts.get(`${shape} relabelled`),
                  receipts.get(`${shape} honest`),
                ];
                assert.deepStrictEqual(plain?.reusedOleans?.metaRoots, []);
                assert.strictEqual(
                  plain?.reusedOleans?.sha256,
                  meta?.reusedOleans?.sha256
                );
                assert.notStrictEqual(plain?.specHash, meta?.specHash);
              }),
          });
          assert.strictEqual(
            relabelled._tag,
            "Passed",
            JSON.stringify(relabelled)
          );
        }),
    }),
  TIMEOUT
);
