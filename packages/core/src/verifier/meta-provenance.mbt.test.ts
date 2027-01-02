import * as fs from "node:fs";
import * as path from "node:path";

import { assert } from "@effect/vitest";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Semaphore from "effect/Semaphore";

import { sha256Digest } from "../contract/text.ts";
import { exhaustive } from "../exhaustive.fake.ts";
import { partitionControls } from "../split-suite.fake.ts";
import { reusedOleanDigest } from "./olean-deps.ts";
import {
  accepted,
  audit,
  compile,
  type Dep,
  project,
  refused,
  rel,
  withFixture,
} from "./olean-harness.fake.ts";
import { compareStatementImmutability } from "./statement-immutability.ts";

const TIMEOUT = 120_000;
const CONCURRENT_AUDITS = 4;
const DELEGATED = [
  "refuses a real plain library that reaches Lean through a pinned meta library",
] as const;
const it = partitionControls(DELEGATED);
const BODIES = {
  definitions: "def Main.value : Nat := Dep.twice 2",
  axiom: "axiom Main.gift : Dep.twice 2 = 5",
} as const;
const SHAPES = ["definitions", "axiom"] as const;
const DEP_MODULES = ["Dep", "Dep.Base"] as const;
const digestIn = (message: string) =>
  /sha256:[0-9a-f]{64}/u.exec(message)?.[0] ?? "";

const pinOf = (depDir: string) =>
  reusedOleanDigest(
    Arr.map(DEP_MODULES, (moduleName) => {
      const file = path.join(depDir, rel({ m: moduleName, ext: "olean" }));
      return { moduleName, sha256: sha256Digest(fs.readFileSync(file)) };
    })
  );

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
              { concurrency: CONCURRENT_AUDITS }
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
      deps: [],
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
          const permits = yield* Semaphore.make(CONCURRENT_AUDITS);
          const runDep = (
            dep: Dep,
            sides: ReadonlyArray<"honest" | "swapped" | "relabelled">
          ) =>
            Effect.gen(function* () {
              yield* compile({ root, dep });
              const depDir = path.join(root, "deps", dep);
              const pin = pinOf(depDir);
              const pinned = Effect.forEach(
                Arr.flatMap(SHAPES, (shape) =>
                  Arr.map(sides, (side) => ({ shape, side }))
                ),
                ({ shape, side }) =>
                  permits.withPermit(
                    Effect.gen(function* () {
                      const label = `${shape} ${side}`;
                      const receipt = yield* accepted({
                        result: yield* audit({
                          dir: dirs.get(shape) ?? root,
                          cache,
                          expectedAxioms: ["Main.gift"],
                          config: {
                            leanPaths: [depDir],
                            leanDeps: [
                              {
                                root: "Dep",
                                sha256: pin,
                                meta: side !== "relabelled",
                              },
                            ],
                          },
                        }),
                        label,
                      });
                      return [label, receipt] as const;
                    })
                  ),
                { concurrency: CONCURRENT_AUDITS }
              );
              const probe = permits.withPermit(
                Effect.map(
                  audit({
                    dir: dirs.get("definitions") ?? root,
                    cache,
                    expectedAxioms: ["Main.gift"],
                    config: {
                      leanPaths: [depDir],
                      leanDeps: [{ root: "Dep", meta: true }],
                    },
                  }),
                  (result) => {
                    const message = refused({
                      result,
                      code: "unaudited-import",
                      message: /Unpinned external root/,
                      label: dep,
                    });
                    assert.strictEqual(digestIn(message), pin, dep);
                  }
                )
              );
              const [entries] = yield* Effect.all([pinned, probe], {
                concurrency: 2,
              });
              return { pin, entries };
            });
          const [honestRun, swappedRun] = yield* Effect.all(
            [
              runDep("honest", ["honest", "relabelled"]),
              runDep("swapped", ["swapped"]),
            ],
            { concurrency: 2 }
          );
          const pins = {
            honest: honestRun.pin,
            swapped: swappedRun.pin,
          } as const;
          const allEntries = [...honestRun.entries, ...swappedRun.entries];
          const receipts = new Map(allEntries);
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
                const sha256 = pins[base];
                assert.deepStrictEqual(
                  before.reusedOleans,
                  {
                    modules: 2,
                    sha256,
                    metaRoots: [{ root: "Dep", sha256 }],
                  },
                  label
                );
                const result = compareStatementImmutability({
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
