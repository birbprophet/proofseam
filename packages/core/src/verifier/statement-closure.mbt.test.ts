import * as fs from "node:fs";
import * as path from "node:path";

import { assert } from "@effect/vitest";
import * as C from "@proofseam/core/contract";
import * as V from "@proofseam/core/verifier";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Layer from "effect/Layer";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import { exhaustive } from "../exhaustive.fake.ts";
import { casesOf, it } from "../split-suite.fake.ts";
import * as LeanServices from "./lean-services.fake.ts";
import {
  accepted,
  audit,
  observed,
  project,
  refused,
  settled,
  withFixture,
} from "./olean-harness.fake.ts";

const TIMEOUT = 120_000;
const digestIn = (message: string) =>
  C.Sha256Digest.make(/sha256:[0-9a-f]{64}/u.exec(message)?.[0] ?? "");
const LOCAL = `theorem Local.half_le (n : Nat) (h : 2 ≤ n) : 1 ≤ n := Nat.le_of_succ_le h\n`;
const main = (proof: string) =>
  `import Dep\nimport Local\ntheorem Main.ok : Dep.twice 3 = 6 := ${proof}\n`;
const PINS = ["none", "right", "wrong"] as const;
const CLOSURE_PARTS = ["full", "tampered", "imports"] as const;
const KEPT_PARTS = casesOf(CLOSURE_PARTS);

const names = (
  theorems: ReadonlyArray<V.InspectedTheoremStatement> | undefined
) => Arr.map(theorems ?? [], (t) => [t.module, t.name]);

it.live(
  "states every theorem a receipt claims, across rebuilt imports and oleans that load only under their own pin",
  () => {
    const runFull = Arr.contains(KEPT_PARTS, "full");
    const runTampered = runFull || Arr.contains(KEPT_PARTS, "tampered");
    const runImports = runFull || Arr.contains(KEPT_PARTS, "imports");
    return withFixture({
      deps: runTampered ? ["honest", "swapped"] : ["honest"],
      run: (root, cache) =>
        Effect.gen(function* () {
          const fixture = (name: string, proof: string) =>
            project({
              root,
              name,
              files: { Main: main(proof), Local: LOCAL },
            });
          const base = fixture("base", "rfl");
          const honest = path.join(root, "deps", "honest");
          const swapped = path.join(root, "deps", "swapped");
          const pinOf = (dir: string, from: string) =>
            Effect.map(
              audit({
                dir,
                cache,
                config: { leanPaths: [from], leanDeps: [{ root: "Dep" }] },
              }),
              (result) =>
                digestIn(
                  refused({
                    result,
                    code: "unaudited-import",
                    message: /Unpinned external root Dep/,
                    label: from,
                  })
                )
            );
          const pinned = (from: string, sha256: C.Sha256Digest) => ({
            leanPaths: [from],
            leanDeps: [{ root: "Dep", sha256 }],
          });
          const inspect = (i: {
            readonly dir: string;
            readonly config: V.LeanPolicyConfig;
            readonly specHash?: string;
            readonly beforeSpawn?: (args: ReadonlyArray<string>) => void;
          }) =>
            settled(
              V.inspectStatements({
                config: {
                  projectDir: i.dir,
                  workspaceDir: i.dir,
                  driverCache: cache,
                  ...i.config,
                },
                request: {
                  moduleName: "Main",
                  sourcePath: "Main.lean",
                  ...(i.specHash === undefined ? {} : { specHash: i.specHash }),
                  includeImports: true,
                },
              }).pipe(
                Effect.provide(
                  observed(i.beforeSpawn ?? (() => {})).pipe(
                    Layer.provideMerge(LeanServices.layer)
                  )
                ),
                Effect.result
              )
            );
          let tamperedSpawns = 0;
          const tamperedRun = (config: V.LeanPolicyConfig) =>
            inspect({
              dir: base,
              config,
              beforeSpawn: (args) => {
                if (!args.includes("build")) return;
                const staged = Str.split(path.delimiter)(
                  args[args.indexOf("LEAN_PATH") + 1] ?? ""
                )[1];
                assert.include(staged, "ps-show-dep-");
                const target = path.join(staged ?? "", "Dep", "Base.olean");
                fs.rmSync(target, { force: true });
                fs.copyFileSync(
                  path.join(swapped, "Dep", "Base.olean"),
                  target
                );
                tamperedSpawns += 1;
              },
            });
          if (!runFull) {
            assert.isTrue(runTampered || runImports);
            let completedTampered = false;
            let completedImports = false;
            const pin = yield* pinOf(base, honest);
            const config = pinned(honest, pin);
            if (runTampered) {
              const tampered = yield* tamperedRun(config);
              assert.isTrue(
                Result.isFailure(tampered) &&
                  tampered.failure.code === "spoofing",
                JSON.stringify(tampered)
              );
              assert.isAtLeast(tamperedSpawns, 1);
              completedTampered = true;
            }
            if (runImports) {
              const baseStatements = yield* Effect.fromResult(
                yield* inspect({ dir: base, config })
              );
              assert.deepStrictEqual(names(baseStatements.theorems), [
                ["Main", "Main.ok"],
              ]);
              assert.deepStrictEqual(names(baseStatements.importedTheorems), [
                ["Dep", "Dep.four"],
                ["Dep.Base", "Dep.twice_eq"],
                ["Local", "Local.half_le"],
              ]);
              completedImports = true;
            }
            assert.strictEqual(completedTampered, runTampered);
            assert.strictEqual(completedImports, runImports);
            return;
          }
          const head = fixture("head", "by decide");
          const [pin, wrong] = yield* Effect.all(
            [pinOf(base, honest), pinOf(base, swapped)],
            { concurrency: 2 }
          );
          const config = pinned(honest, pin);
          const [unpinnedNone, unpinnedWrong, runs] = yield* Effect.all(
            [
              inspect({
                dir: base,
                config: { leanPaths: [honest], leanDeps: [{ root: "Dep" }] },
              }),
              inspect({ dir: base, config: pinned(honest, wrong) }),
              Effect.all(
                {
                  baseAudit: audit({ dir: base, cache, config }),
                  headAudit: audit({ dir: head, cache, config }),
                  baseShown: inspect({ dir: base, config }),
                  tampered: tamperedRun(config),
                },
                {
                  concurrency:
                    process.env["FORMAL_MUTANT_PLAN"] !== undefined ? 2 : 4,
                }
              ),
            ],
            {
              concurrency:
                process.env["FORMAL_MUTANT_PLAN"] !== undefined ? 2 : 3,
            }
          );
          const completedPins = new Set<string>();
          const completedRightPins = new Set<string>();
          const completedRefusedPins = new Set<string>();
          const verdict = yield* exhaustive({
            axes: { pin: PINS },
            prop: (axis) =>
              Effect.sync(() => {
                if (axis.pin === "right") {
                  assert.isTrue(Result.isSuccess(runs.baseShown), axis.pin);
                  completedRightPins.add(axis.pin);
                } else {
                  const result =
                    axis.pin === "none" ? unpinnedNone : unpinnedWrong;
                  assert(Result.isFailure(result), axis.pin);
                  assert.strictEqual(result.failure.code, "unaudited-import");
                  assert.include(result.failure.message, pin);
                  completedRefusedPins.add(axis.pin);
                }
                completedPins.add(axis.pin);
              }),
          });
          assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
          assert.sameMembers([...completedPins], ["none", "right", "wrong"]);
          assert.sameMembers([...completedRightPins], ["right"]);
          assert.sameMembers([...completedRefusedPins], ["none", "wrong"]);

          const baseReceipt = yield* accepted({
            result: runs.baseAudit,
            label: "base",
          });
          const headReceipt = yield* accepted({
            result: runs.headAudit,
            label: "head",
          });
          const baseStatements = yield* Effect.fromResult(runs.baseShown);
          const rest = yield* Effect.all(
            {
              headShown: inspect({
                dir: head,
                config,
                specHash: headReceipt.specHash,
              }),
              stale: inspect({
                dir: head,
                config,
                specHash: baseReceipt.specHash,
              }),
            },
            { concurrency: 2 }
          );
          const headStatements = yield* Effect.fromResult(rest.headShown);
          assert.isTrue(
            Result.isFailure(rest.stale) &&
              rest.stale.failure.code === "invalid-input"
          );
          assert.isTrue(
            Result.isFailure(runs.tampered) &&
              runs.tampered.failure.code === "spoofing",
            JSON.stringify(runs.tampered)
          );
          assert.isAtLeast(tamperedSpawns, 1);
          assert.strictEqual(baseStatements.specHash, baseReceipt.specHash);
          assert.deepStrictEqual(names(baseStatements.theorems), [
            ["Main", "Main.ok"],
          ]);
          assert.deepStrictEqual(names(baseStatements.importedTheorems), [
            ["Dep", "Dep.four"],
            ["Dep.Base", "Dep.twice_eq"],
            ["Local", "Local.half_le"],
          ]);
          assert.notStrictEqual(baseReceipt.specHash, headReceipt.specHash);
          const compared = V.compareStatementImmutability({
            baseReceipt,
            headReceipt,
            baseStatements,
            headStatements,
          });
          assert.isTrue(compared.accepted, JSON.stringify(compared));
          assert.strictEqual(compared.preservedTheorems.length, 4);
        }),
    });
  },
  TIMEOUT
);
