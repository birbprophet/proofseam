import * as fs from "node:fs";
import * as path from "node:path";

import * as NodeServices from "@effect/platform-node/NodeServices";
import { assert, it } from "@effect/vitest";
import { exhaustive } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as V from "@proofseam/core/verifier";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Layer from "effect/Layer";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import {
  accepted,
  audit,
  observed,
  project,
  refused,
  settled,
  TIMEOUT,
  withFixture,
} from "./olean-harness.ts";

const digestIn = (message: string) =>
  C.Sha256Digest.make(/sha256:[0-9a-f]{64}/u.exec(message)?.[0] ?? "");
const LOCAL = `theorem Local.half_le (n : Nat) (h : 2 ≤ n) : 1 ≤ n := Nat.le_of_succ_le h\n`;
const main = (proof: string) =>
  `import Dep\nimport Local\ntheorem Main.ok : Dep.twice 3 = 6 := ${proof}\n`;
const PINS = ["none", "right", "wrong"] as const;

const names = (
  theorems: ReadonlyArray<V.InspectedTheoremStatement> | undefined
) => Arr.map(theorems ?? [], (t) => [t.module, t.name]);

it.live(
  "states every theorem a receipt claims, across rebuilt imports and oleans that load only under their own pin",
  () =>
    withFixture({
      deps: ["honest", "swapped"],
      run: (root, cache) =>
        Effect.gen(function* () {
          const fixture = (name: string, proof: string) =>
            project({
              root,
              name,
              files: { Main: main(proof), Local: LOCAL },
            });
          const [base, head] = [
            fixture("base", "rfl"),
            fixture("head", "by decide"),
          ];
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
          const [pin, wrong] = yield* Effect.all(
            [pinOf(base, honest), pinOf(base, swapped)],
            { concurrency: 2 }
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
                    Layer.provideMerge(NodeServices.layer)
                  )
                ),
                Effect.result
              )
            );
          const verdict = yield* exhaustive({
            axes: { pin: PINS },
            prop: (axis) =>
              Effect.gen(function* () {
                if (axis.pin === "right") return;
                const result = yield* inspect({
                  dir: base,
                  config:
                    axis.pin === "none"
                      ? { leanPaths: [honest], leanDeps: [{ root: "Dep" }] }
                      : pinned(honest, wrong),
                });
                assert.isTrue(Result.isFailure(result), axis.pin);
                if (Result.isSuccess(result)) return;
                assert.strictEqual(result.failure.code, "unaudited-import");
                assert.include(result.failure.message, pin);
              }),
          });
          assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));

          const config = pinned(honest, pin);
          const runs = yield* Effect.all(
            {
              baseAudit: audit({ dir: base, cache, config }),
              headAudit: audit({ dir: head, cache, config }),
              baseShown: inspect({ dir: base, config }),
            },
            { concurrency: 3 }
          );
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
              tampered: inspect({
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
                },
              }),
            },
            { concurrency: 3 }
          );
          const headStatements = yield* Effect.fromResult(rest.headShown);
          assert.isTrue(
            Result.isFailure(rest.stale) &&
              rest.stale.failure.code === "invalid-input"
          );
          assert.isTrue(
            Result.isFailure(rest.tampered) &&
              rest.tampered.failure.code === "spoofing",
            JSON.stringify(rest.tampered)
          );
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
    }),
  TIMEOUT
);
