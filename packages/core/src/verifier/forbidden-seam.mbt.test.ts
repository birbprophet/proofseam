import * as path from "node:path";

import { assert, it } from "@effect/vitest";
import * as C from "@proofseam/core/contract";
import type * as V from "@proofseam/core/verifier";
import * as Effect from "effect/Effect";

import { exhaustive } from "../exhaustive.fake.ts";
import {
  accepted,
  audit,
  project,
  refused,
  withFixture,
} from "./olean-harness.fake.ts";

const TIMEOUT = 120_000;
const digestIn = (message: string) =>
  C.Sha256Digest.make(/sha256:[0-9a-f]{64}/u.exec(message)?.[0] ?? "");
const FILES = {
  Local: `theorem Local.half_le (n : Nat) (h : 2 ≤ n) : 1 ≤ n := Nat.le_of_succ_le h\n`,
  Main: "import Dep\nimport Local\ntheorem Main.ok : Dep.twice 3 = 6 := rfl\n",
};

const SEAMS = {
  free: ["Local.half_le"],
  moduleName: ["Dep.Base"],
  dependency: ["Dep.twice"],
  toolchain: ["Nat.le_of_succ_le"],
  typo: ["Dep.twise"],
  mixed: ["Local.half_le", "Dep.twise"],
} as const;
const SEAM_KEYS = [
  "free",
  "moduleName",
  "dependency",
  "toolchain",
  "typo",
  "mixed",
] as const satisfies ReadonlyArray<keyof typeof SEAMS>;
const SEAM_CODES = {
  free: undefined,
  moduleName: "unresolved-dependency",
  dependency: "forbidden-dependency",
  toolchain: "forbidden-dependency",
  typo: "unresolved-dependency",
  mixed: "unresolved-dependency",
} as const satisfies Record<
  keyof typeof SEAMS,
  V.VerifierDiagnosticCode | undefined
>;

it.live(
  "verifies a module only when no theorem in its whole closure reaches a forbidden declaration",
  () =>
    withFixture({
      deps: ["honest"],
      run: (root, cache) =>
        Effect.gen(function* () {
          const dir = project({
            root,
            name: "seams",
            files: FILES,
          });
          const leanPaths = [path.join(root, "deps", "honest")];
          const [pinRes, blankRes] = yield* Effect.all(
            [
              audit({
                dir,
                cache,
                config: { leanPaths, leanDeps: [{ root: "Dep" }] },
              }),
              audit({
                dir: project({
                  root,
                  name: "blank",
                  files: { Main: "def Main.seam : Nat := 1\n" },
                }),
                cache,
                config: { forbiddenDecls: ["Main.seam"] },
              }),
            ],
            { concurrency: 2 }
          );
          const pin = digestIn(
            refused({
              result: pinRes,
              code: "unaudited-import",
              message: /Unpinned/,
              label: "pin",
            })
          );
          const leanDeps = [{ root: "Dep", sha256: pin }];
          const seamResults = new Map(
            yield* Effect.forEach(
              SEAM_KEYS,
              (seam) =>
                Effect.gen(function* () {
                  const forbiddenDecls = SEAMS[seam];
                  const spawned: Array<string> = [];
                  const result = yield* audit({
                    dir,
                    cache,
                    config: { leanPaths, leanDeps, forbiddenDecls },
                    beforeSpawn: (args) => {
                      if (args.includes("forbid")) spawned.push(seam);
                    },
                  });
                  return [seam, { spawned, result }] as const;
                }),
              { concurrency: 3 }
            )
          );
          const verdict = yield* exhaustive({
            axes: {
              seam: SEAM_KEYS,
            },
            prop: ({ seam }) =>
              Effect.gen(function* () {
                const forbiddenDecls = SEAMS[seam];
                const entry = seamResults.get(seam);
                if (entry === undefined) return yield* Effect.die(seam);
                const { spawned, result } = entry;
                assert.isAbove(spawned.length, 0, seam);
                const code = SEAM_CODES[seam];
                if (code !== undefined) {
                  refused({
                    result,
                    code,
                    message:
                      code === "forbidden-dependency"
                        ? /^Forbidden dependency: .*\S -> \S/u
                        : /^Forbidden declaration not found: Dep\./u,
                    label: seam,
                  });
                  return;
                }
                const receipt = yield* accepted({ result, label: seam });
                assert.deepStrictEqual(receipt.forbiddenDecls, [
                  ...forbiddenDecls,
                ]);
              }),
          });
          assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
          const blank = yield* accepted({
            result: blankRes,
            label: "blank",
          });
          assert.deepStrictEqual(
            [blank.theoremCount, blank.forbiddenDecls],
            [0, ["Main.seam"]]
          );
        }),
    }),
  TIMEOUT
);
