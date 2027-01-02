import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";

import { assert } from "@effect/vitest";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Layer from "effect/Layer";
import * as Result from "effect/Result";
import * as Scope from "effect/Scope";
import * as Str from "effect/String";

import { sha256Digest } from "../contract/text.ts";
import { exhaustive } from "../exhaustive.fake.ts";
import { casesOf, partitionControls } from "../split-suite.fake.ts";
import { auditOlean, inspectStatements } from "./lean-audit.ts";
import { runStrictLeanAudit } from "./lean-runner.ts";
import * as LeanServices from "./lean-services.fake.ts";
import { reusedOleanDigest } from "./olean-deps.ts";
import { compile, project, settled } from "./olean-harness.fake.ts";
import { makeLeanDriverCache } from "./sandbox/driver-cache.ts";
import type { LeanPolicyConfig } from "./types.ts";

const TIMEOUT = 120_000;
const DELEGATED = [
  "inspecting statements refuses an unbounded option with the same message",
  "wide derived equality and bounded options verify, and refusals name the module and cause",
] as const;
const it = partitionControls(DELEGATED);
const DRIVER_CACHE = makeLeanDriverCache();
const HOST_SERVICES = Effect.runSync(
  Effect.cached(
    Effect.uninterruptible(
      Effect.suspend(() =>
        Layer.buildWithScope(LeanServices.layer, Scope.makeUnsafe())
      )
    )
  )
);
const withTemp = <A, E, R>(run: (root: string) => Effect.Effect<A, E, R>) =>
  Effect.scoped(
    Effect.flatMap(
      Effect.acquireRelease(
        Effect.sync(() =>
          fs.realpathSync(
            fs.mkdtempSync(path.join(os.tmpdir(), "decidable-audit-"))
          )
        ),
        (dir) =>
          Effect.sync(() => {
            fs.rmSync(dir, { recursive: true, force: true });
          })
      ),
      run
    )
  );
const runAudit = (i: {
  readonly dir: string;
  readonly config?: LeanPolicyConfig;
}) =>
  Effect.flatMap(HOST_SERVICES, (services) =>
    settled(
      Effect.result(
        Effect.provideContext(
          Effect.map(
            runStrictLeanAudit({
              config: {
                projectDir: i.dir,
                workspaceDir: i.dir,
                driverCache: DRIVER_CACHE,
                sandboxMode: "strict",
                expectedAxioms: [],
                ...i.config,
              },
              request: {
                moduleName: "Main",
                specHash: "unpinned",
                sourcePath: "Main.lean",
              },
            }),
            (report) => report.receipt
          ),
          services
        )
      )
    )
  );
const constructors = (count: number) =>
  Arr.join(
    Arr.makeBy(
      count,
      (i) => `  | c${String(i)}${i % 2 === 0 ? "" : " (n : Nat) (b : Bool)"}`
    ),
    "\n"
  );
const SHAPE = (count: number) => `namespace Kit
inductive Shape where
${constructors(count)}
deriving DecidableEq, BEq, Ord
def Low (n : Nat) : Prop := n < 3
set_option maxHeartbeats 1000000 in
instance (n : Nat) : Decidable (Low n) := by unfold Low; infer_instance
end Kit
`;
const MAIN = `import Kit.Shape
set_option maxRecDepth 10000 in
theorem Main.differ : Kit.Shape.c0 ≠ Kit.Shape.c1 0 true := by decide
theorem Main.low : Kit.Low 2 := by decide
`;
const ORDER =
  "structure Kit.Odd where\n  size : Nat\ninstance : LE Kit.Odd := ⟨fun _ y => y.size = 1⟩\n";
const CASES = {
  nine: { shape: SHAPE(9), main: MAIN },
  ten: { shape: SHAPE(10), main: MAIN },
  many: { shape: SHAPE(24), main: MAIN },
  option: {
    shape: SHAPE(10),
    main: "import Kit.Shape\nset_option maxHeartbeats 0 in\ntheorem Main.ok : 1 = 1 := rfl\n",
    code: "forbidden-syntax",
    message: /^lean build failed in Main: forbidden option maxHeartbeats 0$/u,
  },
  elaboration: {
    shape: SHAPE(10),
    main: "import Kit.Shape\ntheorem Main.bad : 1 = 2 := rfl\n",
    code: "process-failed",
    message: /^lean build failed in Main: Main\.lean:2:\d+: error/u,
  },
  first: {
    shape: "opaque Kit.sealed : Nat\n",
    main: "import Kit.Shape\ntheorem Main.ok : 1 = 1 := rfl\n",
    code: "opaque-declaration",
    message: /^lean build failed in Kit\.Shape: forbidden token opaque$/u,
  },
  order: {
    shape: ORDER,
    main: "import Kit.Shape\ntheorem Main.ok : 1 = 1 := rfl\n",
    code: "olean-extension",
    message:
      /^olean-extension Kit\.Shape: Lean\.Meta\.instanceExtension \(not a public derived or Decidable instance of this module: "instLEOdd"\)$/u,
  },
} as const;
const KEYS = [
  "nine",
  "ten",
  "many",
  "option",
  "elaboration",
  "first",
  "order",
] as const satisfies ReadonlyArray<keyof typeof CASES>;
const KEPT = casesOf(KEYS);

it.live(
  "refuses a pinned olean whose instance entry was forged, in a module audit and alone",
  () =>
    withTemp((root) =>
      Effect.gen(function* () {
        yield* compile({ root, dep: "misordered" });
        const dir = project({
          root,
          name: "pinned",
          files: { Main: "import Dep\ntheorem Main.ok : 1 = 1 := rfl\n" },
        });
        const depDir = path.join(root, "deps", "misordered");
        const depOlean = path.join(depDir, "Dep.olean");
        const depDigest = reusedOleanDigest([
          {
            moduleName: "Dep",
            sha256: sha256Digest(fs.readFileSync(depOlean)),
          },
        ]);
        const services = yield* HOST_SERVICES;
        const [unpinned, forged, single] = yield* Effect.all(
          [
            runAudit({
              dir,
              config: {
                leanPaths: [depDir],
                leanDeps: [{ root: "Dep" }],
              },
            }),
            runAudit({
              dir,
              config: {
                leanPaths: [depDir],
                leanDeps: [{ root: "Dep", sha256: depDigest }],
              },
            }),
            Effect.result(
              Effect.provideContext(auditOlean({ path: depOlean }), services)
            ),
          ],
          { concurrency: "unbounded" }
        );
        assert.isTrue(Result.isFailure(unpinned));
        if (Result.isFailure(unpinned)) {
          assert.strictEqual(unpinned.failure.code, "unaudited-import");
          const digest = /loaded (sha256:[0-9a-f]{64})/u.exec(
            unpinned.failure.message
          )?.[1];
          assert.isDefined(digest, unpinned.failure.message);
          assert.strictEqual(digest, depDigest);
        }
        const verdict = yield* exhaustive({
          axes: { alone: [false, true] },
          prop: ({ alone }) =>
            Effect.sync(() => {
              if (!alone) {
                assert.isTrue(Result.isFailure(forged));
                if (Result.isFailure(forged)) {
                  assert.match(
                    forged.failure.message,
                    /^olean-extension Dep: Lean\.Meta\.instanceExtension entry for "Dep\.fact" differs/u
                  );
                  assert.strictEqual(forged.failure.code, "olean-extension");
                }
                return;
              }
              assert.isTrue(Result.isFailure(single));
              if (Result.isFailure(single)) {
                assert.match(
                  single.failure.message,
                  /^olean-extension input: Lean\.Meta\.instanceExtension entry for "Dep\.fact" differs/u
                );
                assert.strictEqual(single.failure.code, "olean-extension");
              }
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      })
    ),
  TIMEOUT
);

it.live(
  "inspecting statements refuses an unbounded option with the same message",
  () =>
    withTemp((root) =>
      Effect.gen(function* () {
        const services = yield* HOST_SERVICES;
        const limits = ["0", "1000001"] as const;
        const runs = new Map(
          yield* Effect.forEach(
            limits,
            (limit) => {
              const dir = project({
                root,
                name: `option${limit}`,
                files: {
                  "Kit.Shape": CASES.option.shape,
                  Main: Str.replace(
                    "maxHeartbeats 0",
                    `maxHeartbeats ${limit}`
                  )(CASES.option.main),
                },
              });
              return Effect.map(
                Effect.result(
                  Effect.provideContext(
                    inspectStatements({
                      config: {
                        projectDir: dir,
                        workspaceDir: dir,
                        driverCache: DRIVER_CACHE,
                      },
                      request: { moduleName: "Main", sourcePath: "Main.lean" },
                    }),
                    services
                  )
                ),
                (shown) => [limit, shown] as const
              );
            },
            { concurrency: 2 }
          )
        );
        const verdict = yield* exhaustive({
          axes: { limit: limits },
          prop: ({ limit }) =>
            Effect.sync(() => {
              const shown = runs.get(limit);
              assert.isDefined(shown, limit);
              assert.isTrue(Result.isFailure(shown));
              if (Result.isFailure(shown))
                assert.strictEqual(
                  shown.failure.message,
                  `lean build failed in Main: forbidden option maxHeartbeats ${limit}`
                );
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      })
    ),
  TIMEOUT
);

it.live(
  "wide derived equality and bounded options verify, and refusals name the module and cause",
  () =>
    withTemp((root) =>
      Effect.gen(function* () {
        const runs = new Map(
          yield* Effect.forEach(
            KEPT,
            (key) => {
              const item = CASES[key];
              const dir = project({
                root,
                name: key,
                files: { "Kit.Shape": item.shape, Main: item.main },
              });
              return Effect.map(
                runAudit({ dir }),
                (result) => [key, result] as const
              );
            },
            { concurrency: 4 }
          )
        );
        const verdict = yield* exhaustive({
          axes: { key: KEPT },
          prop: ({ key }) =>
            Effect.sync(() => {
              const item = CASES[key];
              const result = runs.get(key);
              assert.isDefined(result, key);
              if (!("code" in item)) {
                assert.isTrue(
                  Result.isSuccess(result),
                  `${key} ${JSON.stringify(result)}`
                );
                if (Result.isFailure(result)) return;
                assert.includeMembers(
                  Arr.map(result.success.claims, (c) =>
                    c.status === "proven" ? c.name : ""
                  ),
                  ["Main.differ", "Main.low"]
                );
                return;
              }
              assert.isTrue(Result.isFailure(result), key);
              if (Result.isSuccess(result)) return;
              assert.match(result.failure.message, item.message, key);
              assert.strictEqual(result.failure.code, item.code, key);
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      })
    ),
  TIMEOUT
);
