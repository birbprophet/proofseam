import * as fs from "node:fs";
import * as path from "node:path";

import { assert, it } from "@effect/vitest";
import * as Effect from "effect/Effect";
import * as Fiber from "effect/Fiber";
import * as Semaphore from "effect/Semaphore";

import { sha256Digest } from "../contract/text.ts";
import { exhaustive } from "../exhaustive.fake.ts";
import { COMPANIONS, reusedOleanDigest } from "./olean-deps.ts";
import {
  audit,
  compile,
  type Dep,
  project,
  refused,
  withFixture,
} from "./olean-harness.fake.ts";
import type { VerifierDiagnosticCode } from "./types.ts";

const TIMEOUT = 120_000;
const MAIN = "import Dep\ntheorem Main.ok : 1 = 1 := rfl\n";

const HOSTILE = {
  axiomatic: ["unexpected-axiom", /Dep\.gift/],
  opaque: ["opaque-declaration", /Dep\.sealed/],
  vacuous: ["vacuous-theorem", /Dep\.hollow/],
  choosing: ["definition-choice", /Dep\.ghost/],
  initializer: ["olean-extension", /olean-extension Dep/],
  moduleSystem: ["olean-extension", /module-system/],
  stowaway: ["unaudited-import", /Unaudited external import: Other/],
  withoutRange: ["olean-extension", /missing declaration range for Dep\.fact/],
  forged: [
    "process-failed",
    /leanchecker failed: (?!Exited(?: \(code \d+\))?$|Signaled \([^)]+\)$)/,
  ],
} as const satisfies Partial<
  Record<Dep, readonly [VerifierDiagnosticCode, RegExp]>
>;

const DEPS = [
  "axiomatic",
  "opaque",
  "vacuous",
  "choosing",
  "forged",
  "withoutRange",
  "initializer",
  "moduleSystem",
  "stowaway",
] as const satisfies ReadonlyArray<keyof typeof HOSTILE>;

const CONCURRENT_BUILDS =
  process.env["FORMAL_MUTANT_PLAN"] !== undefined ? 2 : 4;
const CONCURRENT_AUDITS = 4;

const pinOf = (depDir: string) =>
  reusedOleanDigest([
    {
      moduleName: "Dep",
      sha256: sha256Digest(fs.readFileSync(path.join(depDir, "Dep.olean"))),
    },
  ]);

it.live(
  "refuses every hostile prebuilt olean even when its digest is the pinned one",
  () =>
    withFixture({
      deps: [],
      run: (root, cache) =>
        Effect.gen(function* () {
          const dir = project({ root, name: "hostile", files: { Main: MAIN } });
          const builds = yield* Semaphore.make(CONCURRENT_BUILDS);
          const permits = yield* Semaphore.make(CONCURRENT_AUDITS);
          const prepare = (dep: (typeof DEPS)[number]) =>
            Effect.tap(compile({ root, dep }), () =>
              Effect.sync(() => {
                if (dep !== "moduleSystem") return;
                for (const suffix of COMPANIONS)
                  fs.rmSync(path.join(root, "deps", dep, `Dep${suffix}`));
              })
            );
          const audited = (dep: (typeof DEPS)[number]) =>
            Effect.suspend(() => {
              const depDir = path.join(root, "deps", dep);
              return audit({
                dir,
                cache,
                config: {
                  leanPaths: [depDir],
                  leanDeps: [{ root: "Dep", sha256: pinOf(depDir) }],
                },
              });
            });
          const runs = new Map(
            yield* Effect.forEach(
              DEPS,
              (dep) =>
                Effect.map(
                  Effect.forkScoped(
                    Effect.andThen(
                      builds.withPermit(prepare(dep)),
                      permits.withPermit(audited(dep))
                    )
                  ),
                  (fiber) => [dep, fiber] as const
                ),
              { concurrency: 1 }
            )
          );
          const verdict = yield* exhaustive({
            axes: { dep: DEPS },
            prop: ({ dep }) =>
              Effect.gen(function* () {
                const fiber = runs.get(dep);
                assert.isDefined(fiber, dep);
                const final = yield* Fiber.join(fiber);
                const [code, message] = HOSTILE[dep];
                refused({ result: final, code, message, label: dep });
              }),
          });
          assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
        }),
    }),
  TIMEOUT
);
