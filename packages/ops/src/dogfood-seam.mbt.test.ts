import { mkdirSync, symlinkSync, writeFileSync } from "node:fs";
import { dirname, join } from "node:path";

import * as NodeServices from "@effect/platform-node/NodeServices";
import { assert, it } from "@effect/vitest";
import * as Effect from "effect/Effect";
import * as FileSystem from "effect/FileSystem";
import * as Result from "effect/Result";

import { exhaustive } from "../../core/src/exhaustive.fake.ts";
import { seamStage } from "./dogfood-self.ts";

const risky = "examples/quickstart/src/risky.ts";
const demo = "export const stamp = (): number => Date.now();";
const sourceError = "quickstart must contain exactly one Date.now() source";
const exclusionError = "repository seam scan must exclude only";
const baselineError = "repository seam scan must remain baseline-free";

interface Fixture {
  readonly source?: string;
  readonly sibling?: string;
  readonly exclude?: ReadonlyArray<string>;
  readonly manifest?: string;
  readonly baseline?: string;
  readonly error?: string;
}

const conformance = (cases: ReadonlyArray<Fixture>) =>
  Effect.gen(function* () {
    const fs = yield* FileSystem.FileSystem;
    const verdict = yield* exhaustive({
      axes: { fixture: cases },
      prop: ({ fixture }) =>
        Effect.gen(function* () {
          const root = yield* fs.makeTempDirectoryScoped();
          mkdirSync(dirname(join(root, risky)), { recursive: true });
          writeFileSync(join(root, risky), fixture.source ?? demo);
          writeFileSync(
            join(root, "examples/quickstart/src/other.ts"),
            fixture.sibling ?? "export const ok = 1;"
          );
          const witness = {
            exclude: fixture.exclude ?? [risky],
            baseline: fixture.baseline,
          };
          writeFileSync(
            join(root, "proofseam.json"),
            JSON.stringify({ version: 1, mode: "gate", witness })
          );
          if (fixture.manifest !== undefined)
            symlinkSync("missing", join(root, fixture.manifest));
          const result = yield* Effect.result(seamStage(root));
          if (fixture.error === undefined) {
            assert.isTrue(Result.isSuccess(result), JSON.stringify(result));
          } else {
            if (Result.isSuccess(result)) assert.fail(JSON.stringify(fixture));
            assert.include(result.failure.message, fixture.error);
          }
        }).pipe(Effect.scoped),
    });
    assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
  }).pipe(Effect.provide(NodeServices.layer));

it.effect(
  "checks the excluded demo and its siblings with the witness CLI",
  () =>
    conformance([
      {},
      {
        source: demo + ' export const x = eval("1");',
        error: "quickstart seam control failed",
      },
      {
        sibling: "export const x = Math.random();",
        error: "seam scan regressed",
      },
    ]),
  60_000
);

it.effect(
  "counts raw nondeterministic sources and requires Date.now",
  () =>
    conformance([
      {
        source: "export const stamp = () => Date.now() + Math.random();",
        error: sourceError,
      },
      {
        source: "export const stamp = () => Math.random();",
        error: sourceError,
      },
      { source: "export const stamp = () => 1;", error: sourceError },
      {
        source: demo + "\nexport const x = Math.random();",
        error: sourceError,
      },
    ]),
  60_000
);

it.effect(
  "refuses extra or substituted witness exclusions",
  () =>
    conformance([
      { exclude: [risky, "other.ts"], error: exclusionError },
      { exclude: ["other.ts"], error: exclusionError },
    ]),
  60_000
);

it.effect(
  "refuses configured baselines and root aliases including dangling links",
  () =>
    conformance([
      { baseline: "alternate.json", error: baselineError },
      { manifest: "proofseam-baseline.json", error: baselineError },
      { manifest: "Proofseam-Baseline.json", error: baselineError },
    ]),
  60_000
);
