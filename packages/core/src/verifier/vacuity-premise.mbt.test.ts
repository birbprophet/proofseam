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

import { exhaustive } from "../exhaustive.fake.ts";
import { it } from "../split-suite.fake.ts";
import {
  drawTapeRuns,
  replayTapeRuns,
  type Tape,
} from "../tape-replay.fake.ts";
import { probeTheorems } from "./driver-probe.fake.ts";
import { makeLeanAudit, makeLeanAuditContext } from "./lean-runner.ts";
import * as LeanServices from "./lean-services.fake.ts";
import { makeLeanDriverCache } from "./sandbox/driver-cache.ts";
import type { Shape } from "./vacuity-premise/shapes-core.fake.ts";
import {
  EXHAUSTED,
  KEYS,
  SHAPES,
} from "./vacuity-premise/shapes-fields.fake.ts";

interface Case {
  readonly key: (typeof KEYS)[number];
  readonly value: number;
}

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

it.live(
  "separates refuted claims from contradictory premises",
  () =>
    Effect.scoped(
      Effect.gen(function* () {
        const gen = (t: Tape): Case => ({
          key: t.pick(KEYS) ?? "closedNot",
          value: t.int(0, 400),
        });
        const drawn = drawTapeRuns({ seed: 0x7ac_187, runs: 24, gen });
        const fixed = Arr.map(KEYS, (key): Case => ({ key, value: 5 }));
        const cases = [...fixed, ...Arr.map(drawn, ({ value }) => value)];
        const dir = yield* Effect.acquireRelease(
          Effect.sync(() =>
            fs.realpathSync(
              fs.mkdtempSync(path.join(os.tmpdir(), "vacuity-premise-"))
            )
          ),
          (d) =>
            Effect.sync(() => fs.rmSync(d, { recursive: true, force: true }))
        );
        const name = (i: number) => `t${String(i)}`;
        const bucketCount = 2;
        const buckets = Arr.makeBy(bucketCount, (b) =>
          Arr.filter(
            Arr.map(cases, (c, i) => [c, i] as const),
            ([, i]) => i % bucketCount === b
          )
        );
        const sampleModules = Arr.map(buckets, (bucket, b) => {
          const mod = `Sample${String(b)}`;
          fs.writeFileSync(
            path.join(dir, `${mod}.lean`),
            `${Arr.join(
              Arr.map(bucket, ([c, i]) =>
                SHAPES[c.key].render(name(i), c.value)
              ),
              "\n\n"
            )}\n`
          );
          return mod;
        });
        const cfg = {
          projectDir: dir,
          workspaceDir: dir,
          sandboxMode: "auto" as const,
          driverCache: DRIVER_CACHE,
        };
        const host = yield* HOST_SERVICES;
        const scope = yield* Effect.scope;
        const ctx = yield* makeLeanAuditContext(cfg).pipe(
          Scope.provide(scope),
          Effect.provideContext(host)
        );
        const auditModule = makeLeanAudit({ cfg, ctx, strictInternal: false });
        fs.writeFileSync(path.join(dir, "Exhausted.lean"), EXHAUSTED);
        const [sampleReports, exhausted] = yield* Effect.all(
          [
            Effect.forEach(
              sampleModules,
              (mod) =>
                auditModule({
                  moduleName: mod,
                  specHash: "unpinned",
                  sourcePath: `${mod}.lean`,
                }),
              { concurrency: bucketCount }
            ),
            Effect.result(
              auditModule({
                moduleName: "Exhausted",
                specHash: "unpinned",
                sourcePath: "Exhausted.lean",
              })
            ),
          ],
          { concurrency: 2 }
        );
        assert.include(
          Result.isFailure(exhausted) ? exhausted.failure.message : "accepted",
          "maximum recursion depth"
        );
        const got = new Map(
          Arr.flatMap(sampleReports, (report) =>
            Arr.map(report.vacuity, (v) => [v.name, v] as const)
          )
        );
        const status = new Map(
          Arr.flatMap(sampleReports, (report) =>
            Arr.map(report.receipt.claims, (c) => [c.name, c.status] as const)
          )
        );
        const vacuousTheorems = Arr.flatMap(
          sampleReports,
          (report) => report.vacuousTheorems
        );
        const judge = (c: Case, i: number) => {
          const { expected, hypotheses } = SHAPES[c.key];
          const label = `${c.key} ${String(c.value)}`;
          const outcome = got.get(name(i));
          assert.deepStrictEqual(
            [outcome?.status, outcome?.hypothesisCount],
            [expected, hypotheses],
            label
          );
          assert.strictEqual(
            status.get(name(i)),
            expected === "vacuous" ? "inconclusive" : "proven",
            label
          );
          assert.strictEqual(
            Arr.contains(vacuousTheorems, name(i)),
            expected === "vacuous",
            label
          );
        };
        yield* replayTapeRuns({
          drawn,
          gen,
          prop: (c, run) => Effect.sync(() => judge(c, fixed.length + run)),
        });
        for (const [i, c] of fixed.entries()) judge(c, i);
        assert.sameMembers(
          [...vacuousTheorems],
          Arr.flatMap(cases, (c, i) => {
            const shape: Shape = SHAPES[c.key];
            return [
              ...(shape.expected === "vacuous" ? [name(i)] : []),
              ...(shape.derived?.(name(i)) ?? []),
            ];
          })
        );
      })
    ),
  60_000
);

it.live(
  "classifies every premise shape directly with the vacuity predicate",
  () =>
    Effect.gen(function* () {
      const text = Arr.join(
        Arr.map(KEYS, (key, i) => SHAPES[key].render(`t${String(i)}`, 5)),
        "\n\n"
      );
      const probe = yield* Effect.result(probeTheorems("vacuity")(text));
      if (Result.isFailure(probe)) {
        const { cause } = probe.failure;
        if (
          cause instanceof Error &&
          "stderr" in cause &&
          typeof cause.stderr === "string"
        )
          assert.notMatch(
            cause.stderr,
            /uncaught exception: unknown free variable/u,
            cause.stderr
          );
        return yield* probe.failure;
      }
      const output = probe.success;
      const rows = new Map<string, string>();
      for (const line of Str.split("\n")(output)) {
        const [, name, result] = /^n:VAC:([^:]+):(.+)$/u.exec(line) ?? [];
        if (name === undefined || result === undefined) continue;
        assert.isFalse(rows.has(name), name);
        rows.set(name, result);
      }
      const verdict = yield* exhaustive({
        axes: { index: Arr.range(0, KEYS.length - 1) },
        prop: ({ index }) =>
          Effect.sync(() => {
            const key = Arr.getUnsafe(KEYS, index);
            const shape = SHAPES[key];
            assert.strictEqual(
              rows.get(`t${String(index)}`),
              `${String(shape.hypotheses)}:${shape.expected}`,
              key
            );
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  120_000
);
