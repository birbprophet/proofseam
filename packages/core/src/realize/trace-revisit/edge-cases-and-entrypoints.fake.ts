import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";

import { assert, it } from "@effect/vitest";
import { exhaustive } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import {
  auditTraceSeamCoverage,
  diffTrace,
  diffTraceDetailed,
  diffTraceJsonl,
  hashEntrypointFile,
  parseTraceJsonl,
  type TraceSeamAuditRefusal,
  TraceSeamCoverageManifest,
  type TraceSeamCoverageRequirement,
} from "@proofseam/core/realize";
import * as A from "effect/Array";
import * as Effect from "effect/Effect";
import * as O from "effect/Option";
import * as Order from "effect/Order";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { readEntrypoint } from "../trace-diff.ts";
import { baseOpts, liveDigests } from "./fixtures.fake.ts";

export const registerEdgeCasesAndEntrypointTests = () => {
  it.live(
    "trace-revisit closes undefined-key collisions, duplicate JSONL keys, port-only non-revisit, schema inheritance, lazy state tracking, and order-invariant malformed/tampered refusals",
    () =>
      Effect.sync(() => {
        const undefJsonl =
          '{"tick":0,"state":{}}\n{"tick":1,"state":{"x":{"$undefined":true}}}\n';
        const undefOutcome = diffTraceJsonl(undefJsonl, undefJsonl, {
          ...baseOpts,
          expectedMinTicks: 2,
          coverage: { requireStateRevisit: true },
        });
        assert.isTrue(Result.isSuccess(undefOutcome));
        if (Result.isSuccess(undefOutcome)) {
          assert.strictEqual(undefOutcome.success.receipt.verdict, "diverged");
          assert.isFalse(undefOutcome.success.receipt.coverage?.stateRevisited);
          assert.strictEqual(
            undefOutcome.success.receipt.firstDivergence?.fieldPath,
            "$coverage.requireStateRevisit"
          );
        }

        const undefDirect = diffTrace(
          [
            { tick: 0, state: {} },
            { tick: 1, state: { x: undefined } },
          ],
          [
            { tick: 0, state: {} },
            { tick: 1, state: { x: undefined } },
          ],
          {
            ...baseOpts,
            expectedMinTicks: 2,
            coverage: { requireStateRevisit: true },
          }
        );
        assert.strictEqual(undefDirect.verdict, "diverged");
        assert.isFalse(undefDirect.coverage?.stateRevisited);

        for (const badJsonl of [
          '{"tick":0,"state":{"x":1}}\n{"tick":1,"state":{"x":2,"x":1}}\n',
          '{"tick":0,"state":{"x":1}}\n{"tick":1,"state":{"a":1,"\\u0061":2}}\n',
        ]) {
          const parsed = parseTraceJsonl(badJsonl);
          assert.isTrue(Result.isFailure(parsed), badJsonl);
        }

        const negZeroJsonl =
          '{"tick":0,"state":{"x":{"$f64":"-0"}}}\n{"tick":1,"state":{"x":0}}\n';
        const negZeroParsed = parseTraceJsonl(negZeroJsonl);
        assert.isTrue(Result.isSuccess(negZeroParsed));

        const reqRevisit: TraceSeamCoverageRequirement = {
          seamId: "clonkers-replay",
          referenceEntrypoint: "ref.ts",
          portEntrypoint: "port.ts",
          minTicks: 3,
          tolerance: { mode: "abs", epsilon: 0.1 },
          coverage: { requireStateRevisit: true },
        };
        const refLoop = [
          { tick: 0, state: { x: 1 } },
          { tick: 1, state: { x: 2 } },
          { tick: 2, state: { x: 1 } },
        ];
        const portForward = [
          { tick: 0, state: { x: 1 } },
          { tick: 1, state: { x: 2 } },
          { tick: 2, state: { x: 1.01 } },
        ];
        const portOnlyOut = diffTraceDetailed(refLoop, portForward, {
          ...baseOpts,
          tolerance: { mode: "abs", epsilon: 0.1 },
          expectedMinTicks: 3,
          coverage: { requireStateRevisit: true },
        });
        assert.strictEqual(portOnlyOut.receipt.verdict, "diverged");
        assert.strictEqual(
          portOnlyOut.receipt.firstDivergence?.fieldPath,
          "$coverage.requireStateRevisit"
        );
        assert.isFalse(portOnlyOut.receipt.coverage?.stateRevisited);
        const portOnlyAudit = auditTraceSeamCoverage(
          [reqRevisit],
          [portOnlyOut.receipt],
          liveDigests
        );
        assert.isFalse(portOnlyAudit.ok);
        assert.isTrue(
          A.some(
            portOnlyAudit.refusals,
            (r) => r.reason === "missing-state-revisit"
          )
        );

        const reqLegacy: TraceSeamCoverageRequirement = {
          seamId: "clonkers-replay",
          referenceEntrypoint: "ref.ts",
          portEntrypoint: "port.ts",
          minTicks: 3,
          tolerance: { mode: "exact" },
        };
        const directManifest = S.decodeResult(TraceSeamCoverageManifest)({
          schemaVersion: C.TRACE_SEAMS_SCHEMA_VERSION,
          coverage: { requireStateRevisit: true },
          seams: [reqLegacy],
        });
        assert.isTrue(Result.isSuccess(directManifest));
        if (Result.isSuccess(directManifest))
          assert.isTrue(
            directManifest.success.seams[0]?.coverage?.requireStateRevisit
          );
        assert.isTrue(
          Result.isFailure(
            S.decodeResult(TraceSeamCoverageManifest)({
              schemaVersion: C.TRACE_SEAMS_SCHEMA_VERSION,
              coverage: { requireStateRevisit: true },
              seams: [
                { ...reqLegacy, coverage: { requireStateRevisit: false } },
              ],
            })
          )
        );

        const makeCounted = () => {
          let reads = 0;
          const makeBox = (n: number) =>
            Object.defineProperty({}, "v", {
              enumerable: true,
              get: () => {
                reads += 1;
                return n;
              },
            });
          const steps = [
            { tick: 0, state: { box: makeBox(1) } },
            { tick: 1, state: { box: makeBox(2) } },
            { tick: 2, state: { box: makeBox(1) } },
          ];
          return { steps, getReads: () => reads };
        };
        const cOmitted = makeCounted();
        const cFalse = makeCounted();
        const cTrue = makeCounted();
        const rOmitted = diffTrace(cOmitted.steps, cOmitted.steps, {
          ...baseOpts,
          expectedMinTicks: 3,
        });
        const rFalse = diffTrace(cFalse.steps, cFalse.steps, {
          ...baseOpts,
          expectedMinTicks: 3,
          coverage: { requireStateRevisit: false },
        });
        const rTrue = diffTrace(cTrue.steps, cTrue.steps, {
          ...baseOpts,
          expectedMinTicks: 3,
          coverage: { requireStateRevisit: true },
        });
        assert.isUndefined(rOmitted.coverage);
        assert.isUndefined(rFalse.coverage);
        assert.isDefined(rTrue.coverage);
        assert.strictEqual(cOmitted.getReads(), cFalse.getReads());
        assert.isBelow(cOmitted.getReads(), cTrue.getReads());

        const validLegacy = diffTrace(refLoop, refLoop, {
          ...baseOpts,
          expectedMinTicks: 3,
        });
        const tampered = {
          ...validLegacy,
          ticksChecked: 99,
        };
        const ord1 = auditTraceSeamCoverage(
          [reqRevisit],
          [null, validLegacy],
          liveDigests
        );
        const ord2 = auditTraceSeamCoverage(
          [reqRevisit],
          [validLegacy, null],
          liveDigests
        );
        assert.deepStrictEqual(ord1, ord2);
        assert.isFalse(
          A.some(ord1.refusals, (r) => Str.includes("receipt 0")(r.message))
        );
        const t1 = auditTraceSeamCoverage(
          [reqRevisit],
          [tampered, null, validLegacy],
          liveDigests
        );
        const t2 = auditTraceSeamCoverage(
          [reqRevisit],
          [validLegacy, tampered, null],
          liveDigests
        );
        assert.deepStrictEqual(t1, t2);
        assert.deepStrictEqual(
          t1.refusals,
          A.sort(
            t1.refusals,
            Order.mapInput(
              Order.String,
              (x: TraceSeamAuditRefusal) =>
                `${x.seamId}\0${x.reason}\0${x.message}`
            )
          )
        );
      })
  );

  it.live(
    "binds only regular workspace entry points through their open descriptors",
    () =>
      Effect.gen(function* () {
        const verdict = yield* exhaustive({
          axes: {
            depth: [0, 1, 3],
            absolute: [true, false],
            swap: ["rename", "link"] as const,
          },
          prop: ({ depth, absolute, swap }) =>
            Effect.sync(() => {
              const base = fs.mkdtempSync(path.join(os.tmpdir(), "ps-entry-"));
              try {
                const cwd = path.join(base, "work");
                const dir = path.join(
                  cwd,
                  Str.repeat(depth)("nested/"),
                  "sources"
                );
                fs.mkdirSync(dir, { recursive: true });
                const file = path.join(dir, "step.ts");
                const other = path.join(base, "work-other");
                const content = `step ${String(depth)}`;
                fs.writeFileSync(file, content);
                fs.writeFileSync(other, "different");
                const name = (p: string) =>
                  absolute ? p : path.relative(cwd, p);
                const digest = (p: string) => hashEntrypointFile(cwd, name(p));
                const expected = O.some(C.sha256Digest(content));
                assert.deepStrictEqual(digest(file), expected);
                const alias = path.join(cwd, "alias");
                fs.symlinkSync(path.dirname(dir), alias);
                const leaf = path.join(dir, "link");
                fs.symlinkSync(file, leaf);
                for (const p of [
                  dir,
                  other,
                  leaf,
                  path.join(alias, "sources/step.ts"),
                ])
                  assert.isTrue(O.isNone(digest(p)), p);
                assert.isTrue(O.isNone(hashEntrypointFile("/dev", "null")));
                const actual = readEntrypoint({
                  cwd,
                  entry: name(file),
                  open: (target, flags) => {
                    const fd = fs.openSync(target, flags);
                    fs.renameSync(file, `${file}.old`);
                    if (swap === "link") fs.symlinkSync(other, file);
                    else fs.renameSync(other, file);
                    return fd;
                  },
                });
                assert.deepStrictEqual(actual, expected);
                assert.isTrue(fs.existsSync(`${file}.old`));
              } finally {
                fs.rmSync(base, { recursive: true, force: true });
              }
            }),
        });
        assert.strictEqual(verdict.runs, 12);
      })
  );

  it.live(
    "checks regular entries through search-only parents without following links",
    () =>
      Effect.gen(function* () {
        const result = yield* exhaustive({
          axes: {
            mode: [0o111, 0o711, 0o000],
            absolute: [true, false],
            link: [true, false],
          },
          prop: ({ mode, absolute, link }) =>
            Effect.sync(() => {
              const cwd = fs.mkdtempSync(path.join(os.tmpdir(), "ps-search-"));
              const dir = path.join(cwd, "private");
              fs.mkdirSync(dir);
              try {
                const script =
                  '#!/bin/sh\necho \'{"tick":0,"state":{"x":1}}\'\n';
                const target = path.join(dir, "run");
                fs.writeFileSync(target, script, { mode: 0o700 });
                const file = link ? path.join(dir, "alias") : target;
                if (link) fs.symlinkSync(target, file);
                fs.chmodSync(dir, mode);
                const entry = absolute ? file : path.relative(cwd, file);
                const allowed =
                  !link &&
                  (mode === 0o711 ||
                    (mode === 0o111 && process.platform === "linux"));
                assert.deepStrictEqual(
                  hashEntrypointFile(cwd, entry),
                  allowed ? O.some(C.sha256Digest(script)) : O.none()
                );
              } finally {
                fs.chmodSync(dir, 0o700);
                fs.rmSync(cwd, { recursive: true, force: true });
              }
            }),
        });
        assert.strictEqual(result.runs, 12);
      })
  );
};
