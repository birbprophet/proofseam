import * as fs from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";

import { assert, describe, it } from "@effect/vitest";
import * as C from "@proofseam/contract";
import * as R from "@proofseam/realize";
import * as Arr from "effect/Array";
import * as Deferred from "effect/Deferred";
import * as E from "effect/Effect";
import * as S from "effect/Schema";
import * as TestClock from "effect/testing/TestClock";

const WORKER = `import { createInterface } from "node:readline";
const mode = process.argv[2] ?? "ok";
const clamp = 100n;
const offset = 0n;
const unused = 0n;
import { parse } from "./helper.mjs";
let q = 0n;
const run = (v) => {
  if (v._tag !== "struct" || v.value.x?._tag !== "int")
    return { _tag: "err", code: "rejected", message: "s" };
  const n = parse(v.value.x.value);
  if (mode === "neg" && n < 0n) return { _tag: "err", code: "rejected", message: "n" };
  if (mode === "nd") q += 1n;
  const out = mode === "nd" ? n + q : mode === "cl" && n > clamp ? clamp : n + offset;
  return { _tag: "ok", value: { _tag: "int", value: String(out) } };
};
createInterface({ input: process.stdin }).on("line", async (line) => {
  const req = JSON.parse(line);
  if (mode === "slow" && req._tag === "eval")
    await new Promise((r) => setTimeout(r, 150));
  const out =
    req._tag === "echo"
      ? { _tag: "ok", value: req.value }
      : req._tag === "check_q"
        ? {
            _tag: "ok",
            value: {
              _tag: "bool",
              value: req.output._tag === "int" && BigInt(req.output.value) <= 50n,
            },
          }
        : run(req.input);
  console.log(JSON.stringify(out));
});`;
type TV = C.TaggedValue;
const iv = (x: bigint): TV => ({ _tag: "int", value: String(x) });
const rec = (x: bigint, ext?: Record<string, TV>): TV => ({
  _tag: "struct",
  value: { x: iv(x), ...ext },
});
const none: TV = { _tag: "none" };
const c0 = (s: C.DifferentialSummary) => s.counterexamples[0];
const workers = () =>
  E.gen(function* () {
    const dir = yield* E.acquireRelease(
      E.sync(() => fs.mkdtempSync(join(tmpdir(), "proofseam-diffo-"))),
      (d) => E.sync(() => fs.rmSync(d, { recursive: true, force: true }))
    );
    const file = join(dir, "w.mjs");
    fs.writeFileSync(join(dir, "helper.mjs"), "export const parse = BigInt;");
    fs.writeFileSync(file, WORKER, "utf8");
    const w = (m: string) =>
      R.acquireWorkerProcess({ command: process.execPath, args: [file, m] });
    return { dir, file, w };
  });
const runSuite = () =>
  E.gen(function* () {
    const { dir, file, w } = yield* workers();
    const [l, r, cl, nd, ng] = yield* E.all(
      [w("ok"), w("ok"), w("cl"), w("nd"), w("neg")],
      { concurrency: 5 }
    );
    const m = (search: string, replace: string) => ({
      targetPath: file,
      search,
      replace,
      side: "right" as const,
    });
    const base = {
      left: l,
      right: r,
      probeInputs: [rec(0n), rec(5n), rec(42n)],
      fixtures: [
        {
          file,
          line: 2,
          input: rec(5n),
          expected: iv(5n),
          verbatim: 'const mode = process.argv[2] ?? "ok";',
        },
      ],
      verifyTargetInvocation: E.succeed(true),
    };
    const ok = yield* R.runHarnessChecks({
      ...base,
      mutants: [m("const offset = 0n;", "const offset = 1n;")],
    });
    assert.strictEqual(ok.plantedMutantsKilled, 1);
    const bad = yield* R.runHarnessChecks({
      ...base,
      fixtures: [
        { file, line: 2, verbatim: "NO", input: rec(5n), expected: iv(5n) },
      ],
      verifyTargetInvocation: E.succeed(false),
      mutants: [
        m("const offset = 0n;", "const offset = 1n;"),
        m("const clamp = 100n;", "const clamp = 200n;"),
      ],
    });
    const citationOnly = yield* R.runHarnessChecks({
      ...base,
      fixtures: Arr.map(base.fixtures, ({ file, line, verbatim }) => ({
        file,
        line,
        verbatim,
      })),
    });
    assert.isTrue(citationOnly.fixtureCitation);
    assert.include(citationOnly.failures, "fixtureOutput");
    const wrong = yield* R.runHarnessChecks({
      ...base,
      fixtures: Arr.map(base.fixtures, (f) => ({ ...f, expected: iv(6n) })),
      mutants: [m("const offset = 0n;", "const offset = 1n;")],
    });
    assert.isTrue(wrong.fixtureCitation && wrong.targetInvocation);
    assert.include(wrong.failures, "fixtureOutput");
    assert.strictEqual(wrong.plantedMutantsKilled, 0);
    const badDet = yield* R.runHarnessChecks({ ...base, right: nd });
    const badAcc = yield* R.runHarnessChecks({ ...base, probeInputs: [none] });
    assert.isTrue(
      ok.failures.length === 0 &&
        ok.mutantKillRate === 1 &&
        !bad.fixtureCitation &&
        !bad.targetInvocation &&
        !bad.mutantKill &&
        bad.mutantKillRate === 0 &&
        !badDet.determinism &&
        !badAcc.acceptanceRate &&
        fs.readFileSync(file, "utf8") === WORKER
    );
    fs.chmodSync(file, 0o755);
    fs.utimesSync(file, 1_700_000_000, 1_700_000_000);
    const faulty = [rec(0n), rec(150n)];
    const neutral = yield* R.runHarnessChecks({
      ...base,
      right: cl,
      probeInputs: faulty,
      mutants: [m("const unused = 0n;", "const unused = 1n;")],
    });
    const genuinePartial = yield* R.runHarnessChecks({
      ...base,
      right: cl,
      probeInputs: faulty,
      mutants: [m("const offset = 0n;", "const offset = 1n;")],
    });
    const preserved = fs.statSync(file);
    fs.chmodSync(file, 0o444);
    const concurrent = () =>
      R.runHarnessChecks({
        ...base,
        mutants: [m("const offset = 0n;", "const offset = 1n;")],
      });
    const [readOnly, parallel] = yield* E.all([concurrent(), concurrent()], {
      concurrency: 2,
    });
    assert.strictEqual(parallel.plantedMutantsKilled, 1);
    const cancelled = yield* E.exit(
      R.runHarnessChecks({
        ...base,
        right: {
          ...r,
          withTarget: (_from, to) =>
            E.gen(function* () {
              assert.notStrictEqual(to, file);
              assert.strictEqual(fs.readFileSync(to, "utf8"), WORKER);
              return yield* E.interrupt;
            }),
        },
        mutants: [m("const offset = 0n;", "const offset = 1n;")],
      })
    );
    assert.strictEqual(cancelled._tag, "Failure");
    assert.sameMembers(fs.readdirSync(dir), ["helper.mjs", "w.mjs"]);
    const roStat = fs.statSync(file);
    fs.chmodSync(file, 0o755);
    assert.isTrue(
      neutral.plantedMutantsKilled === 0 &&
        neutral.mutantKillRate === 0 &&
        genuinePartial.plantedMutantsKilled === 1 &&
        readOnly.plantedMutantsKilled === 1 &&
        fs.readFileSync(file, "utf8") === WORKER &&
        (preserved.mode & 0o777) === 0o755 &&
        preserved.mtimeMs === 1_700_000_000_000 &&
        (roStat.mode & 0o777) === 0o444 &&
        roStat.mtimeMs === 1_700_000_000_000
    );
    const run = R.runDifferentialCampaign;
    const sum = yield* run({
      left: l,
      right: cl,
      inputs: [rec(105n, { tag: none, xs: none })],
    });
    const asym = yield* run({
      left: l,
      right: ng,
      inputs: [rec(1n), rec(-500n)],
    });
    const q = yield* run({
      left: l,
      right: l,
      inputs: [rec(10n), rec(99n)],
      checkQ: "left",
    });
    const sb = yield* R.shrinkTaggedValue({
      initial: { _tag: "bytes", value: "001122334455" },
      predicate: (v) => E.succeed(v._tag === "bytes" && v.value.length >= 4),
    });
    assert.deepStrictEqual(c0(sum)?.shrunk, rec(101n, { tag: none, xs: none }));
    assert.deepStrictEqual(
      [c0(asym)?.kind, c0(asym)?.shrunk],
      ["refusal_asymmetry", rec(-1n)]
    );
    assert.deepStrictEqual(
      [c0(q)?.kind, c0(q)?.shrunk],
      ["postcondition_violation", rec(51n)]
    );
    assert.deepStrictEqual(sb.value, { _tag: "bytes", value: "0011" });
  }).pipe(E.scoped);

describe("Diffo differential engine & harness checks", () => {
  it("enforces canonical TaggedValue codec rejections", () => {
    const isTv = S.is(C.TaggedValue);
    const jArr = S.Array(S.Json);
    const bad = [
      ...S.decodeSync(S.fromJsonString(jArr))(
        '[{"_tag":"int","value":"-0"},{"_tag":"int","value":"01"},{"_tag":"int","value":"+5"},{"_tag":"bytes","value":"0A"},{"_tag":"bytes","value":"abc"},{"_tag":"struct","value":{"":{"_tag":"none"}}}]'
      ),
      { _tag: "float", value: Number.NaN },
      { _tag: "float", value: Number.POSITIVE_INFINITY },
      { _tag: "str", value: "\uD800" },
    ];
    assert.isTrue(
      Arr.every(bad, (b) => !isTv(b)) &&
        isTv({ _tag: "int", value: "-9007199254740993" }) &&
        isTv({ _tag: "bytes", value: "00deadbeef" })
    );
  });
  it.effect("verifies 7 checks, refusal asymmetry, and check_q", runSuite);
  it.live(
    "measures elapsed campaign time monotonically under a live clock",
    () =>
      E.gen(function* () {
        const { w } = yield* workers();
        const [fast, clamp, delayed] = yield* E.all(
          [w("ok"), w("cl"), w("slow")],
          { concurrency: 3 }
        );
        const xs = Arr.map(Arr.range(1, 1000), (i) =>
          rec(BigInt(i * 5), {
            tag: { _tag: "str", value: `c${String(i)}` },
            xs: { _tag: "list", value: [iv(BigInt(i))] },
          })
        );
        const measure = (inputs: ReadonlyArray<TV>) =>
          R.runDifferentialCampaign({ left: fast, right: clamp, inputs });
        const warm = yield* measure(Arr.take(xs, 10));
        assert.strictEqual(warm.total, 10);
        for (const result of yield* E.forEach([1, 2, 3], () => measure(xs), {
          concurrency: 1,
        })) {
          assert.strictEqual(result.total, 1000);
          assert.isTrue(
            Number.isFinite(result.durationMs) && result.durationMs >= 0
          );
        }
        const runs = yield* E.forEach(
          [1, 2, 3],
          () =>
            R.runDifferentialCampaign({
              left: delayed,
              right: fast,
              inputs: [rec(1n)],
            }),
          { concurrency: 1 }
        );
        assert.strictEqual(runs.length, 3);
        for (const result of runs) {
          assert.strictEqual(result.total, 1);
          assert.isAbove(result.durationMs, 100);
        }
      }).pipe(E.scoped)
  );
  it.effect(
    "respects TestClock for campaign and harness durations and replaces dollar patterns literally",
    () =>
      E.gen(function* () {
        const fakeWorker = (delayMs: number): R.WorkerHandle => ({
          send: (req) =>
            E.gen(function* () {
              if (delayMs > 0) yield* TestClock.adjust(delayMs);
              if (req._tag === "echo")
                return { _tag: "ok", value: req.value } as const;
              if (req._tag === "check_q")
                return {
                  _tag: "ok",
                  value: { _tag: "bool", value: true },
                } as const;
              return { _tag: "ok", value: req.input } as const;
            }),
          restart: E.void,
        });
        const sum = yield* R.runDifferentialCampaign({
          left: fakeWorker(120),
          right: fakeWorker(0),
          inputs: [rec(1n)],
        });
        assert.strictEqual(sum.durationMs, 120);

        const { file, w } = yield* workers();
        const [l, r] = yield* E.all([w("ok"), w("ok")], { concurrency: 2 });
        const report = yield* R.runHarnessChecks({
          left: l,
          right: r,
          probeInputs: [rec(0n), rec(5n), rec(42n)],
          fixtures: [
            {
              file,
              line: 2,
              input: rec(5n),
              expected: iv(5n),
              verbatim: 'const mode = process.argv[2] ?? "ok";',
            },
          ],
          verifyTargetInvocation: E.succeed(true),
          mutants: [
            {
              targetPath: file,
              search: "const offset = 0n;",
              replace: 'const offset = "$&$$".length > 0 ? 1n : 0n;',
              side: "right",
            },
          ],
        });
        assert.strictEqual(report.plantedMutantsKilled, 1);
      }).pipe(E.scoped)
  );
  it.effect(
    "deduplicates control runs per (side, targetPath) and skips mutant spawns on control failure",
    () =>
      E.gen(function* () {
        const { file, w } = yield* workers();
        const [l, r, nd] = yield* E.all([w("ok"), w("ok"), w("nd")], {
          concurrency: 3,
        });
        let spawns = 0;
        const trackedRight: R.WorkerHandle = {
          ...r,
          withTarget: (from, to) => {
            spawns += 1;
            return r.withTarget ? r.withTarget(from, to) : E.undefined;
          },
        };
        const m = (search: string, replace: string) => ({
          targetPath: file,
          search,
          replace,
          side: "right" as const,
        });
        const mutants = [
          m("const offset = 0n;", "const offset = 1n;"),
          m("const offset = 0n;", "const offset = 2n;"),
          m("const offset = 0n;", "const offset = 3n;"),
          m("const unused = 0n;", "const unused = 1n;"),
        ];
        const base = {
          left: l,
          right: trackedRight,
          probeInputs: [rec(0n), rec(5n), rec(42n)],
          fixtures: [
            {
              file,
              line: 2,
              input: rec(5n),
              expected: iv(5n),
              verbatim: 'const mode = process.argv[2] ?? "ok";',
            },
          ],
          verifyTargetInvocation: E.succeed(true),
        };
        const report = yield* R.runHarnessChecks({ ...base, mutants });
        assert.strictEqual(spawns, 1 + mutants.length);
        assert.strictEqual(report.plantedMutantsTotal, 4);
        assert.strictEqual(report.plantedMutantsKilled, 3);
        assert.strictEqual(report.mutantKillRate, 0.75);

        let undefinedSpawns = 0;
        const noBindRight: R.WorkerHandle = {
          ...r,
          withTarget: () => {
            undefinedSpawns += 1;
            return E.undefined;
          },
        };
        const undefReport = yield* R.runHarnessChecks({
          ...base,
          right: noBindRight,
          mutants,
        });
        assert.strictEqual(undefinedSpawns, 1);
        assert.strictEqual(undefReport.plantedMutantsKilled, 0);
        assert.strictEqual(undefReport.mutantKillRate, 0);

        let badControlSpawns = 0;
        const badControlRight: R.WorkerHandle = {
          ...r,
          withTarget: () => {
            badControlSpawns += 1;
            return E.succeed(nd);
          },
        };
        const badControlReport = yield* R.runHarnessChecks({
          ...base,
          right: badControlRight,
          mutants,
        });
        assert.strictEqual(badControlSpawns, 1);
        assert.strictEqual(badControlReport.plantedMutantsKilled, 0);
        assert.strictEqual(badControlReport.mutantKillRate, 0);
      }).pipe(E.scoped)
  );
  it.effect(
    "short-circuits mutant probe evaluation on the first kill without querying the opposite worker",
    () =>
      E.gen(function* () {
        const { file, w } = yield* workers();
        const [l, r] = yield* E.all([w("ok"), w("ok")], { concurrency: 2 });
        let targetCalls = 0;
        let mutantEvalCalls = 0;
        let leftEvalCallsDuringMutant = 0;
        let inMutantPhase = false;
        const trackedLeft: R.WorkerHandle = {
          ...l,
          send: (req, timeoutMs) => {
            if (inMutantPhase && req._tag === "eval")
              leftEvalCallsDuringMutant += 1;
            return l.send(req, timeoutMs);
          },
        };
        const trackedRight: R.WorkerHandle = {
          ...r,
          withTarget: (from, to) =>
            E.gen(function* () {
              targetCalls += 1;
              const isMutant = targetCalls > 1;
              if (isMutant) inMutantPhase = true;
              const spawned = yield* r.withTarget
                ? r.withTarget(from, to)
                : E.undefined;
              if (!spawned) return undefined;
              if (!isMutant) return spawned;
              return {
                ...spawned,
                send: (req, timeoutMs) => {
                  if (req._tag === "eval") mutantEvalCalls += 1;
                  return spawned.send(req, timeoutMs);
                },
              };
            }),
        };
        const probes = Arr.map(Arr.range(1, 10), (i) => rec(BigInt(i)));
        const report = yield* R.runHarnessChecks({
          left: trackedLeft,
          right: trackedRight,
          probeInputs: probes,
          fixtures: [
            {
              file,
              line: 2,
              input: rec(5n),
              expected: iv(5n),
              verbatim: 'const mode = process.argv[2] ?? "ok";',
            },
          ],
          verifyTargetInvocation: E.succeed(true),
          mutants: [
            {
              targetPath: file,
              search: "const offset = 0n;",
              replace: "const offset = 1n;",
              side: "right",
            },
          ],
        });
        assert.strictEqual(report.plantedMutantsKilled, 1);
        assert.strictEqual(targetCalls, 2);
        assert.strictEqual(mutantEvalCalls, 1);
        assert.strictEqual(leftEvalCallsDuringMutant, 0);
      }).pipe(E.scoped)
  );
  it.live(
    "invokes check_q concurrently when checkQ is both and preserves postcondition verdicts",
    () =>
      E.gen(function* () {
        const makeHandle = (
          qPred: (n: bigint) => boolean,
          onCheckQ: () => E.Effect<void>
        ): R.WorkerHandle => ({
          send: (req) =>
            E.gen(function* () {
              if (req._tag === "echo")
                return { _tag: "ok", value: req.value } as const;
              if (req._tag === "check_q") {
                yield* onCheckQ();
                const ok =
                  req.output._tag === "int" && qPred(BigInt(req.output.value));
                return {
                  _tag: "ok",
                  value: { _tag: "bool", value: ok },
                } as const;
              }
              if (
                req.input._tag !== "struct" ||
                req.input.value.x?._tag !== "int"
              )
                return {
                  _tag: "err",
                  code: "rejected",
                  message: "shape",
                } as const;
              return { _tag: "ok", value: req.input.value.x } as const;
            }),
          restart: E.void,
        });
        let inFlight = 0;
        let maxInFlight = 0;
        let leftReady = yield* Deferred.make<void>();
        let rightReady = yield* Deferred.make<void>();
        const enter = (
          self: Deferred.Deferred<void>,
          other: Deferred.Deferred<void>
        ) =>
          E.gen(function* () {
            inFlight += 1;
            if (inFlight > maxInFlight) maxInFlight = inFlight;
            yield* Deferred.succeed(self, undefined);
            yield* Deferred.await(other).pipe(E.timeoutOption("500 millis"));
            inFlight -= 1;
          });
        const left = makeHandle(
          (n) => n <= 50n,
          () => enter(leftReady, rightReady)
        );
        const right = makeHandle(
          (n) => n <= 30n,
          () => enter(rightReady, leftReady)
        );
        const agreed = yield* R.runDifferentialCampaign({
          left,
          right,
          inputs: [rec(10n)],
          checkQ: "both",
        });
        assert.strictEqual(agreed.agreed, 1);
        assert.strictEqual(agreed.discrepancies, 0);
        assert.strictEqual(maxInFlight, 2);

        leftReady = yield* Deferred.make<void>();
        rightReady = yield* Deferred.make<void>();
        const rightViolation = yield* R.runDifferentialCampaign({
          left,
          right,
          inputs: [rec(40n)],
          checkQ: "both",
          maxShrinkAttempts: 0,
        });
        assert.strictEqual(c0(rightViolation)?.kind, "postcondition_violation");

        leftReady = yield* Deferred.make<void>();
        rightReady = yield* Deferred.make<void>();
        const bothViolation = yield* R.runDifferentialCampaign({
          left,
          right,
          inputs: [rec(60n)],
          checkQ: "both",
          maxShrinkAttempts: 0,
        });
        assert.strictEqual(c0(bothViolation)?.kind, "postcondition_violation");
      })
  );
  it.effect(
    "respects mutantConcurrency while preserving plantedMutantsKilled and mutantKillRate",
    () =>
      E.gen(function* () {
        const { file, w } = yield* workers();
        const [l, r] = yield* E.all([w("ok"), w("ok")], { concurrency: 2 });
        let active = 0;
        let maxActive = 0;
        let callIndex = 0;
        const trackedRight: R.WorkerHandle = {
          ...r,
          withTarget: (from, to) =>
            E.gen(function* () {
              callIndex += 1;
              const isMutant = callIndex > 1;
              if (isMutant) {
                yield* E.acquireRelease(
                  E.sync(() => {
                    active += 1;
                    if (active > maxActive) maxActive = active;
                  }),
                  () =>
                    E.sync(() => {
                      active -= 1;
                    })
                );
              }
              return yield* r.withTarget ? r.withTarget(from, to) : E.undefined;
            }),
        };
        const m = (search: string, replace: string) => ({
          targetPath: file,
          search,
          replace,
          side: "right" as const,
        });
        const mutants = [
          m("const offset = 0n;", "const offset = 1n;"),
          m("const offset = 0n;", "const offset = 2n;"),
          m("const offset = 0n;", "const offset = 3n;"),
          m("const unused = 0n;", "const unused = 1n;"),
        ];
        const base = {
          left: l,
          right: trackedRight,
          probeInputs: [rec(0n), rec(5n), rec(42n)],
          fixtures: [
            {
              file,
              line: 2,
              input: rec(5n),
              expected: iv(5n),
              verbatim: 'const mode = process.argv[2] ?? "ok";',
            },
          ],
          verifyTargetInvocation: E.succeed(true),
          mutants,
        };
        const bounded = yield* R.runHarnessChecks({
          ...base,
          mutantConcurrency: 2,
        });
        assert.isAtMost(maxActive, 2);
        assert.strictEqual(bounded.plantedMutantsKilled, 3);
        assert.strictEqual(bounded.mutantKillRate, 0.75);

        callIndex = 0;
        maxActive = 0;
        const seqReport = yield* R.runHarnessChecks({
          ...base,
          mutantConcurrency: 1,
        });
        assert.strictEqual(maxActive, 1);
        assert.strictEqual(seqReport.plantedMutantsKilled, 3);
        assert.strictEqual(seqReport.mutantKillRate, 0.75);
      }).pipe(E.scoped)
  );
  it.effect(
    "returns inconclusive without shrinking when check_q is unsupported alongside genuine violation and success",
    () =>
      E.gen(function* () {
        const makeHandle = (
          qReply: (output: TV) => C.WorkerReply,
          onEval: () => void
        ): R.WorkerHandle => ({
          send: (req) => {
            if (req._tag === "echo")
              return E.succeed({ _tag: "ok", value: req.value } as const);
            if (req._tag === "check_q") return E.succeed(qReply(req.output));
            onEval();
            if (
              req.input._tag !== "struct" ||
              req.input.value.x?._tag !== "int"
            )
              return E.succeed({
                _tag: "err",
                code: "rejected",
                message: "shape",
              } as const);
            return E.succeed({ _tag: "ok", value: req.input.value.x } as const);
          },
          restart: E.void,
        });
        let passEvals = 0;
        const passHandle = makeHandle(
          () => ({ _tag: "ok", value: { _tag: "bool", value: true } }),
          () => {
            passEvals += 1;
          }
        );
        const passed = yield* R.runDifferentialCampaign({
          left: passHandle,
          right: passHandle,
          inputs: [rec(42n)],
          checkQ: "both",
        });
        assert.strictEqual(passed.status, "conclusive");
        assert.strictEqual(passed.inconclusive, 0);
        assert.strictEqual(passed.agreed, 1);
        assert.strictEqual(passed.accepted, 1);
        assert.strictEqual(passed.discrepancies, 0);
        assert.deepStrictEqual(passed.counterexamples, []);
        assert.strictEqual(passEvals, 2);

        let failEvals = 0;
        const failHandle = makeHandle(
          (out) => ({
            _tag: "ok",
            value: {
              _tag: "bool",
              value: out._tag === "int" && BigInt(out.value) <= 10n,
            },
          }),
          () => {
            failEvals += 1;
          }
        );
        const violated = yield* R.runDifferentialCampaign({
          left: failHandle,
          right: failHandle,
          inputs: [rec(42n)],
          checkQ: "both",
        });
        assert.strictEqual(violated.status, "conclusive");
        assert.strictEqual(violated.inconclusive, 0);
        assert.strictEqual(violated.discrepancies, 1);
        assert.strictEqual(c0(violated)?.kind, "postcondition_violation");
        assert.deepStrictEqual(c0(violated)?.shrunk, rec(11n));
        assert.isAbove(failEvals, 2);

        let unsupEvals = 0;
        const unsupHandle = makeHandle(
          () => ({
            _tag: "err",
            code: "unsupported",
            message: "check_q unsupported",
          }),
          () => {
            unsupEvals += 1;
          }
        );
        const inc = yield* R.runDifferentialCampaign({
          left: unsupHandle,
          right: unsupHandle,
          inputs: [rec(42n)],
          checkQ: "both",
        });
        assert.strictEqual(inc.status, "inconclusive");
        assert.strictEqual(inc.inconclusive, 1);
        assert.strictEqual(inc.agreed, 0);
        assert.strictEqual(inc.accepted, 0);
        assert.strictEqual(inc.discrepancies, 0);
        assert.deepStrictEqual(inc.counterexamples, []);
        assert.strictEqual(unsupEvals, 2);
        assert.isTrue(S.is(C.DifferentialSummary)(inc));

        let nonBoolEvals = 0;
        const nonBoolHandle = makeHandle(
          () => ({ _tag: "ok", value: { _tag: "none" } }),
          () => {
            nonBoolEvals += 1;
          }
        );
        const nonBool = yield* R.runDifferentialCampaign({
          left: nonBoolHandle,
          right: nonBoolHandle,
          inputs: [rec(42n)],
          checkQ: "left",
        });
        assert.strictEqual(nonBool.status, "inconclusive");
        assert.strictEqual(nonBool.inconclusive, 1);
        assert.strictEqual(nonBool.discrepancies, 0);
        assert.deepStrictEqual(nonBool.counterexamples, []);
        assert.strictEqual(nonBoolEvals, 2);

        const mixedPass = yield* R.runDifferentialCampaign({
          left: passHandle,
          right: unsupHandle,
          inputs: [rec(42n)],
          checkQ: "both",
        });
        assert.strictEqual(mixedPass.status, "inconclusive");
        assert.strictEqual(mixedPass.inconclusive, 1);
        assert.deepStrictEqual(mixedPass.counterexamples, []);

        const mixedFail = yield* R.runDifferentialCampaign({
          left: failHandle,
          right: unsupHandle,
          inputs: [rec(42n)],
          checkQ: "both",
          maxShrinkAttempts: 0,
        });
        assert.strictEqual(mixedFail.status, "conclusive");
        assert.strictEqual(mixedFail.inconclusive, 0);
        assert.strictEqual(c0(mixedFail)?.kind, "postcondition_violation");
      })
  );
});
