import * as fs from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";

import { afterEach, assert, describe, it } from "@effect/vitest";
import * as C from "@proofseam/contract";
import {
  auditTraceSeamCoverage,
  diffTrace,
  formatTraceDiffMarkdown,
  runTraceDiffCommands,
  splitCommand,
  toleranceAtLeastAsStrict,
} from "@proofseam/realize";
import { runCli } from "@proofseam/realize/cli";
import * as A from "effect/Array";
import * as E from "effect/Effect";
import * as Exit from "effect/Exit";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import {
  okOf,
  opts,
  PORT_DIGEST,
  PORT_ENTRY,
  REF_DIGEST,
  REF_ENTRY,
  type Step,
  trace,
} from "./trace-diff-test-helpers.ts";

const withState = (s: Step, state: Partial<Step["state"]>): Step => ({
  ...s,
  state: { ...s.state, ...state },
});
const replaceAt = <X>(xs: ReadonlyArray<X>, i: number, f: (x: X) => X) =>
  A.map(xs, (x, k) => (k === i ? f(x) : x));

const exitValue = <X, Err>(x: Exit.Exit<X, Err>): X =>
  Exit.match(x, {
    onFailure: (cause) => assert.fail(String(cause)),
    onSuccess: (v) => v,
  });

describe("trace seam coverage audit", () => {
  const req: C.TraceSeamRequirement = {
    seamId: "controller-loop",
    referenceEntrypoint: REF_ENTRY,
    portEntrypoint: PORT_ENTRY,
    minTicks: 50,
    tolerance: { mode: "ulp", maxUlps: 4 },
  };
  const live = new Map([
    [REF_ENTRY, REF_DIGEST],
    [PORT_ENTRY, PORT_DIGEST],
  ]);
  const good = diffTrace(
    trace(60),
    trace(60),
    opts({ expectedMinTicks: 50, tolerance: { mode: "ulp", maxUlps: 2 } })
  );
  const reasons = (a: C.TraceSeamAuditReport) =>
    A.dedupe(A.map(a.refusals, (r) => r.reason));
  const reseal = (r: C.TraceDiffReceipt): C.TraceDiffReceipt =>
    C.sealTraceDiffReceipt(r);

  it("accepts a fresh, equivalent, sufficiently strict receipt", () => {
    const a = auditTraceSeamCoverage([req], [good], live);
    assert.isTrue(a.ok);
    assert.deepStrictEqual(a.passedSeams, ["controller-loop"]);
    assert.isTrue(
      Result.isSuccess(
        C.decodeTraceDiffReceipt(
          okOf(C.decodeTraceJson(C.encodeTraceJson(good)))
        )
      )
    );
  });

  it("refuses each anti-theater failure mode fail-closed", () => {
    const cases: ReadonlyArray<readonly [string, C.TraceSeamAuditReport]> = [
      ["empty-manifest", auditTraceSeamCoverage([], [good], live)],
      ["duplicate-seam", auditTraceSeamCoverage([req, req], [good], live)],
      ["missing-receipt", auditTraceSeamCoverage([req], [], live)],
      [
        "malformed-receipt",
        auditTraceSeamCoverage([req], [good, { bogus: true }], live),
      ],
      [
        "tampered-digest",
        auditTraceSeamCoverage([req], [{ ...good, ticksChecked: 999 }], live),
      ],
      [
        "inconsistent-receipt",
        auditTraceSeamCoverage(
          [req],
          [reseal({ ...good, ticksChecked: 1 })],
          live
        ),
      ],
      [
        "entrypoint-mismatch",
        auditTraceSeamCoverage(
          [req],
          [reseal({ ...good, portEntrypoint: "steppers/other.mjs" })],
          live
        ),
      ],
      [
        "unbound-entrypoint",
        auditTraceSeamCoverage(
          [req],
          [good],
          new Map([[REF_ENTRY, REF_DIGEST]])
        ),
      ],
      [
        "stale-reference-digest",
        auditTraceSeamCoverage(
          [req],
          [good],
          new Map([
            [REF_ENTRY, C.sha256Digest("edited")],
            [PORT_ENTRY, PORT_DIGEST],
          ])
        ),
      ],
      [
        "stale-port-digest",
        auditTraceSeamCoverage(
          [req],
          [good],
          new Map([
            [REF_ENTRY, REF_DIGEST],
            [PORT_ENTRY, C.sha256Digest("edited")],
          ])
        ),
      ],
      [
        "verdict-not-equivalent",
        auditTraceSeamCoverage(
          [req],
          [
            diffTrace(
              trace(60),
              replaceAt(trace(60), 3, (s) => withState(s, { score: 1e9 })),
              opts({ expectedMinTicks: 50 })
            ),
          ],
          live
        ),
      ],
      [
        "insufficient-ticks",
        auditTraceSeamCoverage(
          [req],
          [diffTrace(trace(20), trace(20), opts())],
          live
        ),
      ],
      [
        "tolerance-weakened",
        auditTraceSeamCoverage(
          [req],
          [
            diffTrace(
              trace(60),
              trace(60),
              opts({
                expectedMinTicks: 50,
                tolerance: { mode: "ulp", maxUlps: 5 },
              })
            ),
          ],
          live
        ),
      ],
    ];
    for (const [reason, a] of cases) {
      assert.isFalse(a.ok, reason);
      assert.isTrue(
        A.contains(reasons(a), reason),
        `${reason}: ${A.join(reasons(a), ",")}`
      );
      assert.deepStrictEqual(
        a.passedSeams,
        reason === "malformed-receipt" || reason === "duplicate-seam"
          ? ["controller-loop"]
          : []
      );
    }
  });

  it("refuses a tolerance weakened only through a field override", () => {
    const sneaky = diffTrace(
      trace(60),
      trace(60),
      opts({
        expectedMinTicks: 50,
        tolerance: {
          mode: "exact",
          fieldTolerances: { state: { mode: "abs", epsilon: 1e9 } },
        },
      })
    );
    const a = auditTraceSeamCoverage([req], [sneaky], live);
    assert.deepStrictEqual(reasons(a), ["tolerance-weakened"]);
  });

  it("orders tolerances by strictness and treats incomparable modes as weaker", () => {
    const ulp = (maxUlps: number, precision?: "f32") =>
      (precision === undefined
        ? { mode: "ulp", maxUlps }
        : { mode: "ulp", maxUlps, precision }) as C.TraceTolerance;
    const abs = (epsilon: number): C.TraceTolerance => ({
      mode: "abs",
      epsilon,
    });
    const exact: C.TraceTolerance = { mode: "exact" };
    const table: ReadonlyArray<
      readonly [C.TraceTolerance, C.TraceTolerance, boolean]
    > = [
      [exact, ulp(0), true],
      [ulp(0), exact, false],
      [ulp(2), ulp(4), true],
      [ulp(5), ulp(4), false],
      [ulp(1, "f32"), ulp(4), false],
      [ulp(1), ulp(4, "f32"), false],
      [abs(1e-6), abs(1e-3), true],
      [abs(1e-2), abs(1e-3), false],
      [abs(0), ulp(4), false],
      [
        exact,
        {
          mode: "abs",
          epsilon: 1,
          fieldTolerances: { "state.x": { mode: "exact" } },
        },
        true,
      ],
      [
        {
          mode: "abs",
          epsilon: 1e-3,
          fieldTolerances: { "state.x": { mode: "abs", epsilon: 2 } },
        },
        {
          mode: "abs",
          epsilon: 1,
          fieldTolerances: { "state.x": { mode: "abs", epsilon: 1 } },
        },
        false,
      ],
    ];
    for (const [cand, reqd, want] of table)
      assert.strictEqual(
        toleranceAtLeastAsStrict(cand, reqd),
        want,
        `${C.encodeTraceJson(cand)} vs ${C.encodeTraceJson(reqd)}`
      );
  });
});

describe("trace-diff command runner and CLI", () => {
  const roots: Array<string> = [];
  afterEach(() => {
    for (const r of roots.splice(0))
      fs.rmSync(r, { recursive: true, force: true });
  });
  const STEPPER = [
    "const args = process.argv.slice(2);",
    "const flipAt = Number(args[0] ?? -1);",
    "const n = Number(args[1] ?? 100);",
    "const seed = Number(process.env.PROOFSEAM_TRACE_SEED ?? 0);",
    "const out = [];",
    "for (let t = 0; t < n; t += 1) {",
    "  const yaw = t === flipAt ? -(0.1 + t / 7) : 0.1 + t / 7;",
    "  out.push(JSON.stringify({ tick: t, actions: [{ yaw: 0.25 * t }, { yaw: -0.5 }, { yaw }], state: { score: t * 10 + seed } }));",
    "}",
    "process.stdout.write(out.join('\\n') + '\\n');",
  ];
  const STEPPER_SRC = A.join(STEPPER, "\n");
  const dir = () => {
    const root = fs.realpathSync(fs.mkdtempSync(join(tmpdir(), "ps-trace-")));
    roots.push(root);
    fs.writeFileSync(join(root, "stepper.mjs"), STEPPER_SRC);
    fs.writeFileSync(join(root, "port.mjs"), STEPPER_SRC);
    return root;
  };
  const node = process.execPath;
  const cmd = (script: string, flip: number, n = 100) =>
    `${node} ${script} ${String(flip)} ${String(n)}`;
  const jsonl = (steps: ReadonlyArray<unknown>) =>
    `${A.join(
      A.map(steps, (s) => C.encodeTraceJson(s)),
      "\n"
    )}\n`;
  const cli = (av: ReadonlyArray<string>) => E.runPromiseExit(runCli(av));

  it("splits commands without a shell and rejects unterminated quotes", () => {
    assert.deepStrictEqual(okOf(splitCommand(`run "a b" 'c $d' e\\ f ""`)), [
      "run",
      "a b",
      "c $d",
      "e f",
      "",
    ]);
    assert.isTrue(Result.isFailure(splitCommand(`run "oops`)));
    assert.isTrue(Result.isFailure(splitCommand("   ")));
  });

  it.effect("runs dual steppers and binds entrypoint digests", () =>
    E.gen(function* () {
      const root = dir();
      const out = yield* runTraceDiffCommands({
        seamId: "cmd-seam",
        cwd: root,
        reference: { command: cmd("stepper.mjs", -1), entry: "stepper.mjs" },
        port: { command: cmd("port.mjs", 47), entry: "port.mjs" },
        seed: 3,
      });
      const d = out.receipt.firstDivergence;
      assert.strictEqual(d?.tick, 47);
      assert.strictEqual(d?.fieldPath, "actions[2].yaw");
      assert.strictEqual(
        out.receipt.referenceDigest,
        C.sha256Digest(STEPPER_SRC)
      );
      assert.strictEqual(out.receipt.seed, 3);
      const fails = yield* E.exit(
        runTraceDiffCommands({
          seamId: "cmd-seam",
          cwd: root,
          reference: { command: `${node} -e process.exit(3)` },
          port: { command: cmd("port.mjs", -1) },
        })
      );
      assert.isTrue(Exit.isFailure(fails));
    })
  );

  it("trace-diff CLI: file mode, receipts, vectors, JSON and Markdown with exit codes", async () => {
    const root = dir();
    fs.writeFileSync(join(root, "ref.jsonl"), jsonl(trace(80)));
    fs.writeFileSync(
      join(root, "port.jsonl"),
      jsonl(
        replaceAt(trace(80), 47, (s) => ({
          ...s,
          actions: replaceAt(s.actions, 2, (a) => ({ yaw: -a.yaw })),
        }))
      )
    );
    const ok = await cli([
      "trace-diff",
      "--cwd",
      root,
      "--ref-trace",
      "ref.jsonl",
      "--port-trace",
      "ref.jsonl",
      "--json",
      "--min-ticks",
      "80",
    ]);
    const okRun = exitValue(ok);
    assert.strictEqual(okRun.exitCode, 0);
    assert.strictEqual(okRun.traceDiff?.verdict, "equivalent");
    const bad = await cli([
      "trace-diff",
      "--cwd",
      root,
      "--seam",
      "loop",
      "--ref-trace",
      "ref.jsonl",
      "--port-trace",
      "port.jsonl",
      "--ref-entry",
      "stepper.mjs",
      "--port-entry",
      "port.mjs",
      "--tolerance",
      "ulp:2",
      "--min-ticks",
      "10",
      "--out-receipt",
      "out/receipt.json",
      "--out-vector",
      "out/vector.json",
      "--markdown",
    ]);
    const badRun = exitValue(bad);
    assert.strictEqual(badRun.exitCode, 1);
    assert.isTrue(Str.includes("`DIVERGED`")(badRun.output));
    assert.isTrue(Str.includes("`actions[2].yaw`")(badRun.output));
    assert.isTrue(Str.includes("tick `47`")(badRun.output));
    const written = okOf(
      C.decodeTraceJson(fs.readFileSync(join(root, "out/receipt.json"), "utf8"))
    );
    const receipt = okOf(C.decodeTraceDiffReceipt(written));
    assert.strictEqual(
      receipt.receiptDigest,
      C.computeTraceDiffReceiptDigest(receipt)
    );
    assert.strictEqual(receipt.portEntrypoint, "port.mjs");
    const vec = S.decodeUnknownSync(C.TraceFailingVector)(
      okOf(
        C.decodeTraceJson(
          fs.readFileSync(join(root, "out/vector.json"), "utf8")
        )
      )
    );
    assert.strictEqual(vec.receiptDigest, receipt.receiptDigest);
    assert.strictEqual(vec.divergence.fieldPath, "actions[2].yaw");
    assert.strictEqual(vec.referenceSteps.at(-1)?.tick, 47);
    assert.strictEqual(vec.portSteps.at(-1)?.tick, 47);
    assert.strictEqual(formatTraceDiffMarkdown(receipt), badRun.output);
    const manifest = {
      schemaVersion: C.TRACE_SEAMS_SCHEMA_VERSION,
      seams: [
        {
          seamId: "loop",
          referenceEntrypoint: "stepper.mjs",
          portEntrypoint: "port.mjs",
          minTicks: 10,
          tolerance: { mode: "ulp", maxUlps: 2 },
        },
      ],
    };
    fs.writeFileSync(join(root, "seams.json"), C.encodeTraceJson(manifest));
    const audit = await cli([
      "trace-audit",
      "--cwd",
      root,
      "--manifest",
      "seams.json",
      "out/receipt.json",
      "--json",
    ]);
    const auditRun = exitValue(audit);
    assert.strictEqual(auditRun.exitCode, 1);
    assert.deepStrictEqual(
      A.map(auditRun.traceAudit?.refusals ?? [], (r) => r.reason),
      ["verdict-not-equivalent"]
    );
  });

  it("trace-diff CLI rejects bad usage", async () => {
    for (const av of [
      ["trace-diff", "--ref-trace", "a"],
      ["trace-diff", "--ref-trace", "a", "--ref-cmd", "b", "--port-trace", "c"],
      [
        "trace-diff",
        "--ref-trace",
        "a",
        "--port-trace",
        "b",
        "--tolerance",
        "ulp:-1",
      ],
      [
        "trace-diff",
        "--ref-trace",
        "a",
        "--port-trace",
        "b",
        "--tolerance",
        "abs:1",
        "--float32",
      ],
      [
        "trace-diff",
        "--ref-trace",
        "a",
        "--port-trace",
        "b",
        "--min-ticks",
        "0",
      ],
      [
        "trace-diff",
        "--ref-trace",
        "a",
        "--port-trace",
        "b",
        "--json",
        "--markdown",
      ],
      ["trace-audit"],
    ]) {
      const exit = await cli(av);
      assert.isTrue(Exit.isFailure(exit), A.join(av, " "));
    }
  });
});
