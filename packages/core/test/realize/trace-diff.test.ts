import * as fs from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";

import { afterEach, assert, describe, expect, it } from "@effect/vitest";
import * as C from "@proofseam/core/contract";
import {
  auditTraceSeamCoverage,
  bisectTrace,
  compareTraceNumbers,
  diffTrace,
  diffTraceDetailed,
  diffTraceJsonl,
  formatTraceDiffMarkdown,
  parseTraceJsonl,
  runTraceDiffCommands,
  splitCommand,
  toleranceAtLeastAsStrict,
  ulpDistance,
} from "@proofseam/core/realize";
import { runCli } from "@proofseam/core/realize/cli";
import * as A from "effect/Array";
import * as E from "effect/Effect";
import * as Exit from "effect/Exit";
import * as Result from "effect/Result";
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

const replaceAt = <X>(xs: ReadonlyArray<X>, i: number, f: (x: X) => X) =>
  A.map(xs, (x, k) => (k === i ? f(x) : x));

const roots: Array<string> = [];
afterEach(() => {
  for (const root of roots.splice(0))
    fs.rmSync(root, { recursive: true, force: true });
});

const dir = () => {
  const root = fs.realpathSync(fs.mkdtempSync(join(tmpdir(), "ps-trace-")));
  roots.push(root);
  return root;
};

const STEPPER = A.join(
  [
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
  ],
  "\n"
);

const jsonl = (steps: ReadonlyArray<unknown>) =>
  `${A.join(
    A.map(steps, (s) => C.encodeTraceJson(s)),
    "\n"
  )}\n`;

const exitValue = <X, Err>(x: Exit.Exit<X, Err>): X =>
  Exit.match(x, {
    onFailure: (cause) => assert.fail(String(cause)),
    onSuccess: (v) => v,
  });

describe("trace diff numeric comparison and tolerances", () => {
  it("compares exact, abs, ulp, f32, and per-field overrides", () => {
    expect(compareTraceNumbers(0, -0, { mode: "exact" }).equal).toBe(false);
    expect(compareTraceNumbers(0, -0, { mode: "ulp", maxUlps: 0 }).equal).toBe(
      true
    );
    expect(compareTraceNumbers(Number.NaN, 1, { mode: "exact" }).equal).toBe(
      false
    );
    expect(
      compareTraceNumbers(Number.NaN, Number.NaN, { mode: "exact" }).equal
    ).toBe(true);
    expect(ulpDistance(1, 1.0000000000000002, "f64")).toBe(1n);
    expect(ulpDistance(1, 1.0000001192092896, "f32")).toBe(1n);
    expect(
      compareTraceNumbers(1, 1.0000001192092896, {
        mode: "ulp",
        maxUlps: 0,
        precision: "f32",
      }).equal
    ).toBe(false);
    expect(
      compareTraceNumbers(1.0000001192092896, 1, {
        mode: "ulp",
        maxUlps: 1,
        precision: "f32",
      }).equal
    ).toBe(true);
    expect(
      compareTraceNumbers(1, 1.25, { mode: "abs", epsilon: 0.25 })
    ).toStrictEqual({
      equal: true,
      ulpDelta: compareTraceNumbers(1, 1.25, { mode: "exact" }).ulpDelta,
      absDelta: 0.25,
    });
    expect(
      toleranceAtLeastAsStrict({ mode: "exact" }, { mode: "ulp", maxUlps: 4 })
    ).toBe(true);
    expect(
      toleranceAtLeastAsStrict(
        { mode: "ulp", maxUlps: 8 },
        { mode: "ulp", maxUlps: 4 }
      )
    ).toBe(false);
    expect(
      toleranceAtLeastAsStrict(
        {
          mode: "ulp",
          maxUlps: 4,
          fieldTolerances: { a: { mode: "abs", epsilon: 1 } },
        },
        {
          mode: "ulp",
          maxUlps: 4,
          fieldTolerances: { a: { mode: "abs", epsilon: 0.5 } },
        }
      )
    ).toBe(false);
  });
});

describe("trace diff receipts and lockstep identifiers", () => {
  it("seals an equivalent receipt and isolates a divergence", () => {
    const good = diffTrace(
      trace(100),
      trace(100),
      opts({ expectedMinTicks: 100 })
    );
    expect(good.verdict).toBe("equivalent");
    expect(good.receiptDigest).toBe(C.computeTraceDiffReceiptDigest(good));
    expect(
      Result.isSuccess(
        C.decodeTraceDiffReceipt(
          okOf(C.decodeTraceJson(C.encodeTraceJson(good)))
        )
      )
    ).toBe(true);
    const badSteps = replaceAt(trace(100), 47, (s) => ({
      ...s,
      actions: replaceAt(s.actions, 2, (a) => ({ yaw: -a.yaw })),
    }));
    const bad = diffTrace(trace(100), badSteps, opts());
    expect(bad.verdict).toBe("diverged");
    expect(bad.firstDivergence?.tick).toBe(47);
    const nonVacuous = diffTrace(
      trace(100),
      trace(100),
      opts({ expectedMinTicks: 100, negativeControl: badSteps })
    );
    expect(nonVacuous.verdict).toBe("equivalent");
    const vacuous = diffTrace(
      trace(100),
      trace(100),
      opts({ expectedMinTicks: 100, negativeControl: trace(100) })
    );
    expect(vacuous.verdict).toBe("VACUOUS_CHECK");
    expect(C.traceDiffReceiptProblems(vacuous)).toStrictEqual([]);
    expect(bad.firstDivergence?.fieldPath).toBe("actions[2].yaw");
    expect(bad.minimalPrefix).toHaveLength(48);
    const nested = diffTrace(
      trace(3),
      replaceAt(trace(3), 1, (s) => ({
        ...s,
        state: { ...s.state, score: s.state.score + 1 },
      })),
      opts()
    );
    expect(nested.firstDivergence?.fieldPath).toBe("state.score");
    const md = formatTraceDiffMarkdown(bad);
    expect(md).toContain("DIVERGED");
    expect(md).toContain("actions[2].yaw");
    expect(md).toContain(bad.receiptDigest);
  });

  it("fails closed on length, alignment, schema, tick order, and maxTicks", () => {
    const short = diffTrace(trace(5), trace(4), opts());
    expect(short.verdict).toBe("incomplete");
    expect(short.firstDivergence?.phase).toBe("length");
    const misaligned = diffTrace(
      trace(3),
      [trace(3)[0], { ...trace(3)[1], tick: 2 }],
      opts()
    );
    expect(misaligned.firstDivergence?.phase).toBe("tick-order");
    const repeated = diffTrace(
      [trace(2)[0], trace(2)[0]],
      [trace(2)[0], trace(2)[0]],
      opts()
    );
    expect(repeated.firstDivergence?.message).toContain("strictly increasing");
    const firstStep = trace(1)[0] ?? assert.fail("missing trace step");
    const unknown = diffTrace(
      [{ ...firstStep, extra: true }],
      trace(1),
      opts()
    );
    expect(unknown.firstDivergence?.phase).toBe("schema");
    const capped = diffTrace(
      trace(20),
      trace(20),
      opts({ maxTicks: 5, expectedMinTicks: 5 })
    );
    expect(capped.verdict).toBe("equivalent");
    expect(capped.ticksChecked).toBe(5);
    const tooShort = diffTrace(
      trace(5),
      trace(5),
      opts({ expectedMinTicks: 6 })
    );
    expect(tooShort.verdict).toBe("incomplete");
  });

  it("parses strict JSONL, rejects unsafe integers, and bisects steppers", async () => {
    expect(
      okOf(parseTraceJsonl(`${C.encodeTraceJson(trace(1)[0])}\r\n`))
    ).toHaveLength(1);
    expect(Result.isFailure(parseTraceJsonl("\n"))).toBe(true);
    expect(Result.isFailure(parseTraceJsonl('{"tick":1.5}'))).toBe(false);
    expect(Result.isFailure(parseTraceJsonl('{"tick":9007199254740993}'))).toBe(
      true
    );
    expect(Result.isFailure(parseTraceJsonl("[]"))).toBe(true);
    expect(okOf(splitCommand(`run "a b" 'c $d' e\\ f ""`))).toStrictEqual([
      "run",
      "a b",
      "c $d",
      "e f",
      "",
    ]);
    expect(Result.isFailure(splitCommand('run "oops'))).toBe(true);
    const closed: Array<string> = [];
    const source = function* (steps: ReadonlyArray<Step>, label: string) {
      try {
        for (const s of steps) yield s;
      } finally {
        closed.push(label);
      }
    };
    const out = await E.runPromise(
      bisectTrace(
        source(trace(10), "ref"),
        source(
          replaceAt(trace(10), 4, (s) => ({
            ...s,
            actions: replaceAt(s.actions, 0, (a) => ({ yaw: a.yaw + 1 })),
          })),
          "port"
        ),
        opts()
      )
    );
    expect(out.receipt.firstDivergence?.tick).toBe(4);
    expect(closed.sort()).toStrictEqual(["port", "ref"]);
    const failing = await E.runPromiseExit(
      bisectTrace(
        (function* () {
          yield trace(1)[0];
          throw new Error("boom");
        })(),
        trace(2),
        opts()
      )
    );
    assert.isTrue(Exit.isFailure(failing));
  });

  it("runs commands and trace-diff/trace-audit through the CLI", async () => {
    const root = dir();
    fs.writeFileSync(join(root, "stepper.mjs"), STEPPER);
    fs.writeFileSync(join(root, "ref.jsonl"), jsonl(trace(80)));
    const portSteps = replaceAt(trace(80), 47, (s) => ({
      ...s,
      actions: replaceAt(s.actions, 2, (a) => ({ yaw: -a.yaw })),
    }));
    fs.writeFileSync(join(root, "port.jsonl"), jsonl(portSteps));
    const cmd = (script: string, flip: number) =>
      `${process.execPath} ${script} ${String(flip)} 100`;
    const run = await E.runPromise(
      runTraceDiffCommands({
        seamId: "cmd-seam",
        cwd: root,
        reference: { command: cmd("stepper.mjs", -1), entry: "stepper.mjs" },
        port: { command: cmd("stepper.mjs", 47), entry: "stepper.mjs" },
        seed: 3,
      })
    );
    expect(run.receipt.firstDivergence?.tick).toBe(47);
    expect(run.receipt.seed).toBe(3);
    const cli = (av: ReadonlyArray<string>) => E.runPromiseExit(runCli(av));
    const okRun = await cli([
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
    const okValue = exitValue(okRun);
    expect(okValue.exitCode).toBe(0);
    expect(okValue.traceDiff?.verdict).toBe("equivalent");
    const badRun = await cli([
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
      "stepper.mjs",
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
    const badValue = exitValue(badRun);
    expect(badValue.exitCode).toBe(1);
    expect(Str.includes("`DIVERGED`")(badValue.output)).toBe(true);
    expect(Str.includes("`actions[2].yaw`")(badValue.output)).toBe(true);
    const negRun = (file: string) =>
      cli([
        "trace-diff",
        "--cwd",
        root,
        "--ref-trace",
        "ref.jsonl",
        "--port-trace",
        "ref.jsonl",
        "--negative-control-trace",
        file,
        "--min-ticks",
        "80",
        "--json",
      ]);
    const negOk = exitValue(await negRun("port.jsonl"));
    expect(negOk.exitCode).toBe(0);
    expect(negOk.traceDiff?.verdict).toBe("equivalent");
    const negBad = exitValue(await negRun("ref.jsonl"));
    expect(negBad.exitCode).toBe(1);
    expect(negBad.traceDiff?.verdict).toBe("VACUOUS_CHECK");
    expect(Str.includes("VACUOUS_CHECK")(negBad.output)).toBe(true);
    const receipt = okOf(
      C.decodeTraceDiffReceipt(
        okOf(
          C.decodeTraceJson(
            fs.readFileSync(join(root, "out/receipt.json"), "utf8")
          )
        )
      )
    );
    expect(receipt.receiptDigest).toBe(
      C.computeTraceDiffReceiptDigest(receipt)
    );
    const vec = okOf(
      C.decodeTraceJson(fs.readFileSync(join(root, "out/vector.json"), "utf8"))
    );
    expect(JSON.stringify(vec)).toContain("actions[2].yaw");
    fs.writeFileSync(
      join(root, "seams.json"),
      C.encodeTraceJson({
        schemaVersion: C.TRACE_SEAMS_SCHEMA_VERSION,
        seams: [
          {
            seamId: "loop",
            referenceEntrypoint: "stepper.mjs",
            portEntrypoint: "stepper.mjs",
            minTicks: 10,
            tolerance: { mode: "ulp", maxUlps: 2 },
          },
        ],
      })
    );
    const auditRun = await cli([
      "trace-audit",
      "--cwd",
      root,
      "--manifest",
      "seams.json",
      "out/receipt.json",
      "--json",
    ]);
    const auditValue = exitValue(auditRun);
    expect(auditValue.exitCode).toBe(1);
    expect(
      A.map(auditValue.traceAudit?.refusals ?? [], (r) => r.reason)
    ).toStrictEqual(["verdict-not-equivalent"]);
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
        "--min-ticks",
        "0",
      ],
      ["trace-audit"],
    ]) {
      assert.isTrue(Exit.isFailure(await cli(av)));
    }
  });
});

describe("trace diff state localization", () => {
  const stateSteps = (state: Record<string, unknown>) => [{ tick: 0, state }];

  it("localizes nested object value mismatches to minimal leaf paths", () => {
    const out = diffTraceDetailed(
      stateSteps({
        balance: 10,
        orders: [
          { id: 1, status: "open" },
          { id: 2, status: "open" },
        ],
      }),
      stateSteps({
        balance: 10,
        orders: [
          { id: 1, status: "open" },
          { id: 2, status: "shipped" },
        ],
      }),
      opts()
    );
    expect(out.receipt.firstDivergence?.fieldPath).toBe(
      "state.orders[1].status"
    );
    const loc = out.vector?.stateLocalization;
    expect(loc?.tick).toBe(0);
    expect(loc?.paths).toStrictEqual(["orders[1].status"]);
    expect(loc?.fields[0]).toMatchObject({
      path: "orders[1].status",
      fieldPath: "state.orders[1].status",
      kind: "value",
      refValue: "open",
      portValue: "shipped",
    });
  });

  it("reports value mismatches before array length mismatches", () => {
    const out = diffTraceDetailed(
      stateSteps({ aItems: [1, 2, 3], flag: true, score: 1, extra: [1] }),
      stateSteps({ aItems: [1, 2], flag: false, score: 2, extra: [1, 2] }),
      opts()
    );
    const loc = out.vector?.stateLocalization;
    expect(loc?.paths).toStrictEqual([
      "flag",
      "score",
      "aItems.length",
      "extra.length",
    ]);
    expect(A.map(loc?.fields ?? [], (f) => f.kind)).toStrictEqual([
      "value",
      "value",
      "length",
      "length",
    ]);
    expect(loc?.fields[2]).toMatchObject({
      path: "aItems.length",
      fieldPath: "state.aItems.length",
      kind: "length",
      message: "array length differs: reference 3, port 2",
      refValue: 3,
      portValue: 2,
    });
    expect(out.receipt.firstDivergence?.fieldPath).toBe("state.flag");
  });

  it("localizes missing keys and records the preceding action", () => {
    const refSteps = trace(4);
    const divergent = refSteps[3] ?? assert.fail("missing trace step");
    const ref = replaceAt(refSteps, 3, (s) => ({
      ...s,
      state: { ...s.state, score: 1, z: 2 },
    }));
    const port = replaceAt(refSteps, 3, (s) => ({
      ...s,
      state: { ...s.state, score: 1 },
    }));
    const out = diffTraceDetailed(ref, port, opts());
    expect(out.vector?.divergence.phase).toBe("state");
    expect(out.vector?.divergence.fieldPath).toBe("state.z");
    const loc = out.vector?.stateLocalization;
    expect(loc?.paths).toStrictEqual(["z"]);
    expect(loc?.fields[0]).toMatchObject({ fieldPath: "state.z", refValue: 2 });
    expect(loc?.precedingAction).toStrictEqual({
      tick: 3,
      index: 2,
      value: divergent.actions[2],
    });
  });

  it("reports no divergence or localization for identical states", () => {
    const out = diffTraceDetailed(
      trace(3),
      trace(3),
      opts({ expectedMinTicks: 3 })
    );
    expect(out.receipt.verdict).toBe("equivalent");
    expect(out.vector).toBeNull();
    const line = '{"tick":0,"state":{"nested":{"items":[1,2]}}}\n';
    const json = okOf(diffTraceJsonl(line, line, opts()));
    expect(json.receipt.verdict).toBe("equivalent");
    expect(json.vector).toBeNull();
  });

  it("writes localized paths and action into failing vector JSON", async () => {
    const root = dir();
    const refSteps = [
      { tick: 0, actions: [{ op: "buy" }], state: { balance: 10 } },
      {
        tick: 1,
        actions: [{ op: "hold" }],
        state: { balance: 10, orders: [{ status: "open" }] },
      },
    ];
    const portSteps = [
      refSteps[0],
      {
        tick: 1,
        actions: [{ op: "hold" }],
        state: {
          balance: 9,
          orders: [{ status: "shipped" }, { status: "open" }],
        },
      },
    ];
    fs.writeFileSync(join(root, "ref.jsonl"), jsonl(refSteps));
    fs.writeFileSync(join(root, "port.jsonl"), jsonl(portSteps));
    const run = exitValue(
      await E.runPromiseExit(
        runCli([
          "trace-diff",
          "--cwd",
          root,
          "--seam",
          "state-seam",
          "--ref-trace",
          "ref.jsonl",
          "--port-trace",
          "port.jsonl",
          "--out-receipt",
          "receipt.json",
          "--out-vector",
          "vector.json",
        ])
      )
    );
    expect(run.exitCode).toBe(1);
    const receipt = okOf(
      C.decodeTraceDiffReceipt(
        okOf(
          C.decodeTraceJson(fs.readFileSync(join(root, "receipt.json"), "utf8"))
        )
      )
    );
    expect(receipt.firstDivergence?.fieldPath).toBe("state.balance");
    expect(receipt.receiptDigest).toBe(
      C.computeTraceDiffReceiptDigest(receipt)
    );
    const vector = okOf(
      C.decodeTraceJson(fs.readFileSync(join(root, "vector.json"), "utf8"))
    );
    expect(vector).toMatchObject({
      schemaVersion: C.TRACE_VECTOR_SCHEMA_VERSION,
      seamId: "state-seam",
      receiptDigest: receipt.receiptDigest,
      divergence: { phase: "state", fieldPath: "state.balance" },
      stateLocalization: {
        tick: 1,
        paths: ["balance", "orders[0].status", "orders.length"],
        precedingAction: { tick: 1, index: 0, value: { op: "hold" } },
      },
    });
    const encoded = C.encodeTraceJson(vector);
    expect(encoded).toContain('"referenceSteps"');
    expect(encoded).toContain('"portSteps"');
  });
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

  it("accepts a fresh strict receipt and refuses each failure mode", () => {
    const ok = auditTraceSeamCoverage([req], [good], live);
    expect(ok.ok).toBe(true);
    expect(ok.passedSeams).toStrictEqual(["controller-loop"]);
    const reseal = (r: C.TraceDiffReceipt): C.TraceDiffReceipt =>
      C.sealTraceDiffReceipt(r);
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
            [REF_ENTRY, C.sha256Digest("x")],
            [PORT_ENTRY, PORT_DIGEST],
          ])
        ),
      ],
      [
        "verdict-not-equivalent",
        auditTraceSeamCoverage(
          [req],
          [diffTrace(trace(60), trace(40), opts())],
          live
        ),
      ],
      [
        "insufficient-ticks",
        auditTraceSeamCoverage([{ ...req, minTicks: 80 }], [good], live),
      ],
      [
        "tolerance-weakened",
        auditTraceSeamCoverage(
          [{ ...req, tolerance: { mode: "exact" } }],
          [good],
          live
        ),
      ],
    ];
    for (const [reason, report] of cases) {
      expect(report.ok, reason).toBe(false);
      expect(reasons(report), reason).toContain(reason);
    }
  });
});
