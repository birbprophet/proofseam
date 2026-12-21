import * as fs from "node:fs";
import { join } from "node:path";

import { assert, describe, expect, it } from "@effect/vitest";
import * as C from "@proofseam/core/contract";
import * as R from "@proofseam/core/realize";
import { runCli } from "@proofseam/core/realize/cli";
import * as A from "effect/Array";
import * as E from "effect/Effect";
import * as Exit from "effect/Exit";
import * as Res from "effect/Result";
import * as S from "effect/String";

import { withTempTreeAsync as tmp } from "./rust-crate-exec-test-helpers.ts";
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

const { auditTraceSeamCoverage: aud, compareTraceNumbers: cmp } = R;
const {
  diffTrace: dt,
  diffTraceDetailed: dd,
  toleranceAtLeastAsStrict: st,
} = R;
const eq = <X>(a: X, b: X, msg?: string) => expect(a, msg).toStrictEqual(b);
const is = (a: unknown, b: unknown) => expect(a).toBe(b);
const repAt = <X>(xs: ReadonlyArray<X>, i: number, f: (x: X) => X) =>
  A.map(xs, (x, k) => (k === i ? f(x) : x));
const jL = (xs: ReadonlyArray<unknown>) =>
  `${A.join(A.map(xs, C.encodeTraceJson), "\n")}\n`;
const rdJ = (p: string) => okOf(C.decodeTraceJson(fs.readFileSync(p, "utf8")));
const ev = <X, Err>(x: Exit.Exit<X, Err>): X =>
  Exit.match(x, {
    onFailure: (c) => assert.fail(String(c)),
    onSuccess: (v) => v,
  });
const cli = (av: ReadonlyArray<string>) => E.runPromiseExit(runCli(av));
const flip47 = (n: number) =>
  repAt(trace(n), 47, (s) => ({
    ...s,
    actions: repAt(s.actions, 2, (a) => ({ yaw: -a.yaw })),
  }));
const STEP = `const [f,n]=[Number(process.argv[2]??-1),Number(process.argv[3]??100)],seed=Number(process.env.PROOFSEAM_TRACE_SEED??0),out=[];for(let t=0;t<n;t+=1)out.push(JSON.stringify({tick:t,actions:[{yaw:.25*t},{yaw:-.5},{yaw:t===f?-(.1+t/7):.1+t/7}],state:{score:t*10+seed}}));process.stdout.write(out.join("\\n")+"\\n");`;

describe("trace diff numeric comparison and tolerances", () => {
  it("compares exact, abs, ulp, f32, and per-field overrides", () => {
    const f32 = 1.0000001192092896;
    const ex = { mode: "exact" } as const;
    const u = (maxUlps: number, precision?: "f32" | "f64") =>
      ({ mode: "ulp", maxUlps, ...(precision ? { precision } : {}) }) as const;
    for (const [a, b, t, ok] of [
      [0, -0, ex, false],
      [0, -0, u(0), true],
      [Number.NaN, 1, ex, false],
      [Number.NaN, Number.NaN, ex, true],
      [1, f32, u(0, "f32"), false],
      [f32, 1, u(1, "f32"), true],
    ] as const)
      is(cmp(a, b, t).equal, ok);
    expect(R.ulpDistance(1, 1.0000000000000002, "f64")).toBe(1n);
    expect(R.ulpDistance(1, f32, "f32")).toBe(1n);
    const abs = cmp(1, 1.25, { mode: "abs", epsilon: 0.25 });
    expect(abs).toStrictEqual({
      equal: true,
      ulpDelta: cmp(1, 1.25, ex).ulpDelta,
      absDelta: 0.25,
    });
    is(st(ex, u(4)), true);
    is(st(u(8), u(4)), false);
    const ov = (e: number) =>
      ({
        ...u(4),
        fieldTolerances: { a: { mode: "abs", epsilon: e } },
      }) as const;
    is(st(ov(1), ov(0.5)), false);
  });
});

describe("trace diff receipts and lockstep identifiers", () => {
  it("seals an equivalent receipt and isolates a divergence", () => {
    const good = dt(trace(100), trace(100), opts({ expectedMinTicks: 100 }));
    is(good.verdict, "equivalent");
    is(good.receiptDigest, C.computeTraceDiffReceiptDigest(good));
    const dec = C.decodeTraceDiffReceipt(
      okOf(C.decodeTraceJson(C.encodeTraceJson(good)))
    );
    is(Res.isSuccess(dec), true);
    const badSteps = flip47(100);
    const bad = dt(trace(100), badSteps, opts());
    eq(
      [
        bad.verdict,
        bad.firstDivergence?.tick,
        bad.firstDivergence?.fieldPath,
        bad.minimalPrefix.length,
      ],
      ["diverged", 47, "actions[2].yaw", 48]
    );
    const neg = (nc: unknown) =>
      dt(
        trace(100),
        trace(100),
        opts({ expectedMinTicks: 100, negativeControl: nc })
      );
    is(neg(badSteps).verdict, "equivalent");
    const vac = neg(trace(100));
    is(vac.verdict, "VACUOUS_CHECK");
    eq(C.traceDiffReceiptProblems(vac), []);
    const p1 = repAt(trace(3), 1, (s) => ({
      ...s,
      state: { ...s.state, score: s.state.score + 1 },
    }));
    is(dt(trace(3), p1, opts()).firstDivergence?.fieldPath, "state.score");
    const md = R.formatTraceDiffMarkdown(bad);
    for (const s of ["DIVERGED", "actions[2].yaw", bad.receiptDigest])
      expect(md).toContain(s);
  });

  it("fails closed on length, alignment, schema, tick order, and maxTicks", () => {
    const t0 = trace(1)[0] ?? assert.fail("missing trace step");
    const sh = dt(trace(5), trace(4), opts());
    eq([sh.verdict, sh.firstDivergence?.phase], ["incomplete", "length"]);
    const t3 = trace(3);
    is(
      dt(t3, [t3[0], { ...t3[1], tick: 2 }], opts()).firstDivergence?.phase,
      "tick-order"
    );
    const t2 = trace(2)[0];
    expect(dt([t2, t2], [t2, t2], opts()).firstDivergence?.message).toContain(
      "strictly increasing"
    );
    is(
      dt([{ ...t0, extra: true }], trace(1), opts()).firstDivergence?.phase,
      "schema"
    );
    const cap = dt(
      trace(20),
      trace(20),
      opts({ maxTicks: 5, expectedMinTicks: 5 })
    );
    eq([cap.verdict, cap.ticksChecked], ["equivalent", 5]);
    is(
      dt(trace(5), trace(5), opts({ expectedMinTicks: 6 })).verdict,
      "incomplete"
    );
  });

  it("parses strict JSONL, rejects unsafe integers, and bisects steppers", async () => {
    expect(
      okOf(R.parseTraceJsonl(`${C.encodeTraceJson(trace(1)[0])}\r\n`))
    ).toHaveLength(1);
    for (const [raw, fails] of [
      ["\n", true],
      ['{"tick":1.5}', false],
      ['{"tick":9007199254740993}', true],
      ["[]", true],
    ] as const)
      is(Res.isFailure(R.parseTraceJsonl(raw)), fails);
    eq(okOf(R.splitCommand(`run "a b" 'c $d' e\\ f ""`)), [
      "run",
      "a b",
      "c $d",
      "e f",
      "",
    ]);
    is(Res.isFailure(R.splitCommand('run "oops')), true);
    const closed: Array<string> = [];
    const src = function* (xs: ReadonlyArray<Step>, lbl: string) {
      try {
        for (const s of xs) yield s;
      } finally {
        closed.push(lbl);
      }
    };
    const p4 = repAt(trace(10), 4, (s) => ({
      ...s,
      actions: repAt(s.actions, 0, (a) => ({ yaw: a.yaw + 1 })),
    }));
    const out = await E.runPromise(
      R.bisectTrace(src(trace(10), "ref"), src(p4, "port"), opts())
    );
    eq(
      [out.receipt.firstDivergence?.tick, closed.sort()],
      [4, ["port", "ref"]]
    );
    const bad = await E.runPromiseExit(
      R.bisectTrace(
        (function* () {
          yield trace(1)[0];
          throw new Error("boom");
        })(),
        trace(2),
        opts()
      )
    );
    assert.isTrue(Exit.isFailure(bad));
  });

  it("runs commands and trace-diff/trace-audit through the CLI", () =>
    tmp({
      prefix: "ps-trace-",
      files: {
        "stepper.mjs": STEP,
        "ref.jsonl": jL(trace(80)),
        "port.jsonl": jL(flip47(80)),
      },
      fn: async (root) => {
        const cmd = (f: number) =>
          `${process.execPath} stepper.mjs ${String(f)} 100`;
        const run = await E.runPromise(
          R.runTraceDiffCommands({
            seamId: "cmd-seam",
            cwd: root,
            reference: { command: cmd(-1), entry: "stepper.mjs" },
            port: { command: cmd(47), entry: "stepper.mjs" },
            seed: 3,
          })
        );
        eq([run.receipt.firstDivergence?.tick, run.receipt.seed], [47, 3]);
        const okV = ev(
          await cli([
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
          ])
        );
        eq([okV.exitCode, okV.traceDiff?.verdict], [0, "equivalent"]);
        const badV = ev(
          await cli([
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
          ])
        );
        is(badV.exitCode, 1);
        for (const s of ["`DIVERGED`", "`actions[2].yaw`"])
          is(S.includes(s)(badV.output), true);
        const neg = (f: string) =>
          cli([
            "trace-diff",
            "--cwd",
            root,
            "--ref-trace",
            "ref.jsonl",
            "--port-trace",
            "ref.jsonl",
            "--negative-control-trace",
            f,
            "--min-ticks",
            "80",
            "--json",
          ]);
        const [nOk, nBad] = [
          ev(await neg("port.jsonl")),
          ev(await neg("ref.jsonl")),
        ];
        eq([nOk.exitCode, nOk.traceDiff?.verdict], [0, "equivalent"]);
        eq([nBad.exitCode, nBad.traceDiff?.verdict], [1, "VACUOUS_CHECK"]);
        is(S.includes("VACUOUS_CHECK")(nBad.output), true);
        const rec = okOf(
          C.decodeTraceDiffReceipt(rdJ(join(root, "out/receipt.json")))
        );
        is(rec.receiptDigest, C.computeTraceDiffReceiptDigest(rec));
        expect(JSON.stringify(rdJ(join(root, "out/vector.json")))).toContain(
          "actions[2].yaw"
        );
        const seams = {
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
        };
        fs.writeFileSync(join(root, "seams.json"), C.encodeTraceJson(seams));
        const a = ev(
          await cli([
            "trace-audit",
            "--cwd",
            root,
            "--manifest",
            "seams.json",
            "out/receipt.json",
            "--json",
          ])
        );
        eq(
          [a.exitCode, A.map(a.traceAudit?.refusals ?? [], (r) => r.reason)],
          [1, ["verdict-not-equivalent"]]
        );
        for (const av of [
          ["trace-diff", "--ref-trace", "a"],
          [
            "trace-diff",
            "--ref-trace",
            "a",
            "--ref-cmd",
            "b",
            "--port-trace",
            "c",
          ],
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
        ])
          assert.isTrue(Exit.isFailure(await cli(av)));
      },
    }));
});

describe("trace diff state localization", () => {
  const st0 = (state: Record<string, unknown>) => [{ tick: 0, state }];
  it("localizes nested object value mismatches to minimal leaf paths", () => {
    const out = dd(
      st0({
        balance: 10,
        orders: [
          { id: 1, status: "open" },
          { id: 2, status: "open" },
        ],
      }),
      st0({
        balance: 10,
        orders: [
          { id: 1, status: "open" },
          { id: 2, status: "shipped" },
        ],
      }),
      opts()
    );
    is(out.receipt.firstDivergence?.fieldPath, "state.orders[1].status");
    const loc = out.vector?.stateLocalization;
    eq([loc?.tick, loc?.paths], [0, ["orders[1].status"]]);
    expect(loc?.fields[0]).toMatchObject({
      path: "orders[1].status",
      fieldPath: "state.orders[1].status",
      kind: "value",
      refValue: "open",
      portValue: "shipped",
    });
  });

  it("reports value mismatches before array length mismatches", () => {
    const out = dd(
      st0({ aItems: [1, 2, 3], flag: true, score: 1, extra: [1] }),
      st0({ aItems: [1, 2], flag: false, score: 2, extra: [1, 2] }),
      opts()
    );
    const loc = out.vector?.stateLocalization;
    eq(loc?.paths, ["flag", "score", "aItems.length", "extra.length"]);
    eq(
      A.map(loc?.fields ?? [], (f) => f.kind),
      ["value", "value", "length", "length"]
    );
    expect(loc?.fields[2]).toMatchObject({
      path: "aItems.length",
      fieldPath: "state.aItems.length",
      kind: "length",
      message: "array length differs: reference 3, port 2",
      refValue: 3,
      portValue: 2,
    });
    is(out.receipt.firstDivergence?.fieldPath, "state.flag");
  });

  it("localizes missing keys and records the preceding action", () => {
    const base = trace(4);
    const out = dd(
      repAt(base, 3, (s) => ({ ...s, state: { ...s.state, score: 1, z: 2 } })),
      repAt(base, 3, (s) => ({ ...s, state: { ...s.state, score: 1 } })),
      opts()
    );
    const v = out.vector;
    eq(
      [
        v?.divergence.phase,
        v?.divergence.fieldPath,
        v?.stateLocalization?.paths,
      ],
      ["state", "state.z", ["z"]]
    );
    expect(v?.stateLocalization?.fields[0]).toMatchObject({
      fieldPath: "state.z",
      refValue: 2,
    });
    eq(v?.stateLocalization?.precedingAction, {
      tick: 3,
      index: 2,
      value: base[3]?.actions[2],
    });
  });

  it("reports no divergence or localization for identical states", () => {
    const out = dd(trace(3), trace(3), opts({ expectedMinTicks: 3 }));
    expect([out.receipt.verdict, out.vector]).toStrictEqual([
      "equivalent",
      null,
    ]);
    const ln = '{"tick":0,"state":{"nested":{"items":[1,2]}}}\n';
    const j = okOf(R.diffTraceJsonl(ln, ln, opts()));
    eq([j.receipt.verdict, j.vector], ["equivalent", null]);
  });

  it("writes localized paths and action into failing vector JSON", () => {
    const s0 = { tick: 0, actions: [{ op: "buy" }], state: { balance: 10 } };
    const ref = [
      s0,
      {
        tick: 1,
        actions: [{ op: "hold" }],
        state: { balance: 10, orders: [{ status: "open" }] },
      },
    ];
    const port = [
      s0,
      {
        tick: 1,
        actions: [{ op: "hold" }],
        state: {
          balance: 9,
          orders: [{ status: "shipped" }, { status: "open" }],
        },
      },
    ];
    return tmp({
      prefix: "ps-trace-loc-",
      files: { "ref.jsonl": jL(ref), "port.jsonl": jL(port) },
      fn: async (root) => {
        const r = ev(
          await cli([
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
        );
        is(r.exitCode, 1);
        const rec = okOf(
          C.decodeTraceDiffReceipt(rdJ(join(root, "receipt.json")))
        );
        eq(
          [rec.firstDivergence?.fieldPath, rec.receiptDigest],
          ["state.balance", C.computeTraceDiffReceiptDigest(rec)]
        );
        const vec = rdJ(join(root, "vector.json"));
        expect(vec).toMatchObject({
          schemaVersion: C.TRACE_VECTOR_SCHEMA_VERSION,
          seamId: "state-seam",
          receiptDigest: rec.receiptDigest,
          divergence: { phase: "state", fieldPath: "state.balance" },
          stateLocalization: {
            tick: 1,
            paths: ["balance", "orders[0].status", "orders.length"],
            precedingAction: { tick: 1, index: 0, value: { op: "hold" } },
          },
        });
        const enc = C.encodeTraceJson(vec);
        expect(enc).toContain('"referenceSteps"');
        expect(enc).toContain('"portSteps"');
      },
    });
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
  const good = dt(
    trace(60),
    trace(60),
    opts({ expectedMinTicks: 50, tolerance: { mode: "ulp", maxUlps: 2 } })
  );
  const rs = C.sealTraceDiffReceipt;

  it("accepts a fresh strict receipt and refuses each failure mode", () => {
    const ok = aud([req], [good], live);
    eq([ok.ok, ok.passedSeams], [true, ["controller-loop"]]);
    const cases: ReadonlyArray<readonly [string, C.TraceSeamAuditReport]> = [
      ["empty-manifest", aud([], [good], live)],
      ["duplicate-seam", aud([req, req], [good], live)],
      ["missing-receipt", aud([req], [], live)],
      ["malformed-receipt", aud([req], [good, { bogus: true }], live)],
      ["tampered-digest", aud([req], [{ ...good, ticksChecked: 999 }], live)],
      [
        "inconsistent-receipt",
        aud([req], [rs({ ...good, ticksChecked: 1 })], live),
      ],
      [
        "entrypoint-mismatch",
        aud(
          [req],
          [rs({ ...good, portEntrypoint: "steppers/other.mjs" })],
          live
        ),
      ],
      [
        "unbound-entrypoint",
        aud([req], [good], new Map([[REF_ENTRY, REF_DIGEST]])),
      ],
      [
        "stale-reference-digest",
        aud(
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
        aud([req], [dt(trace(60), trace(40), opts())], live),
      ],
      ["insufficient-ticks", aud([{ ...req, minTicks: 80 }], [good], live)],
      [
        "tolerance-weakened",
        aud([{ ...req, tolerance: { mode: "exact" } }], [good], live),
      ],
    ];
    for (const [reason, rep] of cases) {
      is(rep.ok, false);
      expect(A.dedupe(A.map(rep.refusals, (r) => r.reason)), reason).toContain(
        reason
      );
    }
  });
});
