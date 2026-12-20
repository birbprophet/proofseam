import { assert, describe, it } from "@effect/vitest";
import * as C from "@proofseam/contract";
import {
  bisectTrace,
  compareTraceNumbers,
  diffTrace,
  diffTraceDetailed,
  diffTraceJsonl,
  formatTraceDiffMarkdown,
  parseTraceJsonl,
  ulpDistance,
} from "@proofseam/realize";
import * as A from "effect/Array";
import * as E from "effect/Effect";
import * as Exit from "effect/Exit";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import {
  okOf,
  opts,
  REF_DIGEST,
  type Step,
  stepAt,
  trace,
} from "./trace-diff-test-helpers.ts";

const withState = (s: Step, state: Partial<Step["state"]>): Step => ({
  ...s,
  state: { ...s.state, ...state },
});
const replaceAt = <X>(xs: ReadonlyArray<X>, i: number, f: (x: X) => X) =>
  A.map(xs, (x, k) => (k === i ? f(x) : x));

const nextUp64 = (x: number, steps = 1): number => {
  const v = new DataView(new ArrayBuffer(8));
  v.setFloat64(0, x);
  v.setBigInt64(0, v.getBigInt64(0) + BigInt(steps));
  return v.getFloat64(0);
};

const nextUp32 = (x: number): number => {
  const v = new DataView(new ArrayBuffer(4));
  v.setFloat32(0, x);
  v.setInt32(0, v.getInt32(0) + 1);
  return v.getFloat32(0);
};

const scalar = (vals: ReadonlyArray<number>) =>
  A.map(vals, (x, t) => ({ tick: t, state: { x } }));

const verdictOf = (
  ref: ReadonlyArray<number>,
  port: ReadonlyArray<number>,
  tolerance: C.TraceTolerance
) => diffTrace(scalar(ref), scalar(port), opts({ tolerance }));

const decodeRoundTrip = (r: C.TraceDiffReceipt) => {
  const revived = C.decodeTraceJson(C.encodeTraceJson(r));
  assert.isTrue(Result.isSuccess(revived));
  const decoded = C.decodeTraceDiffReceipt(okOf(revived));
  assert.isTrue(Result.isSuccess(decoded));
  return okOf(decoded);
};

describe("trace-diff numeric comparator", () => {
  it("exact mode distinguishes -0 from +0 while ulp mode treats them as 0 ULP apart", () => {
    const exact = verdictOf([1, 0], [1, -0], { mode: "exact" });
    assert.strictEqual(exact.verdict, "diverged");
    assert.strictEqual(exact.firstDivergence?.fieldPath, "state.x");
    assert.strictEqual(exact.firstDivergence?.tick, 1);
    assert.isTrue(Object.is(exact.firstDivergence?.portValue, -0));
    assert.strictEqual(
      verdictOf([1, 0], [1, -0], { mode: "ulp", maxUlps: 0 }).verdict,
      "equivalent"
    );
    assert.strictEqual(ulpDistance(0, -0, "f64"), 0n);
  });

  it("always flags NaN against a finite value and accepts NaN against NaN", () => {
    for (const tolerance of [
      { mode: "exact" },
      { mode: "ulp", maxUlps: 1_000_000 },
      { mode: "abs", epsilon: 1e300 },
    ] as const) {
      const r = verdictOf([0, Number.NaN], [0, 1], tolerance);
      assert.strictEqual(r.verdict, "diverged");
      assert.strictEqual(r.firstDivergence?.tick, 1);
      assert.strictEqual(
        verdictOf([Number.NaN], [Number.NaN], tolerance).verdict,
        "equivalent"
      );
    }
  });

  it("never treats an infinity as one ULP from the largest finite value", () => {
    const inf = Number.POSITIVE_INFINITY;
    assert.strictEqual(ulpDistance(Number.MAX_VALUE, inf, "f64"), 1n);
    const c = compareTraceNumbers(Number.MAX_VALUE, inf, {
      mode: "ulp",
      maxUlps: 4,
    });
    assert.isFalse(c.equal);
    assert.isFalse(
      compareTraceNumbers(inf, -inf, { mode: "abs", epsilon: 1e308 }).equal
    );
    assert.isTrue(compareTraceNumbers(inf, inf, { mode: "exact" }).equal);
  });

  it("measures f64 ULP distance as 0, 1 and 2 including across the zero boundary", () => {
    const x = 0.1;
    assert.strictEqual(
      verdictOf([x], [x], { mode: "ulp", maxUlps: 0 }).verdict,
      "equivalent"
    );
    const one = verdictOf([x], [nextUp64(x)], { mode: "ulp", maxUlps: 0 });
    assert.strictEqual(one.verdict, "diverged");
    assert.strictEqual(one.firstDivergence?.ulpDelta, 1);
    assert.strictEqual(
      verdictOf([x], [nextUp64(x)], { mode: "ulp", maxUlps: 1 }).verdict,
      "equivalent"
    );
    const two = verdictOf([x], [nextUp64(x, 2)], { mode: "ulp", maxUlps: 1 });
    assert.strictEqual(two.firstDivergence?.ulpDelta, 2);
    const tiny = Number.MIN_VALUE;
    assert.strictEqual(ulpDistance(tiny, -tiny, "f64"), 2n);
    assert.strictEqual(
      verdictOf([tiny], [-tiny], { mode: "ulp", maxUlps: 2 }).verdict,
      "equivalent"
    );
    assert.strictEqual(
      verdictOf([tiny], [-tiny], { mode: "ulp", maxUlps: 1 }).verdict,
      "diverged"
    );
  });

  it("measures f32 ULP distance after rounding both sides to binary32", () => {
    const up = nextUp32(1);
    const f32 = (maxUlps: number) =>
      ({ mode: "ulp", maxUlps, precision: "f32" }) as const;
    const r = verdictOf([1], [up], f32(0));
    assert.strictEqual(r.verdict, "diverged");
    assert.strictEqual(r.firstDivergence?.ulpDelta, 1);
    assert.strictEqual(verdictOf([1], [up], f32(1)).verdict, "equivalent");
    const below = 1 + 2 ** -40;
    assert.strictEqual(verdictOf([1], [below], f32(0)).verdict, "equivalent");
    assert.strictEqual(
      verdictOf([1], [below], { mode: "ulp", maxUlps: 0 }).verdict,
      "diverged"
    );
    assert.strictEqual(ulpDistance(-1e-45, 1e-45, "f32"), 2n);
  });

  it("applies abs epsilon and reports the absolute delta", () => {
    assert.strictEqual(
      verdictOf([1], [1.0005], { mode: "abs", epsilon: 1e-3 }).verdict,
      "equivalent"
    );
    const r = verdictOf([1], [1.0005], { mode: "abs", epsilon: 1e-4 });
    assert.strictEqual(r.verdict, "diverged");
    assert.closeTo(r.firstDivergence?.absDelta ?? 0, 5e-4, 1e-12);
  });

  it("scopes per-field tolerances to whole path segments with the longest prefix winning", () => {
    const ref = [{ tick: 0, state: { pos: [1, 2], position: 1, score: 3 } }];
    const nudge = (k: "pos" | "position" | "score") => [
      {
        tick: 0,
        state: {
          pos: k === "pos" ? [1, 2.0001] : [1, 2],
          position: k === "position" ? 1.0001 : 1,
          score: k === "score" ? 3.0001 : 3,
        },
      },
    ];
    const tolerance: C.TraceTolerance = {
      mode: "exact",
      fieldTolerances: {
        "state.pos": { mode: "abs", epsilon: 1e-3 },
        "state.pos[1]": { mode: "exact" },
      },
    };
    const run = (k: "pos" | "position" | "score") =>
      diffTrace(ref, nudge(k), opts({ tolerance }));
    assert.strictEqual(run("pos").firstDivergence?.fieldPath, "state.pos[1]");
    assert.strictEqual(
      run("position").firstDivergence?.fieldPath,
      "state.position"
    );
    const loose: C.TraceTolerance = {
      mode: "exact",
      fieldTolerances: { "state.pos": { mode: "abs", epsilon: 1e-3 } },
    };
    assert.strictEqual(
      diffTrace(ref, nudge("pos"), opts({ tolerance: loose })).verdict,
      "equivalent"
    );
    assert.strictEqual(
      diffTrace(ref, nudge("score"), opts({ tolerance: loose })).verdict,
      "diverged"
    );
  });
});

describe("trace-diff lockstep structural diff", () => {
  it("passes 100 identical ticks with a sealed, decodable receipt", () => {
    const r = diffTrace(
      trace(100),
      trace(100),
      opts({ expectedMinTicks: 100 })
    );
    assert.strictEqual(r.verdict, "equivalent");
    assert.strictEqual(r.ticksChecked, 100);
    assert.isNull(r.firstDivergence);
    assert.deepStrictEqual(r.minimalPrefix, []);
    assert.strictEqual(r.receiptDigest, C.computeTraceDiffReceiptDigest(r));
    assert.deepStrictEqual(C.traceDiffReceiptProblems(r), []);
    assert.strictEqual(decodeRoundTrip(r).receiptDigest, r.receiptDigest);
  });

  it("isolates an action sign flip at tick 47 before the state it corrupts", () => {
    const port = replaceAt(trace(200), 47, (s) => ({
      ...withState(s, { score: -1 }),
      actions: replaceAt(s.actions, 2, (a) => ({ yaw: -a.yaw })),
    }));
    const later = replaceAt(port, 48, (s) => withState(s, { score: -2 }));
    const { receipt, vector } = diffTraceDetailed(
      trace(200),
      later,
      opts({ prefixCap: 8 })
    );
    const d = receipt.firstDivergence;
    assert.strictEqual(receipt.verdict, "diverged");
    assert.strictEqual(d?.tick, 47);
    assert.strictEqual(d?.phase, "actions");
    assert.strictEqual(d?.fieldPath, "actions[2].yaw");
    assert.strictEqual(d?.refValue, stepAt(47).actions[2]?.yaw);
    assert.strictEqual(d?.portValue, -(stepAt(47).actions[2]?.yaw ?? 0));
    assert.strictEqual(d?.minimalPrefixLength, 48);
    assert.strictEqual(receipt.ticksChecked, 47);
    assert.strictEqual(receipt.minimalPrefix.length, 8);
    assert.strictEqual(receipt.minimalPrefix.at(-1)?.tick, 47);
    assert.strictEqual(receipt.minimalPrefix[0]?.tick, 40);
    assert.strictEqual(vector?.portSteps.at(-1)?.tick, 47);
    assert.strictEqual(vector?.receiptDigest, receipt.receiptDigest);
  });

  it("reports exact nested state and event paths with sorted keys", () => {
    const port = replaceAt(trace(30), 12, (s) =>
      withState(s, {
        entities: [{ pos: s.state.entities[0]?.pos ?? [], vel: [1, 99] }],
      })
    );
    const st = diffTrace(trace(30), port, opts());
    assert.strictEqual(st.firstDivergence?.phase, "state");
    assert.strictEqual(
      st.firstDivergence?.fieldPath,
      "state.entities[0].vel[1]"
    );
    const ev = replaceAt(trace(30), 20, (s) => ({
      ...s,
      events: [{ kind: "respawn", at: 20 }],
    }));
    const e = diffTrace(trace(30), ev, opts());
    assert.strictEqual(e.firstDivergence?.phase, "events");
    assert.strictEqual(e.firstDivergence?.fieldPath, "events[0].kind");
    const sorted = diffTrace(
      [{ tick: 0, state: { b: 1, a: 1, "odd key": 1 } }],
      [{ tick: 0, state: { b: 2, a: 2, "odd key": 2 } }],
      opts()
    );
    assert.strictEqual(sorted.firstDivergence?.fieldPath, "state.a");
    const odd = diffTrace(
      [{ tick: 0, state: { "odd key": 1 } }],
      [{ tick: 0, state: { "odd key": 2 } }],
      opts()
    );
    assert.strictEqual(odd.firstDivergence?.fieldPath, 'state["odd key"]');
    const missing = diffTrace(
      [{ tick: 0, state: { a: 1 } }],
      [{ tick: 0, state: {} }],
      opts()
    );
    assert.strictEqual(missing.firstDivergence?.fieldPath, "state.a");
    assert.isUndefined(missing.firstDivergence?.portValue);
  });

  it("fails closed on truncated, empty, short and mismatched-length traces", () => {
    const truncated = diffTrace(trace(100), trace(50), opts());
    assert.strictEqual(truncated.verdict, "incomplete");
    assert.strictEqual(truncated.firstDivergence?.phase, "length");
    assert.strictEqual(truncated.firstDivergence?.tick, 50);
    assert.strictEqual(truncated.ticksChecked, 50);
    const longer = diffTrace(trace(10), trace(11), opts());
    assert.strictEqual(longer.verdict, "incomplete");
    assert.strictEqual(longer.firstDivergence?.phase, "length");
    const empty = diffTrace([], [], opts());
    assert.strictEqual(empty.verdict, "incomplete");
    assert.strictEqual(empty.ticksChecked, 0);
    assert.isNull(empty.firstDivergence);
    const short = diffTrace(trace(5), trace(5), opts({ expectedMinTicks: 6 }));
    assert.strictEqual(short.verdict, "incomplete");
    for (const r of [truncated, longer, empty, short])
      assert.deepStrictEqual(C.traceDiffReceiptProblems(r), []);
  });

  it("caps comparison at maxTicks without reporting the tail as truncation", () => {
    const port = replaceAt(trace(40), 20, (s) => withState(s, { score: -1 }));
    const capped = diffTrace(trace(40), port, opts({ maxTicks: 10 }));
    assert.strictEqual(capped.verdict, "equivalent");
    assert.strictEqual(capped.ticksChecked, 10);
    const tooFew = diffTrace(
      trace(40),
      port,
      opts({ maxTicks: 10, expectedMinTicks: 11 })
    );
    assert.strictEqual(tooFew.verdict, "incomplete");
  });

  it("flags misaligned, repeated and malformed ticks", () => {
    const shifted = A.map(trace(5), (s) => ({ ...s, tick: s.tick + 1 }));
    const mis = diffTrace(trace(5), shifted, opts());
    assert.strictEqual(mis.firstDivergence?.phase, "tick-order");
    const repeat = [stepAt(0), stepAt(1), stepAt(1)];
    const rep = diffTrace(repeat, repeat, opts());
    assert.strictEqual(rep.firstDivergence?.phase, "tick-order");
    assert.strictEqual(rep.firstDivergence?.tick, 1);
    const bad = diffTrace(
      trace(3),
      [stepAt(0), { tick: 1 }, stepAt(2)],
      opts()
    );
    assert.strictEqual(bad.verdict, "diverged");
    assert.strictEqual(bad.firstDivergence?.phase, "schema");
    assert.strictEqual(bad.firstDivergence?.tick, 1);
  });
});

describe("trace-diff fail-closed inputs", () => {
  it("treats an unknown top-level step key as a schema divergence instead of ignoring it", () => {
    const r = diffTrace(
      [{ tick: 0, state: {}, action: [1] }],
      [{ tick: 0, state: {}, action: [2] }],
      opts()
    );
    assert.strictEqual(r.verdict, "diverged");
    assert.strictEqual(r.firstDivergence?.phase, "schema");
  });

  it("rejects integer literals that JSON would silently round past 2^53", () => {
    const big = '{"tick":0,"state":{"x":9007199254740993}}';
    const r = parseTraceJsonl(big);
    assert.isTrue(Result.isFailure(r));
    assert.isTrue(
      Result.isFailure(
        diffTraceJsonl(big, '{"tick":0,"state":{"x":9007199254740992}}', opts())
      )
    );
    const tagged = parseTraceJsonl(
      '{"tick":0,"state":{"x":{"$bigint":"9007199254740993"},"s":"9007199254740993","f":1e300}}'
    );
    assert.isTrue(Result.isSuccess(tagged));
    const a = '{"tick":0,"state":{"x":{"$bigint":"9007199254740993"}}}';
    const b = '{"tick":0,"state":{"x":{"$bigint":"9007199254740992"}}}';
    assert.strictEqual(
      okOf(diffTraceJsonl(a, b, opts())).receipt.firstDivergence?.fieldPath,
      "state.x"
    );
  });

  it("refuses distinct finite values that both overflow binary32", () => {
    const f32 = { mode: "ulp", maxUlps: 1_000, precision: "f32" } as const;
    assert.isFalse(compareTraceNumbers(1e39, 2e39, f32).equal);
    assert.isTrue(compareTraceNumbers(1e39, 1e39, f32).equal);
  });

  it("escapes trace-controlled strings in the Markdown summary", () => {
    const r = diffTrace(
      [{ tick: 0, state: { "a`b|c": "x|`y" } }],
      [{ tick: 0, state: { "a`b|c": "z" } }],
      opts({ seamId: "seam|`x" })
    );
    const md = formatTraceDiffMarkdown(r);
    const table = A.filter(Str.split("\n")(md), (l) => Str.startsWith("| ")(l));
    for (const row of table)
      assert.strictEqual(Str.split(/(?<!\\)\|/u)(row).length, 4, row);
    assert.isFalse(Str.includes("seam|`x")(md));
  });
});

describe("trace-diff receipts", () => {
  it("round-trips -0 and NaN divergences losslessly through JSON", () => {
    for (const [a, b] of [
      [0, -0],
      [1, Number.NaN],
    ] as const) {
      const r = verdictOf([a], [b], { mode: "exact" });
      const back = decodeRoundTrip(r);
      assert.isTrue(Object.is(back.firstDivergence?.portValue, b));
      assert.strictEqual(
        C.computeTraceDiffReceiptDigest(back),
        r.receiptDigest
      );
    }
  });

  it("detects tampering with any bound field", () => {
    const r = diffTrace(trace(20), trace(20), opts());
    const forged = [
      { ...r, ticksChecked: 1_000 },
      { ...r, portDigest: REF_DIGEST },
      { ...r, tolerance: { mode: "abs", epsilon: 1 } as const },
      { ...r, seamId: "other" },
    ];
    for (const f of forged)
      assert.notStrictEqual(
        C.computeTraceDiffReceiptDigest(f),
        r.receiptDigest
      );
  });
});

describe("trace-diff JSONL", () => {
  it("parses strict JSONL with tagged non-finite floats and CRLF endings", () => {
    const text =
      '{"tick":0,"state":{"x":{"$f64":"-0"},"y":{"$f64":"NaN"}}}\r\n{"tick":1,"state":{"x":{"$f32":"3f800001"}}}\n';
    const parsed = parseTraceJsonl(text);
    assert.isTrue(Result.isSuccess(parsed));
    const steps = okOf(parsed);
    assert.strictEqual(steps.length, 2);
    const r = diffTraceJsonl(text, text, opts());
    assert.strictEqual(okOf(r).receipt.verdict, "equivalent");
    const zero = diffTraceJsonl(
      '{"tick":0,"state":{"x":0}}',
      '{"tick":0,"state":{"x":-0}}',
      opts()
    );
    assert.strictEqual(
      okOf(zero).receipt.firstDivergence?.fieldPath,
      "state.x"
    );
  });

  it("rejects malformed lines, blank lines and non-object lines", () => {
    for (const bad of [
      '{"tick":0,"state":{}}\n{"tick":1,',
      '{"tick":0,"state":{}}\n\n{"tick":1,"state":{}}\n',
      "[1,2]\n",
      "NaN\n",
    ]) {
      const r = parseTraceJsonl(bad);
      assert.isTrue(Result.isFailure(r), bad);
      assert.isTrue(Result.isFailure(diffTraceJsonl(bad, bad, opts())));
    }
  });
});

describe("trace-diff lockstep bisector", () => {
  const counted = (n: number, mutate: (s: Step) => Step = (s) => s) => {
    const seen = { pulled: 0, closed: false };
    function* gen() {
      try {
        for (let t = 0; t < n; t += 1) {
          seen.pulled += 1;
          yield mutate(stepAt(t));
        }
      } finally {
        seen.closed = true;
      }
    }
    return { seen, gen };
  };

  it.effect("halts both steppers at the first divergence and closes them", () =>
    E.gen(function* () {
      const ref = counted(100_000);
      const port = counted(100_000, (s) =>
        s.tick === 5 ? withState(s, { score: 0.5 }) : s
      );
      const out = yield* bisectTrace(ref.gen(), port.gen(), opts());
      assert.strictEqual(out.receipt.firstDivergence?.tick, 5);
      assert.strictEqual(out.receipt.firstDivergence?.fieldPath, "state.score");
      assert.strictEqual(ref.seen.pulled, 6);
      assert.strictEqual(port.seen.pulled, 6);
      assert.isTrue(ref.seen.closed && port.seen.closed);
    })
  );

  it.effect(
    "drives async steppers to an equivalent verdict and agrees with diffTrace",
    () =>
      E.gen(function* () {
        async function* steps() {
          for (const s of trace(64)) {
            await Promise.resolve();
            yield s;
          }
        }
        const out = yield* bisectTrace(
          steps(),
          steps(),
          opts({ expectedMinTicks: 64 })
        );
        assert.strictEqual(out.receipt.verdict, "equivalent");
        assert.strictEqual(
          out.receipt.receiptDigest,
          diffTrace(trace(64), trace(64), opts({ expectedMinTicks: 64 }))
            .receiptDigest
        );
        const short = yield* bisectTrace(trace(64), trace(30), opts());
        assert.strictEqual(short.receipt.firstDivergence?.phase, "length");
      })
  );

  it.effect("surfaces a throwing stepper as a typed failure", () =>
    E.gen(function* () {
      function* boom() {
        yield stepAt(0);
        throw new Error("stepper crashed");
      }
      const exit = yield* E.exit(bisectTrace(trace(5), boom(), opts()));
      assert.isTrue(Exit.isFailure(exit));
    })
  );
});
