import { assert, it } from "@effect/vitest";
import { checkTape, exhaustive } from "@milkenjoyer/formal/mbt";
import { encodeTraceJson } from "@proofseam/core/contract";
import {
  compareDeclaredTrace,
  readTraceDeclarations,
} from "@proofseam/core/realize";
import * as A from "effect/Array";
import * as E from "effect/Effect";
import * as Rec from "effect/Record";
import * as R from "effect/Result";
import * as S from "effect/String";

const template = `[[trace-diff]]
name="sample"
reference=["ref"]
candidate=["port","two words"]
rows=3
timeout_ms=100
max_bytes=4096
fields=[
 {name="u",type="u64"},
 {name="i",type="i64"},
 {name="x",type="float",comparator="abs",epsilon=0.125},
 {name="y",type="float",comparator="rel",epsilon=0.125},
 {name="q",type="quaternion",comparator="angle",epsilon=0.125},
 {name="hit",type="boolean"}
]
must_hit=[{name="start",field="hit",value=true}]
`;
const config =
  template + 'faults=[{name="scale",tick=0,field="x",value=100}]\n';
const range = S.replace("rows=3", "rows={min=1,max=4}")(config);
type RowVal =
  | undefined
  | null
  | boolean
  | number
  | string
  | ReadonlyArray<RowVal>
  | { readonly [key: string]: RowVal };
const row = (tick: number, state: Record<string, RowVal> = {}) =>
  encodeTraceJson({
    tick,
    state: {
      u: "0",
      i: "0",
      x: 0,
      y: 1,
      q: [1, 0, 0, 0],
      hit: tick === 0,
      ...state,
    },
  }) + "\n";
const base = row(0) + row(1) + row(2);
const capture = (s: string) => ({
  stdout: new TextEncoder().encode(s),
  elapsedMs: 2,
  exitCode: 0,
  timedOut: false,
  truncated: false,
});
const run = (source: string, ref = base, port = ref) =>
  compareDeclaredTrace({
    name: "sample",
    source,
    reference: capture(ref),
    candidate: capture(port),
  });
const report = (r: ReturnType<typeof run>) => {
  if (R.isFailure(r)) assert.fail(r.failure.message);
  return r.success;
};
const cases = (scenarios: ReadonlyArray<string>, check: (s: string) => void) =>
  E.gen(function* () {
    const result = yield* exhaustive({
      axes: { scenario: scenarios },
      prop: ({ scenario }) => E.sync(() => check(scenario)),
    });
    assert.strictEqual(result._tag, "Passed", encodeTraceJson(result));
  });
it.live("trace declarations reject incomplete or ambiguous contracts", () =>
  cases(
    [
      config + config,
      S.replace(/must_hit=.*/u, "must_hit=[]")(config),
      S.replace(
        "value=true}",
        'value=true},{name="finish",field="hit",value=false}'
      )(S.replace("rows=3", "rows=1")(config)),
      config + "unknown=1",
      config + "rows=2",
      S.replace('["ref"]', '"ref"')(config),
      S.replace('["ref"]', "[]")(config),
      S.replace("must_hit", "missing")(config),
      S.replace(/must_hit=.*/u, "")(config),
      S.replace('name="i"', 'name="u"')(config),
      S.replace("rows=3", "rows={min=4,max=2}")(config),
      S.replace("rows=3", "rows=0")(config),
      S.replace("timeout_ms=100", "timeout_ms=0")(config),
      S.replace('type="i64"', 'type="i64",epsilon=0.1')(config),
      ...A.map(["-0.1", "inf", "nan", "1"], (v) =>
        S.replace('rel",epsilon=0.125', 'rel",epsilon=' + v)(config)
      ),
      S.replace('angle",epsilon=0.125', 'angle",epsilon=3.15')(config),
    ],
    (s) => {
      const result = readTraceDeclarations(s);
      assert.isTrue(R.isFailure(result), s);
      if (S.includes("must_hit=[]")(s) && R.isFailure(result)) {
        assert.strictEqual(result.failure.field, "must_hit");
        assert.include(result.failure.reason, '["must_hit"][0]');
      }
      const located = readTraceDeclarations(
        S.replace("timeout_ms=100", "timeout_ms=0")(config)
      );
      if (R.isFailure(located))
        assert.include(located.failure.message, "proofseam.toml:6:");
      if (R.isFailure(result))
        assert.include(result.failure.message, "proofseam.toml");
      assert.isTrue(
        R.isSuccess(
          readTraceDeclarations(config + S.replace("sample", "second")(config))
        )
      );
    }
  )
);

it.live(
  "trace integer domains agree with BigInt and localize generated mutations",
  () =>
    E.gen(function* () {
      const result = yield* checkTape({
        seed: 662,
        runs: 128,
        gen: (t) => [t.next(), t.next(), t.next(), t.next()] as const,
        prop: ([hi, lo, index, key]) =>
          E.sync(() => {
            const bits = (BigInt(hi >>> 0) << 32n) + BigInt(lo >>> 0);
            const tick = (index >>> 0) % 3;
            const field =
              (["u", "i", "x", "y", "q"] as const)[(key >>> 0) % 5] ?? "u";
            const stream = (mutate: boolean) =>
              A.join(
                A.map([0, 1, 2], (i) => {
                  const n = BigInt.asUintN(64, bits + BigInt(i));
                  const state = {
                    u: String(n),
                    i: String(BigInt.asIntN(64, n)),
                    x: i,
                    y: i + 1,
                    q: [1, 0, 0, 0],
                  };
                  const changes = {
                    u: String(n ^ 1n),
                    i: String(BigInt.asIntN(64, n) ^ 1n),
                    x: i + 1,
                    y: i + 2,
                    q: [0, 1, 0, 0],
                  };
                  return row(
                    i,
                    mutate && i === tick
                      ? { ...state, [field]: changes[field] }
                      : state
                  );
                }),
                ""
              );
            const ref = stream(false);
            const clean = report(run(config, ref));
            assert.strictEqual(clean.verdict, "equivalent");
            assert.strictEqual(clean.scope, "examples");
            assert.deepEqual(clean.witnesses, [
              { name: "start", reference: 0, candidate: 0 },
            ]);
            const diff = report(run(config, ref, stream(true)));
            assert.strictEqual(diff.verdict, "diverged");
            assert.strictEqual(diff.divergence?.tick, tick);
            assert.include(diff.divergence?.fieldPath ?? "", `state.${field}`);
          }),
      });
      assert.strictEqual(result._tag, "Passed", encodeTraceJson(result));
    })
);
it.live(
  "trace wire integers have canonical spelling and exact boundaries",
  () =>
    cases(
      [
        "0",
        "-1",
        "9007199254740991",
        "9007199254740992",
        "9007199254740993",
        "9223372036854775807",
        "9223372036854775808",
        "-9223372036854775808",
        "-9223372036854775809",
        "18446744073709551615",
        "18446744073709551616",
        "01",
        "+1",
        "-0",
        "1e3",
        "1.0",
        " 1",
      ],
      (s) => {
        for (const field of ["u", "i"]) {
          const n = R.try(() => BigInt(s));
          const valid =
            R.isSuccess(n) &&
            String(n.success) === s &&
            (field === "u"
              ? n.success >= 0n && n.success < 2n ** 64n
              : n.success >= -(2n ** 63n) && n.success < 2n ** 63n);
          assert.strictEqual(
            R.isSuccess(run(config, row(0, { [field]: s }) + row(1) + row(2))),
            valid,
            s
          );
          assert.isTrue(
            R.isFailure(
              run(config, S.replace(`"${field}":"0"`, `"${field}":${s}`)(base))
            )
          );
        }
      }
    )
);
it.live("trace tolerances match scalar and rotation boundary models", () =>
  cases(["x", "y", "q"], (field) => {
    for (const delta of [0, 0.125 - 1e-10, 0.125 + 1e-10]) {
      const v = new Map<string, unknown>([
        ["x", delta],
        ["y", 1 - delta],
        ["q", [-Math.cos(delta / 2), Math.sin(delta / 2), 0, 0]],
      ]).get(field);
      if (delta === 0)
        assert.isTrue(
          R.isFailure(
            run(
              config,
              row(0, { q: [-1, -Math.sin(delta / 2), 0, 0] }) + row(1) + row(2)
            )
          )
        );
      const diff = report(
        run(config, base, row(0, { [field]: v }) + row(1) + row(2))
      );
      assert.strictEqual(diff.verdict === "equivalent", delta <= 0.125);
      const stat = A.filter(diff.fields, (f) => f.name === field)[0];
      assert.strictEqual(stat?.epsilon, 0.125);
      assert.closeTo(Number(stat?.largest), delta, 1e-14);
    }
    for (const bad of ["-0", "1e999", "NaN", "Infinity", "null"])
      assert.isTrue(
        R.isFailure(run(config, S.replace('"x":0', `"x":${bad}`)(base)))
      );
    assert.isTrue(
      R.isFailure(
        run(config, row(0, { q: [1.001, 0, 0, 0] }) + row(1) + row(2))
      )
    );
  })
);
it.live("trace framing refuses every prefix and failed producer", () =>
  cases([config, range], (source) => {
    const text = source === config ? base : base + '{"end":3}\n';
    assert.strictEqual(report(run(source, text)).verdict, "equivalent");
    for (let i = 0; i < text.length; i += 1)
      assert.isTrue(R.isFailure(run(source, S.slice(0, i)(text))), String(i));
    assert.isTrue(R.isFailure(run(source, text + "partial")));
    assert.isTrue(R.isFailure(run(S.replace("4096", "20")(source), text)));
    const two = S.replace(
      "value=true}",
      'value=true},{name="small",field="x",value=0.1}'
    )(source);
    const early = S.replace('"x":0', '"x":0.1')(text);
    const late = S.replace(row(1), row(1, { x: 0.1 }))(text);
    assert.isTrue(R.isFailure(run(two, early, text)));
    assert.deepEqual(report(run(two, early, late)).witnesses[1], {
      name: "small",
      reference: 0,
      candidate: 1,
    });
    for (const bad of [
      row(1) + row(0) + row(2),
      row(0) + row(0) + row(2),
      row(0) + row(2),
      base + row(3),
      base + "\n",
      S.replace('"tick":0', '"tick":0,"tick":0')(base),
    ]) {
      assert.isTrue(
        R.isFailure(run(source, bad + (source === range ? '{"end":3}\n' : "")))
      );
    }
    for (const patch of [
      { exitCode: 1 },
      { timedOut: true },
      { truncated: true },
      { elapsedMs: 101 },
      { stdout: new Uint8Array([255, 10]) },
      { stdout: new Uint8Array(4097) },
    ]) {
      const good = capture(text);
      const bad = { ...good, ...patch };
      for (const [reference, candidate] of [
        [good, bad],
        [bad, good],
      ] as const)
        assert.isTrue(
          R.isFailure(
            compareDeclaredTrace({
              source,
              name: "sample",
              reference,
              candidate,
            })
          )
        );
    }
    const missed = S.replace('"hit":true', '"hit":false')(text);
    assert.isTrue(R.isFailure(run(source, missed, text)));
    assert.isTrue(R.isFailure(run(source, text, missed)));
  })
);
it.live(
  "trace controls require unique reached changes killed by their bound field",
  () =>
    cases(
      ["no-op", "duplicate", "unreached", "unbound", "undetected"],
      (reason) => {
        const fault = '{name="a",tick=0,field="x",value=1}';
        const invalid = new Map<string, string>(
          Rec.toEntries({
            "no-op": S.replace("value=1", "value=0")(fault),
            duplicate: fault + "," + S.replace('"a"', '"b"')(fault),
            unreached: S.replace("tick=0", "tick=3")(fault),
            unbound: S.replace('"x"', '"z"')(fault),
            undetected: S.replace("value=1", "value=0.01")(fault),
          })
        );
        const replay = (entry: string) =>
          run(
            S.replace(/faults=.*/u, `faults=[${entry}]`)(range),
            base + '{"end":3}\n'
          );
        assert.deepEqual(report(replay(fault)).killed, [
          { name: "a", tick: 0, field: "x", detectedAbsoluteDifference: 1 },
        ]);
        assert.deepEqual(
          report(
            replay(fault + ',{name="turn",tick=1,field="q",value=[0,1,0,0]}')
          ).killed,
          [
            { name: "a", tick: 0, field: "x", detectedAbsoluteDifference: 1 },
            { name: "turn", tick: 1, field: "q" },
          ]
        );
        const result = replay(invalid.get(reason) ?? "");
        assert.isTrue(R.isFailure(result));
        if (R.isFailure(result)) assert.include(result.failure.message, reason);
      }
    )
);

it.live("trace decisions agree with an independent numeric reference", () =>
  E.gen(function* () {
    const result = yield* checkTape({
      runs: 128,
      seed: 1662,
      gen: (t) => [t.next(), t.next(), t.next()] as const,
      prop: ([x, y, z]) =>
        E.sync(() => {
          const a = (1 + ((x >>> 0) % 1000)) / 64;
          const b = a + (((y >>> 0) % 257) - 128) / 512;
          const theta = ((z >>> 0) % 257) / 1024;
          const q = [Math.cos(theta / 2), Math.sin(theta / 2), 0, 0];
          const relative =
            Math.abs(a - b) <= 0.125 * Math.max(Math.abs(a), Math.abs(b));
          const absolute = Math.abs(a - b) <= 0.125;
          const rotation = 2 * Math.acos(Math.abs(q[0] ?? 0)) <= 0.125;
          const ref = row(0, { x: a, y: a }) + row(1) + row(2);
          const port = row(0, { x: b, y: b, q }) + row(1) + row(2);
          const diff = report(run(config, ref, port));
          assert.strictEqual(
            diff.verdict === "equivalent",
            absolute && relative && rotation
          );
        }),
    });
    assert.strictEqual(result._tag, "Passed", encodeTraceJson(result));
  })
);
