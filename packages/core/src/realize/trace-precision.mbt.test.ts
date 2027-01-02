import { assert, it } from "@effect/vitest";
import { checkTape, exhaustive } from "@milkenjoyer/formal/mbt";
import { encodeTraceJson } from "@proofseam/core/contract";
import {
  compareDeclaredTrace,
  readTraceDeclarations,
  type TraceCapture,
} from "@proofseam/core/realize";
import * as A from "effect/Array";
import * as E from "effect/Effect";
import * as R from "effect/Result";
import * as S from "effect/String";
import * as Toml from "smol-toml";

import { readDeclaredFile, type Section } from "./declared-file.ts";

const source = (field = 'type="float"', rows = "1") => `[[trace-diff]]
name="t"
reference=["a"]
candidate=["b"]
rows=${rows}
timeout_ms=100
max_bytes=2000000
fields=[{name="h",type="boolean"},{name="x",${field}}]
must_hit=[{name="m",field="h",value=true}]
`;
const fault = (value: string) =>
  `faults=[{name="f",field="x",tick=0,value=${value}}]\n`;
const tolerance = (mode: string, epsilon: number, rows = "1") =>
  source(
    `type="${mode === "angle" ? "quaternion" : "float"}",comparator="${mode}",epsilon=${String(epsilon)}`,
    rows
  ) + (mode === "abs" ? fault("20000") : "");
const row = (x: unknown, tick = 0) =>
  encodeTraceJson({ tick, state: { h: true, x } }) + "\n";
const capture = (text: string): TraceCapture => ({
  stdout: new TextEncoder().encode(text),
  elapsedMs: 1,
  exitCode: 0,
  timedOut: false,
  truncated: false,
});
const compare = (
  config: string,
  reference: TraceCapture,
  candidate = reference
) => compareDeclaredTrace({ source: config, name: "t", reference, candidate });
const run = (config: string, a: unknown, b = a) =>
  compare(config, capture(row(a)), capture(row(b)));
const report = (result: ReturnType<typeof compare>) => {
  if (R.isFailure(result)) assert.fail(result.failure.message);
  return result.success;
};
const equivalent = (config: string, a: unknown, b: unknown) =>
  report(run(config, a, b)).verdict === "equivalent";
const cases = (values: ReadonlyArray<string>, check: (value: string) => void) =>
  E.gen(function* () {
    const result = yield* exhaustive({
      axes: { value: values },
      prop: ({ value }) => E.sync(() => check(value)),
    });
    assert.strictEqual(result._tag, "Passed", encodeTraceJson(result));
  });
const witness = (value: string) =>
  S.replace('field="h",value=true', `field="x",value=${value}`)(source());

it.live("TOML preserves every numeric token before decoding", () =>
  cases(
    [
      witness("1e-400"),
      witness("1.00000000000000001"),
      S.replace("0.125", "0.124999999999999999")(tolerance("abs", 0.125)),
      ...A.map(["1.00000000000000001", "1.0", "1e0", "{min=1,max=2.0}"], (v) =>
        source(undefined, v)
      ),
      S.replace("rows=1", "rows.min=1.0\nrows.max=2")(source()),
      S.replace("100", "100.0")(source()),
      S.replace("2000000", "2e6")(source()),
      source() + S.replace("tick=0", "tick=1e-400")(fault("1")),
      source() + fault("1e-400"),
      source('type="quaternion"') + fault("[1,1e-400,0,0]"),
    ],
    (text) => {
      const result = readTraceDeclarations(text);
      assert.isTrue(R.isFailure(result), text);
      if (R.isFailure(result))
        assert.strictEqual(result.failure.code, "number");
    }
  )
);

it.live(
  "declared file dispatch distinguishes settings and located TOML tokens",
  () =>
    cases(
      [
        "version",
        "mode",
        "witness",
        "realize",
        "verifier",
        "gates",
        "contractLocks",
        "traceChecks",
        "coverage",
      ],
      (key) => {
        for (const input of [
          source() + `${key}=1\n`,
          source() + `[${key}]\n`,
          `[${key}]\n`,
        ]) {
          const r = readTraceDeclarations(input);
          assert.isTrue(R.isFailure(r));
          if (R.isFailure(r)) {
            assert.strictEqual(r.failure.code, "setting");
            assert.strictEqual(r.failure.field, key);
            assert.strictEqual(
              r.failure.reason,
              `${key} belongs in proofseam.json`
            );
          }
        }
        for (const [assignment, code] of [
          ['"rows"=0', "schema"],
          ["rows=2020-01-01", "number"],
          ["[other]", "section"],
        ] as const) {
          const r = readTraceDeclarations(
            S.replace("rows=1", assignment)(source())
          );
          assert.isTrue(R.isFailure(r));
          if (R.isFailure(r)) {
            assert.strictEqual(r.failure.position?.line, 5);
            assert.strictEqual(r.failure.code, code);
            assert.notInclude(r.failure.reason, "missing min");
          }
        }
        for (const s of [
          S.replace("rows=1", 'rows=1 # """')(source()),
          S.replace('["a"]', `['"""']`)(source()),
          S.replace("trace-diff", '"trace-diff"')(source()),
        ])
          assert.isTrue(R.isSuccess(readTraceDeclarations(s)));
      }
    )
);

it.live("tokenized declarations agree with smol TOML on generated files", () =>
  E.gen(function* () {
    const result = yield* checkTape({
      runs: 64,
      seed: 2662,
      gen: (t) => t.next() >>> 0,
      prop: (n) =>
        E.sync(() => {
          const rows = 1 + (n % 100);
          const epsilon = (n % 1024) / 1024;
          const s =
            S.replace(
              "rows=",
              n % 2 === 0 ? '"rows"=' : "rows="
            )(
              S.replace(
                '["a"]',
                `["a # ${String(n)}", '"""']`
              )(tolerance("rel", epsilon, String(rows)))
            ) + `# ${String(n)} 1e-400\n`;
          const actual = readTraceDeclarations(s);
          assert.isTrue(R.isSuccess(actual));
          if (R.isSuccess(actual))
            assert.deepEqual<unknown>(
              actual.success,
              Toml.parse(s)["trace-diff"]
            );
        }),
    });
    assert.strictEqual(result._tag, "Passed", encodeTraceJson(result));
  })
);

it.live("capture and row schemas reject review mutations", () =>
  cases(["boolean", "string"], (type) => {
    const config = source(`type="${type}"`);
    const text = row(type === "string" ? "a" : true);
    const valid = capture(text);
    for (const elapsedMs of [NaN, -1])
      assert.isTrue(R.isFailure(compare(config, { ...valid, elapsedMs })));
    for (const bad of [
      S.replace('"tick":0', '"tick":0,"z":0')(text),
      S.replace('"h":true', '"h":true,"z":0')(text),
    ])
      assert.isTrue(R.isFailure(compare(config, capture(bad))));
    assert.isTrue(
      R.isFailure(
        compare(
          S.replace("rows=1", "rows={min=1,max=2}")(config),
          capture(text + '{"end":1,"z":0}\n')
        )
      )
    );
    assert.isTrue(
      R.isFailure(readTraceDeclarations(S.replace('["a"]', '[" "]')(config)))
    );
    assert.isTrue(
      R.isFailure(readTraceDeclarations(tolerance("angle", Math.PI)))
    );
    if (type === "boolean") {
      const result = run(config, true, "true");
      assert.isTrue(R.isFailure(result));
      if (R.isFailure(result)) {
        assert.strictEqual(result.failure.field, "x");
        assert.strictEqual(result.failure.side, "candidate");
        assert.strictEqual(result.failure.code, "row");
        assert.strictEqual(result.failure.position?.line, 1);
      }
    } else {
      assert.isFalse(equivalent(config, "a", "b"));
      const bad = capture(row("!"));
      bad.stdout[bad.stdout.indexOf(33)] = 255;
      assert.isTrue(R.isFailure(compare(config, bad)));
    }
  })
);

it.live(
  "absolute comparisons require a discriminating same-field control",
  () =>
    cases(["0.1", "0.125", "0.2"], (replacement) => {
      const abs = source('type="float",comparator="abs",epsilon=0.125');
      assert.isTrue(R.isFailure(readTraceDeclarations(abs)));
      assert.isTrue(
        R.isFailure(
          readTraceDeclarations(
            abs + S.replace('field="x"', 'field="h"')(fault("false"))
          )
        )
      );
      const result = run(abs + fault(replacement), 0, 0.125);
      if (replacement === "0.2") assert.lengthOf(report(result).killed, 1);
      else {
        assert.isTrue(R.isFailure(result));
        if (R.isFailure(result))
          assert.include(
            result.failure.reason,
            replacement === "0.1" ? "undetected" : "no-op"
          );
      }
      assert.isTrue(equivalent(tolerance("abs", 2), 10000, 10001));
      const stats = report(
        compare(
          tolerance("abs", 0.5, "2"),
          capture(row(0) + row(0, 1)),
          capture(row(0.5) + row(0.25, 1))
        )
      );
      assert.strictEqual(stats.fields[1]?.largest, 0.5);
      assert.isFalse(equivalent(tolerance("abs", 0.125), 0.125, -1e-18));
      assert.isFalse(
        equivalent(tolerance("rel", 0.75), 1, 0.24999999999999997)
      );
      assert.isTrue(equivalent(tolerance("rel", 0.125), 1, 0.875));
    })
);

it.live(
  "rotation evidence distinguishes components proportionality and norm",
  () =>
    cases(["", ',comparator="exact"'], (suffix) => {
      const unit = [1, 0, 0, 0];
      const q = [0.6, 0.8, 0, 0];
      const exact = source('type="quaternion"' + suffix);
      const angle = tolerance("angle", 0);
      for (const other of [
        [1.0000005, 0, 0, 0],
        [-1, 0, 0, 0],
      ]) {
        assert.isFalse(equivalent(exact, unit, other));
        assert.isTrue(equivalent(angle, unit, other));
      }
      assert.isFalse(
        equivalent(angle, q, [0.6000000041399999, 0.80000000552, 0, 0])
      );
      assert.isFalse(equivalent(angle, unit, [1, 5e-324, 0, 0]));
      assert.strictEqual(
        report(run(angle, unit, [1, 5e-324, 0, 0])).fields[1]?.largest,
        1e-323
      );
      assert.closeTo(
        Number(
          report(run(angle, q, [0.6000000041399999, 0.80000000552, 0, 0]))
            .fields[1]?.largest
        ),
        4.440892006574162e-17,
        1e-30
      );
      assert.isTrue(
        equivalent(
          tolerance("angle", 2e-16),
          q,
          [0.6, 0.8000000000000002, 0, 0]
        )
      );
      assert.isTrue(R.isFailure(run(exact, [1, 0.0014142139159264416, 0, 0])));
    })
);

it.live(
  "ordered witnesses share rows and preserve exact integer ordering",
  () =>
    cases(["u64", "i64", "float"], (type) => {
      const cfg = source(`type="${type}"`);
      const target = (x: number) => (type === "float" ? x : String(x));
      const pair = (lo: unknown, hi: unknown) =>
        S.replace(
          /must_hit=.*/u,
          `must_hit=[{name="lo",field="x",op="gte",value=${encodeTraceJson(lo)}},{name="hi",field="x",op="lte",value=${encodeTraceJson(hi)}}]`
        )(cfg);
      const hits = pair(target(100), target(102));
      assert.lengthOf(report(run(hits, target(101))).witnesses, 2);
      for (const x of [100, 102])
        assert.lengthOf(report(run(hits, target(x))).witnesses, 2);
      for (const x of [99, 103])
        assert.isTrue(R.isFailure(run(hits, target(x))));
      assert.isTrue(
        R.isFailure(
          readTraceDeclarations(
            S.replace('field="h"', 'field="h",op="gte"')(cfg)
          )
        )
      );
      assert.isTrue(
        R.isFailure(
          readTraceDeclarations(S.replace('op="gte"', 'op="unknown"')(hits))
        )
      );
      if (type !== "float") {
        const adjacent = pair("9007199254740993", "9007199254740994");
        assert.isTrue(R.isFailure(run(adjacent, "9007199254740992")));
        assert.strictEqual(report(run(cfg, "0")).fields[1]?.largest, "0");
        assert.strictEqual(report(run(cfg, "0", "1")).fields[1]?.largest, "1");
      }
    })
);

const fraction = (x: number) => {
  let n = x;
  let d = 1n;
  while (!Number.isInteger(n)) {
    n *= 2;
    d *= 2n;
  }
  return { n: BigInt(n), d };
};
const near = (x: number, offset: number) => {
  const view = new DataView(new ArrayBuffer(8));
  view.setFloat64(0, x);
  view.setBigUint64(0, view.getBigUint64(0) + BigInt(offset));
  return view.getFloat64(0);
};
const scalarModel = (a: number, b: number, e: number, relative: boolean) => {
  const x = fraction(a);
  const y = fraction(b);
  const limit = fraction(e);
  const size = fraction(relative ? Math.max(Math.abs(a), Math.abs(b)) : 1);
  const diff = x.n * y.d - y.n * x.d;
  return (
    (diff < 0n ? -diff : diff) * limit.d * size.d <=
    size.n * limit.n * x.d * y.d
  );
};
const angleModel = (z: number, e: number) => {
  const { n, d } = fraction(z);
  let top = 0n;
  let bottom = 1n;
  for (let k = 1n; k <= 23n; k += 2n) {
    const denom = k * d ** k;
    top = top * denom + (k % 4n === 1n ? 2n : -2n) * n ** k * bottom;
    bottom *= denom;
  }
  const limit = fraction(e);
  const difference = limit.n * bottom - top * limit.d;
  assert.isTrue(
    (difference < 0n ? -difference : difference) * 25n * d ** 25n >
      2n * n ** 25n * bottom * limit.d
  );
  return difference > 0n;
};
const normModel = (x: number, y: number) => {
  const a = fraction(x),
    b = fraction(y),
    e = fraction(1e-6);
  const n = ((a.n * b.d) ** 2n + (b.n * a.d) ** 2n) * e.d ** 2n;
  return (
    n >= ((e.d - e.n) * a.d * b.d) ** 2n && n <= ((e.d + e.n) * a.d * b.d) ** 2n
  );
};
it.live(
  "adjacent binary64 thresholds agree with rational and bounded arctangent models",
  () =>
    E.gen(function* () {
      const result = yield* checkTape({
        seed: 3662,
        runs: 48,
        gen: (t) => [t.next() >>> 0, t.next() >>> 0] as const,
        prop: ([u, v]) =>
          E.sync(() => {
            const a = 1 + u / 2 ** 32;
            const b = 0.625 + v / 2 ** 33;
            const z = (1 + v / 2 ** 32) / 2048;
            const y = (1 + u / 2 ** 32) / 2048;
            for (const step of [-2, -1, 0, 1, 2]) {
              for (const mode of ["abs", "rel"]) {
                const epsilon = near(
                  Math.abs(a - b) / (mode === "abs" ? 1 : Math.max(a, b)),
                  step
                );
                assert.strictEqual(
                  equivalent(tolerance(mode, epsilon), a, b),
                  scalarModel(a, b, epsilon, mode === "rel")
                );
              }
              const radians = near(2 * Math.atan(z), step);
              assert.strictEqual(
                equivalent(
                  tolerance("angle", radians),
                  [1, 0, 0, 0],
                  [1, z, 0, 0]
                ),
                angleModel(z, radians)
              );
              for (const sign of [-1, 1]) {
                const x = near(Math.sqrt((1 + sign * 1e-6) ** 2 - y * y), step);
                assert.strictEqual(
                  R.isSuccess(run(source('type="quaternion"'), [x, y, 0, 0])),
                  normModel(x, y)
                );
              }
            }
          }),
      });
      assert.strictEqual(result._tag, "Passed", encodeTraceJson(result));
    })
);

it.live("registered TOML siblings are all decoded or refused", () =>
  cases(["first", "second"], (key) => {
    const input = "[[first]]\nx=1\n[[second]]\nx=2\n";
    const accept = (section: Section) => R.succeed(section.entries);
    const sections = new Map([
      ["first", accept],
      ["second", accept],
    ]);
    const result = readDeclaredFile({ source: input, sections });
    assert.isTrue(R.isSuccess(result));
    if (R.isSuccess(result)) assert.strictEqual(result.success.size, 2);
    sections.delete(key);
    assert.isTrue(R.isFailure(readDeclaredFile({ source: input, sections })));
  })
);
