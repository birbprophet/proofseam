import { assert, it } from "@effect/vitest";
import { checkTape, exhaustive } from "@milkenjoyer/formal/mbt";
import { encodeTraceJson } from "@proofseam/core/contract";
import {
  compareDeclaredTrace,
  readTraceDeclarations,
} from "@proofseam/core/realize";
import * as A from "effect/Array";
import * as E from "effect/Effect";
import * as R from "effect/Result";
import * as S from "effect/String";
import * as Toml from "smol-toml";

import { readDeclaredFile, type Section } from "./declared-file.ts";
import { isRec } from "./proc.ts";
import { boundDivergence } from "./trace-declared.ts";

const base = `[[trace-diff]]
name="t"
reference=["a"]
candidate=["b"]
rows=1
timeout_ms=100
max_bytes=2000000
fields=[{name="h",type="boolean"},{name="x",type="float"}]
must_hit=[{name="m",field="h",value=true}]
`;
const capture = (xs: ReadonlyArray<unknown>) => ({
  stdout: new TextEncoder().encode(
    A.join(
      A.map(
        xs,
        (x, tick) => encodeTraceJson({ tick, state: { h: true, x } }) + "\n"
      ),
      ""
    )
  ),
  exitCode: 0,
  elapsedMs: 1,
  timedOut: false,
  truncated: false,
});
const run = (source: string, xs: ReadonlyArray<unknown>, ys = xs) =>
  compareDeclaredTrace({
    source,
    name: "t",
    reference: capture(xs),
    candidate: capture(ys),
  });
const report = (r: ReturnType<typeof run>) => {
  if (R.isFailure(r)) assert.fail(r.failure.message);
  return r.success;
};
const cases = (values: ReadonlyArray<string>, check: (s: string) => void) =>
  E.gen(function* () {
    const r = yield* exhaustive({
      axes: { s: values },
      prop: ({ s }) => E.sync(() => check(s)),
    });
    assert.strictEqual(r._tag, "Passed", encodeTraceJson(r));
  });
it.live(
  "both TOML string forms survive ten million characters inside Result",
  () =>
    cases(['"', "'"], (quote) => {
      for (const x of [S.repeat("a", 10_000_000), "a,12=5 #"]) {
        const text = S.replace(
          'field="h",value=true',
          `field="x",value=${quote}${x}${quote}`
        )(S.replace("float", "string")(S.replace("2000000", "12000000")(base)));
        const result = R.try(() => run(text, [x]));
        assert.isTrue(R.isSuccess(result));
        if (R.isSuccess(result))
          assert.strictEqual(report(result.success).verdict, "equivalent");
      }
      const invalid = R.try(() => readTraceDeclarations(base + "x=" + quote));
      assert.isTrue(R.isSuccess(invalid));
      if (R.isSuccess(invalid)) assert.isTrue(R.isFailure(invalid.success));
    })
);

it.live("TOML roots keep nested declarations and locate legacy settings", () =>
  cases(
    ["verifier.leanRoots", '"verifier".leanRoots', "verifier . leanRoots"],
    (key) => {
      const bad = readTraceDeclarations(`# ok\n${key}=["lean"]\n${base}`);
      assert.isTrue(R.isFailure(bad));
      if (R.isFailure(bad)) {
        assert.strictEqual(
          bad.failure.message,
          "proofseam.toml:2:1: verifier belongs in proofseam.json"
        );
        assert.strictEqual(bad.failure.code, "setting");
      }
      for (const s of [
        ...A.map(
          ["trace-diff.rows", '"trace-diff".rows'],
          (path) =>
            S.replace("rows=1\n", "")(base) + `[${path}]\nmin=1\nmax=2\n`
        ),
        S.replace(/fields=.*\n/u, "")(base) +
          '[[trace-diff.fields]]\nname="h"\ntype="boolean"\n[[trace-diff.fields]]\nname="x"\ntype="float"\n',
      ]) {
        const result = readTraceDeclarations(s);
        assert.isTrue(R.isSuccess(result));
        if (R.isSuccess(result))
          assert.deepEqual<unknown>(
            result.success,
            Toml.parse(s)["trace-diff"]
          );
      }
      const dotted = readTraceDeclarations(
        base + '["trace-diff.rows"]\nmin=1\n'
      );
      assert.isTrue(R.isFailure(dotted));
      if (R.isFailure(dotted))
        assert.strictEqual(dotted.failure.field, "trace-diff.rows");
    }
  )
);

it.live(
  "numeric token paths match parser tables arrays and quoted segments",
  () =>
    E.gen(function* () {
      const result = yield* checkTape({
        seed: 4662,
        runs: 64,
        gen: (t) => t.next() >>> 0,
        prop: (n) =>
          E.sync(() => {
            const dot = n % 2 === 0 ? " . " : ".";
            const root = n % 3 === 0 ? '"s"' : "s";
            const key = n % 5 === 0 ? "'a.b'" : '"a.b"';
            const term = n % 7 === 0 ? "\r\n" : "\n";
            const document = A.join(
              A.map(
                [0, 1],
                (i) => `[[${root}]]
tick=${String(n + i)}.5
${key}${dot}max=1.25
[${root}${dot}nested]
value=[2,3]
[[${root}${dot}list]]
value=4
[[${root}${dot}list]]
value=5`
              ),
              term
            );
            const expected = Toml.parse(document);
            const file = readDeclaredFile({
              source: document,
              sections: new Map([
                ["s", (section: Section) => R.succeed(section)],
              ]),
            });
            if (R.isFailure(file)) assert.fail(file.failure.message);
            const section = file.success.get("s");
            assert.deepEqual(section?.entries, expected["s"]);
            assert.lengthOf(section?.numbers ?? [], 12);
            for (const { path, literal, position } of section?.numbers ?? []) {
              let v: unknown = expected;
              for (const part of path) {
                if (typeof part === "number" && A.isArray(v)) v = v[part];
                else if (typeof part === "string" && isRec(v)) v = v[part];
                else assert.fail("missing parser path");
              }
              assert.strictEqual(v, Number(literal));
              const line = S.split(document, "\n")[position.line - 1] ?? "";
              assert.strictEqual(
                S.slice(
                  position.column - 1,
                  position.column - 1 + literal.length
                )(line),
                literal
              );
            }
          }),
      });
      assert.strictEqual(result._tag, "Passed", encodeTraceJson(result));
    })
);

it.live("domain-wide predicates cannot establish coverage alone", () =>
  cases(["u64", "i64", "float"], (type) => {
    const typed = S.replace("float", type)(base);
    const [min, max] =
      type === "float"
        ? [Number.MIN_SAFE_INTEGER, Number.MAX_SAFE_INTEGER]
        : ["0", "18446744073709551615"];
    const limits =
      type === "i64"
        ? ["-9223372036854775808", "9223372036854775807"]
        : [min, max];
    const targets = A.join(
      A.map(
        limits,
        (v, i) =>
          `{name="edge${String(i)}",field="x",op="${i === 0 ? "gte" : "lte"}",value=${encodeTraceJson(v)}}`
      ),
      ","
    );
    const only = S.replace(/must_hit=.*/u, `must_hit=[${targets}]`)(typed);
    assert.isTrue(R.isFailure(readTraceDeclarations(only)));
    if (type === "u64") {
      const sole = S.replace(
        /must_hit=.*/u,
        'must_hit=[{name="all",field="x",op="gte",value="0"}]'
      )(S.replace("rows=1", "rows=2")(typed));
      assert.isTrue(R.isFailure(run(sole, ["99", "101"])));
    }
    const mixed = S.replace("value=true}]", `value=true},${targets}]`)(typed);
    const value = type === "float" ? 99 : "99";
    assert.deepEqual(
      A.map(
        report(run(mixed, [value])).witnesses,
        (w) => w.domainWide === true
      ),
      [false, true, true]
    );
  })
);

const absolute = (epsilon: number, control: number, range = "") =>
  S.replace(
    'type="float"',
    `type="float",comparator="abs",epsilon=${String(epsilon)}${range}`
  )(base) + `faults=[{name="f",field="x",tick=0,value=${String(control)}}]\n`;
it.live(
  "absolute evidence states the detected distance and respects the declared range",
  () =>
    cases(["", " ,range={min=0,max=10000}"], (range) => {
      const config = absolute(10000, 10001, range);
      if (range === "") {
        const r = report(run(config, [0], [10000]));
        assert.strictEqual(r.verdict, "equivalent");
        assert.strictEqual(r.killed[0]?.detectedAbsoluteDifference, 10001);
      } else {
        assert.isTrue(
          R.isFailure(readTraceDeclarations(absolute(10000, 10000, range)))
        );
        assert.isTrue(
          R.isFailure(readTraceDeclarations(absolute(1, 10001, range)))
        );
        assert.isTrue(R.isFailure(run(absolute(1, 10000, range), [-1])));
        const all = S.replace(
          'field="h",value=true',
          'field="x",op="lte",value=10000'
        )(absolute(1, 10000, range));
        assert.isTrue(R.isFailure(readTraceDeclarations(all)));
        assert.strictEqual(
          report(run(absolute(1, 10000, range), [2])).killed[0]
            ?.detectedAbsoluteDifference,
          9998
        );
      }
    })
);

it.live(
  "indexed witnesses preserve first ticks on both sides across many targets",
  () =>
    cases(["eq", "gte", "lte"], (op) => {
      const n = 4000;
      const ticks = A.range(0, n - 1);
      const targets = A.map(
        ticks,
        (i) => `{name="x${String(i)}",field="x",op="${op}",value=${String(i)}}`
      );
      const config = S.replace(
        /must_hit=.*/u,
        `must_hit=[${A.join(targets, ",")}]`
      )(S.replace("rows=1", `rows=${String(n)}`)(base));
      const reportRows = report(run(config, ticks, A.reverse(ticks))).witnesses;
      assert.lengthOf(reportRows, n);
      for (const i of ticks) {
        assert.strictEqual(reportRows[i]?.reference, op === "lte" ? 0 : i);
        assert.strictEqual(
          reportRows[i]?.candidate,
          op === "gte" ? 0 : n - 1 - i
        );
      }
      const repeated = S.replace(
        /must_hit=.*/u,
        `must_hit=[{name="same",field="x",op="${op}",value=100}]`
      )(S.replace("rows=1", "rows=3")(base));
      assert.strictEqual(
        report(run(repeated, [100, 100, 100])).witnesses[0]?.candidate,
        0
      );
      const jump = S.replace(
        /must_hit=.*/u,
        `must_hit=[{name="edge",field="x",op="${op}",value=100}]`
      )(S.replace("rows=1", "rows=2")(base));
      const result = run(jump, [99, 101], [101, 99]);
      if (op === "eq") assert.isTrue(R.isFailure(result));
      else
        assert.deepEqual(report(result).witnesses, [
          {
            name: "edge",
            reference: op === "gte" ? 1 : 0,
            candidate: op === "gte" ? 0 : 1,
          },
        ]);
    })
);

it.live(
  "near pi and lower norm limits remain exact and kills require the bound field",
  () =>
    cases(["x", "y"], (field) => {
      const angle = S.replace(
        'type="float"',
        'type="quaternion",comparator="angle",epsilon=3.1415926535897927'
      )(base);
      const identity = [[1, 0, 0, 0]];
      assert.strictEqual(
        report(run(angle, identity, [[2.3e-16, 1, 0, 0]])).verdict,
        "diverged"
      );
      assert.strictEqual(
        report(run(angle, identity, [[3e-16, 1, 0, 0]])).verdict,
        "equivalent"
      );
      assert.isTrue(R.isFailure(run(angle, [[0.999998, 0, 0, 0]])));
      for (const path of ["state.x", "state.x[0]", "state.xy"]) {
        assert.strictEqual(
          boundDivergence({
            field,
            tick: 0,
            div: { phase: "state", tick: 0, fieldPath: path },
          }),
          field === "x" && path !== "state.xy"
        );
      }
    })
);

it.live("bare numeric TOML keys never become numeric value markers", () =>
  cases(["123", "2nd", "0", "007", "4_5", "6-7"], (key) => {
    const sections = new Map([
      [key, (section: Section) => R.succeed(section)],
      ["s", (section: Section) => R.succeed(section)],
    ]);
    for (const [root, source] of [
      ["s", "[[s]]\na={abc=1,2nd=42}\n"],
      ["s", "[[s]]\n123=42\n"],
      [key, `${key}=42`],
      [key, `[${key}]\n${key} = 42`],
      [key, `[[${key}]]\n${key} . ${key}=42`],
      ["s", `[s.${key}]\n${key}.k.${key}=42`],
      [
        "s",
        `[[s.${key}]]\na={${key}=42, b=[1,{c=2, ${key}=3},4], ${key}x.${key}=5}`,
      ],
      [
        "s",
        `[[s]]\na=[\n  { b=1,\n ${key}=[2,\n 3] },\n 4, # next value\n 5]\n`,
      ],
    ] as const) {
      const expected = Toml.parse(source);
      const result = readDeclaredFile({ source, sections });
      assert.isTrue(R.isSuccess(result), source);
      if (R.isSuccess(result))
        assert.deepEqual(result.success.get(root)?.entries, expected[root]);
    }
  })
);

const date = "2001-01-01";
const times = ["12:34", "12:34:56", "12:34:56.123456789"];
const temporal = [
  date,
  ...times,
  ...A.flatMap([" ", "T", "t"], (separator) =>
    A.flatMap(times, (time) =>
      A.map(
        ["", "Z", "z", "+05:30", "-07:00"],
        (zone) => date + separator + time + zone
      )
    )
  ),
];

it.live("TOML diagnostics quote complete original values without markers", () =>
  cases([...temporal, "+1_000e-400", "-9_007_199_254_740_993"], (literal) => {
    const source = S.replace("rows=1", `rows=${literal}`)(base);
    for (const text of [
      source,
      S.replace(
        "rows=",
        "rows= "
      )(S.replace("timeout_ms=100", "timeout_ms=997")(source)),
    ]) {
      const r = readTraceDeclarations(text);
      assert.isTrue(R.isFailure(r), text);
      if (R.isFailure(r)) {
        const column = text === source ? 6 : 7;
        assert.strictEqual(r.failure.code, "number");
        assert.deepEqual(r.failure.position, { line: 5, column });
        assert.strictEqual(
          r.failure.message,
          `proofseam.toml:5:${String(column)}: rows: expected a finite, round-tripping decimal number, got ${literal}`
        );
      }
    }
  })
);
