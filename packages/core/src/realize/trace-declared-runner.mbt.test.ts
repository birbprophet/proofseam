import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";
import { fileURLToPath } from "node:url";

import { assert, it } from "@effect/vitest";
import { exhaustive } from "@milkenjoyer/formal/mbt";
import { encodeTraceJson, parseStrictJson } from "@proofseam/core/contract";
import {
  formatDeclaredTraceMarkdown,
  formatDeclaredTraceText,
  MAX_DECLARED_STDERR_BYTES,
  runDeclaredTraceSuite,
} from "@proofseam/core/realize";
import { runCli } from "@proofseam/core/realize/cli";
import * as A from "effect/Array";
import * as E from "effect/Effect";
import * as R from "effect/Result";
import * as Sc from "effect/Schema";
import * as S from "effect/String";

const REPO_ROOT = path.resolve(
  path.dirname(fileURLToPath(import.meta.url)),
  "../../../.."
);
const NODE_BIN = process.execPath;

const withTempDir = <X, Err>(fn: (dir: string) => E.Effect<X, Err>) =>
  E.acquireUseRelease(
    E.sync(() => fs.mkdtempSync(path.join(os.tmpdir(), "proofseam-tr-"))),
    fn,
    (dir) => E.sync(() => fs.rmSync(dir, { recursive: true, force: true }))
  );

const writeFile = (dir: string, rel: string, content: string | Uint8Array) => {
  const full = path.join(dir, rel);
  fs.mkdirSync(path.dirname(full), { recursive: true });
  fs.writeFileSync(full, content);
  return full;
};

const tomlStr = (s: string) => JSON.stringify(s);
const tomlArgv = (argv: ReadonlyArray<string>) =>
  `[${A.join(A.map(argv, tomlStr), ", ")}]`;

const makeToml = (opts: {
  readonly name?: string;
  readonly reference: ReadonlyArray<string>;
  readonly candidate: ReadonlyArray<string>;
  readonly rows?: string;
  readonly timeoutMs?: number;
  readonly maxBytes?: number;
  readonly extra?: string;
}) => `[[trace-diff]]
name = ${tomlStr(opts.name ?? "sample")}
reference = ${tomlArgv(opts.reference)}
candidate = ${tomlArgv(opts.candidate)}
rows = ${opts.rows ?? "3"}
timeout_ms = ${String(opts.timeoutMs ?? 15_000)}
max_bytes = ${String(opts.maxBytes ?? 8192)}
fields = [
  { name = "u", type = "u64" },
  { name = "i", type = "i64" },
  { name = "x", type = "float", comparator = "abs", epsilon = 0.125, range = { min = -10, max = 100 } },
  { name = "q", type = "quaternion", comparator = "angle", epsilon = 0.125 },
  { name = "hit", type = "boolean" },
]
must_hit = [{ name = "start", field = "hit", value = true }]
faults = [{ name = "scale", tick = 0, field = "x", value = 50 }]
${opts.extra ?? ""}`;

const PRODUCER_SCRIPT = `
import fs from "node:fs";
import { spawn } from "node:child_process";

const mode = process.argv[2] ?? "ok";
const arg = process.argv[3] ?? "";
const count = 3;
const makeRow = (tick, overrides = {}) => JSON.stringify({
  tick,
  state: {
    u: String(18446744073709551610n + BigInt(tick)),
    i: String(tick - 1),
    x: tick * 0.25,
    q: [1, 0, 0, 0],
    hit: tick === 0,
    ...overrides,
  },
}) + "\\n";
const full = (ranged) => {
  let out = "";
  for (let t = 0; t < count; t += 1) out += makeRow(t);
  if (ranged) out += JSON.stringify({ end: count }) + "\\n";
  return out;
};

if (mode === "ok") {
  process.stdout.write(full(false));
} else if (mode === "ok-ranged") {
  process.stdout.write(full(true));
} else if (mode === "mutate") {
  const [tickStr, field] = arg.split(":");
  const target = Number(tickStr);
  for (let t = 0; t < count; t += 1) {
    const ov = t !== target ? {} : (
      field === "u" ? { u: String(18446744073709551610n + BigInt(t) - 1n) } :
      field === "i" ? { i: String(t - 2) } :
      field === "x" ? { x: t * 0.25 + 5 } :
      field === "q" ? { q: [0, 1, 0, 0] } :
      { hit: t !== 0 }
    );
    process.stdout.write(makeRow(t, ov));
  }
} else if (mode === "empty-output") {
} else if (mode === "mid-row") {
  process.stdout.write(full(false).slice(0, 20));
} else if (mode === "missing-newline") {
  process.stdout.write(full(false).slice(0, -1));
} else if (mode === "missing-trailer") {
  process.stdout.write(full(false));
} else if (mode === "wrong-trailer") {
  process.stdout.write(full(false) + JSON.stringify({ end: count + 1 }) + "\\n");
} else if (mode === "after-trailer-row") {
  process.stdout.write(full(true) + makeRow(count));
} else if (mode === "after-trailer-blank") {
  process.stdout.write(full(true) + "\\n");
} else if (mode === "after-trailer-garbage") {
  process.stdout.write(full(true) + "trailing\\n");
} else if (mode === "too-few-rows") {
  process.stdout.write(makeRow(0) + makeRow(1));
} else if (mode === "too-many-rows") {
  process.stdout.write(full(false) + makeRow(count));
} else if (mode === "invalid-utf8") {
  process.stdout.write(Buffer.from([0xff, 0xfe, 0x0a]));
} else if (mode === "nonzero-after-complete") {
  process.stdout.write(full(false));
  process.stderr.write("late failure on stderr\\n");
  process.exit(7);
} else if (mode === "killed-after-complete") {
  process.stdout.write(full(false), () => {
    process.kill(process.pid, "SIGKILL");
  });
  setTimeout(() => {}, 5000);
} else if (mode === "slow-timeout") {
  process.stdout.write(full(false));
  setTimeout(() => {}, 5000);
} else if (mode === "silent-timeout") {
  setTimeout(() => {}, 5000);
} else if (mode === "stdout-overflow") {
  const bytes = Number(arg) + 1;
  process.stdout.write("x".repeat(bytes));
} else if (mode === "stdout-infinite") {
  const chunk = "y".repeat(65536);
  const pump = () => {
    while (process.stdout.write(chunk)) {}
  };
  process.stdout.on("drain", pump);
  pump();
} else if (mode === "stderr-only") {
  process.stderr.write("only stderr message\\n");
} else if (mode === "stderr-long-ok") {
  process.stderr.write("ERR_HEAD:" + "z".repeat(4096) + ":ERR_TAIL");
  process.stdout.write(full(false));
} else if (mode === "stderr-overflow") {
  const size = Number(arg) + 1024;
  process.stdout.write(full(false));
  process.stderr.write("e".repeat(size));
} else if (mode === "orphan-with-stdout") {
  const child = spawn("sleep", ["10"], {
    stdio: ["ignore", "inherit", "ignore"],
  });
  if (arg !== "") fs.writeFileSync(arg, String(child.pid));
  process.stdout.write(full(false));
} else if (mode === "orphan-detached-stdio") {
  const child = spawn("sleep", ["10"], {
    stdio: "ignore",
  });
  if (arg !== "") fs.writeFileSync(arg, String(child.pid));
  process.stdout.write(full(false));
  child.unref();
} else if (mode === "waited-child-ok") {
  const child = spawn("true", [], {
    stdio: "ignore",
  });
  child.on("exit", (code) => {
    if (code === 0) process.stdout.write(full(false));
    else process.exit(1);
  });
} else if (mode === "echo-env-arg") {
  const payload = {
    arg,
    name: process.env.PROOFSEAM_TRACE_NAME ?? null,
    maxTicks: process.env.PROOFSEAM_TRACE_MAX_TICKS ?? null,
    rowsMin: process.env.PROOFSEAM_TRACE_ROWS_MIN ?? null,
    rowsMax: process.env.PROOFSEAM_TRACE_ROWS_MAX ?? null,
  };
  fs.writeFileSync(process.argv[4], JSON.stringify(payload));
  process.stdout.write(full(false));
}
`;

const pidAlive = (pid: number): boolean =>
  R.match(
    R.try(() => process.kill(pid, 0)),
    {
      onSuccess: () => true,
      onFailure: () => false,
    }
  );

it.live(
  "declared trace runner accepts valid producers and localizes single-field divergences",
  () =>
    withTempDir((dir) =>
      E.gen(function* () {
        const script = writeFile(dir, "producer.mjs", PRODUCER_SCRIPT);
        const rangedSource = makeToml({
          reference: [NODE_BIN, script, "ok-ranged"],
          candidate: [NODE_BIN, script, "ok-ranged"],
          rows: "{ min = 1, max = 4 }",
        });
        const exampleDir = path.join(REPO_ROOT, "examples/declared-trace-diff");
        const [okRes, exampleRes] = yield* E.all(
          [
            runDeclaredTraceSuite({
              source: rangedSource,
              configPath: "proofseam.toml",
              cwd: dir,
            }),
            runCli([
              "trace-diff",
              "--cwd",
              exampleDir,
              "--config",
              "proofseam.toml",
              "--json",
            ]),
          ],
          { concurrency: 2 }
        );
        assert.isTrue(okRes.ok);
        assert.deepStrictEqual(okRes.counts, {
          total: 1,
          equivalent: 1,
          diverged: 0,
          incomplete: 0,
          refused: 0,
        });
        const entry = okRes.comparisons[0];
        assert.isDefined(entry);
        assert.strictEqual(entry.verdict, "equivalent");
        assert.isNull(entry.firstDifference);
        assert.isNull(entry.refusal);
        assert.deepStrictEqual(entry.counts, { reference: 3, candidate: 3 });
        assert.strictEqual(entry.coverage.length, 1);
        assert.strictEqual(entry.coverage[0]?.name, "start");
        assert.strictEqual(entry.tolerances.length, 5);
        assert.strictEqual(entry.plantedFaults.length, 1);
        assert.strictEqual(entry.plantedFaults[0]?.name, "scale");
        assert.strictEqual(entry.plantedFaults[0]?.field, "x");

        assert.strictEqual(exampleRes.exitCode, 0, exampleRes.output);
        const exampleJson = exampleRes.declaredTraceDiff;
        assert.isDefined(exampleJson);
        assert.isTrue(exampleJson.ok);
        assert.strictEqual(
          exampleJson.comparisons[0]?.name,
          "accumulator_step"
        );
        assert.strictEqual(
          exampleJson.comparisons[0]?.plantedFaults[0]?.name,
          "ratio_jump"
        );

        const divergenceCases = [
          { tick: 0, field: "u" },
          { tick: 1, field: "i" },
          { tick: 2, field: "x" },
          { tick: 0, field: "q" },
          { tick: 0, field: "hit" },
          { tick: 1, field: "hit" },
          { tick: 2, field: "u" },
          { tick: 0, field: "i" },
          { tick: 1, field: "x" },
          { tick: 2, field: "q" },
        ] as const;
        const divergenceOutcomes = new Map(
          yield* E.forEach(
            divergenceCases,
            (c) =>
              E.gen(function* () {
                const key = `${String(c.tick)}:${c.field}`;
                const src = makeToml({
                  reference: [NODE_BIN, script, "ok"],
                  candidate: [NODE_BIN, script, "mutate", key],
                });
                const res = yield* runDeclaredTraceSuite({
                  source: src,
                  configPath: "proofseam.toml",
                  cwd: dir,
                });
                return [key, res] as const;
              }),
            { concurrency: 2 }
          )
        );
        const divergenceVerdict = yield* exhaustive({
          axes: { c: divergenceCases },
          prop: ({ c: { tick, field } }) =>
            E.sync(() => {
              const key = `${String(tick)}:${field}`;
              const res = divergenceOutcomes.get(key);
              assert.isDefined(res, key);
              assert.isFalse(res.ok);
              const c = res.comparisons[0];
              assert.isDefined(c);
              if (tick === 0 && field === "hit") {
                assert.strictEqual(res.counts.refused, 1);
                assert.strictEqual(c.verdict, "refused");
                assert.strictEqual(c.refusal?.code, "coverage");
                assert.strictEqual(c.refusal?.side, "candidate");
                assert.strictEqual(c.refusal?.field, "hit");
              } else {
                assert.strictEqual(res.counts.diverged, 1);
                assert.strictEqual(c.verdict, "diverged");
                assert.isNotNull(c.firstDifference);
                assert.strictEqual(c.firstDifference.tick, tick);
                assert.isTrue(
                  c.firstDifference.fieldPath === `state.${field}` ||
                    S.startsWith(`state.${field}[`)(c.firstDifference.fieldPath)
                );
              }
            }),
        });
        assert.strictEqual(
          divergenceVerdict._tag,
          "Passed",
          encodeTraceJson(divergenceVerdict)
        );
      })
    )
);

const isTimeoutMode = (mode: string) =>
  mode === "slow-timeout" ||
  mode === "silent-timeout" ||
  mode === "orphan-with-stdout";

const runFaultScenarios = (
  dir: string,
  script: string,
  scenarios: ReadonlyArray<{
    readonly mode: string;
    readonly code: string;
    readonly ranged: boolean;
  }>
) =>
  E.gen(function* () {
    const maxBytes = 1024;
    const runOne = (s: {
      readonly mode: string;
      readonly code: string;
      readonly ranged: boolean;
    }) =>
      E.gen(function* () {
        const pidFile = path.join(dir, `${s.mode}.pid`);
        let arg = "";
        if (s.mode === "stdout-overflow") arg = String(maxBytes);
        else if (s.mode === "stderr-overflow")
          arg = String(MAX_DECLARED_STDERR_BYTES);
        else if (S.startsWith("orphan-")(s.mode)) arg = pidFile;
        const src = makeToml({
          reference: [NODE_BIN, script, s.ranged ? "ok-ranged" : "ok"],
          candidate: [NODE_BIN, script, s.mode, arg],
          rows: s.ranged ? "{ min = 1, max = 4 }" : "3",
          timeoutMs: isTimeoutMode(s.mode) ? 2500 : 15_000,
          maxBytes,
        });
        const res = yield* runDeclaredTraceSuite({
          source: src,
          configPath: "proofseam.toml",
          cwd: dir,
        });
        const orphan =
          s.mode === "orphan-detached-stdio" || s.mode === "orphan-with-stdout"
            ? (() => {
                const pid = Number(S.trim(fs.readFileSync(pidFile, "utf8")));
                return { pid, alive: pidAlive(pid) };
              })()
            : undefined;
        return [s.mode, { res, orphan }] as const;
      });
    const fast = A.filter(scenarios, (s) => !isTimeoutMode(s.mode));
    const timed = A.filter(scenarios, (s) => isTimeoutMode(s.mode));
    const fastOutcomes = yield* E.forEach(fast, runOne, { concurrency: 2 });
    const timedOutcomes = yield* E.forEach(timed, runOne, { concurrency: 1 });
    const outcomes = new Map([...fastOutcomes, ...timedOutcomes]);
    const result = yield* exhaustive({
      axes: { s: scenarios },
      prop: ({ s }) =>
        E.sync(() => {
          const outcome = outcomes.get(s.mode);
          assert.isDefined(outcome, s.mode);
          const { res, orphan } = outcome;
          assert.isFalse(res.ok, s.mode);
          assert.strictEqual(res.counts.refused, 1, s.mode);
          const c = res.comparisons[0];
          assert.isDefined(c, s.mode);
          assert.strictEqual(c.verdict, "refused", s.mode);
          assert.isNotNull(c.refusal, s.mode);
          assert.strictEqual(
            c.refusal.code,
            s.code,
            `${s.mode}: ${encodeTraceJson(c.refusal)}`
          );
          assert.strictEqual(
            c.refusal.side,
            "candidate",
            `${s.mode}: ${encodeTraceJson(c.refusal)}`
          );
          if (s.mode === "stdout-overflow") {
            assert.include(c.refusal.message, "max_bytes");
          }
          if (s.mode === "stderr-only") {
            assert.include(c.stderr?.candidate ?? "", "only stderr message");
          }
          if (s.mode === "nonzero-after-complete") {
            assert.include(c.refusal.message, "7");
            assert.include(c.stderr?.candidate ?? "", "late failure");
          }
          if (s.mode === "orphan-detached-stdio") {
            assert.include(c.refusal.message, "child");
          }
          if (
            s.mode === "orphan-detached-stdio" ||
            s.mode === "orphan-with-stdout"
          ) {
            assert.isDefined(orphan, s.mode);
            assert.isTrue(Number.isInteger(orphan.pid) && orphan.pid > 1);
            assert.isFalse(
              orphan.alive,
              `${s.mode} leaked pid ${String(orphan.pid)}`
            );
          }
        }),
    });
    assert.strictEqual(result._tag, "Passed", encodeTraceJson(result));
  });

it.live(
  "declared trace runner refuses every framing, truncation, and UTF-8 fault",
  () =>
    withTempDir((dir) =>
      E.gen(function* () {
        const script = writeFile(dir, "producer.mjs", PRODUCER_SCRIPT);
        yield* runFaultScenarios(dir, script, [
          { mode: "empty-output", code: "framing", ranged: false },
          { mode: "mid-row", code: "framing", ranged: false },
          { mode: "missing-newline", code: "framing", ranged: false },
          { mode: "missing-trailer", code: "framing", ranged: true },
          { mode: "wrong-trailer", code: "framing", ranged: true },
          { mode: "after-trailer-row", code: "framing", ranged: true },
          { mode: "after-trailer-blank", code: "framing", ranged: true },
          { mode: "after-trailer-garbage", code: "framing", ranged: true },
          { mode: "too-few-rows", code: "framing", ranged: false },
          { mode: "too-many-rows", code: "framing", ranged: false },
          { mode: "invalid-utf8", code: "output", ranged: false },
          { mode: "stderr-only", code: "framing", ranged: false },
        ]);
      })
    )
);

it.live(
  "declared trace runner refuses every exit, signal, timeout, overflow, and orphan fault",
  () =>
    withTempDir((dir) =>
      E.gen(function* () {
        const script = writeFile(dir, "producer.mjs", PRODUCER_SCRIPT);
        yield* runFaultScenarios(dir, script, [
          { mode: "nonzero-after-complete", code: "producer", ranged: false },
          { mode: "killed-after-complete", code: "producer", ranged: false },
          { mode: "slow-timeout", code: "producer", ranged: false },
          { mode: "silent-timeout", code: "producer", ranged: false },
          { mode: "stdout-overflow", code: "producer", ranged: false },
          { mode: "stdout-infinite", code: "producer", ranged: false },
          { mode: "stderr-overflow", code: "producer", ranged: false },
          { mode: "orphan-with-stdout", code: "producer", ranged: false },
          { mode: "orphan-detached-stdio", code: "producer", ranged: false },
        ]);

        const longErr = makeToml({
          reference: [NODE_BIN, script, "ok"],
          candidate: [NODE_BIN, script, "stderr-long-ok"],
        });
        const waited = makeToml({
          reference: [NODE_BIN, script, "ok"],
          candidate: [NODE_BIN, script, "waited-child-ok"],
        });
        const [longRes, waitedRes] = yield* E.all(
          [
            runDeclaredTraceSuite({
              source: longErr,
              configPath: "proofseam.toml",
              cwd: dir,
            }),
            runDeclaredTraceSuite({
              source: waited,
              configPath: "proofseam.toml",
              cwd: dir,
            }),
          ],
          { concurrency: 2 }
        );
        assert.isTrue(longRes.ok);
        const longC = longRes.comparisons[0];
        assert.isDefined(longC);
        assert.isTrue(longC.stderr?.truncated?.candidate === true);
        assert.include(longC.stderr?.candidate ?? "", "ERR_HEAD:");
        assert.include(longC.stderr?.candidate ?? "", ":ERR_TAIL");
        assert.isBelow((longC.stderr?.candidate ?? "").length, 2500);
        assert.isTrue(waitedRes.ok);
      })
    )
);

it.live(
  "declared trace runner passes argv literally, shares identical env, and is order-independent",
  () =>
    withTempDir((dir) =>
      E.gen(function* () {
        const script = writeFile(dir, "producer.mjs", PRODUCER_SCRIPT);
        const metaArg = "$(echo injected); exit 99 'quoted'";
        const refOut = path.join(dir, "ref-meta.json");
        const candOut = path.join(dir, "cand-meta.json");
        const envToml = makeToml({
          reference: [NODE_BIN, script, "echo-env-arg", metaArg, refOut],
          candidate: [NODE_BIN, script, "echo-env-arg", metaArg, candOut],
        });
        const envRes = yield* runDeclaredTraceSuite({
          source: envToml,
          configPath: "proofseam.toml",
          cwd: dir,
        });
        assert.isTrue(envRes.ok);
        const refMeta = parseStrictJson(fs.readFileSync(refOut, "utf8"));
        const candMeta = parseStrictJson(fs.readFileSync(candOut, "utf8"));
        assert.isTrue(R.isSuccess(refMeta) && R.isSuccess(candMeta));
        if (R.isSuccess(refMeta) && R.isSuccess(candMeta)) {
          assert.deepStrictEqual(refMeta.success, candMeta.success);
          const obs = yield* Sc.decodeUnknownEffect(
            Sc.Struct({
              arg: Sc.String,
              name: Sc.String,
              maxTicks: Sc.String,
              rowsMin: Sc.String,
              rowsMax: Sc.String,
            })
          )(refMeta.success);
          assert.strictEqual(obs.arg, metaArg);
          assert.strictEqual(obs.name, "sample");
          assert.strictEqual(obs.maxTicks, "3");
          assert.strictEqual(obs.rowsMin, "3");
          assert.strictEqual(obs.rowsMax, "3");
        }

        const cases = [
          makeToml({
            reference: [NODE_BIN, script, "ok"],
            candidate: [NODE_BIN, script, "ok"],
          }),
          makeToml({
            reference: [NODE_BIN, script, "ok"],
            candidate: [NODE_BIN, script, "mutate", "1:x"],
          }),
          makeToml({
            reference: [NODE_BIN, script, "nonzero-after-complete"],
            candidate: [
              NODE_BIN,
              script,
              "stderr-overflow",
              String(MAX_DECLARED_STDERR_BYTES),
            ],
          }),
        ];
        const parsedCases = yield* exhaustive({
          axes: { source: cases },
          prop: ({ source }) =>
            E.gen(function* () {
              const [r0, r1, r2] = yield* E.all(
                [
                  runDeclaredTraceSuite({
                    source,
                    configPath: "proofseam.toml",
                    cwd: dir,
                    order: "parallel",
                  }),
                  runDeclaredTraceSuite({
                    source,
                    configPath: "proofseam.toml",
                    cwd: dir,
                    order: "ref-first",
                  }),
                  runDeclaredTraceSuite({
                    source,
                    configPath: "proofseam.toml",
                    cwd: dir,
                    order: "candidate-first",
                  }),
                ],
                { concurrency: 2 }
              );
              if (S.includes("nonzero-after-complete")(source))
                assert.strictEqual(
                  r0.comparisons[0]?.refusal?.side,
                  "reference"
                );
              const normalize = (r: typeof r0) =>
                A.map(r.comparisons, (x) => ({
                  name: x.name,
                  verdict: x.verdict,
                  firstDifference: x.firstDifference,
                  coverage: x.coverage,
                  tolerances: x.tolerances,
                  plantedFaults: x.plantedFaults,
                  counts: x.counts,
                  refusalCode: x.refusal?.code ?? null,
                  refusalSide: x.refusal?.side ?? null,
                  refusalField: x.refusal?.field ?? null,
                }));
              assert.deepStrictEqual(normalize(r1), normalize(r0));
              assert.deepStrictEqual(normalize(r2), normalize(r0));
            }),
        });
        assert.strictEqual(parsedCases._tag, "Passed");
      })
    )
);

it.live(
  "trace-diff CLI handles --config, --name, formats, errors, and preserves legacy flags",
  () =>
    withTempDir((dir) =>
      E.gen(function* () {
        const script = writeFile(dir, "producer.mjs", PRODUCER_SCRIPT);
        const multiToml =
          makeToml({
            name: "passing_one",
            reference: [NODE_BIN, script, "ok"],
            candidate: [NODE_BIN, script, "ok"],
          }) +
          "\n" +
          makeToml({
            name: "failing_one",
            reference: [NODE_BIN, script, "ok"],
            candidate: [NODE_BIN, script, "stderr-only"],
          });
        writeFile(dir, "proofseam.toml", multiToml);
        writeFile(dir, "empty.toml", "");

        const [allRes, oneRes, textRes] = yield* E.all(
          [
            runCli([
              "trace-diff",
              "--cwd",
              dir,
              "--config",
              "proofseam.toml",
              "--json",
            ]),
            runCli([
              "trace-diff",
              "--cwd",
              dir,
              "--config",
              "proofseam.toml",
              "--name",
              "passing_one",
              "--json",
            ]),
            runCli(["trace-diff", "--cwd", dir, "--config", "proofseam.toml"]),
          ],
          { concurrency: 2 }
        );
        assert.strictEqual(allRes.exitCode, 1);
        const parsedAllRes = parseStrictJson(allRes.output);
        assert.isTrue(R.isSuccess(parsedAllRes));
        if (R.isSuccess(parsedAllRes)) {
          const parsedAll = yield* Sc.decodeUnknownEffect(
            Sc.Struct({
              ok: Sc.Boolean,
              comparisons: Sc.Array(Sc.Struct({ name: Sc.String })),
            })
          )(parsedAllRes.success);
          assert.isFalse(parsedAll.ok);
          assert.strictEqual(parsedAll.comparisons.length, 2);
        }

        assert.strictEqual(oneRes.exitCode, 0);
        assert.isTrue(oneRes.declaredTraceDiff?.ok === true);

        assert.strictEqual(textRes.exitCode, 1);
        assert.include(textRes.output, "passing_one equivalent");
        assert.include(textRes.output, "failing_one refused");
        assert.include(textRes.output, "not read as trace");

        assert.isDefined(oneRes.declaredTraceDiff);
        assert.include(
          formatDeclaredTraceText(oneRes.declaredTraceDiff),
          "passing_one equivalent"
        );
        assert.include(
          formatDeclaredTraceMarkdown(oneRes.declaredTraceDiff),
          "PASS"
        );
        const firstComparison = oneRes.declaredTraceDiff.comparisons[0];
        assert.isDefined(firstComparison);
        const mdEscaped = formatDeclaredTraceMarkdown({
          ...oneRes.declaredTraceDiff,
          config: "a|b\nc.toml",
          comparisons: [
            {
              ...firstComparison,
              name: "n|1\nline",
              refusal: {
                code: "producer",
                reason: "err|pipe\r\nnext",
                message: "err|pipe\r\nnext",
              },
            },
          ],
        });
        assert.include(mdEscaped, "`a\\|b c.toml`");
        assert.include(mdEscaped, "`n\\|1 line`");
        assert.include(mdEscaped, "`err\\|pipe next`");
        const tableLines = A.filter(S.split(mdEscaped, "\n"), (l) =>
          S.startsWith("|")(l)
        );
        assert.lengthOf(tableLines, 3);

        const usageCases: ReadonlyArray<ReadonlyArray<string>> = [
          [
            "trace-diff",
            "--cwd",
            dir,
            "--config",
            "proofseam.toml",
            "--name",
            "missing",
          ],
          ["trace-diff", "--cwd", dir, "--config", "empty.toml"],
          ["trace-diff", "--cwd", dir, "--name", "passing_one"],
          [
            "trace-diff",
            "--cwd",
            dir,
            "--config",
            "proofseam.toml",
            "--json",
            "--markdown",
          ],
          [
            "trace-diff",
            "--cwd",
            dir,
            "--config",
            "missing.toml",
            "--ref-cmd",
            "a",
          ],
          [
            "trace-diff",
            "--cwd",
            dir,
            "--config",
            "missing.toml",
            "--port-cmd",
            "a",
          ],
          [
            "trace-diff",
            "--cwd",
            dir,
            "--config",
            "missing.toml",
            "--ref-trace",
            "a",
          ],
          [
            "trace-diff",
            "--cwd",
            dir,
            "--config",
            "missing.toml",
            "--port-trace",
            "a",
          ],
          [
            "trace-diff",
            "--cwd",
            dir,
            "--config",
            "missing.toml",
            "--tolerance",
            "exact",
          ],
          ["trace-diff", "--cwd", dir, "--config", "missing.toml", "--float32"],
          [
            "trace-diff",
            "--cwd",
            dir,
            "--config",
            "missing.toml",
            "--min-ticks",
            "1",
          ],
          [
            "trace-diff",
            "--cwd",
            dir,
            "--config",
            "missing.toml",
            "--max-ticks",
            "1",
          ],
          [
            "trace-diff",
            "--cwd",
            dir,
            "--config",
            "missing.toml",
            "--seed",
            "1",
          ],
          [
            "trace-diff",
            "--cwd",
            dir,
            "--config",
            "missing.toml",
            "--timeout-ms",
            "1",
          ],
          [
            "trace-diff",
            "--cwd",
            dir,
            "--config",
            "missing.toml",
            "--audit-timeout-ms",
            "1000",
          ],
          [
            "trace-diff",
            "--cwd",
            dir,
            "--config",
            "missing.toml",
            "--require-state-revisit",
          ],
          [
            "trace-diff",
            "--cwd",
            dir,
            "--config",
            "missing.toml",
            "--seam",
            "s",
          ],
          [
            "trace-diff",
            "--cwd",
            dir,
            "--config",
            "missing.toml",
            "--out-receipt",
            "r",
          ],
          [
            "trace-diff",
            "--cwd",
            dir,
            "--config",
            "missing.toml",
            "--out-vector",
            "v",
          ],
        ];
        const usageCheck = yield* exhaustive({
          axes: { args: usageCases },
          prop: ({ args }) =>
            E.gen(function* () {
              const res = yield* E.result(runCli(args));
              assert.isTrue(R.isFailure(res), A.join(args, " "));
              if (R.isFailure(res)) {
                assert.strictEqual(
                  res.failure.code,
                  "usage",
                  A.join(args, " ")
                );
                if (A.contains(args, "--name") && !A.contains(args, "--config"))
                  assert.include(
                    res.failure.message,
                    "--name requires --config"
                  );
              }
            }),
        });
        assert.strictEqual(usageCheck._tag, "Passed");

        const traceLine = encodeTraceJson({ tick: 0, state: { v: 1 } }) + "\n";
        writeFile(dir, "ref.jsonl", traceLine);
        writeFile(dir, "port.jsonl", traceLine);
        const legacyRes = yield* runCli([
          "trace-diff",
          "--cwd",
          dir,
          "--ref-trace",
          "ref.jsonl",
          "--port-trace",
          "port.jsonl",
          "--json",
        ]);
        assert.strictEqual(legacyRes.exitCode, 0);
        assert.strictEqual(legacyRes.traceDiff?.verdict, "equivalent");
      })
    )
);
