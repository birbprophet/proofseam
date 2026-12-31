import { execFileSync, spawn, spawnSync } from "node:child_process";
import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";

import { assert, it } from "@effect/vitest";
import * as Arr from "effect/Array";
import * as Clock from "effect/Clock";
import * as Effect from "effect/Effect";
import * as Option from "effect/Option";
import * as P from "effect/Predicate";
import * as Str from "effect/String";

import { exhaustive } from "../../core/src/exhaustive.fake.ts";
import {
  DEFAULT_DIFF_EVENT,
  DEFAULT_DIFF_PERIOD,
  DEFAULT_DIFF_TOP,
  DEFAULT_LIMIT_CAPS,
  DEFAULT_LIMIT_FLAGS,
  DEFAULT_SAMPLE_FILE_TIMEOUT_MS,
  MAX_LIMITS_JOBS,
  PINNED_ARENA_COUNTS,
  PINNED_ARENA_TARBALL,
  PINNED_ARENA_TARBALL_SHA256,
  buildPairSchedule,
  classifyLimitProbe,
  classifyParityExit,
  compareLimits,
  computePairedComparison,
  computeStats,
  countProfileWarnings,
  diffParityCase,
  diffPerfSamples,
  evaluateParityVerdict,
  findMinAcceptedLimit,
  formatLimitRow,
  normalizeRustSymbol,
  parseDiffArgs,
  parseLimitsArgs,
  parsePerfReport,
  parseSha256Sums,
  resolveBuildPaths,
  type LimitFlag,
  type ParityExpected,
  type ParityOutcome,
} from "./arena-kcheck.ts";

const TIMEOUT = 60_000;
const SCRIPT = path.resolve(import.meta.dirname, "./arena-kcheck.ts");
const EXPECTED_AXES: ReadonlyArray<ParityExpected> = ["accept", "reject"];
const OUTCOME_AXES: ReadonlyArray<ParityOutcome> = [
  "accept",
  "reject",
  "policy",
  "io",
  "timeout",
  "signal",
  "error",
];
const EXIT_CODES: ReadonlyArray<number | null> = [null, 0, 1, 2, 3, 42];

const outcomeExitCode = (outcome: ParityOutcome): number | null => {
  if (outcome === "accept") return 0;
  if (outcome === "reject") return 1;
  if (outcome === "io") return 2;
  if (outcome === "policy") return 3;
  if (outcome === "timeout" || outcome === "signal") return null;
  return 99;
};

it.effect(
  "buildPairSchedule alternates AB/BA across every pair count",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: {
          pairs: [0, 1, 2, 3, 4, 5, 8],
        },
        prop: ({ pairs }) =>
          Effect.sync(() => {
            const schedule = buildPairSchedule(pairs);
            assert.strictEqual(schedule.length, pairs);
            for (let i = 0; i < schedule.length; i += 1) {
              const pair = schedule[i];
              assert.isDefined(pair);
              const expectedFirst = i % 2 === 0 ? "ref" : "cand";
              const expectedSecond = i % 2 === 0 ? "cand" : "ref";
              assert.deepStrictEqual(pair, [expectedFirst, expectedSecond]);
            }
            const abCount = Arr.filter(schedule, (p) => p[0] === "ref").length;
            const baCount = Arr.filter(schedule, (p) => p[0] === "cand").length;
            assert.strictEqual(abCount, Math.ceil(pairs / 2));
            assert.strictEqual(baCount, Math.floor(pairs / 2));
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  TIMEOUT
);

it.effect(
  "computeStats and computePairedComparison satisfy order and delta invariants",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: {
          a: [10, 20, 40],
          b: [10, 25, 30],
          c: [5, 20, 50],
          shift: [-10, 0, 15],
        },
        prop: ({ a, b, c, shift }) =>
          Effect.sync(() => {
            const vals = [a, b, c];
            const stats = computeStats(vals);
            assert.isTrue(stats.min <= stats.median);
            assert.isTrue(stats.median <= stats.max);
            assert.strictEqual(stats.spread, stats.max - stats.min);

            const shifted = computeStats(Arr.map(vals, (v) => v + shift));
            assert.strictEqual(shifted.min, stats.min + shift);
            assert.strictEqual(shifted.max, stats.max + shift);
            assert.strictEqual(shifted.median, stats.median + shift);
            assert.strictEqual(shifted.spread, stats.spread);

            const comp = computePairedComparison([
              { ref: a, cand: a + shift },
              { ref: b, cand: b + shift },
              { ref: c, cand: c + shift },
            ]);
            assert.strictEqual(comp.delta.min, shift);
            assert.strictEqual(comp.delta.max, shift);
            assert.strictEqual(comp.delta.median, shift);
            assert.strictEqual(comp.delta.spread, 0);
            const expectedPct = (shift / stats.median) * 100;
            assert.isTrue(Math.abs(comp.pctMedian - expectedPct) < 1e-9);
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      assert.deepStrictEqual(computeStats([]), {
        min: 0,
        max: 0,
        median: 0,
        spread: 0,
      });
      assert.strictEqual(computeStats([1, 2, 3, 10]).median, 2.5);
    }),
  TIMEOUT
);

it.effect(
  "classifyParityExit, diffParityCase, and evaluateParityVerdict fail closed across all states",
  () =>
    Effect.gen(function* () {
      const exitVerdict = yield* exhaustive({
        axes: {
          code: EXIT_CODES,
          timedOut: [false, true] as const,
        },
        prop: ({ code, timedOut }) =>
          Effect.sync(() => {
            const actual = classifyParityExit({ exitCode: code, timedOut });
            if (timedOut) {
              assert.strictEqual(actual, "timeout");
            } else if (code === null) {
              assert.strictEqual(actual, "signal");
            } else if (code === 0) {
              assert.strictEqual(actual, "accept");
            } else if (code === 1) {
              assert.strictEqual(actual, "reject");
            } else if (code === 2) {
              assert.strictEqual(actual, "io");
            } else if (code === 3) {
              assert.strictEqual(actual, "policy");
            } else {
              assert.strictEqual(actual, "error");
            }
          }),
      });
      assert.strictEqual(
        exitVerdict._tag,
        "Passed",
        JSON.stringify(exitVerdict)
      );

      const diffVerdict = yield* exhaustive({
        axes: {
          expected: EXPECTED_AXES,
          refOutcome: OUTCOME_AXES,
          candOutcome: OUTCOME_AXES,
          sameStdout: [true, false] as const,
          failOnDiff: [true, false] as const,
        },
        prop: ({ expected, refOutcome, candOutcome, sameStdout, failOnDiff }) =>
          Effect.sync(() => {
            const refRes = {
              outcome: refOutcome,
              exitCode: outcomeExitCode(refOutcome),
              stdoutSha256: "aaa",
            };
            const candRes = {
              outcome: candOutcome,
              exitCode: outcomeExitCode(candOutcome),
              stdoutSha256: sameStdout ? "aaa" : "bbb",
            };
            const kind = diffParityCase({
              expected,
              refResult: refRes,
              candResult: candRes,
            });
            const wrongAccepts =
              expected === "reject" && candOutcome === "accept"
                ? ["bad/x"]
                : [];
            const diffs = kind === "match" ? [] : [{ kind }];
            const evalRes = evaluateParityVerdict({
              wrongAccepts,
              diffs,
              failOnDiff,
            });

            if (expected === "reject" && candOutcome === "accept") {
              assert.strictEqual(kind, "wrong_accept");
              assert.isFalse(evalRes.ok);
            } else if (
              refOutcome === "accept" &&
              candOutcome === "accept" &&
              !sameStdout
            ) {
              assert.strictEqual(kind, "accept_stdout_mismatch");
              assert.isFalse(evalRes.ok);
            } else if (refOutcome === candOutcome) {
              assert.strictEqual(kind, "match");
              assert.isTrue(evalRes.ok);
            } else if (
              (expected === "accept" && candOutcome === "accept") ||
              (expected === "reject" && candOutcome === "reject")
            ) {
              assert.strictEqual(kind, "gain");
              assert.strictEqual(evalRes.ok, !failOnDiff);
            } else if (
              (expected === "accept" && refOutcome === "accept") ||
              (expected === "reject" && refOutcome === "reject")
            ) {
              assert.strictEqual(kind, "regression");
              assert.isFalse(evalRes.ok);
            } else {
              assert.strictEqual(kind, "other_diff");
              assert.isFalse(evalRes.ok);
            }
          }),
      });
      assert.strictEqual(
        diffVerdict._tag,
        "Passed",
        JSON.stringify(diffVerdict)
      );
    }),
  TIMEOUT
);

it("resolveBuildPaths, parseSha256Sums, countProfileWarnings, and pinned Arena constants hold", () => {
  const def = resolveBuildPaths({
    repoFlag: "",
    outDirFlag: "",
    defaultRoot: "/tmp/sample-repo",
  });
  assert.strictEqual(def.repoDir, path.resolve("/tmp/sample-repo"));
  assert.strictEqual(def.rustDir, path.resolve("/tmp/sample-repo/rust"));
  assert.strictEqual(
    def.outDir,
    path.resolve("/tmp/sample-repo/rust/target/arena")
  );

  const custom = resolveBuildPaths({
    repoFlag: "/tmp/other",
    outDirFlag: "/tmp/out",
    defaultRoot: "/tmp/base",
  });
  assert.strictEqual(custom.repoDir, path.resolve("/tmp/other"));
  assert.strictEqual(custom.rustDir, path.resolve("/tmp/other/rust"));
  assert.strictEqual(custom.outDir, path.resolve("/tmp/out"));

  const sums = parseSha256Sums(
    Arr.join(
      [
        `${PINNED_ARENA_TARBALL_SHA256}  ${PINNED_ARENA_TARBALL}`,
        "08ba5bcf28eed731b5861392c6e13b1a35f1ffef94d1f1872230b3f895636883 *init.ndjson",
        "not-a-sum line",
        "",
      ],
      "\n"
    )
  );
  assert.strictEqual(
    sums.get(PINNED_ARENA_TARBALL),
    PINNED_ARENA_TARBALL_SHA256
  );
  assert.strictEqual(
    sums.get("init.ndjson"),
    "08ba5bcf28eed731b5861392c6e13b1a35f1ffef94d1f1872230b3f895636883"
  );
  assert.strictEqual(sums.size, 2);

  assert.strictEqual(
    countProfileWarnings(
      "warning: profile mismatch for foo\ninfo: ok\nwarning: no profile data available\n"
    ),
    2
  );
  assert.strictEqual(countProfileWarnings("Finished release target\n"), 0);
  assert.strictEqual(
    PINNED_ARENA_COUNTS.good + PINNED_ARENA_COUNTS.bad,
    PINNED_ARENA_COUNTS.total
  );
  assert.strictEqual(PINNED_ARENA_COUNTS.total, 492);
});

it.effect(
  "parity CLI records receipts and fails closed on wrong accepts and regressions",
  () =>
    Effect.acquireUseRelease(
      Effect.sync(() =>
        fs.realpathSync(
          fs.mkdtempSync(path.join(os.tmpdir(), "arena-parity-mbt-"))
        )
      ),
      (dir) =>
        Effect.sync(() => {
          const corpus = path.join(dir, "corpus");
          fs.mkdirSync(path.join(corpus, "good"), { recursive: true });
          fs.mkdirSync(path.join(corpus, "bad"), { recursive: true });
          fs.writeFileSync(path.join(corpus, "good", "a.ndjson"), "{}\n");
          fs.writeFileSync(path.join(corpus, "bad", "b.ndjson"), "{}\n");

          const makeStub = (name: string, body: string): string => {
            const p = path.join(dir, name);
            fs.writeFileSync(p, `#!/bin/sh\n${body}\n`, { mode: 0o755 });
            return p;
          };

          const goodBin = makeStub(
            "good.sh",
            'for a in "$@"; do f="$a"; done\ncase "$f" in */good/*) echo ok; exit 0;; *) echo err >&2; exit 1;; esac'
          );
          const wrongAcceptBin = makeStub("wrong.sh", "echo ok; exit 0");
          const regressBin = makeStub("regress.sh", "echo err >&2; exit 1");

          const okJson = path.join(dir, "ok.json");
          const okOut = execFileSync(
            "bun",
            [
              "run",
              SCRIPT,
              "parity",
              "--bin",
              goodBin,
              "--ref",
              goodBin,
              "--corpus-dir",
              corpus,
              "--json",
              okJson,
            ],
            { encoding: "utf8" }
          );
          assert.isTrue(Str.includes("good_accept=1/1")(okOut));
          assert.isTrue(Str.includes("bad_reject=1/1 wrong_accept=0")(okOut));
          assert.isTrue(Str.includes("status=ok")(okOut));
          assert.isTrue(fs.existsSync(okJson));

          const wrongRes = spawnSync(
            "bun",
            [
              "run",
              SCRIPT,
              "parity",
              "--bin",
              wrongAcceptBin,
              "--ref",
              goodBin,
              "--corpus-dir",
              corpus,
            ],
            { encoding: "utf8" }
          );
          assert.strictEqual(wrongRes.status, 1);
          assert.isTrue(Str.includes("wrong_accept=1")(wrongRes.stdout));
          assert.isTrue(Str.includes("bad/b.ndjson")(wrongRes.stdout));

          const regressRes = spawnSync(
            "bun",
            [
              "run",
              SCRIPT,
              "parity",
              "--bin",
              regressBin,
              "--ref",
              goodBin,
              "--corpus-dir",
              corpus,
            ],
            { encoding: "utf8" }
          );
          assert.strictEqual(regressRes.status, 1);
          assert.isTrue(Str.includes("regression")(regressRes.stdout));

          const dryRes = spawnSync(
            "bun",
            [
              "run",
              SCRIPT,
              "parity",
              "--bin",
              goodBin,
              "--corpus-dir",
              corpus,
              "--dry-run",
            ],
            { encoding: "utf8" }
          );
          assert.strictEqual(dryRes.status, 0);
          assert.isTrue(Str.includes("status=dry-run")(dryRes.stdout));
        }),
      (dir) =>
        Effect.sync(() => {
          fs.rmSync(dir, { recursive: true, force: true });
        })
    ),
  TIMEOUT
);

it("parseDiffArgs and parseLimitsArgs validate options and fail closed on invalid args", () => {
  const diffHelp = parseDiffArgs(["--help"]);
  assert.isTrue(diffHelp.ok && diffHelp.help);

  const diffMin = parseDiffArgs(["--ref", "/bin/ref"]);
  assert.isTrue(diffMin.ok && !diffMin.help);
  if (diffMin.ok && !diffMin.help) {
    assert.strictEqual(diffMin.value.refBin, "/bin/ref");
    assert.strictEqual(diffMin.value.period, DEFAULT_DIFF_PERIOD);
    assert.strictEqual(DEFAULT_DIFF_PERIOD, 1_000_000);
    assert.strictEqual(diffMin.value.event, DEFAULT_DIFF_EVENT);
    assert.strictEqual(DEFAULT_DIFF_EVENT, "instructions:u");
    assert.strictEqual(diffMin.value.top, DEFAULT_DIFF_TOP);
    assert.strictEqual(DEFAULT_DIFF_TOP, 30);
    assert.strictEqual(diffMin.value.jobs, "1");
  }

  const diffFull = parseDiffArgs([
    "--ref",
    "/bin/ref",
    "--bin",
    "/bin/cand",
    "--corpus",
    "init",
    "--period",
    "500000",
    "--event",
    "cycles:u",
    "--top",
    "15",
    "--jobs",
    "2",
    "--input",
    "custom=/tmp/c.ndjson",
    "--allow-axiom",
    "Classical.choice",
    "--strict-axioms",
    "--parse-only",
    "--extra-arg",
    "--foo",
    "--",
    "--max-steps",
    "999",
  ]);
  assert.isTrue(diffFull.ok && !diffFull.help);
  if (diffFull.ok && !diffFull.help) {
    assert.strictEqual(diffFull.value.corpus, "init");
    assert.strictEqual(diffFull.value.period, 500_000);
    assert.strictEqual(diffFull.value.event, "cycles:u");
    assert.strictEqual(diffFull.value.top, 15);
    assert.strictEqual(diffFull.value.jobs, "2");
    assert.deepStrictEqual(diffFull.value.explicitInputs, [
      { name: "custom", path: "/tmp/c.ndjson" },
    ]);
    assert.deepStrictEqual(diffFull.value.extraArgs, [
      "--allow-axiom",
      "Classical.choice",
      "--strict-axioms",
      "--parse-only",
      "--foo",
      "--max-steps",
      "999",
    ]);
  }

  const badDiffCases: ReadonlyArray<ReadonlyArray<string>> = [
    [],
    ["--bin", "/bin/cand"],
    ["--ref"],
    ["--ref", "/bin/ref", "-F", "99"],
    ["--ref", "/bin/ref", "--freq", "99"],
    ["--ref", "/bin/ref", "--period", "0"],
    ["--ref", "/bin/ref", "--period", "-5"],
    ["--ref", "/bin/ref", "--period", "abc"],
    ["--ref", "/bin/ref", "--period", "99999999999999999999"],
    ["--ref", "/bin/ref", "--event", "   "],
    ["--ref", "/bin/ref", "--top", "0"],
    ["--ref", "/bin/ref", "--jobs", "0"],
    ["--ref", "/bin/ref", "--input", "missing-equals"],
    ["--ref", "/bin/ref", "--input", "=only-path"],
    ["--ref", "/bin/ref", "--input", "only-name="],
    ["--ref", "/bin/ref", "--unknown"],
  ];
  for (const argv of badDiffCases) {
    const res = parseDiffArgs(argv);
    assert.isFalse(
      res.ok,
      `expected diff args to fail: ${Arr.join(argv, " ")}`
    );
  }

  const limHelp = parseLimitsArgs(["-h"]);
  assert.isTrue(limHelp.ok && limHelp.help);

  const limMin = parseLimitsArgs(["--ref", "/bin/ref"]);
  assert.isTrue(limMin.ok && !limMin.help);
  if (limMin.ok && !limMin.help) {
    assert.deepStrictEqual(limMin.value.flags, DEFAULT_LIMIT_FLAGS);
    assert.deepStrictEqual(DEFAULT_LIMIT_FLAGS, [
      "max-steps",
      "max-depth",
      "max-nodes",
    ]);
    assert.isTrue(limMin.value.failOnRegression);
    assert.isUndefined(limMin.value.sample);
    assert.isUndefined(limMin.value.maxCap);
    assert.isUndefined(limMin.value.fileTimeoutMs);
    assert.strictEqual(limMin.value.jobs, "1");
  }

  const limFull = parseLimitsArgs([
    "--ref",
    "/bin/ref",
    "--bin",
    "/bin/cand",
    "--files",
    "a.ndjson",
    "b.ndjson,c.ndjson",
    "--sample",
    "2",
    "--flags",
    "steps,max-depth,steps",
    "--flags",
    "nodes",
    "--max-cap",
    "4096",
    "--timeout-ms",
    "5000",
    "--file-timeout-ms",
    "15000",
    "--jobs",
    "4",
    "--no-fail-on-regression",
  ]);
  assert.isTrue(limFull.ok && !limFull.help);
  if (limFull.ok && !limFull.help) {
    assert.deepStrictEqual(limFull.value.files, [
      "a.ndjson",
      "b.ndjson",
      "c.ndjson",
    ]);
    assert.strictEqual(limFull.value.sample, 2);
    assert.deepStrictEqual(limFull.value.flags, [
      "max-steps",
      "max-depth",
      "max-nodes",
    ]);
    assert.strictEqual(limFull.value.maxCap, 4096);
    assert.strictEqual(limFull.value.timeoutMs, 5000);
    assert.strictEqual(limFull.value.fileTimeoutMs, 15000);
    assert.strictEqual(limFull.value.jobs, "4");
    assert.isFalse(limFull.value.failOnRegression);
  }

  const limMaxJobs = parseLimitsArgs([
    "--ref",
    "/bin/ref",
    "--jobs",
    String(MAX_LIMITS_JOBS),
  ]);
  assert.isTrue(limMaxJobs.ok && !limMaxJobs.help);
  assert.strictEqual(DEFAULT_SAMPLE_FILE_TIMEOUT_MS, 60_000);
  assert.strictEqual(MAX_LIMITS_JOBS, 64);

  const limReEnable = parseLimitsArgs([
    "--ref",
    "/bin/ref",
    "--no-fail-on-regression",
    "--fail-on-regression",
  ]);
  assert.isTrue(limReEnable.ok && !limReEnable.help);
  if (limReEnable.ok && !limReEnable.help) {
    assert.isTrue(limReEnable.value.failOnRegression);
  }

  const badLimitsCases: ReadonlyArray<ReadonlyArray<string>> = [
    [],
    ["--ref"],
    ["--ref", "/bin/ref", "--files"],
    ["--ref", "/bin/ref", "--flags", ""],
    ["--ref", "/bin/ref", "--flags", "bogus"],
    ["--ref", "/bin/ref", "--sample", "0"],
    ["--ref", "/bin/ref", "--max-cap", "0"],
    ["--ref", "/bin/ref", "--max-cap", "99999999999999999999"],
    ["--ref", "/bin/ref", "--timeout-ms", "0"],
    ["--ref", "/bin/ref", "--file-timeout-ms", "0"],
    ["--ref", "/bin/ref", "--file-timeout-ms", "-10"],
    ["--ref", "/bin/ref", "--file-timeout-ms", "abc"],
    ["--ref", "/bin/ref", "--file-timeout-ms", "99999999999999999999"],
    ["--ref", "/bin/ref", "--jobs", "0"],
    ["--ref", "/bin/ref", "--jobs", "-1"],
    ["--ref", "/bin/ref", "--jobs", "1.5"],
    ["--ref", "/bin/ref", "--jobs", "abc"],
    ["--ref", "/bin/ref", "--jobs", String(MAX_LIMITS_JOBS + 1)],
    ["--ref", "/bin/ref", "--jobs", "999999"],
    ["--ref", "/bin/ref", "--extra-arg", "-j"],
    ["--ref", "/bin/ref", "--extra-arg", "-j8"],
    ["--ref", "/bin/ref", "--extra-arg", "-j=8"],
    ["--ref", "/bin/ref", "--extra-arg", "--jobs"],
    ["--ref", "/bin/ref", "--extra-arg", "--jobs=8"],
    ["--ref", "/bin/ref", "--unknown"],
  ];
  for (const argv of badLimitsCases) {
    const res = parseLimitsArgs(argv);
    assert.isFalse(
      res.ok,
      `expected limits args to fail: ${Arr.join(argv, " ")}`
    );
  }

  for (const flag of DEFAULT_LIMIT_FLAGS) {
    assert.isTrue(Number.isSafeInteger(DEFAULT_LIMIT_CAPS[flag]));
    assert.isTrue(DEFAULT_LIMIT_CAPS[flag] >= 1);
  }
});

it.effect(
  "normalizeRustSymbol, parsePerfReport, and diffPerfSamples preserve symbol alignment and delta invariants",
  () =>
    Effect.gen(function* () {
      assert.strictEqual(
        normalizeRustSymbol(
          "  proofseam_kcheck_core::nbe::whnf::h0123456789abcdef  "
        ),
        "proofseam_kcheck_core::nbe::whnf"
      );
      assert.strictEqual(
        normalizeRustSymbol(
          "foo::h0123456789abcdef::{{closure}}::hfedcba9876543210"
        ),
        "foo::{{closure}}"
      );
      assert.strictEqual(
        normalizeRustSymbol(
          "alloc::vec::Vec<crate::Term::h0011223344556677>::push::h8899aabbccddeeff"
        ),
        "alloc::vec::Vec<crate::Term>::push"
      );
      assert.strictEqual(
        normalizeRustSymbol("foo::helper_1234567890abcdef"),
        "foo::helper_1234567890abcdef"
      );
      assert.strictEqual(
        normalizeRustSymbol("foo::h0123456789abcdefg"),
        "foo::h0123456789abcdefg"
      );
      assert.strictEqual(
        normalizeRustSymbol("foo::h0123456789ABCDE"),
        "foo::h0123456789ABCDE"
      );

      const report = Arr.join(
        [
          "# To display the perf.data header info",
          "# Overhead  Period  Samples  Command  Shared Object  Symbol",
          "",
          "  60.00%    60000000   60  kcheck  kcheck  [.] proofseam_kcheck_core::whnf::h1111111111111111",
          "  20.00%\t20000000\t20\tkcheck\tkcheck\t[.]\tproofseam_kcheck_core::whnf::h2222222222222222",
          "  15.00%    15000000   15  kcheck  [kernel.kallsyms]  [k] do_syscall_64",
          "   5.00%     5000000    5  [.] libc::memcpy::h3333333333333333",
        ],
        "\n"
      );
      const parsed = parsePerfReport(report);
      assert.isTrue(parsed.ok);
      assert.deepStrictEqual(parsed.samples, [
        {
          symbol: "proofseam_kcheck_core::whnf",
          period: 60_000_000,
          samples: 60,
        },
        {
          symbol: "proofseam_kcheck_core::whnf",
          period: 20_000_000,
          samples: 20,
        },
        { symbol: "do_syscall_64", period: 15_000_000, samples: 15 },
        { symbol: "libc::memcpy", period: 5_000_000, samples: 5 },
      ]);

      const malformedLines = [
        "not a perf report line",
        "12.34%  abc  1  kcheck  kcheck  [.] foo",
        "12.34%  -100  1  kcheck  kcheck  [.] foo",
        "12.34%  1000  1  kcheck  kcheck  no_marker_symbol",
        "12.34%  1000  1  [.]    ",
        "12.34%  99999999999999999999  1  kcheck  kcheck  [.] foo",
      ];
      for (const bad of malformedLines) {
        const res = parsePerfReport(bad);
        assert.isFalse(res.ok, `expected parsePerfReport to fail on: ${bad}`);
      }

      const uniqueCheck = diffPerfSamples({
        refSamples: [
          { symbol: "only_ref::h0123456789abcdef", period: 100, samples: 1 },
        ],
        candSamples: [
          { symbol: "only_cand::hfedcba9876543210", period: 250, samples: 2 },
        ],
      });
      assert.strictEqual(uniqueCheck.refTotal, 100);
      assert.strictEqual(uniqueCheck.candTotal, 250);
      assert.strictEqual(uniqueCheck.deltaTotal, 150);
      assert.strictEqual(uniqueCheck.rows[0]?.symbol, "only_cand");
      assert.strictEqual(uniqueCheck.rows[0]?.delta, 250);
      assert.isNull(uniqueCheck.rows[0]?.deltaPct);
      assert.strictEqual(uniqueCheck.rows[1]?.symbol, "only_ref");
      assert.strictEqual(uniqueCheck.rows[1]?.delta, -100);
      assert.strictEqual(uniqueCheck.rows[1]?.deltaPct, -100);

      const tieCheck = diffPerfSamples({
        refSamples: [
          { symbol: "zeta", period: 100, samples: 1 },
          { symbol: "alpha", period: 100, samples: 1 },
        ],
        candSamples: [
          { symbol: "zeta", period: 150, samples: 1 },
          { symbol: "alpha", period: 50, samples: 1 },
        ],
      });
      assert.deepStrictEqual(
        Arr.map(tieCheck.rows, (r) => r.symbol),
        ["alpha", "zeta"]
      );

      const verdict = yield* exhaustive({
        axes: {
          aRef: [0, 50, 200],
          aCand: [0, 100, 150],
          bRef: [10, 100],
          bCand: [10, 250],
          top: [0, 1, 2, 5],
        },
        prop: ({ aRef, aCand, bRef, bCand, top }) =>
          Effect.sync(() => {
            const diff = diffPerfSamples({
              refSamples: [
                { symbol: "symA::h0000000000000001", period: aRef, samples: 1 },
                { symbol: "symB::h0000000000000002", period: bRef, samples: 1 },
              ],
              candSamples: [
                {
                  symbol: "symA::haaaaaaaaaaaaaaaa",
                  period: aCand,
                  samples: 1,
                },
                {
                  symbol: "symB::hbbbbbbbbbbbbbbbb",
                  period: bCand,
                  samples: 1,
                },
              ],
              top,
            });
            assert.strictEqual(diff.refTotal, aRef + bRef);
            assert.strictEqual(diff.candTotal, aCand + bCand);
            assert.strictEqual(diff.deltaTotal, diff.candTotal - diff.refTotal);
            assert.strictEqual(diff.totalSymbols, 2);
            assert.strictEqual(diff.rows.length, Math.min(2, top));
            for (let i = 1; i < diff.rows.length; i += 1) {
              const prev = diff.rows[i - 1];
              const curr = diff.rows[i];
              assert.isDefined(prev);
              assert.isDefined(curr);
              assert.isTrue(Math.abs(prev.delta) >= Math.abs(curr.delta));
              if (Math.abs(prev.delta) === Math.abs(curr.delta)) {
                assert.isTrue(prev.symbol <= curr.symbol);
              }
            }
            if (top >= 2 && diff.refTotal > 0 && diff.deltaPctTotal !== null) {
              const shareSum = Arr.reduce(
                diff.rows,
                0,
                (acc, r) => acc + r.sharePct
              );
              assert.isTrue(Math.abs(shareSum - diff.deltaPctTotal) < 1e-9);
            }
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  TIMEOUT
);

it.effect(
  "classifyLimitProbe, findMinAcceptedLimit, and compareLimits solve exact thresholds and fail closed",
  () =>
    Effect.gen(function* () {
      const probeExitVerdict = yield* exhaustive({
        axes: {
          code: EXIT_CODES,
          timedOut: [false, true] as const,
        },
        prop: ({ code, timedOut }) =>
          Effect.sync(() => {
            const res = classifyLimitProbe({
              exitCode: code,
              timedOut,
              stdoutSha256: "deadbeef",
            });
            if (timedOut) {
              assert.deepStrictEqual(res, {
                status: "error",
                reason: "timeout",
              });
            } else if (code === 0) {
              assert.deepStrictEqual(res, {
                status: "accept",
                stdoutSha256: "deadbeef",
              });
            } else if (code === 1) {
              assert.deepStrictEqual(res, { status: "limit_reject" });
            } else {
              assert.strictEqual(res.status, "error");
            }
          }),
      });
      assert.strictEqual(
        probeExitVerdict._tag,
        "Passed",
        JSON.stringify(probeExitVerdict)
      );

      const thresholds = [
        1, 2, 3, 4, 5, 7, 8, 9, 15, 16, 17, 31, 32, 33, 63, 64, 65, 100, 1024,
        1025, 100_000,
      ];
      for (const threshold of thresholds) {
        const res = yield* Effect.promise(() =>
          findMinAcceptedLimit({
            cap: Math.max(threshold, 200_000),
            probe: (limit) =>
              Promise.resolve(
                limit >= threshold
                  ? { status: "accept", stdoutSha256: "ok-sha" }
                  : { status: "limit_reject" }
              ),
          })
        );
        assert.isTrue(res.ok, `failed for threshold ${String(threshold)}`);
        assert.strictEqual(res.minAccepted, threshold);
        assert.strictEqual(res.stdoutSha256, "ok-sha");
        const bound = 2 * Math.ceil(Math.log2(threshold + 1)) + 4;
        assert.isTrue(res.probes <= bound);

        const exactCapRes = yield* Effect.promise(() =>
          findMinAcceptedLimit({
            cap: threshold,
            probe: (limit) =>
              Promise.resolve(
                limit >= threshold
                  ? { status: "accept", stdoutSha256: "ok-sha" }
                  : { status: "limit_reject" }
              ),
          })
        );
        assert.isTrue(exactCapRes.ok);
        assert.strictEqual(exactCapRes.minAccepted, threshold);

        if (threshold > 1) {
          const underCapRes = yield* Effect.promise(() =>
            findMinAcceptedLimit({
              cap: threshold - 1,
              probe: (limit) =>
                Promise.resolve(
                  limit >= threshold
                    ? { status: "accept", stdoutSha256: "ok-sha" }
                    : { status: "limit_reject" }
                ),
            })
          );
          assert.isFalse(underCapRes.ok);
          assert.strictEqual(underCapRes.reason, "cap_exceeded");
        }
      }

      const invalidCap = yield* Effect.promise(() =>
        findMinAcceptedLimit({
          cap: 0,
          probe: () => Promise.resolve({ status: "accept", stdoutSha256: "x" }),
        })
      );
      assert.isFalse(invalidCap.ok);
      assert.strictEqual(invalidCap.reason, "invalid_cap");

      const probeErr = yield* Effect.promise(() =>
        findMinAcceptedLimit({
          cap: 16,
          probe: (limit) =>
            Promise.resolve(
              limit === 4
                ? { status: "error", reason: "timeout" }
                : { status: "limit_reject" }
            ),
        })
      );
      assert.isFalse(probeErr.ok);
      assert.strictEqual(probeErr.reason, "probe_error");

      const nonMonoHole = yield* Effect.promise(() =>
        findMinAcceptedLimit({
          cap: 32,
          probe: (limit) =>
            Promise.resolve(
              limit === 4 || limit >= 10
                ? { status: "accept", stdoutSha256: "ok" }
                : { status: "limit_reject" }
            ),
        })
      );
      assert.isFalse(nonMonoHole.ok);
      assert.strictEqual(nonMonoHole.reason, "non_monotonic");

      const nonMonoSha = yield* Effect.promise(() =>
        findMinAcceptedLimit({
          cap: 32,
          probe: (limit) =>
            Promise.resolve(
              limit < 5
                ? { status: "limit_reject" }
                : {
                    status: "accept",
                    stdoutSha256: limit === 8 ? "sha-a" : "sha-b",
                  }
            ),
        })
      );
      assert.isFalse(nonMonoSha.ok);
      assert.strictEqual(nonMonoSha.reason, "non_monotonic");

      const cmpVerdict = yield* exhaustive({
        axes: {
          refMin: [1, 5, 16],
          candMin: [1, 5, 16],
          failOnRegression: [true, false] as const,
        },
        prop: ({ refMin, candMin, failOnRegression }) =>
          Effect.promise(async () => {
            const summary = await compareLimits({
              files: ["a.ndjson"],
              flags: ["max-steps"] as ReadonlyArray<LimitFlag>,
              caps: { "max-steps": 64 },
              failOnRegression,
              probe: ({ side, limit }) => {
                const target = side === "ref" ? refMin : candMin;
                return Promise.resolve(
                  limit >= target
                    ? { status: "accept", stdoutSha256: "same-sha" }
                    : { status: "limit_reject" }
                );
              },
            });
            assert.strictEqual(summary.checked, 1);
            const row = summary.rows[0];
            assert.isDefined(row);
            assert.strictEqual(row.refMin, refMin);
            assert.strictEqual(row.candMin, candMin);
            assert.strictEqual(row.delta, candMin - refMin);
            if (candMin < refMin) {
              assert.strictEqual(row.status, "IMPROVED");
              assert.strictEqual(summary.improved, 1);
              assert.isTrue(summary.ok);
            } else if (candMin > refMin) {
              assert.strictEqual(row.status, "REGRESSED");
              assert.strictEqual(summary.regressed, 1);
              assert.strictEqual(summary.maxRegression, candMin - refMin);
              assert.strictEqual(summary.ok, !failOnRegression);
            } else {
              assert.strictEqual(row.status, "SAME");
              assert.strictEqual(summary.same, 1);
              assert.isTrue(summary.ok);
            }
          }),
      });
      assert.strictEqual(cmpVerdict._tag, "Passed", JSON.stringify(cmpVerdict));

      const mismatchSummary = yield* Effect.promise(() =>
        compareLimits({
          files: ["a.ndjson"],
          flags: ["max-depth"],
          caps: { "max-depth": 32 },
          probe: ({ side, limit }) =>
            Promise.resolve(
              limit >= 5
                ? {
                    status: "accept",
                    stdoutSha256: side === "ref" ? "sha-ref" : "sha-cand",
                  }
                : { status: "limit_reject" }
            ),
        })
      );
      assert.isFalse(mismatchSummary.ok);
      assert.isTrue(
        mismatchSummary.failureReason !== null &&
          Str.includes("stdout_mismatch")(mismatchSummary.failureReason)
      );

      const refNonMonoAtCand = yield* Effect.promise(() =>
        compareLimits({
          files: ["a.ndjson"],
          flags: ["max-nodes"],
          caps: { "max-nodes": 32 },
          probe: ({ side, limit }) => {
            if (side === "ref") {
              if (limit === 3 || limit === 4 || limit === 5) {
                return Promise.resolve({
                  status: "accept",
                  stdoutSha256: "same",
                });
              }
              return Promise.resolve({ status: "limit_reject" });
            }
            return Promise.resolve(
              limit >= 9
                ? { status: "accept", stdoutSha256: "same" }
                : { status: "limit_reject" }
            );
          },
        })
      );
      assert.isFalse(refNonMonoAtCand.ok);
      assert.isTrue(
        refNonMonoAtCand.failureReason !== null &&
          Str.includes("non_monotonic")(refNonMonoAtCand.failureReason)
      );
      assert.strictEqual(refNonMonoAtCand.errored, 1);
      assert.strictEqual(refNonMonoAtCand.rows[0]?.status, "ERROR");
    }),
  TIMEOUT
);

it.live(
  "compareLimits streams rows live, enforces bounded --jobs concurrency, reports TIMEOUT/BUDGET/ERROR fail-closed, and stops cleanly on abort",
  () =>
    Effect.gen(function* () {
      const events: Array<string> = [];
      const streamed = yield* Effect.promise(() =>
        compareLimits({
          files: ["f1.ndjson", "f2.ndjson", "f3.ndjson"],
          flags: ["max-steps", "max-depth"],
          caps: { "max-steps": 16, "max-depth": 16 },
          jobs: 1,
          onRow: (row) => {
            events.push(`row:${row.file}:${row.flag}`);
          },
          probe: ({ file, flag, limit }) => {
            const key = `probe:${file}:${flag}`;
            if (!events.includes(key)) events.push(key);
            return Promise.resolve(
              limit >= 3
                ? { status: "accept", stdoutSha256: "ok" }
                : { status: "limit_reject" }
            );
          },
        })
      );
      assert.isTrue(streamed.ok);
      assert.strictEqual(streamed.checked, 6);
      assert.deepStrictEqual(
        Arr.map(streamed.rows, (r) => `${r.file}:${r.flag}`),
        [
          "f1.ndjson:max-steps",
          "f1.ndjson:max-depth",
          "f2.ndjson:max-steps",
          "f2.ndjson:max-depth",
          "f3.ndjson:max-steps",
          "f3.ndjson:max-depth",
        ]
      );
      assert.isTrue(
        events.indexOf("row:f1.ndjson:max-steps") <
          events.indexOf("probe:f2.ndjson:max-steps")
      );
      assert.isTrue(
        events.indexOf("row:f2.ndjson:max-depth") <
          events.indexOf("probe:f3.ndjson:max-steps")
      );

      for (const jobs of [1, 2, 3]) {
        let inFlight = 0;
        let maxInFlight = 0;
        const activeFiles = new Set<string>();
        const releaseQueue: Array<() => void> = [];
        const flushBarriers = (): void => {
          const target = Math.min(jobs, 6);
          if (activeFiles.size >= target) {
            const pending = releaseQueue.splice(0, releaseQueue.length);
            for (const fn of pending) fn();
          }
        };
        const parallelFiles = [
          "p0.ndjson",
          "p1.ndjson",
          "p2.ndjson",
          "p3.ndjson",
          "p4.ndjson",
          "p5.ndjson",
        ];
        const parRows: Array<string> = [];
        const parSummary = yield* Effect.promise(() =>
          compareLimits({
            files: parallelFiles,
            flags: ["max-steps"],
            caps: { "max-steps": 8 },
            jobs,
            onRow: (row) => {
              parRows.push(`${row.file}:${row.flag}`);
            },
            probe: async ({ file, limit }) => {
              inFlight += 1;
              if (inFlight > maxInFlight) maxInFlight = inFlight;
              if (!activeFiles.has(file)) {
                activeFiles.add(file);
                flushBarriers();
                if (jobs > 1 && activeFiles.size < jobs) {
                  await new Promise<void>((resolveBarrier) => {
                    releaseQueue.push(resolveBarrier);
                  });
                }
              }
              await Promise.resolve();
              inFlight -= 1;
              return limit >= 2
                ? { status: "accept", stdoutSha256: "ok" }
                : { status: "limit_reject" };
            },
          })
        );
        assert.isTrue(parSummary.ok);
        assert.strictEqual(parSummary.checked, 6);
        assert.strictEqual(parRows.length, 6);
        assert.isTrue(maxInFlight <= jobs);
        if (jobs > 1) {
          assert.strictEqual(maxInFlight, jobs);
        } else {
          assert.strictEqual(maxInFlight, 1);
        }
        assert.deepStrictEqual(
          Arr.map(parSummary.rows, (r) => r.file),
          parallelFiles
        );
      }

      const mixedSummary = yield* Effect.promise(() =>
        compareLimits({
          files: ["ok.ndjson", "slow.ndjson", "huge.ndjson", "err.ndjson"],
          flags: ["max-steps", "max-depth"],
          caps: { "max-steps": 16, "max-depth": 16 },
          failOnRegression: false,
          onRow: () => undefined,
          probe: ({ file, flag, limit }) => {
            if (file === "slow.ndjson" && flag === "max-steps") {
              return Promise.resolve({ status: "error", reason: "timeout" });
            }
            if (file === "huge.ndjson" && flag === "max-steps") {
              return Promise.resolve({
                status: "error",
                reason: "budget_exceeded",
              });
            }
            if (file === "err.ndjson" && flag === "max-steps") {
              return Promise.resolve({ status: "limit_reject" });
            }
            return Promise.resolve(
              limit >= 4
                ? { status: "accept", stdoutSha256: "ok" }
                : { status: "limit_reject" }
            );
          },
        })
      );
      assert.isFalse(mixedSummary.ok);
      assert.strictEqual(mixedSummary.checked, 3);
      assert.strictEqual(mixedSummary.timedOut, 1);
      assert.strictEqual(mixedSummary.budgeted, 1);
      assert.strictEqual(mixedSummary.errored, 1);
      assert.strictEqual(mixedSummary.rows.length, 6);
      assert.strictEqual(
        Arr.filter(mixedSummary.rows, (r) => r.status === "TIMEOUT").length,
        1
      );
      assert.strictEqual(
        Arr.filter(mixedSummary.rows, (r) => r.status === "BUDGET").length,
        1
      );
      assert.strictEqual(
        Arr.filter(mixedSummary.rows, (r) => r.status === "ERROR").length,
        1
      );
      const formattedNormal = formatLimitRow({
        file: "ok.ndjson",
        flag: "max-steps",
        refMin: 4,
        candMin: 4,
        delta: 0,
        status: "SAME",
        refProbes: 3,
        candProbes: 3,
      });
      assert.strictEqual(
        formattedNormal,
        "ok.ndjson\tmax-steps\t4\t4\t0\tSAME"
      );
      const formattedBudget = formatLimitRow({
        file: "huge.ndjson",
        flag: "max-steps",
        refMin: null,
        candMin: null,
        delta: null,
        status: "BUDGET",
        refProbes: 1,
        candProbes: 0,
        detail: "exceeded file_timeout_ms=500",
      });
      assert.strictEqual(
        formattedBudget,
        "huge.ndjson\tmax-steps\t-\t-\t-\tBUDGET (exceeded file_timeout_ms=500)"
      );

      let abortedFlag = false;
      const abortedRows: Array<string> = [];
      const probedFiles: Array<string> = [];
      const abortSummary = yield* Effect.promise(() =>
        compareLimits({
          files: ["a.ndjson", "b.ndjson", "c.ndjson"],
          flags: ["max-steps"],
          caps: { "max-steps": 8 },
          isAborted: () => abortedFlag,
          abortReason: () => "SIGTERM",
          onRow: (row) => {
            abortedRows.push(row.file);
          },
          probe: ({ file, limit }) => {
            if (!probedFiles.includes(file)) probedFiles.push(file);
            if (file === "b.ndjson") {
              abortedFlag = true;
              return Promise.resolve({ status: "error", reason: "aborted" });
            }
            return Promise.resolve(
              limit >= 2
                ? { status: "accept", stdoutSha256: "ok" }
                : { status: "limit_reject" }
            );
          },
        })
      );
      assert.isFalse(abortSummary.ok);
      assert.isTrue(abortSummary.aborted);
      assert.strictEqual(abortSummary.timedOut, 0);
      assert.strictEqual(abortSummary.budgeted, 0);
      assert.strictEqual(abortSummary.errored, 0);
      assert.deepStrictEqual(abortedRows, ["a.ndjson"]);
      assert.deepStrictEqual(probedFiles, ["a.ndjson", "b.ndjson"]);
      assert.strictEqual(abortSummary.failureReason, "interrupted by SIGTERM");

      const runWithServices = Effect.runPromiseWith(yield* Effect.context());
      const lateBudgetSummary = yield* Effect.promise(() =>
        compareLimits({
          files: ["slow-final.ndjson"],
          flags: ["max-steps"],
          caps: { "max-steps": 1 },
          fileTimeoutMs: 100,
          probe: async ({ side }) => {
            if (side === "cand") {
              await runWithServices(Effect.sleep("200 millis"));
            }
            return { status: "accept", stdoutSha256: "ok" };
          },
        })
      );
      assert.isFalse(lateBudgetSummary.ok);
      assert.strictEqual(lateBudgetSummary.checked, 0);
      assert.strictEqual(lateBudgetSummary.budgeted, 1);
      assert.strictEqual(lateBudgetSummary.rows.length, 1);
      assert.strictEqual(lateBudgetSummary.rows[0]?.status, "BUDGET");

      const implicitAbortSummary = yield* Effect.promise(() =>
        compareLimits({
          files: ["a.ndjson", "b.ndjson"],
          flags: ["max-steps"],
          caps: { "max-steps": 4 },
          probe: () => Promise.resolve({ status: "error", reason: "aborted" }),
        })
      );
      assert.isTrue(implicitAbortSummary.aborted);
      assert.isFalse(implicitAbortSummary.ok);
      assert.strictEqual(implicitAbortSummary.checked, 0);
      assert.strictEqual(implicitAbortSummary.timedOut, 0);
      assert.strictEqual(implicitAbortSummary.budgeted, 0);
      assert.strictEqual(implicitAbortSummary.errored, 0);
      assert.strictEqual(
        implicitAbortSummary.failureReason,
        "interrupted by signal"
      );
    }),
  TIMEOUT
);

it.effect(
  "limits and diff CLI execute end-to-end with stub scripts and fail closed on regressions and mismatches",
  () =>
    Effect.acquireUseRelease(
      Effect.sync(() =>
        fs.realpathSync(
          fs.mkdtempSync(path.join(os.tmpdir(), "arena-diff-limits-mbt-"))
        )
      ),
      (dir) =>
        Effect.sync(() => {
          const input = path.join(dir, "sample.ndjson");
          fs.writeFileSync(input, "{}\n");

          const makeStub = (name: string, body: string): string => {
            const p = path.join(dir, name);
            fs.writeFileSync(p, `#!/bin/sh\n${body}\n`, { mode: 0o755 });
            return p;
          };

          const makeLimiterBin = (
            name: string,
            steps: number,
            depth: number,
            nodes: number,
            outText: string
          ): string =>
            makeStub(
              name,
              Arr.join(
                [
                  "s=999999",
                  "d=999999",
                  "n=999999",
                  'while [ "$#" -gt 0 ]; do',
                  '  case "$1" in',
                  '    --max-steps) s="$2"; shift 2;;',
                  '    --max-depth) d="$2"; shift 2;;',
                  '    --max-nodes) n="$2"; shift 2;;',
                  "    *) shift;;",
                  "  esac",
                  "done",
                  `if [ "$s" -ge ${String(steps)} ] && [ "$d" -ge ${String(depth)} ] && [ "$n" -ge ${String(nodes)} ]; then`,
                  `  echo "${outText}"`,
                  "  exit 0",
                  "fi",
                  'echo "error: limit exceeded" >&2',
                  "exit 1",
                ],
                "\n"
              )
            );

          const refBin = makeLimiterBin("ref.sh", 10, 7, 13, "ok v1");
          const sameBin = makeLimiterBin("same.sh", 10, 7, 13, "ok v1");
          const betterBin = makeLimiterBin("better.sh", 8, 6, 11, "ok v1");
          const worseBin = makeLimiterBin("worse.sh", 12, 7, 13, "ok v1");
          const mismatchBin = makeLimiterBin("mismatch.sh", 10, 7, 13, "ok v2");

          const sameRes = spawnSync(
            "bun",
            [
              "run",
              SCRIPT,
              "limits",
              "--ref",
              refBin,
              "--bin",
              sameBin,
              "--files",
              input,
              "--max-cap",
              "64",
            ],
            { encoding: "utf8" }
          );
          assert.strictEqual(sameRes.status, 0, sameRes.stderr);
          assert.isTrue(
            Str.includes(
              "checked=3 improved=0 same=3 regressed=0 max_regression=0"
            )(sameRes.stdout)
          );
          assert.isTrue(Str.includes("status=ok")(sameRes.stdout));

          const betterRes = spawnSync(
            "bun",
            [
              "run",
              SCRIPT,
              "limits",
              "--ref",
              refBin,
              "--bin",
              betterBin,
              "--files",
              input,
              "--max-cap",
              "64",
            ],
            { encoding: "utf8" }
          );
          assert.strictEqual(betterRes.status, 0, betterRes.stderr);
          assert.isTrue(
            Str.includes(
              "checked=3 improved=3 same=0 regressed=0 max_regression=0"
            )(betterRes.stdout)
          );
          assert.isTrue(Str.includes("IMPROVED")(betterRes.stdout));

          const worseRes = spawnSync(
            "bun",
            [
              "run",
              SCRIPT,
              "limits",
              "--ref",
              refBin,
              "--bin",
              worseBin,
              "--files",
              input,
              "--max-cap",
              "64",
            ],
            { encoding: "utf8" }
          );
          assert.strictEqual(worseRes.status, 1);
          assert.isTrue(Str.includes("REGRESSED")(worseRes.stdout));
          assert.isTrue(
            Str.includes(
              "checked=3 improved=0 same=2 regressed=1 max_regression=2"
            )(worseRes.stdout)
          );

          const worseAllowedRes = spawnSync(
            "bun",
            [
              "run",
              SCRIPT,
              "limits",
              "--ref",
              refBin,
              "--bin",
              worseBin,
              "--files",
              input,
              "--max-cap",
              "64",
              "--no-fail-on-regression",
            ],
            { encoding: "utf8" }
          );
          assert.strictEqual(worseAllowedRes.status, 0, worseAllowedRes.stderr);
          assert.isTrue(Str.includes("status=ok")(worseAllowedRes.stdout));

          const mismatchRes = spawnSync(
            "bun",
            [
              "run",
              SCRIPT,
              "limits",
              "--ref",
              refBin,
              "--bin",
              mismatchBin,
              "--files",
              input,
              "--max-cap",
              "64",
            ],
            { encoding: "utf8" }
          );
          assert.strictEqual(mismatchRes.status, 1);
          assert.isTrue(Str.includes("stdout_mismatch")(mismatchRes.stdout));

          const perfLog = path.join(dir, "perf-calls.log");
          const fakePerf = makeStub(
            "fake-perf.sh",
            Arr.join(
              [
                `echo "$*" >> "${perfLog}"`,
                'sub="$1"',
                'if [ "$sub" = "stat" ]; then exit 0; fi',
                'if [ "$sub" = "record" ]; then',
                "  shift",
                '  out=""',
                '  while [ "$#" -gt 0 ]; do',
                '    case "$1" in',
                '      -F|--freq) echo "forbidden -F flag" >&2; exit 9;;',
                '      -o) out="$2"; shift 2;;',
                "      --) shift; break;;",
                "      *) shift;;",
                "    esac",
                "  done",
                '  target="$1"',
                '  "$target" "$@"',
                "  rc=$?",
                '  printf "%s\\n" "$target" > "$out"',
                "  exit $rc",
                "fi",
                'if [ "$sub" = "report" ]; then',
                '  data=""',
                '  while [ "$#" -gt 0 ]; do',
                '    case "$1" in',
                '      -i) data="$2"; shift 2;;',
                "      *) shift;;",
                "    esac",
                "  done",
                '  label=$(cat "$data")',
                '  echo "# Overhead  Period  Samples  Command  Shared Object  Symbol"',
                '  case "$label" in',
                "    *worse.sh)",
                '      echo "  70.00%  7000000  7  kcheck  kcheck  [.] kcheck::whnf::hbbbbbbbbbbbbbbbb"',
                '      echo "  30.00%  3000000  3  kcheck  kcheck  [.] kcheck::alloc::h2222222222222222"',
                "      ;;",
                "    *)",
                '      echo "  50.00%  5000000  5  kcheck  kcheck  [.] kcheck::whnf::haaaaaaaaaaaaaaaa"',
                '      echo "  50.00%  5000000  5  kcheck  kcheck  [.] kcheck::alloc::h1111111111111111"',
                "      ;;",
                "  esac",
                "  exit 0",
                "fi",
                "exit 1",
              ],
              "\n"
            )
          );

          const diffRes = spawnSync(
            "bun",
            [
              "run",
              SCRIPT,
              "diff",
              "--ref",
              refBin,
              "--bin",
              worseBin,
              "--corpus",
              input,
              "--period",
              "1000000",
              "--top",
              "5",
            ],
            {
              encoding: "utf8",
              env: { ...process.env, PERF: fakePerf },
            }
          );
          assert.strictEqual(diffRes.status, 0, diffRes.stderr);
          assert.isTrue(Str.includes("kcheck::whnf")(diffRes.stdout));
          assert.isTrue(Str.includes("kcheck::alloc")(diffRes.stdout));
          assert.isTrue(Str.includes("+2000000")(diffRes.stdout));
          assert.isTrue(Str.includes("-2000000")(diffRes.stdout));
          assert.isTrue(
            Str.includes("TOTAL\t10000000\t10000000\t0")(diffRes.stdout)
          );
          const recordedCalls = fs.readFileSync(perfLog, "utf8");
          assert.isTrue(
            Str.includes("record -c 1000000 -e instructions:u")(recordedCalls)
          );
          assert.isFalse(Str.includes(" -F ")(recordedCalls));
          assert.isTrue(
            Str.includes(
              "report --stdio --no-children --percent-limit 0 --show-total-period -n -g none"
            )(recordedCalls)
          );

          const diffMismatchRes = spawnSync(
            "bun",
            [
              "run",
              SCRIPT,
              "diff",
              "--ref",
              refBin,
              "--bin",
              mismatchBin,
              "--corpus",
              input,
            ],
            {
              encoding: "utf8",
              env: { ...process.env, PERF: fakePerf },
            }
          );
          assert.strictEqual(diffMismatchRes.status, 1);
          assert.isTrue(
            Str.includes("stdout mismatch")(diffMismatchRes.stderr)
          );
        }),
      (dir) =>
        Effect.sync(() => {
          fs.rmSync(dir, { recursive: true, force: true });
        })
    ),
  TIMEOUT
);

const isPidAlive = (pid: number): boolean => {
  try {
    process.kill(pid, 0);
  } catch (error) {
    if (!P.hasProperty(error, "code") || error.code !== "ESRCH") throw error;
    return false;
  }
  if (process.platform === "win32") return true;
  if (process.platform === "linux") {
    try {
      const stat = fs.readFileSync(`/proc/${String(pid)}/stat`, "utf8");
      const closeParen = Str.lastIndexOf(")")(stat);
      if (Option.isSome(closeParen)) {
        const rest = Str.trim(Str.slice(closeParen.value + 1)(stat));
        if (Str.startsWith("Z")(rest) || Str.startsWith("X")(rest)) {
          return false;
        }
      }
      return true;
    } catch (error) {
      if (
        !P.hasProperty(error, "code") ||
        (error.code !== "ENOENT" && error.code !== "ESRCH")
      )
        throw error;
      return false;
    }
  }
  try {
    const res = spawnSync("ps", ["-o", "stat=", "-p", String(pid)], {
      encoding: "utf8",
      stdio: ["ignore", "pipe", "ignore"],
    });
    if (res.status !== 0) return false;
    const procState = Str.trim(res.stdout);
    if (
      procState === "" ||
      Str.startsWith("Z")(procState) ||
      Str.startsWith("X")(procState)
    )
      return false;
    return true;
  } catch {
    return true;
  }
};

const WAIT_CLOCK = Clock.Clock.defaultValue();
const waitUntil = (
  predicate: () => boolean,
  timeoutMs: number
): Promise<boolean> =>
  Effect.runPromise(
    Effect.gen(function* () {
      const deadline =
        WAIT_CLOCK.monotonicTimeNanosUnsafe() + BigInt(timeoutMs) * 1_000_000n;
      while (WAIT_CLOCK.monotonicTimeNanosUnsafe() < deadline) {
        if (predicate()) return true;
        yield* Effect.sleep("20 millis");
      }
      return predicate();
    })
  );

it.effect(
  "limits CLI streams rows live, runs --jobs in parallel, enforces timeouts/budgets fail-closed, and kills children on SIGTERM/SIGINT",
  () =>
    Effect.acquireUseRelease(
      Effect.sync(() =>
        fs.realpathSync(
          fs.mkdtempSync(path.join(os.tmpdir(), "arena-limits-stream-mbt-"))
        )
      ),
      (dir) =>
        Effect.promise(async () => {
          const makeStub = (name: string, body: string): string => {
            const p = path.join(dir, name);
            fs.writeFileSync(p, `#!/bin/sh\n${body}\n`, { mode: 0o755 });
            return p;
          };

          const f1 = path.join(dir, "01-fast.ndjson");
          const f2 = path.join(dir, "02-gated.ndjson");
          const marker = path.join(dir, "released.marker");
          fs.writeFileSync(f1, "{}\n");
          fs.writeFileSync(f2, "{}\n");

          const streamBin = makeStub(
            "stream.sh",
            Arr.join(
              [
                'for a in "$@"; do f="$a"; done',
                'case "$f" in',
                "  *02-gated.ndjson)",
                "    i=0",
                `    while [ ! -f "${marker}" ] && [ "$i" -lt 200 ]; do`,
                "      sleep 0.05",
                "      i=$((i+1))",
                "    done",
                `    if [ ! -f "${marker}" ]; then echo "marker timeout" >&2; exit 2; fi`,
                "    ;;",
                "esac",
                'echo "ok"',
                "exit 0",
              ],
              "\n"
            )
          );

          const streamChild = spawn(
            "bun",
            [
              "run",
              SCRIPT,
              "limits",
              "--ref",
              streamBin,
              "--bin",
              streamBin,
              "--files",
              f1,
              f2,
              "--flags",
              "steps",
              "--max-cap",
              "8",
              "--jobs",
              "1",
            ],
            { stdio: ["ignore", "pipe", "pipe"] }
          );
          let streamOut = "";
          let sawRowBeforeFooter = false;
          streamChild.stdout.on("data", (chunk: Buffer) => {
            streamOut += chunk.toString("utf8");
            if (
              !sawRowBeforeFooter &&
              Str.includes("01-fast.ndjson\tmax-steps\t1\t1\t0\tSAME")(
                streamOut
              ) &&
              !Str.includes("checked=")(streamOut)
            ) {
              sawRowBeforeFooter = true;
              fs.writeFileSync(marker, "go\n");
            }
          });
          const streamCode = await new Promise<number | null>((resolveExit) => {
            streamChild.on("close", (code) => {
              resolveExit(code);
            });
          });
          assert.isTrue(sawRowBeforeFooter);
          assert.strictEqual(streamCode, 0);
          assert.isTrue(
            Str.includes("02-gated.ndjson\tmax-steps\t1\t1\t0\tSAME")(streamOut)
          );
          assert.isTrue(Str.includes("checked=2")(streamOut));

          const readyA = path.join(dir, "ready-a");
          const readyB = path.join(dir, "ready-b");
          const parA = path.join(dir, "par-a.ndjson");
          const parB = path.join(dir, "par-b.ndjson");
          fs.writeFileSync(parA, "{}\n");
          fs.writeFileSync(parB, "{}\n");
          const barrierBin = makeStub(
            "barrier.sh",
            Arr.join(
              [
                'for a in "$@"; do f="$a"; done',
                'case "$f" in',
                `  *par-a.ndjson) me="${readyA}"; other="${readyB}";;`,
                `  *par-b.ndjson) me="${readyB}"; other="${readyA}";;`,
                `  *) echo "ok"; exit 0;;`,
                "esac",
                'echo ok > "$me"',
                "i=0",
                'while [ ! -f "$other" ] && [ "$i" -lt 100 ]; do',
                "  sleep 0.05",
                "  i=$((i+1))",
                "done",
                'if [ ! -f "$other" ]; then echo "not parallel" >&2; exit 2; fi',
                'echo "ok"',
                "exit 0",
              ],
              "\n"
            )
          );
          const parRes = spawnSync(
            "bun",
            [
              "run",
              SCRIPT,
              "limits",
              "--ref",
              barrierBin,
              "--bin",
              barrierBin,
              "--files",
              parA,
              parB,
              "--flags",
              "steps",
              "--max-cap",
              "8",
              "--jobs",
              "2",
            ],
            { encoding: "utf8" }
          );
          assert.strictEqual(parRes.status, 0, parRes.stdout + parRes.stderr);
          assert.isTrue(Str.includes("jobs=2")(parRes.stdout));
          assert.isTrue(Str.includes("checked=2")(parRes.stdout));

          const makeHangBin = (name: string, pidFile: string): string =>
            makeStub(
              name,
              Arr.join(
                [
                  'for a in "$@"; do f="$a"; done',
                  'case "$f" in',
                  "  *hang.ndjson)",
                  "    sleep 60 &",
                  "    child=$!",
                  `    printf "%s %s\\n" "$$" "$child" > "${pidFile}"`,
                  '    wait "$child"',
                  "    exit 1",
                  "    ;;",
                  "esac",
                  'echo "ok"',
                  "exit 0",
                ],
                "\n"
              )
            );

          const hangFile = path.join(dir, "02-hang.ndjson");
          fs.writeFileSync(hangFile, "{}\n");

          const budgetPidFile = path.join(dir, "budget.pids");
          const budgetBin = makeHangBin("budget.sh", budgetPidFile);
          const budgetRes = spawnSync(
            "bun",
            [
              "run",
              SCRIPT,
              "limits",
              "--ref",
              budgetBin,
              "--bin",
              budgetBin,
              "--files",
              f1,
              hangFile,
              "--flags",
              "steps,depth",
              "--max-cap",
              "1",
              "--timeout-ms",
              "10000",
              "--file-timeout-ms",
              "500",
              "--no-fail-on-regression",
            ],
            { encoding: "utf8" }
          );
          assert.strictEqual(
            budgetRes.status,
            1,
            budgetRes.stdout + budgetRes.stderr
          );
          assert.isTrue(
            Str.includes("01-fast.ndjson\tmax-steps\t1\t1\t0\tSAME")(
              budgetRes.stdout
            ),
            budgetRes.stdout
          );
          assert.isTrue(
            Str.includes("02-hang.ndjson\tmax-steps\t-\t-\t-\tBUDGET")(
              budgetRes.stdout
            ),
            budgetRes.stdout
          );
          assert.isTrue(
            Str.includes("budgeted=1")(budgetRes.stdout),
            budgetRes.stdout
          );
          assert.isTrue(
            Str.includes("file_timeout_ms=500")(budgetRes.stdout),
            budgetRes.stdout
          );
          const budgetPids = Arr.map(
            Arr.filter(
              Str.split(/\s+/u)(
                Str.trim(fs.readFileSync(budgetPidFile, "utf8"))
              ),
              (s) => s !== ""
            ),
            (s) => Number(s)
          );
          assert.isTrue(budgetPids.length === 2);
          const budgetDead = await waitUntil(
            () => Arr.every(budgetPids, (pid) => !isPidAlive(pid)),
            2000
          );
          assert.isTrue(budgetDead);

          const timeoutPidFile = path.join(dir, "timeout.pids");
          const timeoutBin = makeHangBin("timeout.sh", timeoutPidFile);
          const timeoutRes = spawnSync(
            "bun",
            [
              "run",
              SCRIPT,
              "limits",
              "--ref",
              timeoutBin,
              "--bin",
              timeoutBin,
              "--files",
              f1,
              hangFile,
              "--flags",
              "steps,depth",
              "--max-cap",
              "1",
              "--timeout-ms",
              "400",
              "--no-fail-on-regression",
            ],
            { encoding: "utf8" }
          );
          assert.strictEqual(
            timeoutRes.status,
            1,
            timeoutRes.stdout + timeoutRes.stderr
          );
          assert.isTrue(
            Str.includes("01-fast.ndjson\tmax-steps\t1\t1\t0\tSAME")(
              timeoutRes.stdout
            ),
            timeoutRes.stdout
          );
          assert.isTrue(
            Str.includes("02-hang.ndjson\tmax-steps\t-\t-\t-\tTIMEOUT")(
              timeoutRes.stdout
            ),
            timeoutRes.stdout
          );
          assert.isTrue(
            Str.includes("timed_out=1")(timeoutRes.stdout),
            timeoutRes.stdout
          );
          const timeoutPids = Arr.map(
            Arr.filter(
              Str.split(/\s+/u)(
                Str.trim(fs.readFileSync(timeoutPidFile, "utf8"))
              ),
              (s) => s !== ""
            ),
            (s) => Number(s)
          );
          assert.isTrue(timeoutPids.length === 2);
          const timeoutDead = await waitUntil(
            () => Arr.every(timeoutPids, (pid) => !isPidAlive(pid)),
            2000
          );
          assert.isTrue(timeoutDead);

          const corpusDir = path.join(dir, "corpus");
          fs.mkdirSync(path.join(corpusDir, "good"), { recursive: true });
          fs.writeFileSync(path.join(corpusDir, "good", "x.ndjson"), "{}\n");
          const sampleRes = spawnSync(
            "bun",
            [
              "run",
              SCRIPT,
              "limits",
              "--ref",
              streamBin,
              "--bin",
              streamBin,
              "--corpus-dir",
              corpusDir,
              "--sample",
              "1",
              "--flags",
              "steps",
              "--max-cap",
              "8",
            ],
            { encoding: "utf8" }
          );
          assert.strictEqual(sampleRes.status, 0, sampleRes.stderr);
          assert.isTrue(
            Str.includes(
              `file_timeout_ms=${String(DEFAULT_SAMPLE_FILE_TIMEOUT_MS)}`
            )(sampleRes.stdout)
          );

          for (const sig of ["SIGTERM", "SIGINT"] as const) {
            const sigPidFile = path.join(dir, `sig-${sig}.pids`);
            const sigBin = makeHangBin(`sig-${sig}.sh`, sigPidFile);
            const proc = spawn(
              "bun",
              [
                "run",
                SCRIPT,
                "limits",
                "--ref",
                sigBin,
                "--bin",
                sigBin,
                "--files",
                f1,
                hangFile,
                "--flags",
                "steps",
                "--max-cap",
                "8",
                "--timeout-ms",
                "30000",
              ],
              { stdio: ["ignore", "pipe", "pipe"] }
            );
            let sigOut = "";
            proc.stdout.on("data", (chunk: Buffer) => {
              sigOut += chunk.toString("utf8");
            });
            const ready = await waitUntil(
              () =>
                Str.includes("01-fast.ndjson\tmax-steps\t1\t1\t0\tSAME")(
                  sigOut
                ) &&
                fs.existsSync(sigPidFile) &&
                Arr.filter(
                  Str.split(/\s+/u)(
                    Str.trim(fs.readFileSync(sigPidFile, "utf8"))
                  ),
                  (s) => s !== ""
                ).length === 2,
              5000
            );
            assert.isTrue(ready, `hang stub did not start for ${sig}`);
            const spawnedPids = Arr.map(
              Arr.filter(
                Str.split(/\s+/u)(
                  Str.trim(fs.readFileSync(sigPidFile, "utf8"))
                ),
                (s) => s !== ""
              ),
              (s) => Number(s)
            );
            proc.kill(sig);
            const exitCode = await new Promise<number | null>((resolveExit) => {
              proc.on("close", (code) => {
                resolveExit(code);
              });
            });
            const expectedCode = sig === "SIGTERM" ? 143 : 130;
            assert.strictEqual(exitCode, expectedCode, sigOut);
            assert.isTrue(
              Str.includes("01-fast.ndjson\tmax-steps\t1\t1\t0\tSAME")(sigOut)
            );
            assert.isTrue(
              Str.includes(`interrupted by ${sig}`)(sigOut),
              sigOut
            );
            const allDead = await waitUntil(
              () => Arr.every(spawnedPids, (pid) => !isPidAlive(pid)),
              2000
            );
            assert.isTrue(
              allDead,
              `leftover child PIDs after ${sig}: ${JSON.stringify(spawnedPids)}`
            );
          }

          for (const forbidden of ["--jobs=8", "-j"] as const) {
            const rejectedRes = spawnSync(
              "bun",
              [
                "run",
                SCRIPT,
                "limits",
                "--ref",
                streamBin,
                "--bin",
                streamBin,
                "--files",
                f1,
                "--flags",
                "steps",
                "--max-cap",
                "1",
                "--extra-arg",
                forbidden,
              ],
              { encoding: "utf8" }
            );
            assert.strictEqual(
              rejectedRes.status,
              2,
              rejectedRes.stdout + rejectedRes.stderr
            );
          }

          const argvLog = path.join(dir, "argv.log");
          const argvBin = makeStub(
            "argv.sh",
            Arr.join(
              [`printf "%s\\n" "$@" >> "${argvLog}"`, 'echo "ok"', "exit 0"],
              "\n"
            )
          );
          const argvRes = spawnSync(
            "bun",
            [
              "run",
              SCRIPT,
              "limits",
              "--ref",
              argvBin,
              "--bin",
              argvBin,
              "--files",
              f1,
              "--flags",
              "steps",
              "--max-cap",
              "1",
              "--jobs",
              "2",
              "--extra-arg",
              "--strict-axioms",
            ],
            { encoding: "utf8" }
          );
          assert.strictEqual(
            argvRes.status,
            0,
            argvRes.stdout + argvRes.stderr
          );
          const argvLines = Arr.filter(
            Str.split("\n")(fs.readFileSync(argvLog, "utf8")),
            (line) => line !== ""
          );
          const strictIdx = argvLines.indexOf("--strict-axioms");
          const jobsIdx = argvLines.indexOf("--jobs");
          assert.isTrue(strictIdx !== -1);
          assert.isTrue(jobsIdx > strictIdx);
          assert.strictEqual(argvLines[jobsIdx + 1], "1");

          const isolatedTmp = path.join(dir, "isolated-tmp");
          fs.mkdirSync(isolatedTmp, { recursive: true });
          const failBin = makeStub("fail.sh", "exit 1");
          const failRes = spawnSync(
            "bun",
            [
              "run",
              SCRIPT,
              "limits",
              "--ref",
              failBin,
              "--bin",
              failBin,
              "--files",
              f1,
              "--flags",
              "steps",
              "--max-cap",
              "1",
            ],
            {
              encoding: "utf8",
              env: {
                ...process.env,
                TMPDIR: isolatedTmp,
                TMP: isolatedTmp,
                TEMP: isolatedTmp,
              },
            }
          );
          assert.strictEqual(
            failRes.status,
            1,
            failRes.stdout + failRes.stderr
          );
          const leftovers = Arr.filter(fs.readdirSync(isolatedTmp), (entry) =>
            Str.startsWith("arena-limits-")(entry)
          );
          assert.deepStrictEqual(leftovers, []);

          const emptyCorpusDir = path.join(dir, "empty-corpus");
          fs.mkdirSync(emptyCorpusDir, { recursive: true });
          const emptyCorpusRes = spawnSync(
            "bun",
            [
              "run",
              SCRIPT,
              "limits",
              "--ref",
              streamBin,
              "--bin",
              streamBin,
              "--corpus-dir",
              emptyCorpusDir,
              "--flags",
              "steps",
              "--max-cap",
              "1",
            ],
            {
              encoding: "utf8",
              env: {
                ...process.env,
                TMPDIR: isolatedTmp,
                TMP: isolatedTmp,
                TEMP: isolatedTmp,
              },
            }
          );
          assert.strictEqual(
            emptyCorpusRes.status,
            1,
            emptyCorpusRes.stdout + emptyCorpusRes.stderr
          );
          assert.isTrue(
            Str.includes("no .ndjson files found")(emptyCorpusRes.stderr),
            emptyCorpusRes.stderr
          );
          const emptyLeftovers = Arr.filter(
            fs.readdirSync(isolatedTmp),
            (entry) => Str.startsWith("arena-limits-")(entry)
          );
          assert.deepStrictEqual(emptyLeftovers, []);

          const badArchive = path.join(dir, "corrupt-round.tar.gz");
          fs.writeFileSync(badArchive, "not a gzip archive\n");
          const emptyCacheDir = path.join(dir, "empty-cache");
          fs.mkdirSync(emptyCacheDir, { recursive: true });
          const badArchiveRes = spawnSync(
            "bun",
            [
              "run",
              SCRIPT,
              "limits",
              "--ref",
              streamBin,
              "--bin",
              streamBin,
              "--cache-dir",
              emptyCacheDir,
              "--corpus",
              "round-2026-12",
              "--round-archive",
              badArchive,
              "--flags",
              "steps",
              "--max-cap",
              "1",
            ],
            {
              encoding: "utf8",
              env: {
                ...process.env,
                TMPDIR: isolatedTmp,
                TMP: isolatedTmp,
                TEMP: isolatedTmp,
              },
            }
          );
          assert.strictEqual(
            badArchiveRes.status,
            1,
            badArchiveRes.stdout + badArchiveRes.stderr
          );
          assert.isTrue(
            Str.includes("failed to extract archive")(badArchiveRes.stderr),
            badArchiveRes.stderr
          );
          const archiveLeftovers = Arr.filter(
            fs.readdirSync(isolatedTmp),
            (entry) => Str.startsWith("arena-limits-")(entry)
          );
          assert.deepStrictEqual(archiveLeftovers, []);
        }),
      (dir) =>
        Effect.sync(() => {
          fs.rmSync(dir, { recursive: true, force: true });
        })
    ),
  TIMEOUT
);
