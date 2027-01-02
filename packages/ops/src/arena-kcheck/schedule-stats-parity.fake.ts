import { execFileSync, spawnSync } from "node:child_process";
import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";

import { assert } from "@effect/vitest";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Str from "effect/String";

import { exhaustive } from "../../../core/src/exhaustive.fake.ts";
import {
  buildPairSchedule,
  classifyParityExit,
  computePairedComparison,
  computeStats,
  countProfileWarnings,
  diffParityCase,
  evaluateParityVerdict,
  parseSha256Sums,
  PINNED_ARENA_COUNTS,
  PINNED_ARENA_TARBALL,
  PINNED_ARENA_TARBALL_SHA256,
  resolveBuildPaths,
} from "../arena-kcheck.ts";
import {
  EXIT_CODES,
  EXPECTED_AXES,
  OUTCOME_AXES,
  outcomeExitCode,
} from "./support.fake.ts";

export const testPairSchedule = () =>
  Effect.gen(function* () {
    const pairCounts = [0, 1, 2, 3, 4, 5, 8] as const;
    const completedPairs = new Set<number>();
    const verdict = yield* exhaustive({
      axes: {
        pairs: pairCounts,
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
          completedPairs.add(pairs);
        }),
    });
    assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    assert.sameMembers([...completedPairs], [...pairCounts]);
  });

export const testStatsAndPairedComparison = () =>
  Effect.gen(function* () {
    const as = [10, 20, 40] as const;
    const bs = [10, 25, 30] as const;
    const cs = [5, 20, 50] as const;
    const shifts = [-10, 0, 15] as const;
    const completedCells = new Set<string>();
    const verdict = yield* exhaustive({
      axes: {
        a: as,
        b: bs,
        c: cs,
        shift: shifts,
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
          completedCells.add(
            `${String(a)}:${String(b)}:${String(c)}:${String(shift)}`
          );
        }),
    });
    assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    assert.sameMembers(
      [...completedCells],
      Arr.flatMap(as, (a) =>
        Arr.flatMap(bs, (b) =>
          Arr.flatMap(cs, (c) =>
            Arr.map(
              shifts,
              (shift) =>
                `${String(a)}:${String(b)}:${String(c)}:${String(shift)}`
            )
          )
        )
      )
    );
    assert.deepStrictEqual(computeStats([]), {
      min: 0,
      max: 0,
      median: 0,
      spread: 0,
    });
    assert.strictEqual(computeStats([1, 2, 3, 10]).median, 2.5);
  });

export const testParityClassification = () =>
  Effect.gen(function* () {
    const timedOutFlags = [false, true] as const;
    const completedByExit = new Map<string, Set<string>>();
    const recordExit = (outcome: string, key: string) => {
      const bucket = completedByExit.get(outcome) ?? new Set<string>();
      bucket.add(key);
      completedByExit.set(outcome, bucket);
    };
    const exitVerdict = yield* exhaustive({
      axes: {
        code: EXIT_CODES,
        timedOut: timedOutFlags,
      },
      prop: ({ code, timedOut }) =>
        Effect.sync(() => {
          const key = `${String(code)}:${String(timedOut)}`;
          const actual = classifyParityExit({ exitCode: code, timedOut });
          if (timedOut) {
            assert.strictEqual(actual, "timeout");
            recordExit("timeout", key);
          } else if (code === null) {
            assert.strictEqual(actual, "signal");
            recordExit("signal", key);
          } else if (code === 0) {
            assert.strictEqual(actual, "accept");
            recordExit("accept", key);
          } else if (code === 1) {
            assert.strictEqual(actual, "reject");
            recordExit("reject", key);
          } else if (code === 2) {
            assert.strictEqual(actual, "io");
            recordExit("io", key);
          } else if (code === 3) {
            assert.strictEqual(actual, "policy");
            recordExit("policy", key);
          } else {
            assert.strictEqual(actual, "error");
            recordExit("error", key);
          }
        }),
    });
    assert.strictEqual(exitVerdict._tag, "Passed", JSON.stringify(exitVerdict));
    const expectedExitOutcome = (code: number | null, timedOut: boolean) => {
      if (timedOut) return "timeout";
      if (code === null) return "signal";
      if (code === 0) return "accept";
      if (code === 1) return "reject";
      if (code === 2) return "io";
      if (code === 3) return "policy";
      return "error";
    };
    const expectedByExit = new Map<string, Array<string>>();
    for (const code of EXIT_CODES) {
      for (const timedOut of timedOutFlags) {
        const key = `${String(code)}:${String(timedOut)}`;
        const outcome = expectedExitOutcome(code, timedOut);
        const bucket = expectedByExit.get(outcome) ?? [];
        bucket.push(key);
        expectedByExit.set(outcome, bucket);
      }
    }
    for (const [outcome, keys] of expectedByExit) {
      assert.sameMembers(
        [...(completedByExit.get(outcome) ?? [])],
        keys,
        outcome
      );
    }

    const boolFlags = [true, false] as const;
    const completedByDiff = new Map<string, Set<string>>();
    const recordDiff = (kind: string, key: string) => {
      const bucket = completedByDiff.get(kind) ?? new Set<string>();
      bucket.add(key);
      completedByDiff.set(kind, bucket);
    };
    const diffVerdict = yield* exhaustive({
      axes: {
        expected: EXPECTED_AXES,
        refOutcome: OUTCOME_AXES,
        candOutcome: OUTCOME_AXES,
        sameStdout: boolFlags,
        failOnDiff: boolFlags,
      },
      prop: ({ expected, refOutcome, candOutcome, sameStdout, failOnDiff }) =>
        Effect.sync(() => {
          const key = `${expected}:${refOutcome}:${candOutcome}:${String(sameStdout)}:${String(failOnDiff)}`;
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
            expected === "reject" && candOutcome === "accept" ? ["bad/x"] : [];
          const diffs = kind === "match" ? [] : [{ kind }];
          const evalRes = evaluateParityVerdict({
            wrongAccepts,
            diffs,
            failOnDiff,
          });

          if (expected === "reject" && candOutcome === "accept") {
            assert.strictEqual(kind, "wrong_accept");
            assert.isFalse(evalRes.ok);
            recordDiff("wrong_accept", key);
          } else if (
            refOutcome === "accept" &&
            candOutcome === "accept" &&
            !sameStdout
          ) {
            assert.strictEqual(kind, "accept_stdout_mismatch");
            assert.isFalse(evalRes.ok);
            recordDiff("accept_stdout_mismatch", key);
          } else if (refOutcome === candOutcome) {
            assert.strictEqual(kind, "match");
            assert.isTrue(evalRes.ok);
            recordDiff("match", key);
          } else if (
            (expected === "accept" && candOutcome === "accept") ||
            (expected === "reject" && candOutcome === "reject")
          ) {
            assert.strictEqual(kind, "gain");
            assert.strictEqual(evalRes.ok, !failOnDiff);
            recordDiff("gain", key);
          } else if (
            (expected === "accept" && refOutcome === "accept") ||
            (expected === "reject" && refOutcome === "reject")
          ) {
            assert.strictEqual(kind, "regression");
            assert.isFalse(evalRes.ok);
            recordDiff("regression", key);
          } else {
            assert.strictEqual(kind, "other_diff");
            assert.isFalse(evalRes.ok);
            recordDiff("other_diff", key);
          }
        }),
    });
    assert.strictEqual(diffVerdict._tag, "Passed", JSON.stringify(diffVerdict));
    const expectedDiffKind = (
      expected: string,
      refOutcome: string,
      candOutcome: string,
      sameStdout: boolean
    ) => {
      if (expected === "reject" && candOutcome === "accept")
        return "wrong_accept";
      if (refOutcome === "accept" && candOutcome === "accept" && !sameStdout)
        return "accept_stdout_mismatch";
      if (refOutcome === candOutcome) return "match";
      if (
        (expected === "accept" && candOutcome === "accept") ||
        (expected === "reject" && candOutcome === "reject")
      )
        return "gain";
      if (
        (expected === "accept" && refOutcome === "accept") ||
        (expected === "reject" && refOutcome === "reject")
      )
        return "regression";
      return "other_diff";
    };
    const expectedByDiff = new Map<string, Array<string>>();
    for (const expected of EXPECTED_AXES) {
      for (const refOutcome of OUTCOME_AXES) {
        for (const candOutcome of OUTCOME_AXES) {
          for (const sameStdout of boolFlags) {
            for (const failOnDiff of boolFlags) {
              const key = `${expected}:${refOutcome}:${candOutcome}:${String(sameStdout)}:${String(failOnDiff)}`;
              const kind = expectedDiffKind(
                expected,
                refOutcome,
                candOutcome,
                sameStdout
              );
              const bucket = expectedByDiff.get(kind) ?? [];
              bucket.push(key);
              expectedByDiff.set(kind, bucket);
            }
          }
        }
      }
    }
    for (const [kind, keys] of expectedByDiff) {
      assert.sameMembers([...(completedByDiff.get(kind) ?? [])], keys, kind);
    }
  });

export const testBuildPathsAndConstants = (): void => {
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
};

export const testParityCli = (script: string) =>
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
            script,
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
            script,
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
            script,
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
            script,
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
  );
