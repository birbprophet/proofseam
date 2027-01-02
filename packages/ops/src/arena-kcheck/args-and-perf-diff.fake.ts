import { assert } from "@effect/vitest";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";

import { exhaustive } from "../../../core/src/exhaustive.fake.ts";
import {
  DEFAULT_DIFF_EVENT,
  DEFAULT_DIFF_PERIOD,
  DEFAULT_DIFF_TOP,
  DEFAULT_LIMIT_CAPS,
  DEFAULT_LIMIT_FLAGS,
  DEFAULT_SAMPLE_FILE_TIMEOUT_MS,
  DEFAULT_TIMEOUT_MS,
  diffPerfSamples,
  MAX_LIMITS_JOBS,
  normalizeRustSymbol,
  parseDiffArgs,
  parseLimitsArgs,
  parsePerfReport,
  resolveLimitsFileTimeoutMs,
} from "../arena-kcheck.ts";

export const testParseDiffAndLimitsArgs = () =>
  Effect.gen(function* () {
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
    assert.strictEqual(DEFAULT_SAMPLE_FILE_TIMEOUT_MS, 300_000);
    assert.isAtLeast(DEFAULT_SAMPLE_FILE_TIMEOUT_MS, DEFAULT_TIMEOUT_MS);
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

    const timeoutVerdict = yield* exhaustive({
      axes: {
        fileTimeoutMs: [undefined, 500, 60_000, 300_000, 600_000] as const,
        sample: [undefined, 1, 110] as const,
        timeoutMs: [
          400,
          60_000,
          DEFAULT_TIMEOUT_MS,
          DEFAULT_SAMPLE_FILE_TIMEOUT_MS,
          450_000,
        ] as const,
      },
      prop: ({ fileTimeoutMs, sample, timeoutMs }) =>
        Effect.sync(() => {
          const effective = resolveLimitsFileTimeoutMs({
            fileTimeoutMs,
            sample,
            timeoutMs,
          });
          if (fileTimeoutMs !== undefined) {
            assert.strictEqual(effective, fileTimeoutMs);
          } else if (sample === undefined) {
            assert.isUndefined(effective);
          } else {
            assert.strictEqual(
              effective,
              Math.max(DEFAULT_SAMPLE_FILE_TIMEOUT_MS, timeoutMs)
            );
            assert.isDefined(effective);
            assert.isTrue(effective >= DEFAULT_SAMPLE_FILE_TIMEOUT_MS);
            assert.isTrue(effective >= timeoutMs);
            assert.isTrue(effective >= DEFAULT_TIMEOUT_MS);
          }
        }),
    });
    assert.strictEqual(
      timeoutVerdict._tag,
      "Passed",
      JSON.stringify(timeoutVerdict)
    );
  });

export const testNormalizeAndDiffPerfSamples = () =>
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

    const aRefs = [0, 50, 200] as const;
    const aCands = [0, 100, 150] as const;
    const bRefs = [10, 100] as const;
    const bCands = [10, 250] as const;
    const tops = [0, 1, 2, 5] as const;
    const completedAll = new Set<string>();
    const completedTies = new Set<string>();
    const completedShareSum = new Set<string>();
    const verdict = yield* exhaustive({
      axes: {
        aRef: aRefs,
        aCand: aCands,
        bRef: bRefs,
        bCand: bCands,
        top: tops,
      },
      prop: ({ aRef, aCand, bRef, bCand, top }) =>
        Effect.sync(() => {
          const key = `${String(aRef)}:${String(aCand)}:${String(bRef)}:${String(bCand)}:${String(top)}`;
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
              completedTies.add(key);
            }
          }
          if (top >= 2 && diff.refTotal > 0 && diff.deltaPctTotal !== null) {
            const shareSum = Arr.reduce(
              diff.rows,
              0,
              (acc, r) => acc + r.sharePct
            );
            assert.isTrue(Math.abs(shareSum - diff.deltaPctTotal) < 1e-9);
            completedShareSum.add(key);
          }
          completedAll.add(key);
        }),
    });
    assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    const expectedAll: Array<string> = [];
    const expectedTies: Array<string> = [];
    const expectedShareSum: Array<string> = [];
    for (const aRef of aRefs) {
      for (const aCand of aCands) {
        for (const bRef of bRefs) {
          for (const bCand of bCands) {
            for (const top of tops) {
              const key = `${String(aRef)}:${String(aCand)}:${String(bRef)}:${String(bCand)}:${String(top)}`;
              expectedAll.push(key);
              if (top >= 2 && Math.abs(aCand - aRef) === Math.abs(bCand - bRef))
                expectedTies.push(key);
              if (top >= 2 && aRef + bRef > 0) expectedShareSum.push(key);
            }
          }
        }
      }
    }
    assert.sameMembers([...completedAll], expectedAll);
    assert.sameMembers([...completedTies], expectedTies);
    assert.sameMembers([...completedShareSum], expectedShareSum);
  });
