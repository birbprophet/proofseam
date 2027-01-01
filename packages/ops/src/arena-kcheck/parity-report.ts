import * as Arr from "effect/Array";

import { diffParityCase, evaluateParityVerdict } from "./stats-parity.ts";
import type {
  ParityCaseDiff,
  ParityCaseResult,
  ParityCorpusSpec,
  ReportVal,
} from "./types.ts";

const reportCorpusParity = (options: {
  readonly corpus: ParityCorpusSpec;
  readonly totalCases: number;
  readonly goodCount: number;
  readonly badCount: number;
  readonly manifestSha256: string;
  readonly candResults: ReadonlyArray<ParityCaseResult>;
  readonly refResults: ReadonlyArray<ParityCaseResult>;
  readonly refBin: string;
  readonly failOnDiff: boolean;
}): {
  readonly ok: boolean;
  readonly report: Readonly<Record<string, ReportVal>>;
} => {
  const {
    corpus,
    totalCases,
    goodCount,
    badCount,
    manifestSha256,
    candResults,
    refResults,
    refBin,
    failOnDiff,
  } = options;

  const goodAccept = Arr.filter(
    candResults,
    (r) => r.expected === "accept" && r.outcome === "accept"
  ).length;
  const goodReject = Arr.filter(
    candResults,
    (r) => r.expected === "accept" && r.outcome === "reject"
  ).length;
  const goodOther = goodCount - goodAccept - goodReject;

  const badReject = Arr.filter(
    candResults,
    (r) => r.expected === "reject" && r.outcome === "reject"
  ).length;
  const wrongAccepts = Arr.filter(
    candResults,
    (r) => r.expected === "reject" && r.outcome === "accept"
  );
  const badOther = badCount - badReject - wrongAccepts.length;

  const goodNonAccepts = Arr.filter(
    candResults,
    (r) => r.expected === "accept" && r.outcome !== "accept"
  );
  const badNonRejects = Arr.filter(
    candResults,
    (r) => r.expected === "reject" && r.outcome !== "reject"
  );

  const diffs: Array<ParityCaseDiff> = [];
  if (refBin !== "") {
    for (let i = 0; i < candResults.length; i += 1) {
      const candRes = candResults[i];
      const refRes = refResults[i];
      if (candRes === undefined || refRes === undefined) continue;
      const kind = diffParityCase({
        expected: candRes.expected,
        refResult: refRes,
        candResult: candRes,
      });
      if (kind !== "match") {
        diffs.push({
          path: candRes.path,
          expected: candRes.expected,
          kind,
          refOutcome: refRes.outcome,
          refExitCode: refRes.exitCode,
          candOutcome: candRes.outcome,
          candExitCode: candRes.exitCode,
        });
      }
    }
  }

  const verdict = evaluateParityVerdict({
    wrongAccepts: Arr.map(wrongAccepts, (r) => r.path),
    diffs,
    failOnDiff,
  });

  process.stdout.write(
    `good_accept=${String(goodAccept)}/${String(goodCount)} good_reject=${String(goodReject)} good_other=${String(goodOther)}\n`
  );
  process.stdout.write(
    `bad_reject=${String(badReject)}/${String(badCount)} wrong_accept=${String(wrongAccepts.length)} bad_other=${String(badOther)}\n`
  );

  if (wrongAccepts.length > 0) {
    process.stdout.write("wrong_accepts:\n");
    for (const item of wrongAccepts) {
      process.stdout.write(`  - ${item.path}\n`);
    }
  }
  if (goodNonAccepts.length > 0) {
    process.stdout.write(
      `good_non_accepts=${String(goodNonAccepts.length)}:\n`
    );
    for (const item of goodNonAccepts) {
      process.stdout.write(
        `  - ${item.path}\t${item.outcome}\texit=${String(item.exitCode)}\n`
      );
    }
  }
  if (badNonRejects.length > 0) {
    process.stdout.write(`bad_non_rejects=${String(badNonRejects.length)}:\n`);
    for (const item of badNonRejects) {
      process.stdout.write(
        `  - ${item.path}\t${item.outcome}\texit=${String(item.exitCode)}\n`
      );
    }
  }
  if (refBin !== "") {
    process.stdout.write(`diff_count=${String(diffs.length)}\n`);
    for (const diff of diffs) {
      process.stdout.write(
        `  - ${diff.kind}\t${diff.path}\tref=${diff.refOutcome}(${String(diff.refExitCode)})\tcand=${diff.candOutcome}(${String(diff.candExitCode)})\n`
      );
    }
  }
  process.stdout.write(
    `status=${verdict.ok ? "ok" : `fail (${Arr.join(verdict.reasons, ",")})`}\n`
  );

  return {
    ok: verdict.ok,
    report: {
      name: corpus.name,
      dir: corpus.dirPath,
      archivePath: corpus.archivePath || null,
      archiveSha256: corpus.archiveSha256 || null,
      manifestSha256,
      counts: {
        total: totalCases,
        good: goodCount,
        goodAccept,
        goodReject,
        goodOther,
        bad: badCount,
        badReject,
        wrongAccept: wrongAccepts.length,
        badOther,
      },
      wrongAccepts: Arr.map(wrongAccepts, (r) => r.path),
      goodNonAccepts: Arr.map(goodNonAccepts, (r) => ({
        path: r.path,
        outcome: r.outcome,
        exitCode: r.exitCode,
      })),
      badNonRejects: Arr.map(badNonRejects, (r) => ({
        path: r.path,
        outcome: r.outcome,
        exitCode: r.exitCode,
      })),
      diffs,
      ok: verdict.ok,
      reasons: verdict.reasons,
    },
  };
};

export const parityReportOps = {
  reportCorpusParity,
};
