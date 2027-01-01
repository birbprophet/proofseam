import * as Arr from "effect/Array";
import * as Result from "effect/Result";

import {
  DEFAULT_TIMEOUT_MS,
  formatEquivalence,
  rejectPathTraversal,
} from "../kcheck-bench.ts";
import { bugReplayIoOps } from "./io.ts";
import {
  type BugReplayCommand,
  bugReplaySchemaOps,
  type BugSplitFilter,
  DEFAULT_BUG_REPLAY_MANIFEST_PATH,
  type EscalationSummary,
  type HoldoutReplayReport,
  type HoldoutVerifyReport,
  type TargetVerificationReport,
} from "./schemas.ts";

const parseBugReplayArgs = (
  argv: ReadonlyArray<string>
): Result.Result<BugReplayCommand, string> =>
  Result.gen(function* () {
    const mode = argv[0];
    const args = Arr.drop(argv, 1);
    if (
      mode !== "summary" &&
      mode !== "verify" &&
      mode !== "export-manifest" &&
      mode !== "replay"
    ) {
      return yield* Result.fail(
        `unknown or missing subcommand (expected summary, verify, export-manifest, or replay)`
      );
    }

    let manifestPath: string | undefined;
    let sourceRoot: string | undefined;
    let split: BugSplitFilter | undefined;
    let holdoutManifestPath: string | undefined;
    let holdoutSha256: string | undefined;
    let holdoutDetails = false;
    let outPath: string | undefined;
    let checkCmd: string | undefined;
    const checkArgs: Array<string> = [];
    let timeoutMs: number | undefined;
    let compareRecorded = false;
    let json = false;

    const allowHoldout = mode === "verify" || mode === "replay";

    for (let i = 0; i < args.length; i += 1) {
      const arg = args[i] ?? "";
      if (arg === "--manifest") {
        if (manifestPath !== undefined)
          return yield* Result.fail("duplicate --manifest flag");
        manifestPath = yield* rejectPathTraversal(
          yield* bugReplayIoOps.readFlagValue(args, i, arg)
        );
        i += 1;
        continue;
      }
      if (arg === "--source-root") {
        if (sourceRoot !== undefined)
          return yield* Result.fail("duplicate --source-root flag");
        sourceRoot = yield* rejectPathTraversal(
          yield* bugReplayIoOps.readFlagValue(args, i, arg)
        );
        i += 1;
        continue;
      }
      if (arg === "--split") {
        if (split !== undefined)
          return yield* Result.fail("duplicate --split flag");
        split = yield* bugReplayIoOps.parseSplitFlag(
          yield* bugReplayIoOps.readFlagValue(args, i, arg)
        );
        i += 1;
        continue;
      }
      if (allowHoldout && arg === "--holdout-manifest") {
        if (holdoutManifestPath !== undefined)
          return yield* Result.fail("duplicate --holdout-manifest flag");
        const val = yield* bugReplayIoOps.readFlagValue(args, i, arg);
        if (Result.isFailure(rejectPathTraversal(val))) {
          return yield* Result.fail("invalid --holdout-manifest path");
        }
        holdoutManifestPath = val;
        i += 1;
        continue;
      }
      if (allowHoldout && arg === "--holdout-sha256") {
        if (holdoutSha256 !== undefined)
          return yield* Result.fail("duplicate --holdout-sha256 flag");
        holdoutSha256 = yield* bugReplayIoOps.parseSha256Pin(
          yield* bugReplayIoOps.readFlagValue(args, i, arg)
        );
        i += 1;
        continue;
      }
      if (allowHoldout && arg === "--holdout-details") {
        holdoutDetails = true;
        continue;
      }
      if (arg === "--out") {
        if (outPath !== undefined)
          return yield* Result.fail("duplicate --out flag");
        outPath = yield* rejectPathTraversal(
          yield* bugReplayIoOps.readFlagValue(args, i, arg)
        );
        i += 1;
        continue;
      }
      if (arg === "--check-cmd") {
        if (checkCmd !== undefined)
          return yield* Result.fail("duplicate --check-cmd flag");
        checkCmd = yield* Result.mapError(
          rejectPathTraversal(
            yield* bugReplayIoOps.readFlagValue(args, i, arg)
          ),
          () => "invalid --check-cmd path"
        );
        i += 1;
        continue;
      }
      if (arg === "--check-arg") {
        checkArgs.push(yield* bugReplayIoOps.readFlagValue(args, i, arg));
        i += 1;
        continue;
      }
      if (arg === "--timeout-ms") {
        if (timeoutMs !== undefined)
          return yield* Result.fail("duplicate --timeout-ms flag");
        timeoutMs = yield* bugReplayIoOps.parseStrictIntFlag(
          arg,
          yield* bugReplayIoOps.readFlagValue(args, i, arg)
        );
        i += 1;
        continue;
      }
      if (
        mode === "replay" &&
        arg === "--compare-recorded" &&
        !compareRecorded
      ) {
        compareRecorded = true;
        continue;
      }
      if (arg === "--json") {
        json = true;
        continue;
      }
      return yield* Result.fail(`unknown ${mode} flag`);
    }

    if (holdoutSha256 !== undefined && holdoutManifestPath === undefined) {
      return yield* Result.fail("--holdout-sha256 requires --holdout-manifest");
    }
    if (holdoutDetails && holdoutManifestPath === undefined) {
      return yield* Result.fail(
        "--holdout-details requires --holdout-manifest"
      );
    }
    if (holdoutManifestPath !== undefined && split !== undefined) {
      return yield* Result.fail(
        "--split cannot be combined with --holdout-manifest"
      );
    }

    if (
      compareRecorded &&
      (holdoutManifestPath !== undefined || split !== "all")
    )
      return yield* Result.fail("--compare-recorded requires --split all");
    const resolvedManifest = manifestPath ?? DEFAULT_BUG_REPLAY_MANIFEST_PATH;
    if (mode === "summary") {
      return yield* Result.mapError(
        bugReplaySchemaOps.decodeBugReplayCommand({
          mode,
          manifestPath: resolvedManifest,
          json,
        }),
        (err) => err.message
      );
    }
    if (mode === "verify") {
      return yield* Result.mapError(
        bugReplaySchemaOps.decodeBugReplayCommand({
          mode,
          manifestPath: resolvedManifest,
          sourceRoot: sourceRoot ?? ".",
          split: split ?? "all",
          ...(holdoutManifestPath === undefined ? {} : { holdoutManifestPath }),
          ...(holdoutSha256 === undefined ? {} : { holdoutSha256 }),
          ...(holdoutDetails ? { holdoutDetails: true } : {}),
          json,
        }),
        (err) => err.message
      );
    }
    if (mode === "export-manifest") {
      return yield* Result.mapError(
        bugReplaySchemaOps.decodeBugReplayCommand({
          mode,
          manifestPath: resolvedManifest,
          split: split ?? "dev",
          ...(outPath === undefined ? {} : { outPath }),
        }),
        (err) => err.message
      );
    }
    return yield* Result.mapError(
      bugReplaySchemaOps.decodeBugReplayCommand({
        mode,
        manifestPath: resolvedManifest,
        sourceRoot: sourceRoot ?? ".",
        split: split ?? "dev",
        ...(holdoutManifestPath === undefined ? {} : { holdoutManifestPath }),
        ...(holdoutSha256 === undefined ? {} : { holdoutSha256 }),
        ...(holdoutDetails ? { holdoutDetails: true } : {}),
        ...(compareRecorded ? { compareRecorded } : {}),
        checkCmd,
        checkArgs,
        timeoutMs: timeoutMs ?? DEFAULT_TIMEOUT_MS,
        json,
      }),
      (err) => err.message
    );
  });

const formatEscalationSummary = (summary: EscalationSummary): string =>
  `${Arr.join(
    [
      `total=${String(summary.total)} dev=${String(summary.devCount)} eval=${String(summary.evalCount)} ratio=${summary.evalRatio.toFixed(2)} known_bad_soundness=${String(summary.knownBadSoundnessCount)}`,
      formatEquivalence(summary),
      `ladder: WontCompile=${String(summary.byLadder.WontCompile)} WontLint=${String(summary.byLadder.WontLint)} WontHold=${String(summary.byLadder.WontHold)}`,
      `provenance: pr-590-named=${String(summary.byProvenance["pr-590-named"])} pr-590-reconstructed=${String(summary.byProvenance["pr-590-reconstructed"])} commit-fix=${String(summary.byProvenance["commit-fix"])} soundness-fixture=${String(summary.byProvenance["soundness-fixture"])}`,
      `subsystems: kcheck=${String(summary.bySubsystem.kcheck)} witness=${String(summary.bySubsystem.witness)} verifier=${String(summary.bySubsystem.verifier)} contract=${String(summary.bySubsystem.contract)} ops=${String(summary.bySubsystem.ops)} core=${String(summary.bySubsystem.core)}`,
    ],
    "\n"
  )}\n`;

const formatTargetVerification = (report: TargetVerificationReport): string => {
  const lines: Array<string> = [
    `total=${String(report.total)} passed=${String(report.passed)} failed=${String(report.failed)} ok=${String(report.ok)}`,
  ];
  for (const row of report.rows) {
    lines.push(
      `${row.id}\t${row.split}\t${row.ladder}\t${row.file}\tmatch=${String(row.matchedOnce)}\trestored=${String(row.restoredExact)}\tok=${String(row.ok)}`
    );
  }
  return `${Arr.join(lines, "\n")}\n`;
};

const formatHoldoutVerification = (report: HoldoutVerifyReport): string => {
  const lines: Array<string> = [
    `kind=holdout sha256=${report.manifestSha256} total=${String(report.total)} passed=${String(report.passed)} failed=${String(report.failed)} ok=${String(report.ok)}`,
  ];
  if (report.rows !== undefined) {
    for (const row of report.rows) {
      lines.push(
        `${row.id}\t${row.split}\t${row.ladder}\t${row.file}\tmatch=${String(row.matchedOnce)}\trestored=${String(row.restoredExact)}\tok=${String(row.ok)}`
      );
    }
  }
  return `${Arr.join(lines, "\n")}\n`;
};

const formatHoldoutReplay = (report: HoldoutReplayReport): string => {
  const lines: Array<string> = [
    `kind=holdout sha256=${report.manifestSha256} total=${String(report.total)} killed=${String(report.killed)} survived=${String(report.survived)} source_unchanged=${String(report.sourceUnchanged)} timed_out=${String(report.timedOut)} mismatched=${String(report.mismatchedExpected)} ok=${String(report.ok)}`,
    `ladder: WontCompile=${String(report.byLadder.WontCompile.killed)}/${String(report.byLadder.WontCompile.total)} WontLint=${String(report.byLadder.WontLint.killed)}/${String(report.byLadder.WontLint.total)} WontHold=${String(report.byLadder.WontHold.killed)}/${String(report.byLadder.WontHold.total)}`,
  ];
  if (report.results !== undefined) {
    for (const row of report.results) {
      lines.push(
        `${row.id}\t${row.file}\texpected=${row.expectedOutcome}\tactual=${row.actualOutcome}\trestored=${String(row.restoredExact)}\tok=${String(row.matchesExpected)}`
      );
    }
  }
  return `${Arr.join(lines, "\n")}\n`;
};

const usage = `Usage: bun run packages/ops/src/bug-replay.ts <command> [options]
  --help
  summary [--json]
  export-manifest [--split dev|eval|all] [--out FILE]
  verify [--source-root DIR] [--json]
  replay --check-cmd CMD [--check-arg ARG]... [--timeout-ms MS] [--source-root DIR] [--json]

Use --manifest FILE to select a public regression corpus. Neither dev nor eval
measures overfitting. For verify and replay, choose --split dev|eval|all or
--holdout-manifest FILE [--holdout-sha256 HEX] [--holdout-details].
The optional pin is the file's SHA-256 in 64 lowercase hex digits.

Create and keep a real holdout outside the repository and source root.
Default output never names holdout entries. --holdout-details reveals them.
Keep the file and logs private.
The trusted check runs unsandboxed with the operator's own rights.
Run the same checks in each copy. Exit 0 with fd 3 empty on success.
Only for a recognized failure, write JSON.stringify([ladder,oracle]) plus
one newline to fd 3 and exit 1. Use another exit for infrastructure errors.
Ordinary public replay requires every selected bug to be caught.
Export produces a version 2 mutation manifest with stage and oracle.
Regenerate old exports before using kcheck-bench mutate.
Use --split all --compare-recorded to check the independent public ID and outcome record
for changes in either direction. Reviewed equivalent-mutant entries still run.
They count separately. A catch invalidates the equivalence and fails replay.
The unmodified baseline must pass. stdout and stderr are ignored.
Private JSON: {"version":1,"mutations":[...]} with at least one entry.
Entry fields: id, sourceRef, provenance, subsystem, ladder, oracle,
knownBadSoundness, file, find, replace, expectedOutcome.
`;

export const bugReplayArgsFormatOps = {
  formatEscalationSummary,
  formatHoldoutReplay,
  formatHoldoutVerification,
  formatTargetVerification,
  parseBugReplayArgs,
  usage,
};
