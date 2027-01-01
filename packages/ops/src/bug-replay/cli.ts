import {
  closeSync,
  constants,
  fstatSync,
  ftruncateSync,
  openSync,
  writeFileSync,
} from "node:fs";

import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";

import {
  equivalenceSummary,
  formatEquivalence,
  formatMutationReport,
  type MutateRunnerDeps,
  type MutationManifest,
  rejectPathTraversal,
} from "../kcheck-bench.ts";
import { bugReplayArgsFormatOps } from "./args-format.ts";
import { bugReplayIoOps } from "./io.ts";
import {
  type BugReplayEntryLike,
  type BugReplayExecutionReport,
  type BugReplayRunCommand,
  bugReplaySchemaOps,
  type BugSplitFilter,
  type HoldoutReplayReport,
  type HoldoutVerifyReport,
  type TargetVerificationReport,
} from "./schemas.ts";

const runBugReplayCliWith = <
  TManifest extends { readonly mutations: ReadonlyArray<BugReplayEntryLike> },
>(input: {
  readonly argv: ReadonlyArray<string>;
  readonly repoRoot?: string;
  readonly deps?: MutateRunnerDeps;
  readonly parseBugReplayManifest: (
    raw: string
  ) => Result.Result<TManifest, string>;
  readonly toKcheckBenchManifest: (args: {
    readonly manifest: TManifest;
    readonly split?: BugSplitFilter;
  }) => Result.Result<MutationManifest, string>;
  readonly verifyBugReplayTargets: (args: {
    readonly manifest: TManifest;
    readonly sourceRoot: string;
    readonly split?: BugSplitFilter;
  }) => Result.Result<TargetVerificationReport, string>;
  readonly verifyHoldoutTargets: (args: {
    readonly publicManifest: TManifest;
    readonly holdoutManifestPath: string;
    readonly sourceRoot: string;
    readonly repoRoot?: string;
    readonly expectedSha256?: string;
    readonly holdoutDetails?: boolean;
  }) => Result.Result<HoldoutVerifyReport, string>;
  readonly runBugReplay: (args: {
    readonly options: BugReplayRunCommand;
    readonly deps?: MutateRunnerDeps;
  }) => Effect.Effect<BugReplayExecutionReport, string>;
  readonly runHoldoutReplay: (args: {
    readonly options: BugReplayRunCommand;
    readonly repoRoot?: string;
    readonly deps?: MutateRunnerDeps;
  }) => Effect.Effect<HoldoutReplayReport, string>;
}): Effect.Effect<{
  readonly exitCode: number;
  readonly stdout: string;
  readonly stderr: string;
}> =>
  Effect.gen(function* () {
    if (input.argv.length === 1 && input.argv[0] === "--help") {
      return { exitCode: 0, stdout: bugReplayArgsFormatOps.usage, stderr: "" };
    }
    const parsed = bugReplayArgsFormatOps.parseBugReplayArgs(input.argv);
    if (Result.isFailure(parsed)) {
      return {
        exitCode: 2,
        stdout: "",
        stderr: `error: invalid arguments\n\n${bugReplayArgsFormatOps.usage}`,
      };
    }
    const command = parsed.success;
    if (command.mode === "summary") {
      const outcome = Result.gen(function* () {
        yield* rejectPathTraversal(command.manifestPath);
        const raw = yield* bugReplayIoOps.readUtf8File(command.manifestPath);
        const manifest = yield* input.parseBugReplayManifest(raw);
        return bugReplayIoOps.computeEscalationSummary(manifest);
      });
      if (Result.isFailure(outcome)) {
        return {
          exitCode: 1,
          stdout: "",
          stderr: `error: ${outcome.failure}\n`,
        };
      }
      const stdout = command.json
        ? `${bugReplaySchemaOps.encodeJsonPretty(outcome.success)}\n`
        : bugReplayArgsFormatOps.formatEscalationSummary(outcome.success);
      return { exitCode: 0, stdout, stderr: "" };
    }
    if (command.mode === "verify") {
      if (command.holdoutManifestPath !== undefined) {
        const holdoutManifestPath = command.holdoutManifestPath;
        const outcome = Result.gen(function* () {
          yield* rejectPathTraversal(command.manifestPath);
          const rawPublic = yield* bugReplayIoOps.readUtf8File(
            command.manifestPath
          );
          const publicManifest = yield* input.parseBugReplayManifest(rawPublic);
          return yield* input.verifyHoldoutTargets({
            publicManifest,
            holdoutManifestPath,
            sourceRoot: command.sourceRoot,
            ...(input.repoRoot === undefined
              ? {}
              : { repoRoot: input.repoRoot }),
            ...(command.holdoutSha256 === undefined
              ? {}
              : { expectedSha256: command.holdoutSha256 }),
            ...(command.holdoutDetails === undefined
              ? {}
              : { holdoutDetails: command.holdoutDetails }),
          });
        });
        if (Result.isFailure(outcome)) {
          return {
            exitCode: 1,
            stdout: "",
            stderr: `error: ${outcome.failure}\n`,
          };
        }
        const stdout = command.json
          ? `${bugReplaySchemaOps.encodeJsonPretty(outcome.success)}\n`
          : bugReplayArgsFormatOps.formatHoldoutVerification(outcome.success);
        return { exitCode: outcome.success.ok ? 0 : 1, stdout, stderr: "" };
      }
      const outcome = Result.gen(function* () {
        yield* rejectPathTraversal(command.manifestPath);
        const raw = yield* bugReplayIoOps.readUtf8File(command.manifestPath);
        const manifest = yield* input.parseBugReplayManifest(raw);
        const verified = yield* input.verifyBugReplayTargets({
          manifest,
          sourceRoot: command.sourceRoot,
          split: command.split,
        });
        return {
          ...verified,
          ...equivalenceSummary(
            bugReplayIoOps.filterEntriesBySplit({
              manifest,
              split: command.split,
            })
          ),
        };
      });
      if (Result.isFailure(outcome)) {
        return {
          exitCode: 1,
          stdout: "",
          stderr: `error: ${outcome.failure}\n`,
        };
      }
      const stdout = command.json
        ? `${bugReplaySchemaOps.encodeJsonPretty(outcome.success)}\n`
        : bugReplayArgsFormatOps.formatTargetVerification(outcome.success) +
          formatEquivalence(outcome.success) +
          "\n";
      return { exitCode: outcome.success.ok ? 0 : 1, stdout, stderr: "" };
    }
    if (command.mode === "export-manifest") {
      const outcome = Result.gen(function* () {
        yield* rejectPathTraversal(command.manifestPath);
        const raw = yield* bugReplayIoOps.readUtf8File(command.manifestPath);
        const manifest = yield* input.parseBugReplayManifest(raw);
        const projected = yield* input.toKcheckBenchManifest({
          manifest,
          split: command.split,
        });
        const body = `${bugReplaySchemaOps.encodeJsonPretty(projected)}\n`;
        const outPath = command.outPath;
        if (outPath !== undefined) {
          yield* Result.try({
            try: () => {
              const fd = openSync(
                outPath,
                constants.O_WRONLY |
                  constants.O_CREAT |
                  constants.O_NONBLOCK |
                  constants.O_NOFOLLOW
              );
              try {
                if (!fstatSync(fd).isFile())
                  throw new Error("output must be a regular file");
                ftruncateSync(fd, 0);
                writeFileSync(fd, body, "utf8");
              } finally {
                closeSync(fd);
              }
            },
            catch: (err) =>
              `failed to write exported manifest ${outPath}: ${err instanceof Error ? err.message : String(err)}`,
          });
          return "";
        }
        return body;
      });
      if (Result.isFailure(outcome)) {
        return {
          exitCode: 1,
          stdout: "",
          stderr: `error: ${outcome.failure}\n`,
        };
      }
      return { exitCode: 0, stdout: outcome.success, stderr: "" };
    }
    if (command.holdoutManifestPath !== undefined) {
      const holdoutOutcome = yield* Effect.result(
        input.runHoldoutReplay({
          options: command,
          ...(input.repoRoot === undefined ? {} : { repoRoot: input.repoRoot }),
          ...(input.deps === undefined ? {} : { deps: input.deps }),
        })
      );
      if (Result.isFailure(holdoutOutcome)) {
        return {
          exitCode: 1,
          stdout: "",
          stderr: `error: ${holdoutOutcome.failure}\n`,
        };
      }
      const stdout = command.json
        ? `${bugReplaySchemaOps.encodeJsonPretty(holdoutOutcome.success)}\n`
        : bugReplayArgsFormatOps.formatHoldoutReplay(holdoutOutcome.success);
      return {
        exitCode: holdoutOutcome.success.ok ? 0 : 1,
        stdout,
        stderr: "",
      };
    }
    const replayOutcome = yield* Effect.result(
      input.runBugReplay({
        options: command,
        ...(input.deps === undefined ? {} : { deps: input.deps }),
      })
    );
    if (Result.isFailure(replayOutcome)) {
      return {
        exitCode: 1,
        stdout: "",
        stderr: `error: ${replayOutcome.failure}\n`,
      };
    }
    const stdout = command.json
      ? `${bugReplaySchemaOps.encodeJsonPretty(replayOutcome.success)}\n`
      : `${bugReplayArgsFormatOps.formatEscalationSummary(replayOutcome.success.summary)}${formatMutationReport(replayOutcome.success.replay)}changed_outcomes=${Arr.join(replayOutcome.success.changedOutcomes, ",")} ok=${String(replayOutcome.success.ok)}\n`;
    return {
      exitCode: replayOutcome.success.ok ? 0 : 1,
      stdout,
      stderr: "",
    };
  });

export const bugReplayCliOps = {
  runBugReplayCliWith,
};
