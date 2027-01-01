import { parseStrictJson } from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";

import { kcheckBenchDuelOps } from "./duel.ts";
import { kcheckBenchFsArgsOps } from "./fs-args.ts";
import {
  type DuelRunnerDeps,
  type EquivalenceSummary,
  kcheckBenchSchemaOps,
  type MutateOptions,
  type MutateRunnerDeps,
  type MutationReplayReport,
} from "./schemas.ts";

const formatMutationReport = (input: {
  readonly report: MutationReplayReport;
  readonly formatEquivalence: (summary: EquivalenceSummary) => string;
}): string => {
  const { report } = input;
  const lines: Array<string> = [
    `total=${String(report.total)} killed=${String(report.killed)} survived=${String(report.survived)} source_unchanged=${String(report.sourceUnchanged)} timed_out=${String(report.timedOut)} mismatched=${String(report.mismatchedExpected)} ok=${String(report.ok)}`,
  ];
  lines.push(input.formatEquivalence(report));
  for (const r of report.results) {
    lines.push(
      `${r.id}\t${r.file}\texpected=${r.expectedOutcome}\tactual=${r.actualOutcome}\tmatch=${String(r.matchesExpected)}\ttimed_out=${String(r.timedOut)}`
    );
  }
  return `${Arr.join(lines, "\n")}\n`;
};

const parseMutationManifestWith = <
  TEntry extends {
    readonly id: string;
    readonly file: string;
    readonly find: string;
    readonly replace: string;
  },
  TManifest extends { readonly mutations: ReadonlyArray<TEntry> },
>(input: {
  readonly raw: string;
  readonly decode: (
    value: unknown
  ) => Result.Result<TManifest, { readonly message: string }>;
  readonly validEquivalence: (entry: TEntry) => boolean;
}): Result.Result<TManifest, string> =>
  Result.gen(function* () {
    const parsed = yield* Result.mapError(
      parseStrictJson(input.raw),
      ({ message }) => `invalid mutation manifest JSON: ${message}`
    );
    const manifest = yield* Result.mapError(
      input.decode(parsed),
      ({ message }) => `invalid mutation manifest schema: ${message}`
    );
    const seenIds = new Set<string>();
    for (const entry of manifest.mutations) {
      if (!input.validEquivalence(entry))
        return yield* Result.fail("invalid equivalent mutation");
      if (seenIds.has(entry.id)) {
        return yield* Result.fail(`duplicate mutation id: ${entry.id}`);
      }
      seenIds.add(entry.id);
      yield* kcheckBenchFsArgsOps.validateSafeRelativePath(entry.file);
      if (entry.find === entry.replace) {
        return yield* Result.fail(
          `no-op mutation ${entry.id}: find and replace are identical`
        );
      }
    }
    return manifest;
  });

const runBenchCliWith = (input: {
  readonly argv: ReadonlyArray<string>;
  readonly deps?: {
    readonly duel?: DuelRunnerDeps;
    readonly mutate?: MutateRunnerDeps;
  };
  readonly runMutationReplay: (args: {
    readonly options: MutateOptions;
    readonly deps?: MutateRunnerDeps;
  }) => Effect.Effect<MutationReplayReport, string>;
  readonly formatEquivalence: (summary: EquivalenceSummary) => string;
}): Effect.Effect<{
  readonly exitCode: number;
  readonly stdout: string;
  readonly stderr: string;
}> =>
  Effect.gen(function* () {
    const parsed = kcheckBenchFsArgsOps.parseBenchArgs(input.argv);
    if (Result.isFailure(parsed)) {
      return {
        exitCode: 2,
        stdout: "",
        stderr: `error: ${parsed.failure}\n`,
      };
    }
    const command = parsed.success;
    if (command.mode === "duel") {
      const duelArgs =
        input.deps?.duel === undefined
          ? { options: command }
          : { options: command, deps: input.deps.duel };
      const outcome = yield* Effect.result(
        kcheckBenchDuelOps.runDuel(duelArgs)
      );
      if (Result.isFailure(outcome)) {
        return {
          exitCode: 1,
          stdout: "",
          stderr: `error: ${outcome.failure}\n`,
        };
      }
      const stdout = command.json
        ? `${kcheckBenchSchemaOps.encodeJsonPretty(outcome.success)}\n`
        : kcheckBenchDuelOps.formatDuelSummary(outcome.success);
      return { exitCode: 0, stdout, stderr: "" };
    }
    const mutateArgs =
      input.deps?.mutate === undefined
        ? { options: command }
        : { options: command, deps: input.deps.mutate };
    const outcome = yield* Effect.result(input.runMutationReplay(mutateArgs));
    if (Result.isFailure(outcome)) {
      return {
        exitCode: 1,
        stdout: "",
        stderr: `error: ${outcome.failure}\n`,
      };
    }
    const stdout = command.json
      ? `${kcheckBenchSchemaOps.encodeJsonPretty(outcome.success)}\n`
      : formatMutationReport({
          report: outcome.success,
          formatEquivalence: input.formatEquivalence,
        });
    return {
      exitCode: outcome.success.ok ? 0 : 1,
      stdout,
      stderr: "",
    };
  });

export const kcheckBenchCliOps = {
  formatMutationReport,
  parseMutationManifestWith,
  runBenchCliWith,
};
