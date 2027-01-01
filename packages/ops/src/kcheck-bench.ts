import { spawn } from "node:child_process";
import {
  mkdtempSync,
  realpathSync,
  rmSync,
  statSync,
  writeFileSync,
} from "node:fs";
import { tmpdir } from "node:os";
import { join, resolve, sep } from "node:path";
import { fileURLToPath } from "node:url";

import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { kcheckBenchCliOps } from "./kcheck-bench/cli.ts";
import { kcheckBenchDuelOps } from "./kcheck-bench/duel.ts";
import { kcheckBenchFsArgsOps } from "./kcheck-bench/fs-args.ts";
import { kcheckBenchMetricsOps } from "./kcheck-bench/metrics.ts";
import {
  type DuelRunnerDeps,
  EquivalenceFields,
  type EquivalenceSummary,
  ExpectedOutcomeSchema,
  kcheckBenchSchemaOps,
  type MutateCheckRun,
  type MutateOptions,
  type MutateRunnerDeps,
  type MutationReplayReport,
  type MutationResult,
} from "./kcheck-bench/schemas.ts";

export {
  type ActiveProfiler,
  ActiveProfilerSchema,
  type BenchCommand,
  BenchCommandSchema,
  type CachegrindCounters,
  DEFAULT_CONCURRENCY,
  DEFAULT_JOBS,
  DEFAULT_MIN_AVAILABLE_MEM_MIB,
  DEFAULT_PAIRS,
  DEFAULT_TIMEOUT_MS,
  type DuelOptions,
  DuelOptionsSchema,
  type DuelPairMeasurement,
  type DuelRole,
  DuelRoleSchema,
  type DuelRunnerDeps,
  type DuelSummary,
  EquivalenceFields,
  type EquivalenceSummary,
  type ExpectedOutcome,
  ExpectedOutcomeSchema,
  LARGE_INPUT_BYTES_THRESHOLD,
  type MetricDeltaSummary,
  type MutateCheckRun,
  type MutateOptions,
  MutateOptionsSchema,
  type MutateRunnerDeps,
  type MutationReplayReport,
  type MutationResult,
  PERF_EVENTS,
  type PerfStatCounters,
  type ProfilerKind,
  ProfilerKindSchema,
  type RusageMetrics,
  RusageMetricsSchema,
  type TrialMeasurement,
} from "./kcheck-bench/schemas.ts";

export const rejectPathTraversal = kcheckBenchFsArgsOps.rejectPathTraversal;
export const validateSafeRelativePath =
  kcheckBenchFsArgsOps.validateSafeRelativePath;
export const resolvePathWithinRoot = kcheckBenchFsArgsOps.resolvePathWithinRoot;
export const parseBenchArgs = kcheckBenchFsArgsOps.parseBenchArgs;
export const applyExactSingleMatch = kcheckBenchFsArgsOps.applyExactSingleMatch;
export const restoreExactSingleMatch =
  kcheckBenchFsArgsOps.restoreExactSingleMatch;
export const parseMemAvailableKib = kcheckBenchMetricsOps.parseMemAvailableKib;
export const checkDuelSafetyPolicy =
  kcheckBenchMetricsOps.checkDuelSafetyPolicy;
export const validateDuelBinaries = kcheckBenchMetricsOps.validateDuelBinaries;
export const buildInterleavedSchedule =
  kcheckBenchMetricsOps.buildInterleavedSchedule;
export const parsePerfStatOutput = kcheckBenchMetricsOps.parsePerfStatOutput;
export const parseCachegrindOutput =
  kcheckBenchMetricsOps.parseCachegrindOutput;
export const parseTimeVerboseOutput =
  kcheckBenchMetricsOps.parseTimeVerboseOutput;
export const parseRusageOutput = kcheckBenchMetricsOps.parseRusageOutput;
export const validateTrialMeasurement =
  kcheckBenchMetricsOps.validateTrialMeasurement;
export const computeMedian = kcheckBenchMetricsOps.computeMedian;
export const computeMetricDelta = kcheckBenchMetricsOps.computeMetricDelta;
export const summarizeDuelPairs = kcheckBenchMetricsOps.summarizeDuelPairs;
export const runDuel = kcheckBenchDuelOps.runDuel;
export const formatDuelSummary = kcheckBenchDuelOps.formatDuelSummary;

export const MutationEntrySchema = S.Struct({
  ...EquivalenceFields,
  id: S.NonEmptyString.check(S.isPattern(kcheckBenchSchemaOps.MUTATION_ID_RE)),
  file: S.NonEmptyString,
  find: S.NonEmptyString,
  replace: S.String,
  expectedOutcome: ExpectedOutcomeSchema,
  ladder: S.Literals(["WontCompile", "WontLint", "WontHold"]),
  oracle: S.NonEmptyString.check(S.isPattern(/\S/u)),
});
export type MutationEntry = typeof MutationEntrySchema.Type;

export const reviewedEquivalentId = "pr590-fit-bvar-ignore-none";

export const validEquivalence = (entry: MutationEntry): boolean => {
  if (entry.label === undefined)
    return (
      entry.reason === undefined &&
      entry.review === undefined &&
      entry.id !== reviewedEquivalentId
    );
  const reason = Str.trim(entry.reason ?? "");
  return (
    entry.id === reviewedEquivalentId &&
    entry.file === "rust/proofseam-kcheck-core/src/nbe/constant/fit.rs" &&
    entry.find === "if known != arg || known == Val::NONE {" &&
    entry.replace === "if known != arg {" &&
    entry.ladder === "WontHold" &&
    entry.oracle === "cargo test -p proofseam-kcheck-core apply_test" &&
    entry.expectedOutcome === "killed" &&
    reason.length >= 120 &&
    Arr.every(
      [
        "Val::NONE",
        "value.rs",
        "can_push_slot",
        "fits_ready",
        "new_app1",
        "new_app2",
        "new_app_fixed",
        "new_app_n",
      ],
      (name) => Str.includes(name)(reason)
    ) &&
    entry.review ===
      "https://github.com/birbprophet/proofseam/pull/666#issuecomment-8229022559"
  );
};

export const equivalenceSummary = (entries: ReadonlyArray<MutationEntry>) => {
  const equivalents = Arr.map(
    Arr.filter(entries, (e) => e.label === "equivalent-mutant"),
    ({ id, label, reason, review }) => ({ id, label, reason, review })
  );
  return { equivalent: equivalents.length, equivalents };
};

export const formatEquivalence = (summary: EquivalenceSummary): string =>
  Arr.join(
    [
      `equivalent=${String(summary.equivalent)}`,
      ...Arr.map(
        summary.equivalents,
        (e) => `${e.id} equivalent-mutant ${e.reason ?? ""} ${e.review ?? ""}`
      ),
    ],
    "\n"
  );

export const MutationManifestSchema = S.Struct({
  version: S.Literal(2),
  mutations: S.NonEmptyArray(MutationEntrySchema),
});
export type MutationManifest = typeof MutationManifestSchema.Type;

const decodeMutationManifest = S.decodeUnknownResult(
  MutationManifestSchema,
  kcheckBenchSchemaOps.STRICT_DECODE
);

export const parseMutationManifest = (
  raw: string
): Result.Result<MutationManifest, string> =>
  kcheckBenchCliOps.parseMutationManifestWith({
    raw,
    decode: decodeMutationManifest,
    validEquivalence,
  });

const encodeEvidence = S.encodeSync(S.fromJsonString(S.Unknown));
type Cancellation = { aborted: boolean; stop: () => void };
type CheckInput = Parameters<NonNullable<MutateRunnerDeps["runCheck"]>>[0];

export const installCheckStop = ({
  cancellation,
  stop,
  timedOut,
}: {
  readonly cancellation: Cancellation;
  readonly stop: () => void;
  readonly timedOut: boolean;
}): void => {
  cancellation.stop = stop;
  if (timedOut || cancellation.aborted) stop();
};

const defaultRunMutateCheck = (
  input: CheckInput,
  cancellation: Cancellation
): Effect.Effect<MutateCheckRun, string> =>
  Effect.gen(function* () {
    let timedOut = false;
    yield* Effect.forkScoped(
      Effect.map(Effect.sleep(input.timeoutMs), () => {
        timedOut = true;
        cancellation.stop();
      })
    );
    const child = yield* Effect.try({
      try: () =>
        spawn(input.checkCmd, [...input.checkArgs], {
          cwd: input.cwd,
          detached: true,
          stdio: ["ignore", "ignore", "ignore", "pipe"],
        }),
      catch: () => "cannot launch check",
    });
    return yield* Effect.callback<MutateCheckRun, string>((resume) => {
      const evidence: Array<Buffer> = [];
      let size = 0;
      let failed = false;
      const stop = () => {
        if (child.pid !== undefined && child.pid > 0) {
          try {
            process.kill(-child.pid, "SIGKILL");
          } catch {
            if (child.exitCode === null && child.signalCode === null)
              child.kill("SIGKILL");
          }
        }
      };
      installCheckStop({ cancellation, stop, timedOut });
      const channel = child.stdio[3];
      let ended = false;
      let status: MutateCheckRun | undefined;
      const complete = () => {
        if (status === undefined || !ended) return;
        const completed = status;
        cancellation.stop = () => undefined;
        if (
          failed ||
          cancellation.aborted ||
          timedOut ||
          status.signal !== null ||
          status.exitCode === null
        ) {
          resume(
            Effect.fail("check failed to run, timed out or was interrupted")
          );
          return;
        }
        resume(
          Effect.map(
            Effect.fromResult(
              kcheckBenchFsArgsOps.decodeUtf8Strict(Buffer.concat(evidence))
            ),
            (value) => ({ ...completed, evidence: value })
          )
        );
      };
      if (channel) {
        channel.on("data", (chunk: Buffer) => {
          size += chunk.length;
          if (size > 8192) {
            failed = true;
            stop();
          } else evidence.push(chunk);
        });
        channel.once("error", () => {
          failed = true;
          stop();
          ended = true;
          complete();
        });
        channel.once("end", () => {
          ended = true;
          complete();
        });
      }
      child.once("error", () => {
        failed = true;
        ended = true;
        status = { exitCode: null, signal: null, timedOut: false };
        complete();
      });
      child.once("exit", (exitCode, childSignal) => {
        stop();
        status = { exitCode, signal: childSignal, timedOut };
        complete();
      });
    });
  }).pipe(Effect.scoped, Effect.uninterruptible);

type ReplayInput = { readonly deps?: MutateRunnerDeps } & (
  | { readonly options: MutateOptions; readonly projected?: never }
  | {
      readonly options: Omit<MutateOptions, "manifestPath">;
      readonly projected: MutationManifest;
    }
);

export const runMutationReplay = (
  input: ReplayInput
): Effect.Effect<MutationReplayReport, string> =>
  Effect.gen(function* () {
    const { options } = input;
    const deps = input.deps ?? {};
    const precheck = yield* Effect.fromResult(
      Result.gen(function* () {
        yield* kcheckBenchFsArgsOps.rejectPathTraversal(options.sourceRoot);
        yield* Result.mapError(
          kcheckBenchFsArgsOps.rejectPathTraversal(options.checkCmd),
          () => "invalid --check-cmd path"
        );
        const manifest =
          input.projected ??
          (yield* parseMutationManifest(
            yield* kcheckBenchFsArgsOps.readUtf8File(
              yield* kcheckBenchFsArgsOps.rejectPathTraversal(
                input.options.manifestPath
              )
            )
          ));
        const sourceReal = yield* Result.try({
          try: () => {
            const st = statSync(options.sourceRoot);
            if (!st.isDirectory()) return "";
            return realpathSync(options.sourceRoot);
          },
          catch: () =>
            `source root directory does not exist: ${options.sourceRoot}`,
        });
        if (sourceReal === "") {
          return yield* Result.fail(
            `source root directory does not exist: ${options.sourceRoot}`
          );
        }
        for (const entry of manifest.mutations) {
          const targetPath = yield* kcheckBenchFsArgsOps.resolvePathWithinRoot({
            rootDir: sourceReal,
            relPath: entry.file,
          });
          const text = yield* kcheckBenchFsArgsOps.readUtf8File(targetPath);
          const applied = kcheckBenchFsArgsOps.applyExactSingleMatch({
            source: text,
            find: entry.find,
            replace: entry.replace,
          });
          if (Result.isFailure(applied)) {
            return yield* Result.fail(
              `mutation ${entry.id} (${entry.file}): ${applied.failure}`
            );
          }
        }
        return { manifest, sourceReal };
      })
    );

    const { sourceReal, manifest } = precheck;

    const cancellation: Cancellation = {
      aborted: false,
      stop: () => undefined,
    };
    const interrupt = () => {
      cancellation.aborted = true;
      cancellation.stop();
    };
    const snapshot = () =>
      Effect.try({
        try: () => kcheckBenchFsArgsOps.sourceDigest(sourceReal),
        catch: () => "cannot compare source bytes",
      });
    const run = (initial: string, entry?: MutationEntry) =>
      Effect.acquireUseRelease(
        Effect.try({
          try: () => mkdtempSync(join(tmpdir(), "proofseam-kcheck-mut-")),
          catch: () => "cannot create workspace",
        }),
        (cwd) =>
          Effect.gen(function* () {
            yield* Effect.try({
              try: () => {
                if (
                  Str.startsWith(sourceReal + sep)(realpathSync(cwd)) ||
                  kcheckBenchFsArgsOps.sourceDigest(sourceReal, cwd) !== initial
                )
                  throw new Error("source changed");
              },
              catch: () => "cannot copy source or source bytes changed",
            });
            if (entry !== undefined) {
              const target = yield* Effect.fromResult(
                kcheckBenchFsArgsOps.resolvePathWithinRoot({
                  rootDir: cwd,
                  relPath: entry.file,
                })
              );
              const source = yield* Effect.fromResult(
                kcheckBenchFsArgsOps.readUtf8File(target)
              );
              const edited = yield* Effect.fromResult(
                kcheckBenchFsArgsOps.applyExactSingleMatch({
                  source,
                  find: entry.find,
                  replace: entry.replace,
                })
              );
              yield* Effect.try({
                try: () => writeFileSync(target, edited),
                catch: () => "cannot edit workspace",
              });
            }
            const ctx = {
              cwd,
              checkCmd: options.checkCmd,
              checkArgs: options.checkArgs,
              timeoutMs: options.timeoutMs,
              mutationId: entry?.id ?? "",
            };
            if (cancellation.aborted) return yield* Effect.fail("interrupted");
            const verdict = yield* Effect.result(
              deps.runCheck === undefined
                ? defaultRunMutateCheck(ctx, cancellation)
                : Effect.fromResult(deps.runCheck(ctx))
            );
            const restoredExact = (yield* snapshot()) === initial;
            if (!restoredExact)
              return yield* Effect.fail("source bytes changed");
            const check = yield* Effect.fromResult(verdict);
            if (
              check.timedOut ||
              check.signal !== null ||
              check.exitCode === null
            )
              return yield* Effect.fail("check interrupted");
            if (check.exitCode === 0) {
              if (check.evidence)
                return yield* Effect.fail("unexpected success evidence");
            } else {
              if (entry === undefined)
                return yield* Effect.fail("baseline failed");

              if (
                check.exitCode !== 1 ||
                check.evidence !==
                  encodeEvidence([entry.ladder, entry.oracle]) + "\n"
              )
                return yield* Effect.fail("unrecognized check failure");
            }
            return { ...check, restoredExact };
          }),
        (cwd) =>
          Effect.sync(() => rmSync(cwd, { recursive: true, force: true }))
      );
    return yield* Effect.acquireUseRelease(
      Effect.sync(() => {
        process.on("SIGINT", interrupt);
        process.on("SIGTERM", interrupt);
      }),
      () =>
        Effect.gen(function* () {
          const initial = yield* snapshot();
          yield* run(initial);
          const labels = equivalenceSummary(manifest.mutations);
          const results: Array<MutationResult> = [];
          let killed = 0;
          let mismatchedExpected = 0;
          for (const entry of manifest.mutations) {
            const check = yield* run(initial, entry);
            const actualOutcome = check.exitCode === 0 ? "survived" : "killed";
            const expectedOutcome =
              entry.label === "equivalent-mutant"
                ? "survived"
                : entry.expectedOutcome;
            const matchesExpected = actualOutcome === expectedOutcome;
            if (!matchesExpected) mismatchedExpected += 1;
            if (entry.label === undefined && actualOutcome === "killed")
              killed += 1;
            results.push({
              id: entry.id,
              file: entry.file,
              expectedOutcome,
              actualOutcome,
              matchesExpected,
              exitCode: check.exitCode,
              signal: check.signal,
              timedOut: check.timedOut,
              restoredExact: check.restoredExact,
            });
          }
          return {
            sourceUnchanged: Arr.every(results, (r) => r.restoredExact),
            total: results.length,
            killed,
            ...labels,
            survived: results.length - labels.equivalent - killed,
            timedOut: 0,
            mismatchedExpected,
            ok: mismatchedExpected === 0,
            results,
          };
        }),
      () =>
        Effect.sync(() => {
          process.off("SIGINT", interrupt);
          process.off("SIGTERM", interrupt);
        })
    );
  });

export const formatMutationReport = (report: MutationReplayReport): string =>
  kcheckBenchCliOps.formatMutationReport({ report, formatEquivalence });

export const runBenchCli = (input: {
  readonly argv: ReadonlyArray<string>;
  readonly deps?: {
    readonly duel?: DuelRunnerDeps;
    readonly mutate?: MutateRunnerDeps;
  };
}): Effect.Effect<{
  readonly exitCode: number;
  readonly stdout: string;
  readonly stderr: string;
}> =>
  kcheckBenchCliOps.runBenchCliWith({
    argv: input.argv,
    ...(input.deps === undefined ? {} : { deps: input.deps }),
    runMutationReplay,
    formatEquivalence,
  });

const isMain = (): boolean => {
  const argv1 = process.argv[1];
  if (argv1 === undefined || argv1 === "") return false;
  try {
    return (
      realpathSync(resolve(argv1)) ===
      realpathSync(fileURLToPath(import.meta.url))
    );
  } catch {
    return false;
  }
};

if (isMain()) {
  const outcome = await Effect.runPromise(
    runBenchCli({ argv: process.argv.slice(2) })
  );
  if (outcome.stdout !== "") process.stdout.write(outcome.stdout);
  if (outcome.stderr !== "") process.stderr.write(outcome.stderr);
  process.exitCode = outcome.exitCode;
}
