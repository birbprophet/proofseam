import * as fs from "node:fs";
import * as path from "node:path";

import * as A from "effect/Array";
import * as Duration from "effect/Duration";
import * as E from "effect/Effect";
import * as O from "effect/Option";
import { ChildProcess } from "effect/process";
import type { ChildProcessSpawner } from "effect/process/ChildProcessSpawner";
import * as R from "effect/Result";
import * as S from "effect/Schema";
import * as Stream from "effect/Stream";
import * as T from "effect/String";

import * as Sh from "./cli-shared.ts";
import * as Runtime from "./runtime.ts";

const TraceStepSchema = S.Struct({
  action: S.NullOr(S.String),
  args: S.Array(S.Unknown),
  state: S.Record(S.String, S.Unknown),
});

const OutcomeSchema = S.Union([
  S.Struct({ kind: S.Literal("ok") }),
  S.Struct({ kind: S.Literal("invariant"), name: S.String }),
  S.Struct({ kind: S.Literal("deadlock") }),
  S.Struct({ kind: S.Literal("error"), message: S.String }),
  S.Struct({
    kind: S.Literals(["assumption", "step_property", "property"]),
    name: S.String,
  }),
  S.Struct({ kind: S.Literal("contract"), name: S.String, clause: S.String }),
]);

const ReportLineSchema = S.Union([
  S.Struct({
    version: S.Literal(1),
    spec: S.String,
    model: S.NullOr(S.String),
    outcome: OutcomeSchema,
    unchecked: S.Array(S.String),
    trace: S.Array(TraceStepSchema),
    passed: S.Boolean,
  }),
  S.Struct({
    kind: S.Literals(["note", "diagnostic"]),
    message: S.String,
  }),
]);

export type SpockDriftOutcome =
  | { readonly status: "ok"; readonly steps: -1 }
  | { readonly status: "invariant"; readonly steps: number };

const sameSpecPath = (reported: string, requested: string): boolean => {
  if (reported === requested) return true;
  const resolved = R.try(
    () => fs.realpathSync(reported) === fs.realpathSync(requested)
  );
  return R.isSuccess(resolved) && resolved.success;
};

const SPOCK_INVARIANT_EXIT_CODE = 12;

export const parseSpockDriftOutput = (input: {
  readonly stdout: string;
  readonly stderr: string;
  readonly exitCode: number;
  readonly requestedSpec: string;
}): R.Result<SpockDriftOutcome, Sh.ProofseamCliError> => {
  const failSpock = (message: string) =>
    R.fail(Runtime.failure("spock-cli")(message));
  const raw = T.trim(input.stdout);
  if (raw === "")
    return failSpock(
      `spock returned no output (exit ${String(input.exitCode)})${T.trim(input.stderr) === "" ? "" : `: ${T.trim(input.stderr)}`}`
    );
  const lines = A.filter(T.split(/\r?\n/u)(raw), (line) => T.trim(line) !== "");
  const decoded = A.map(lines, (line) =>
    S.decodeResult(S.fromJsonString(ReportLineSchema))(line)
  );
  for (const row of decoded) {
    if (R.isFailure(row))
      return failSpock(
        `spock returned unparseable JSON (exit ${String(input.exitCode)})`
      );
  }
  const rows = A.getSuccesses(decoded);
  const reports = A.filter(
    rows,
    (row) => !("kind" in row && row.kind === "note")
  );
  const [report] = reports;
  if (report === undefined) return failSpock("spock check returned no report");
  if ("kind" in report) return failSpock(report.message);
  if (reports.length !== 1) return failSpock("expected one Spock model report");
  if (!sameSpecPath(report.spec, input.requestedSpec))
    return failSpock(
      `expected spec ${input.requestedSpec}, got ${report.spec}`
    );
  if (report.model !== "drift")
    return failSpock(`expected model drift, got ${report.model ?? "null"}`);
  if (report.unchecked.length > 0)
    return failSpock(
      `spock left unchecked obligations: ${A.join(report.unchecked, ", ")}`
    );
  if (report.outcome.kind === "ok") {
    if (input.exitCode !== 0 || !report.passed)
      return failSpock(
        `spock reported ok with passed=${String(report.passed)} exit=${String(input.exitCode)}`
      );
    return R.succeed({ status: "ok", steps: -1 });
  }
  if (report.outcome.kind === "invariant") {
    if (input.exitCode !== SPOCK_INVARIANT_EXIT_CODE || report.passed)
      return failSpock(
        `spock reported invariant violation with passed=${String(report.passed)} exit=${String(input.exitCode)}`
      );
    if (report.trace.length < 1)
      return failSpock("spock reported invariant violation with empty trace");
    return R.succeed({ status: "invariant", steps: report.trace.length - 1 });
  }
  return failSpock(
    report.outcome.kind === "error"
      ? report.outcome.message
      : report.outcome.kind
  );
};

export const runSpockDriftCheck = (input: {
  readonly spec: string;
  readonly timeoutSeconds?: number | undefined;
  readonly env?: Readonly<Record<string, string | undefined>> | undefined;
}): E.Effect<SpockDriftOutcome, Sh.ProofseamCliError, ChildProcessSpawner> =>
  E.gen(function* () {
    const resolved = yield* E.try({
      try: () =>
        Runtime.resolveSpockBinary({
          env: input.env,
        }),
      catch: (cause) => Runtime.failure("spock-cli")(cause),
    });
    const specPath = fs.realpathSync(input.spec);
    const timeoutSeconds = input.timeoutSeconds ?? 4;
    const args = [
      "check",
      "--json",
      "--ignore-expect",
      "--exact",
      "--max-seconds",
      String(Math.ceil(timeoutSeconds)),
      "--workers",
      "1",
      "--no-cache",
      specPath,
    ];
    const exec = E.scoped(
      E.gen(function* () {
        const handle = yield* ChildProcess.make(resolved.binary, args, {
          cwd: path.dirname(specPath),
          stdin: "ignore",
          killSignal: "SIGKILL",
        });
        const [stdout, stderr, exitCode] = yield* E.all(
          [
            handle.stdout.pipe(Stream.decodeText, Stream.mkString),
            handle.stderr.pipe(Stream.decodeText, Stream.mkString),
            handle.exitCode,
          ],
          { concurrency: "unbounded" }
        );
        return { stdout, stderr, exitCode: Number(exitCode) };
      })
    ).pipe(
      E.mapError((cause) => Runtime.failure("spock-cli")(cause)),
      E.timeoutOption(Duration.seconds(timeoutSeconds + 2))
    );
    const outcome = yield* exec;
    if (O.isNone(outcome))
      return yield* Runtime.failure("spock-cli")(
        `spock timed out after ${String(timeoutSeconds)}s`
      );
    return yield* E.fromResult(
      parseSpockDriftOutput({
        ...outcome.value,
        requestedSpec: specPath,
      })
    );
  });
