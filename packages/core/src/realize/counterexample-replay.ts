import { resolve } from "node:path";

import * as A from "effect/Array";
import * as Effect from "effect/Effect";
import * as Match from "effect/Match";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as S from "effect/Schema";

import * as C from "../contract/index.ts";
import { runProcAsync } from "./proc.ts";
import { formatSchemaIssueSummary } from "./rust-spec.ts";

const Path = C.WellFormedString.check(S.isTrimmed(), S.isPattern(/^[^\0]+$/u));

const isArray = (value: S.Json): value is S.JsonArray => A.isArray(value);
const safeIntegers = (value: S.Json): boolean => {
  if (typeof value === "number")
    return !Number.isInteger(value) || Number.isSafeInteger(value);
  if (value === null || typeof value !== "object") return true;
  return A.every(isArray(value) ? value : Rec.values(value), safeIntegers);
};
const integerError =
  "Encode integers outside the safe JSON range as decimal strings";

type ReplayWitness = Extract<C.WitnessEnvelope, { kind: "counterexample" }> & {
  readonly expected: S.Json;
};

export const CounterexampleReplayInput = S.Struct({
  witness: C.WitnessEnvelope.pipe(
    S.refine(
      (w): w is ReplayWitness =>
        w.kind === "counterexample" && w.expected !== undefined,
      { message: "Replay requires a counterexample with an expected output" }
    ),
    S.check(
      S.makeFilter(
        (w) =>
          (safeIntegers(w.input) && safeIntegers(w.expected)) || integerError
      )
    )
  ),
  realization: S.Struct({
    kind: S.Literals(["rust", "typescript"]),
    entry: Path,
    cwd: Path,
    timeoutMs: S.optionalKey(
      S.Int.check(S.isBetween({ minimum: 1, maximum: 60_000 }))
    ),
  }),
});
export type CounterexampleReplayInput = typeof CounterexampleReplayInput.Type;

const Observation = S.Struct({
  seamId: C.WellFormedString,
  input: S.Json,
  property: C.WellFormedString,
  expectedViolation: S.Literal("output != expected"),
  solverObserved: S.optionalKey(S.Json),
  expected: S.Json,
  observed: S.Json,
});

export const CounterexampleReplayVerdict = S.Union([
  S.TaggedStruct("confirmed_refutation", {
    code: S.Literal("IMPL_VIOLATION"),
    exitCode: S.Literal(C.GATE_EXIT_CODES.IMPL_VIOLATION),
    diagnostic: Observation,
  }),
  S.TaggedStruct("translation_mismatch", {
    code: S.Literal("TRANSLATION_MISMATCH"),
    exitCode: S.Literal(C.GATE_EXIT_CODES.TRANSLATION_MISMATCH),
    diagnostic: Observation,
  }),
  S.TaggedStruct("replay_error", {
    code: S.Literal("INTERNAL_ERROR"),
    exitCode: S.Literal(C.GATE_EXIT_CODES.INFRA_ERROR),
    diagnostic: S.Struct({ message: S.NonEmptyString }),
  }),
]);
export type CounterexampleReplayVerdict =
  typeof CounterexampleReplayVerdict.Type;

const replayError = (message: string): CounterexampleReplayVerdict => ({
  _tag: "replay_error",
  code: "INTERNAL_ERROR",
  exitCode: C.GATE_EXIT_CODES.INFRA_ERROR,
  diagnostic: { message },
});

const decodeInput = S.decodeUnknownResult(CounterexampleReplayInput);
const decodeOutput = S.decodeResult(S.fromJsonString(S.Json));

export const replayCounterexample = (
  request: unknown
): Effect.Effect<CounterexampleReplayVerdict> =>
  Effect.gen(function* () {
    const decoded = decodeInput(request, { onExcessProperty: "error" });
    if (Result.isFailure(decoded))
      return replayError(
        `Invalid replay input: ${formatSchemaIssueSummary(decoded.failure)}`
      );
    const { witness, realization } = structuredClone(decoded.success);
    const cwd = resolve(realization.cwd);
    const entry = resolve(cwd, realization.entry);
    const command = Match.value(realization.kind).pipe(
      Match.when("rust", () => ({ cmd: entry, args: [] })),
      Match.when("typescript", () => ({
        cmd: process.execPath,
        args: [entry],
      })),
      Match.exhaustive
    );
    const result = yield* runProcAsync({
      ...command,
      cwd,
      identity: "fresh",
      input: `${C.canonicalJson(witness.input)}\n`,
      timeoutMs: realization.timeoutMs ?? 5_000,
    });
    if (result.code !== 0)
      return replayError(`Realization exited with code ${String(result.code)}`);
    const output = decodeOutput(result.stdout);
    if (Result.isFailure(output))
      return replayError("Realization must emit exactly one JSON value");
    if (!safeIntegers(output.success)) return replayError(integerError);
    const diagnostic = {
      seamId: witness.seamId,
      input: witness.input,
      property: witness.property,
      expectedViolation: "output != expected" as const,
      ...(witness.observed === undefined
        ? {}
        : { solverObserved: witness.observed }),
      expected: witness.expected,
      observed: output.success,
    };
    return C.canonicalJson(output.success) === C.canonicalJson(witness.expected)
      ? CounterexampleReplayVerdict.make({
          _tag: "translation_mismatch",
          code: "TRANSLATION_MISMATCH",
          exitCode: C.GATE_EXIT_CODES.TRANSLATION_MISMATCH,
          diagnostic,
        })
      : CounterexampleReplayVerdict.make({
          _tag: "confirmed_refutation",
          code: "IMPL_VIOLATION",
          exitCode: C.GATE_EXIT_CODES.IMPL_VIOLATION,
          diagnostic,
        });
  }).pipe(
    Effect.catch((error) => Effect.succeed(replayError(error.message))),
    Effect.catchCause(() => Effect.succeed(replayError("Replay failed")))
  );
