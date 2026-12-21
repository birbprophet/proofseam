import * as Arr from "effect/Array";
import { dual } from "effect/Function";

import {
  sealTraceDiffReceipt,
  type TraceDiffReceipt,
} from "../contract/index.ts";
import type {
  TraceDiffOptions,
  TraceDiffOutcome,
  TraceEntrypoint,
} from "./trace-diff.ts";

type Diff = (
  refSteps: ReadonlyArray<unknown>,
  portSteps: ReadonlyArray<unknown>,
  options: TraceDiffOptions
) => TraceDiffOutcome;

const isRec = (v: unknown): v is Record<string, unknown> =>
  typeof v === "object" && v !== null && !Arr.isArray(v);

const entrypointOf = (v: unknown): TraceEntrypoint | undefined =>
  isRec(v) &&
  typeof v["entrypoint"] === "string" &&
  typeof v["digest"] === "string"
    ? { entrypoint: v["entrypoint"], digest: v["digest"] }
    : undefined;

const stepsOf = (v: unknown): ReadonlyArray<unknown> | undefined =>
  Arr.isArray(v) ? v : undefined;

const normalize = (raw: unknown, refSteps: ReadonlyArray<unknown>) => {
  if (Arr.isArray(raw)) return { referenceSteps: refSteps, portSteps: raw };
  if (!isRec(raw)) return undefined;
  const ref = raw["reference"];
  const port = raw["port"];
  const referenceSteps =
    stepsOf(raw["referenceSteps"]) ??
    stepsOf(raw["refSteps"]) ??
    stepsOf(ref) ??
    refSteps;
  const portSteps =
    stepsOf(raw["portSteps"]) ?? stepsOf(raw["steps"]) ?? stepsOf(port);
  if (portSteps === undefined) return undefined;
  const reference = entrypointOf(ref);
  const portEntry = entrypointOf(port);
  return {
    referenceSteps,
    portSteps,
    ...(reference === undefined ? {} : { reference }),
    ...(portEntry === undefined ? {} : { port: portEntry }),
  };
};

const vacuousReceipt = (receipt: TraceDiffReceipt): TraceDiffReceipt => {
  const { receiptDigest: _ignored, ...body } = receipt;
  return sealTraceDiffReceipt({
    ...body,
    verdict: "VACUOUS_CHECK",
    firstDivergence: null,
    minimalPrefix: [],
  });
};

export const withControl: {
  (
    options: TraceDiffOptions,
    refSteps: ReadonlyArray<unknown>,
    diff: Diff
  ): (primary: TraceDiffOutcome) => TraceDiffOutcome;
  (
    primary: TraceDiffOutcome,
    options: TraceDiffOptions,
    refSteps: ReadonlyArray<unknown>,
    diff: Diff
  ): TraceDiffOutcome;
} = dual(
  4,
  (
    primary: TraceDiffOutcome,
    options: TraceDiffOptions,
    refSteps: ReadonlyArray<unknown>,
    diff: Diff
  ): TraceDiffOutcome => {
    if (options.negativeControl === undefined) return primary;
    const control = normalize(options.negativeControl, refSteps);
    if (control === undefined)
      return { receipt: vacuousReceipt(primary.receipt), vector: null };
    const { negativeControl: _ignored, ...rest } = options;
    const neg = diff(control.referenceSteps, control.portSteps, {
      ...rest,
      ...(control.reference === undefined
        ? {}
        : { reference: control.reference }),
      ...(control.port === undefined ? {} : { port: control.port }),
    });
    return neg.receipt.verdict === "diverged"
      ? primary
      : { receipt: vacuousReceipt(neg.receipt), vector: null };
  }
);
