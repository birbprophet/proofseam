import * as Arr from "effect/Array";
import { dual } from "effect/Function";

import {
  sealTraceDiffReceipt,
  type TraceDiffReceipt,
} from "../contract/index.ts";
import { isRec } from "./proc.ts";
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

const entryOf = (v: unknown): TraceEntrypoint | undefined =>
  isRec(v) &&
  typeof v["entrypoint"] === "string" &&
  typeof v["digest"] === "string"
    ? { entrypoint: v["entrypoint"], digest: v["digest"] }
    : undefined;

const arrOf = (v: unknown): ReadonlyArray<unknown> | undefined =>
  Arr.isArray(v) ? v : undefined;

const normalize = (raw: unknown, refSteps: ReadonlyArray<unknown>) => {
  if (Arr.isArray(raw)) return { referenceSteps: refSteps, portSteps: raw };
  if (!isRec(raw)) return undefined;
  const [ref, port] = [raw["reference"], raw["port"]];
  const portSteps =
    arrOf(raw["portSteps"]) ?? arrOf(raw["steps"]) ?? arrOf(port);
  if (portSteps === undefined) return undefined;
  const [rEntry, pEntry] = [entryOf(ref), entryOf(port)];
  return {
    referenceSteps:
      arrOf(raw["referenceSteps"]) ??
      arrOf(raw["refSteps"]) ??
      arrOf(ref) ??
      refSteps,
    portSteps,
    ...(rEntry === undefined ? {} : { reference: rEntry }),
    ...(pEntry === undefined ? {} : { port: pEntry }),
  };
};

const vacuous = (receipt: TraceDiffReceipt): TraceDiffOutcome => {
  const { receiptDigest: _ignored, ...body } = receipt;
  return {
    receipt: sealTraceDiffReceipt({
      ...body,
      verdict: "VACUOUS_CHECK",
      firstDivergence: null,
      minimalPrefix: [],
    }),
    vector: null,
  };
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
    if (control === undefined) return vacuous(primary.receipt);
    const { negativeControl: _ignored, ...rest } = options;
    const neg = diff(control.referenceSteps, control.portSteps, {
      ...rest,
      ...(control.reference === undefined
        ? {}
        : { reference: control.reference }),
      ...(control.port === undefined ? {} : { port: control.port }),
    });
    return neg.receipt.verdict === "diverged" ? primary : vacuous(neg.receipt);
  }
);
