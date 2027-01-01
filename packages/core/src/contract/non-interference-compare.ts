import * as Arr from "effect/Array";
import * as Order from "effect/Order";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import {
  niSchemaOps,
  type NonInterferenceRun,
  type NonInterferenceViolationCode,
  type NonInterferenceWitness,
  type VerifyEquityNonInterferenceInput,
} from "./non-interference-schema.ts";
import {
  type CanonicalCheckArgs,
  niShapeOps,
} from "./non-interference-shape.ts";
import {
  cloneSeamValue,
  encodeSeamValue,
  isIeee754BitsTag,
  isNonBlankWellFormed,
  isPlainRecord,
  MAX_SEAM_VALUE_DEPTH,
  ownKeysSorted,
  safeErrorText,
  type SeamRec,
} from "./seam-value.ts";

const { formatChildPath } = niSchemaOps;
const sh = niShapeOps;

const sortedUnionKeys = <V>(
  a: Readonly<Record<string, V>>,
  b: Readonly<Record<string, V>>
): ReadonlyArray<string> =>
  Arr.sort(Arr.dedupe([...Rec.keys(a), ...Rec.keys(b)]), Order.String);

const checkCanonicalOther = (
  args: CanonicalCheckArgs,
  recurse: (a: CanonicalCheckArgs) => void
): boolean => {
  const { value, path, depth, seen } = args;
  if (depth > MAX_SEAM_VALUE_DEPTH) {
    sh.pushCanonicalWitness(
      args,
      "non-canonical-public-value",
      '["err","max-depth"]',
      `Public value at ${path} exceeds maximum depth ${String(MAX_SEAM_VALUE_DEPTH)}`
    );
    return true;
  }
  if (value === undefined) {
    sh.pushCanonicalWitness(
      args,
      "missing-public-field",
      "<undefined>",
      `Public field ${path} has missing/undefined value`
    );
    return true;
  }
  if (value === null || typeof value === "boolean") return true;
  if (typeof value === "number") return false;
  if (typeof value === "string") {
    if (!value.isWellFormed() || Str.includes("\0")(value))
      sh.pushCanonicalWitness(
        args,
        "non-canonical-public-value",
        encodeSeamValue(value),
        `Ill-formed UTF-16 or NUL character in public output string at ${path}`
      );
    return true;
  }
  if (typeof value !== "object") {
    sh.pushCanonicalWitness(
      args,
      "non-canonical-public-value",
      encodeSeamValue(value),
      `Unsupported non-canonical ${typeof value} value in public output at ${path}`
    );
    return true;
  }
  if (seen.has(value)) {
    sh.pushCanonicalWitness(
      args,
      "non-canonical-public-value",
      '["err","cycle"]',
      `Cyclic object reference in public output at ${path}`
    );
    return true;
  }
  if (Arr.isArray(value)) {
    seen.add(value);
    for (let i = 0; i < value.length; i += 1)
      recurse({
        ...args,
        value: value[i],
        path: `${path}[${String(i)}]`,
        depth: depth + 1,
      });
    seen.delete(value);
    return true;
  }
  if (!isPlainRecord(value)) {
    sh.pushCanonicalWitness(
      args,
      "non-canonical-public-value",
      encodeSeamValue(value),
      `Non-plain object value in public output at ${path}`
    );
    return true;
  }
  if (isIeee754BitsTag(value)) return false;
  seen.add(value);
  for (const key of ownKeysSorted(value)) {
    const childPath = formatChildPath(path, key);
    if (!isNonBlankWellFormed(key))
      sh.pushCanonicalWitness(
        args,
        "non-canonical-public-value",
        encodeSeamValue(key),
        `Blank or ill-formed object key in public output at ${childPath}`,
        childPath
      );
    recurse({ ...args, value: value[key], path: childPath, depth: depth + 1 });
  }
  seen.delete(value);
  return true;
};

const pushPresencePair = (args: {
  readonly push: (w: NonInterferenceWitness) => void;
  readonly divergence: NonInterferenceViolationCode;
  readonly channel: string;
  readonly baselineRunId: string;
  readonly perturbedRunId: string;
  readonly fieldPath: string;
  readonly baselineValue: string;
  readonly perturbedValue: string;
  readonly privateDeltaFields: ReadonlyArray<string>;
  readonly presenceMsg: string;
  readonly divergeMsg: string;
}): void => {
  for (const [code, message] of [
    ["missing-public-field", args.presenceMsg],
    [args.divergence, args.divergeMsg],
  ] as const)
    args.push({
      code,
      channel: args.channel,
      baselineRunId: args.baselineRunId,
      perturbedRunId: args.perturbedRunId,
      fieldPath: args.fieldPath,
      baselineValue: args.baselineValue,
      perturbedValue: args.perturbedValue,
      privateDeltaFields: args.privateDeltaFields,
      message,
    });
};

const makeCompareCtx = (
  baseline: NonInterferenceRun,
  perturbed: NonInterferenceRun,
  privateDeltaFields: ReadonlyArray<string>,
  push: (w: NonInterferenceWitness) => void
) => ({
  cutOrFee: (kind: "cut" | "fee", bVal: string, pVal: string) =>
    push({
      code: kind === "cut" ? "cut-amount-divergence" : "fee-amount-divergence",
      channel: "amounts",
      baselineRunId: baseline.runId,
      perturbedRunId: perturbed.runId,
      fieldPath: `amounts.${kind}`,
      baselineValue: bVal,
      perturbedValue: pVal,
      privateDeltaFields,
      message: `Public ${kind} amount diverged across private input perturbation (${bVal} vs ${pVal})`,
    }),
  extraPresence: (
    key: string,
    fieldPath: string,
    hasB: boolean,
    hasP: boolean,
    bVal: string | undefined,
    pVal: string | undefined
  ) =>
    pushPresencePair({
      push,
      divergence: "amount-divergence",
      channel: "amounts",
      baselineRunId: baseline.runId,
      perturbedRunId: perturbed.runId,
      fieldPath,
      baselineValue: hasB ? (bVal ?? "") : "<missing>",
      perturbedValue: hasP ? (pVal ?? "") : "<missing>",
      privateDeltaFields,
      presenceMsg: `Additional amount field ${key} presence diverged across private input perturbation`,
      divergeMsg: `Additional amount field ${key} diverged across private input perturbation`,
    }),
  extraDiv: (key: string, fieldPath: string, bVal: string, pVal: string) =>
    push({
      code: "amount-divergence",
      channel: "amounts",
      baselineRunId: baseline.runId,
      perturbedRunId: perturbed.runId,
      fieldPath,
      baselineValue: bVal,
      perturbedValue: pVal,
      privateDeltaFields,
      message: `Additional amount ${key} diverged across private input perturbation`,
    }),
  statePresence: (
    key: string,
    fieldPath: string,
    hasB: boolean,
    hasP: boolean,
    bVal: unknown,
    pVal: unknown
  ) =>
    pushPresencePair({
      push,
      divergence: "public-state-divergence",
      channel: "onChainState",
      baselineRunId: baseline.runId,
      perturbedRunId: perturbed.runId,
      fieldPath,
      baselineValue: hasB ? encodeSeamValue(bVal) : "<missing>",
      perturbedValue: hasP ? encodeSeamValue(pVal) : "<missing>",
      privateDeltaFields,
      presenceMsg: `Public onChainState field ${key} presence diverged across private input perturbation`,
      divergeMsg: `Public onChainState field ${key} diverged across private input perturbation`,
    }),
  eventCount: (bLen: number, pLen: number) =>
    push({
      code: "event-count-mismatch",
      channel: "events",
      baselineRunId: baseline.runId,
      perturbedRunId: perturbed.runId,
      fieldPath: "events.length",
      baselineValue: String(bLen),
      perturbedValue: String(pLen),
      privateDeltaFields,
      message: `Emitted public event count diverged (${String(bLen)} vs ${String(pLen)})`,
    }),
  eventHeaders: (
    ei: number,
    bEv: { readonly seq: number; readonly name: string },
    pEv: { readonly seq: number; readonly name: string }
  ) => {
    if (bEv.seq !== pEv.seq)
      push({
        code: "event-divergence",
        channel: "events",
        baselineRunId: baseline.runId,
        perturbedRunId: perturbed.runId,
        fieldPath: `events[${String(ei)}].seq`,
        eventIndex: ei,
        eventName: bEv.name,
        baselineValue: String(bEv.seq),
        perturbedValue: String(pEv.seq),
        privateDeltaFields,
        message: `Event ${String(ei)} seq diverged (${String(bEv.seq)} vs ${String(pEv.seq)})`,
      });
    if (bEv.name !== pEv.name)
      push({
        code: "event-divergence",
        channel: "events",
        baselineRunId: baseline.runId,
        perturbedRunId: perturbed.runId,
        fieldPath: `events[${String(ei)}].name`,
        eventIndex: ei,
        eventName: bEv.name,
        baselineValue: bEv.name,
        perturbedValue: pEv.name,
        privateDeltaFields,
        message: `Event ${String(ei)} name diverged (${bEv.name} vs ${pEv.name})`,
      });
  },
  eventPayloadPresence: (
    ei: number,
    eventName: string,
    pk: string,
    pPath: string,
    hasB: boolean,
    hasP: boolean,
    bVal: unknown,
    pVal: unknown
  ) =>
    push({
      code: "event-divergence",
      channel: "events",
      baselineRunId: baseline.runId,
      perturbedRunId: perturbed.runId,
      fieldPath: pPath,
      eventIndex: ei,
      eventName,
      baselineValue: hasB ? encodeSeamValue(bVal) : "<missing>",
      perturbedValue: hasP ? encodeSeamValue(pVal) : "<missing>",
      privateDeltaFields,
      message: `Event ${String(ei)} payload key ${pk} presence diverged`,
    }),
  channelPresence: (
    ch: string,
    chPath: string,
    hasB: boolean,
    hasP: boolean,
    bVal: unknown,
    pVal: unknown
  ) =>
    pushPresencePair({
      push,
      divergence: "channel-divergence",
      channel: ch,
      baselineRunId: baseline.runId,
      perturbedRunId: perturbed.runId,
      fieldPath: chPath,
      baselineValue: hasB ? encodeSeamValue(bVal) : "<missing>",
      perturbedValue: hasP ? encodeSeamValue(pVal) : "<missing>",
      privateDeltaFields,
      presenceMsg: `Declared public channel ${ch} presence diverged across private input perturbation`,
      divergeMsg: `Declared public channel ${ch} diverged across private input perturbation`,
    }),
});

const makeEvalWitnesses = (
  baselineRunId: string,
  push: (w: NonInterferenceWitness) => void
) => ({
  insufficient: (count: number) =>
    push({
      code: "insufficient-runs",
      channel: "runs",
      baselineRunId,
      perturbedRunId: baselineRunId,
      fieldPath: "runs",
      baselineValue: ">= 2 runs (baseline + >= 1 private perturbation)",
      perturbedValue: String(count),
      privateDeltaFields: [],
      message: `equity_non_interference requires at least 2 runs, got ${String(count)}`,
    }),
  dupRunId: (runId: string) =>
    push({
      code: "duplicate-run-id",
      channel: "runs",
      baselineRunId,
      perturbedRunId: runId,
      fieldPath: "runId",
      baselineValue: "unique runId",
      perturbedValue: runId,
      privateDeltaFields: [],
      message: `Duplicate runId ${runId} in non-interference trace`,
    }),
  pubMismatch: (
    runId: string,
    diff: {
      readonly path: string;
      readonly leftEncoded: string;
      readonly rightEncoded: string;
      readonly message: string;
    }
  ) =>
    push({
      code: "public-input-mismatch",
      channel: "publicInput",
      baselineRunId,
      perturbedRunId: runId,
      fieldPath: diff.path,
      baselineValue: diff.leftEncoded,
      perturbedValue: diff.rightEncoded,
      privateDeltaFields: [],
      message: `Perturbed run ${runId} altered publicInput at ${diff.path}: ${diff.message}`,
    }),
  unperturbed: (runId: string, baseDigest: string, pertDigest: string) =>
    push({
      code: "unperturbed-private-input",
      channel: "privateInput",
      baselineRunId,
      perturbedRunId: runId,
      fieldPath: "privateInput",
      baselineValue: baseDigest,
      perturbedValue: pertDigest,
      privateDeltaFields: [],
      message: `Perturbed run ${runId} did not perturb privateInput relative to baseline ${baselineRunId}`,
    }),
  dupPrivate: (
    priorRun: string,
    runId: string,
    pertDigest: string,
    deltaFields: ReadonlyArray<string>
  ) =>
    push({
      code: "duplicate-private-input",
      channel: "privateInput",
      baselineRunId: priorRun,
      perturbedRunId: runId,
      fieldPath: "privateInput",
      baselineValue: pertDigest,
      perturbedValue: pertDigest,
      privateDeltaFields: deltaFields,
      message: `Perturbed run ${runId} repeats the exact privateInput already tested in ${priorRun}`,
    }),
  missingPrivate: (reqPrivateField: string) =>
    push({
      code: "missing-private-perturbation",
      channel: "privateInput",
      baselineRunId,
      perturbedRunId: baselineRunId,
      fieldPath: formatChildPath("privateInput", reqPrivateField),
      baselineValue: `at least one perturbation of ${reqPrivateField}`,
      perturbedValue: "<unperturbed>",
      privateDeltaFields: [],
      message: `Required private input field ${reqPrivateField} was never perturbed across runs`,
    }),
});

const jsonRefusalWitness = (
  perturbedValue: string,
  baselineValue: string,
  message: string
): NonInterferenceWitness => ({
  code: "invalid-input",
  channel: "<json>",
  baselineRunId: "<none>",
  perturbedRunId: "<none>",
  fieldPath: "<json>",
  baselineValue,
  perturbedValue,
  privateDeltaFields: [],
  message,
});

const evalRefusalWitness = (
  code: NonInterferenceViolationCode,
  channel: string,
  perturbedRunId: string,
  fieldPath: string,
  baselineValue: string,
  perturbedValue: string,
  message: string
): NonInterferenceWitness => ({
  code,
  channel,
  baselineRunId: "baseline",
  perturbedRunId,
  fieldPath,
  baselineValue,
  perturbedValue,
  privateDeltaFields: [],
  message,
});

interface CollectedEquityRun {
  readonly runId: string;
  readonly publicInput: Readonly<SeamRec>;
  readonly privateInput: Readonly<SeamRec>;
  readonly publicOutput: unknown;
}

const collectEquityRuns = (
  input: VerifyEquityNonInterferenceInput,
  makeRun: (
    runId: string,
    privateInput: Readonly<SeamRec>,
    res: Result.Success<unknown, unknown>
  ) => CollectedEquityRun
):
  | { readonly ok: true; readonly runs: ReadonlyArray<CollectedEquityRun> }
  | {
      readonly ok: false;
      readonly witnesses: ReadonlyArray<NonInterferenceWitness>;
    } => {
  const allPrivateInputs = [
    { runId: "baseline", privateInput: input.baselinePrivateInput },
    ...Arr.map(input.perturbedPrivateInputs, (priv, i) => ({
      runId: `perturbed-${String(i + 1)}`,
      privateInput: priv,
    })),
  ];
  const runs: Array<CollectedEquityRun> = [];
  const runtimeWitnesses: Array<NonInterferenceWitness> = [];
  const expectedPublicEncoded = encodeSeamValue(input.publicInput);

  for (const entry of allPrivateInputs) {
    const expectedPrivateEncoded = encodeSeamValue(entry.privateInput);
    const pubClone = cloneSeamValue(input.publicInput);
    const privClone = cloneSeamValue(entry.privateInput);
    if (!isPlainRecord(pubClone) || !isPlainRecord(privClone))
      return {
        ok: false,
        witnesses: [
          evalRefusalWitness(
            "invalid-input",
            "<input>",
            entry.runId,
            "<input>",
            "plain object publicInput and privateInput",
            "non-plain object",
            "publicInput and privateInput must be plain records"
          ),
        ],
      };
    const res = Result.try(() =>
      input.evaluate({ publicInput: pubClone, privateInput: privClone })
    );
    if (Result.isFailure(res)) {
      runtimeWitnesses.push(
        evalRefusalWitness(
          "runtime-error",
          "<runtime>",
          entry.runId,
          "<evaluate>",
          "successful PublicExecutionOutput",
          safeErrorText(res.failure),
          `Evaluator threw during ${entry.runId}: ${safeErrorText(res.failure)}`
        )
      );
      continue;
    }
    if (encodeSeamValue(pubClone) !== expectedPublicEncoded)
      runtimeWitnesses.push(
        evalRefusalWitness(
          "input-mutated",
          "publicInput",
          entry.runId,
          "publicInput",
          expectedPublicEncoded,
          encodeSeamValue(pubClone),
          `Evaluator mutated publicInput during ${entry.runId}`
        )
      );
    if (encodeSeamValue(privClone) !== expectedPrivateEncoded)
      runtimeWitnesses.push(
        evalRefusalWitness(
          "input-mutated",
          "privateInput",
          entry.runId,
          "privateInput",
          expectedPrivateEncoded,
          encodeSeamValue(privClone),
          `Evaluator mutated privateInput during ${entry.runId}`
        )
      );
    runs.push(makeRun(entry.runId, entry.privateInput, res));
  }
  return runtimeWitnesses.length > 0
    ? { ok: false, witnesses: runtimeWitnesses }
    : { ok: true, runs };
};

export const niCompareOps = {
  sortedUnionKeys,
  checkCanonicalOther,
  pushPresencePair,
  makeCompareCtx,
  makeEvalWitnesses,
  jsonRefusalWitness,
  collectEquityRuns,
};
