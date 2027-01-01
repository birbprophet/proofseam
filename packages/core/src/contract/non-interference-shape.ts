import * as Arr from "effect/Array";
import * as Rec from "effect/Record";
import * as Str from "effect/String";

import {
  EQUITY_NON_INTERFERENCE_LAW,
  niSchemaOps,
  NON_INTERFERENCE_SCHEMA_VERSION,
  type NonInterferenceRun,
  type NonInterferenceViolationCode,
  type NonInterferenceWitness,
  type ParsedPolicy,
} from "./non-interference-schema.ts";
import {
  encodeSeamValue,
  isNonBlankWellFormed,
  isPlainRecord,
  ownKeysSorted,
} from "./seam-value.ts";

const { formatChildPath, isCanonicalUint128String, isNanValue, NAN_TEXT_RE } =
  niSchemaOps;

const ALLOWED_PUBLIC_OUTPUT_KEYS = new Set<string>([
  "onChainState",
  "amounts",
  "events",
  "channels",
]);
const ALLOWED_AMOUNTS_KEYS = new Set<string>(["cut", "fee", "additional"]);
const ALLOWED_EVENT_KEYS = new Set<string>(["seq", "name", "payload"]);

export interface CanonicalCheckArgs {
  readonly value: unknown;
  readonly channel: string;
  readonly path: string;
  readonly baselineRunId: string;
  readonly runId: string;
  readonly eventIndex?: number;
  readonly eventName?: string;
  readonly depth: number;
  readonly seen: Set<object>;
  readonly push: (w: NonInterferenceWitness) => void;
}

const pushCanonicalWitness = (
  args: CanonicalCheckArgs,
  code: NonInterferenceViolationCode,
  perturbedValue: string,
  message: string,
  fieldPath?: string
): void => {
  args.push({
    code,
    channel: args.channel,
    baselineRunId: args.baselineRunId,
    perturbedRunId: args.runId,
    fieldPath: fieldPath ?? args.path,
    ...(args.eventIndex === undefined ? {} : { eventIndex: args.eventIndex }),
    ...(args.eventName === undefined ? {} : { eventName: args.eventName }),
    baselineValue: "",
    perturbedValue,
    privateDeltaFields: [],
    message,
  });
};

const checkRawPublicShape = (
  raw: unknown
): {
  readonly seamId: string;
  readonly assetId: string;
  readonly witnesses: ReadonlyArray<NonInterferenceWitness>;
} => {
  if (!isPlainRecord(raw))
    return { seamId: "<input>", assetId: "<input>", witnesses: [] };
  const seamId =
    Rec.has(raw, "seamId") && isNonBlankWellFormed(raw["seamId"])
      ? raw["seamId"]
      : "<input>";
  const assetId =
    Rec.has(raw, "assetId") && isNonBlankWellFormed(raw["assetId"])
      ? raw["assetId"]
      : "<input>";
  if (
    !Rec.has(raw, "schemaVersion") ||
    raw["schemaVersion"] !== NON_INTERFERENCE_SCHEMA_VERSION ||
    !Rec.has(raw, "law") ||
    raw["law"] !== EQUITY_NON_INTERFERENCE_LAW
  )
    return { seamId, assetId, witnesses: [] };
  const witnesses: Array<NonInterferenceWitness> = [];
  if (!Rec.has(raw, "runs") || !Arr.isArray(raw["runs"]))
    return { seamId, assetId, witnesses };
  const rawRuns = raw["runs"];
  const firstRun: unknown = rawRuns[0];
  const baselineRunId =
    isPlainRecord(firstRun) &&
    Rec.has(firstRun, "runId") &&
    isNonBlankWellFormed(firstRun["runId"])
      ? firstRun["runId"]
      : "run[0]";

  for (let i = 0; i < rawRuns.length; i += 1) {
    const r: unknown = rawRuns[i];
    if (!isPlainRecord(r)) continue;
    const runId =
      Rec.has(r, "runId") && isNonBlankWellFormed(r["runId"])
        ? r["runId"]
        : `run[${String(i)}]`;
    if (!Rec.has(r, "publicOutput") || r["publicOutput"] === undefined) {
      witnesses.push({
        code: "missing-public-field",
        channel: "publicOutput",
        baselineRunId,
        perturbedRunId: runId,
        fieldPath: `runs[${String(i)}].publicOutput`,
        baselineValue: "",
        perturbedValue: "<missing>",
        privateDeltaFields: [],
        message: `Run ${runId} is missing required publicOutput`,
      });
      continue;
    }
    const pub = r["publicOutput"];
    if (!isPlainRecord(pub)) continue;
    for (const key of ownKeysSorted(pub)) {
      if (!ALLOWED_PUBLIC_OUTPUT_KEYS.has(key))
        witnesses.push({
          code: "undeclared-channel",
          channel: isNonBlankWellFormed(key) ? key : "<invalid-channel>",
          baselineRunId,
          perturbedRunId: runId,
          fieldPath: formatChildPath("publicOutput", key),
          baselineValue: "",
          perturbedValue: encodeSeamValue(pub[key]),
          privateDeltaFields: [],
          message: `Undeclared public output channel ${key} on run ${runId}`,
        });
    }
    if (!Rec.has(pub, "onChainState") || pub["onChainState"] === undefined)
      witnesses.push({
        code: "missing-public-field",
        channel: "onChainState",
        baselineRunId,
        perturbedRunId: runId,
        fieldPath: "onChainState",
        baselineValue: "",
        perturbedValue: "<missing>",
        privateDeltaFields: [],
        message: `Run ${runId} is missing required public channel onChainState`,
      });
    if (!Rec.has(pub, "events") || pub["events"] === undefined)
      witnesses.push({
        code: "missing-public-field",
        channel: "events",
        baselineRunId,
        perturbedRunId: runId,
        fieldPath: "events",
        baselineValue: "",
        perturbedValue: "<missing>",
        privateDeltaFields: [],
        message: `Run ${runId} is missing required public channel events`,
      });
    else if (Arr.isArray(pub["events"])) {
      for (let ei = 0; ei < pub["events"].length; ei += 1) {
        const ev: unknown = pub["events"][ei];
        if (!isPlainRecord(ev)) continue;
        for (const ek of ownKeysSorted(ev)) {
          if (!ALLOWED_EVENT_KEYS.has(ek))
            witnesses.push({
              code: "undeclared-channel",
              channel: "events",
              baselineRunId,
              perturbedRunId: runId,
              fieldPath: formatChildPath(`events[${String(ei)}]`, ek),
              eventIndex: ei,
              baselineValue: "",
              perturbedValue: encodeSeamValue(ev[ek]),
              privateDeltaFields: [],
              message: `Undeclared property ${ek} on event ${String(ei)} in run ${runId}`,
            });
        }
        for (const reqKey of ["seq", "name", "payload"] as const) {
          if (!Rec.has(ev, reqKey) || ev[reqKey] === undefined)
            witnesses.push({
              code: "missing-public-field",
              channel: "events",
              baselineRunId,
              perturbedRunId: runId,
              fieldPath: `events[${String(ei)}].${reqKey}`,
              eventIndex: ei,
              baselineValue: "",
              perturbedValue: "<missing>",
              privateDeltaFields: [],
              message: `Event ${String(ei)} in run ${runId} is missing required field ${reqKey}`,
            });
        }
      }
    }
    if (!Rec.has(pub, "amounts") || pub["amounts"] === undefined) {
      witnesses.push({
        code: "missing-public-field",
        channel: "amounts",
        baselineRunId,
        perturbedRunId: runId,
        fieldPath: "amounts",
        baselineValue: "",
        perturbedValue: "<missing>",
        privateDeltaFields: [],
        message: `Run ${runId} is missing required public channel amounts`,
      });
    } else if (isPlainRecord(pub["amounts"])) {
      const am = pub["amounts"];
      for (const ak of ownKeysSorted(am)) {
        if (!ALLOWED_AMOUNTS_KEYS.has(ak))
          witnesses.push({
            code: "undeclared-channel",
            channel: "amounts",
            baselineRunId,
            perturbedRunId: runId,
            fieldPath: formatChildPath("amounts", ak),
            baselineValue: "",
            perturbedValue: encodeSeamValue(am[ak]),
            privateDeltaFields: [],
            message: `Undeclared amount field ${ak} on run ${runId}`,
          });
      }
      for (const reqAmt of ["cut", "fee"] as const) {
        if (!Rec.has(am, reqAmt) || am[reqAmt] === undefined) {
          witnesses.push({
            code: "missing-public-field",
            channel: "amounts",
            baselineRunId,
            perturbedRunId: runId,
            fieldPath: `amounts.${reqAmt}`,
            baselineValue: "",
            perturbedValue: "<missing>",
            privateDeltaFields: [],
            message: `Run ${runId} is missing required public amount amounts.${reqAmt}`,
          });
        } else {
          const val = am[reqAmt];
          if (isNanValue(val))
            witnesses.push({
              code: "nan-public-value",
              channel: "amounts",
              baselineRunId,
              perturbedRunId: runId,
              fieldPath: `amounts.${reqAmt}`,
              baselineValue: "",
              perturbedValue: encodeSeamValue(val),
              privateDeltaFields: [],
              message: `NaN value in public amount amounts.${reqAmt} on run ${runId}`,
            });
          else if (!isNonBlankWellFormed(val))
            witnesses.push({
              code: "non-canonical-public-value",
              channel: "amounts",
              baselineRunId,
              perturbedRunId: runId,
              fieldPath: `amounts.${reqAmt}`,
              baselineValue: "",
              perturbedValue: encodeSeamValue(val),
              privateDeltaFields: [],
              message: `Non-canonical public amount amounts.${reqAmt} on run ${runId}`,
            });
        }
      }
      if (Rec.has(am, "additional") && isPlainRecord(am["additional"])) {
        const extra = am["additional"];
        for (const ek of ownKeysSorted(extra)) {
          const val = extra[ek];
          const path = formatChildPath("amounts.additional", ek);
          if (val === undefined)
            witnesses.push({
              code: "missing-public-field",
              channel: "amounts",
              baselineRunId,
              perturbedRunId: runId,
              fieldPath: path,
              baselineValue: "",
              perturbedValue: "<undefined>",
              privateDeltaFields: [],
              message: `Missing value for public amount ${path} on run ${runId}`,
            });
          else if (isNanValue(val))
            witnesses.push({
              code: "nan-public-value",
              channel: "amounts",
              baselineRunId,
              perturbedRunId: runId,
              fieldPath: path,
              baselineValue: "",
              perturbedValue: encodeSeamValue(val),
              privateDeltaFields: [],
              message: `NaN value in public amount ${path} on run ${runId}`,
            });
          else if (!isNonBlankWellFormed(val))
            witnesses.push({
              code: "non-canonical-public-value",
              channel: "amounts",
              baselineRunId,
              perturbedRunId: runId,
              fieldPath: path,
              baselineValue: "",
              perturbedValue: encodeSeamValue(val),
              privateDeltaFields: [],
              message: `Non-canonical public amount ${path} on run ${runId}`,
            });
        }
      }
    }
  }
  return { seamId, assetId, witnesses };
};

const validateRunCore = (args: {
  readonly run: NonInterferenceRun;
  readonly baselineRunId: string;
  readonly policy: ParsedPolicy;
  readonly push: (w: NonInterferenceWitness) => void;
  readonly checkCanonical: (a: CanonicalCheckArgs) => void;
}): void => {
  const { run, baselineRunId, policy, push, checkCanonical } = args;
  if (Rec.keys(run.privateInput).length === 0)
    push({
      code: "empty-private-input",
      channel: "privateInput",
      baselineRunId,
      perturbedRunId: run.runId,
      fieldPath: "privateInput",
      baselineValue: "non-empty private input record",
      perturbedValue: "{}",
      privateDeltaFields: [],
      message: `Run ${run.runId} has an empty privateInput record`,
    });

  const pub = run.publicOutput;
  for (const reqField of policy.requiredPublicStateFields) {
    if (
      !Rec.has(pub.onChainState, reqField) ||
      pub.onChainState[reqField] === undefined
    )
      push({
        code: "missing-public-field",
        channel: "onChainState",
        baselineRunId,
        perturbedRunId: run.runId,
        fieldPath: formatChildPath("onChainState", reqField),
        baselineValue: "",
        perturbedValue: "<missing>",
        privateDeltaFields: [],
        message: `Run ${run.runId} is missing required onChainState field ${reqField}`,
      });
  }

  for (const key of ownKeysSorted(pub.onChainState)) {
    const fieldPath = formatChildPath("onChainState", key);
    if (
      policy.allowedPublicStateFields !== undefined &&
      !policy.allowedPublicStateFields.has(key)
    )
      push({
        code: "undeclared-channel",
        channel: "onChainState",
        baselineRunId,
        perturbedRunId: run.runId,
        fieldPath,
        baselineValue: "",
        perturbedValue: encodeSeamValue(pub.onChainState[key]),
        privateDeltaFields: [],
        message: `Run ${run.runId} emitted undeclared onChainState field ${key}`,
      });
    checkCanonical({
      value: pub.onChainState[key],
      channel: "onChainState",
      path: fieldPath,
      baselineRunId,
      runId: run.runId,
      depth: 0,
      seen: new Set<object>(),
      push,
    });
  }

  const checkAmt = (field: string, rawVal: string): void => {
    if (NAN_TEXT_RE.test(Str.trim(rawVal)))
      push({
        code: "nan-public-value",
        channel: "amounts",
        baselineRunId,
        perturbedRunId: run.runId,
        fieldPath: field,
        baselineValue: "",
        perturbedValue: rawVal,
        privateDeltaFields: [],
        message: `NaN string in public amount ${field} on run ${run.runId}`,
      });
    else if (!isCanonicalUint128String(rawVal))
      push({
        code: "non-canonical-public-value",
        channel: "amounts",
        baselineRunId,
        perturbedRunId: run.runId,
        fieldPath: field,
        baselineValue: "",
        perturbedValue: rawVal,
        privateDeltaFields: [],
        message: `Non-canonical exact uint128 string ${rawVal} for ${field} on run ${run.runId}`,
      });
  };
  checkAmt("amounts.cut", pub.amounts.cut);
  checkAmt("amounts.fee", pub.amounts.fee);

  const extraAmounts = pub.amounts.additional;
  for (const reqAmt of policy.requiredAmountFields) {
    if (
      extraAmounts === undefined ||
      !Rec.has(extraAmounts, reqAmt) ||
      extraAmounts[reqAmt] === undefined
    )
      push({
        code: "missing-public-field",
        channel: "amounts",
        baselineRunId,
        perturbedRunId: run.runId,
        fieldPath: formatChildPath("amounts.additional", reqAmt),
        baselineValue: "",
        perturbedValue: "<missing>",
        privateDeltaFields: [],
        message: `Run ${run.runId} is missing required additional amount ${reqAmt}`,
      });
  }
  if (extraAmounts !== undefined) {
    for (const key of ownKeysSorted(extraAmounts)) {
      const path = formatChildPath("amounts.additional", key);
      if (
        policy.allowedAmountFields !== undefined &&
        !policy.allowedAmountFields.has(key)
      )
        push({
          code: "undeclared-channel",
          channel: "amounts",
          baselineRunId,
          perturbedRunId: run.runId,
          fieldPath: path,
          baselineValue: "",
          perturbedValue: extraAmounts[key] ?? "",
          privateDeltaFields: [],
          message: `Run ${run.runId} emitted undeclared additional amount ${key}`,
        });
      const val = extraAmounts[key];
      if (val !== undefined) checkAmt(path, val);
    }
  }

  let prevEventSeq: number | undefined;
  for (let ei = 0; ei < pub.events.length; ei += 1) {
    const ev = pub.events[ei];
    if (ev === undefined) continue;
    if (prevEventSeq !== undefined && ev.seq <= prevEventSeq)
      push({
        code: "non-monotonic-event-seq",
        channel: "events",
        baselineRunId,
        perturbedRunId: run.runId,
        fieldPath: `events[${String(ei)}].seq`,
        eventIndex: ei,
        eventName: ev.name,
        baselineValue: `> ${String(prevEventSeq)}`,
        perturbedValue: String(ev.seq),
        privateDeltaFields: [],
        message: `Event ${String(ei)} (${ev.name}) seq ${String(ev.seq)} is not strictly greater than previous seq ${String(prevEventSeq)}`,
      });
    prevEventSeq = ev.seq;
    if (
      policy.declaredEventNames !== undefined &&
      !policy.declaredEventNames.has(ev.name)
    )
      push({
        code: "undeclared-channel",
        channel: "events",
        baselineRunId,
        perturbedRunId: run.runId,
        fieldPath: `events[${String(ei)}].name`,
        eventIndex: ei,
        eventName: ev.name,
        baselineValue: "",
        perturbedValue: ev.name,
        privateDeltaFields: [],
        message: `Run ${run.runId} emitted undeclared event channel ${ev.name}`,
      });
    for (const key of ownKeysSorted(ev.payload)) {
      checkCanonical({
        value: ev.payload[key],
        channel: "events",
        path: formatChildPath(`events[${String(ei)}].payload`, key),
        baselineRunId,
        runId: run.runId,
        eventIndex: ei,
        eventName: ev.name,
        depth: 0,
        seen: new Set<object>(),
        push,
      });
    }
  }
};

export const niShapeOps = {
  pushCanonicalWitness,
  checkRawPublicShape,
  validateRunCore,
};
