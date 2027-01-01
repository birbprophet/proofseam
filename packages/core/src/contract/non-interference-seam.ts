import * as Arr from "effect/Array";
import * as Order from "effect/Order";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { canonicalJson } from "./receipt.ts";
import {
  classifyIeee754Bits,
  cloneSeamValue,
  compareSeamValues,
  decodeIeee754Bits,
  digestSeamValue,
  encodeSeamValue,
  EXACT_SEAM_FLOAT_POLICY,
  isIeee754BitsTag,
  isNonBlankWellFormed,
  isPlainRecord,
  isSafeNat,
  MAX_SEAM_VALUE_DEPTH,
  NonBlankWellFormedString as NB,
  ownKeysSorted,
  safeErrorText,
  type SeamRec,
} from "./seam-value.ts";
import { parseStrictJson } from "./strict-json.ts";
import {
  decodeStrict,
  digestOf,
  Sha256Digest as H,
  kit,
  Nat,
  strict,
  WellFormedText as Txt,
} from "./text.ts";

export const NON_INTERFERENCE_SCHEMA_VERSION =
  "non-interference-seam/1" as const;

export const EQUITY_NON_INTERFERENCE_LAW = "equity_non_interference" as const;

export const CORE_PUBLIC_CHANNELS = [
  "onChainState",
  "amounts",
  "events",
] as const;

const { Struct: St, Array: A, Literal: L, Literals: Lit, optionalKey: Opt } = S;
const { Boolean: B } = S;

const MAX_U128 = (1n << 128n) - 1n;
const UINT_RE = /^(?:0|[1-9]\d*)$/u;
const NAN_TEXT_RE = /^[+-]?nan$/iu;
const JSON_STRING_OR_NUMBER_RE =
  /"[^"\\]*(?:\\.[^"\\]*)*"|-?\d+(?:\.\d+)?(?:[eE][+-]?\d+)?/gu;
const IDENT_RE = /^[A-Za-z_$][A-Za-z0-9_$]*$/u;

const StrictNat = Nat.check(
  S.makeFilter((n: number) => !Object.is(n, -0) || "value cannot be -0")
);

export const PublicAmounts = St({
  cut: NB,
  fee: NB,
  additional: Opt(S.Record(NB, NB)),
});
export type PublicAmounts = typeof PublicAmounts.Type;

export const PublicEmittedEvent = St({
  seq: StrictNat,
  name: NB,
  payload: S.Record(NB, S.Unknown),
});
export type PublicEmittedEvent = typeof PublicEmittedEvent.Type;

export const PublicExecutionOutput = St({
  onChainState: S.Record(NB, S.Unknown),
  amounts: PublicAmounts,
  events: A(PublicEmittedEvent),
  channels: Opt(S.Record(NB, S.Unknown)),
});
export type PublicExecutionOutput = typeof PublicExecutionOutput.Type;

export const NonInterferencePolicy = St({
  declaredChannels: Opt(A(NB)),
  requiredPublicStateFields: Opt(A(NB)),
  allowedPublicStateFields: Opt(A(NB)),
  requiredAmountFields: Opt(A(NB)),
  allowedAmountFields: Opt(A(NB)),
  declaredEventNames: Opt(A(NB)),
  requiredPerturbedPrivateFields: Opt(A(NB)),
});
export type NonInterferencePolicy = typeof NonInterferencePolicy.Type;

export const NonInterferenceRun = St({
  runId: NB,
  publicInput: S.Record(NB, S.Unknown),
  privateInput: S.Record(NB, S.Unknown),
  publicOutput: PublicExecutionOutput,
});
export type NonInterferenceRun = typeof NonInterferenceRun.Type;

export const NonInterferenceSeamInput = St({
  schemaVersion: L(NON_INTERFERENCE_SCHEMA_VERSION),
  law: L(EQUITY_NON_INTERFERENCE_LAW),
  seamId: NB,
  assetId: NB,
  policy: Opt(NonInterferencePolicy),
  runs: A(NonInterferenceRun),
});
export type NonInterferenceSeamInput = typeof NonInterferenceSeamInput.Type;

export const decodeNonInterferenceSeamInput = decodeStrict(
  NonInterferenceSeamInput
);

export const NonInterferenceViolationCode = Lit([
  "invalid-input",
  "invalid-policy",
  "insufficient-runs",
  "duplicate-run-id",
  "public-input-mismatch",
  "empty-private-input",
  "unperturbed-private-input",
  "duplicate-private-input",
  "missing-private-perturbation",
  "undeclared-channel",
  "missing-public-field",
  "nan-public-value",
  "non-canonical-public-value",
  "non-monotonic-event-seq",
  "cut-amount-divergence",
  "fee-amount-divergence",
  "amount-divergence",
  "public-state-divergence",
  "event-count-mismatch",
  "event-divergence",
  "channel-divergence",
  "input-mutated",
  "runtime-error",
]);
export type NonInterferenceViolationCode =
  typeof NonInterferenceViolationCode.Type;

export const NonInterferenceWitness = St({
  code: NonInterferenceViolationCode,
  channel: NB,
  baselineRunId: NB,
  perturbedRunId: NB,
  fieldPath: NB,
  eventIndex: Opt(StrictNat),
  eventName: Opt(NB),
  baselineValue: Txt,
  perturbedValue: Txt,
  privateDeltaFields: A(NB),
  message: NB,
});
export type NonInterferenceWitness = typeof NonInterferenceWitness.Type;

export const NonInterferenceVerdict = St({
  schemaVersion: L(NON_INTERFERENCE_SCHEMA_VERSION),
  law: L(EQUITY_NON_INTERFERENCE_LAW),
  seamId: NB,
  assetId: NB,
  accepted: B,
  evaluatedRuns: StrictNat,
  baselineRunId: NB,
  comparedPerturbations: StrictNat,
  publicOutputDigest: S.NullOr(H),
  witnesses: A(NonInterferenceWitness),
  verdictDigest: H,
}).check(
  S.makeFilter((v) =>
    v.accepted === (v.witnesses.length === 0) &&
    v.accepted === (v.publicOutputDigest !== null)
      ? undefined
      : "accepted iff zero witnesses and non-null publicOutputDigest"
  )
);
export type NonInterferenceVerdict = typeof NonInterferenceVerdict.Type;

export interface VerifyEquityNonInterferenceInput {
  readonly seamId: string;
  readonly assetId: string;
  readonly publicInput: Readonly<SeamRec>;
  readonly baselinePrivateInput: Readonly<SeamRec>;
  readonly perturbedPrivateInputs: ReadonlyArray<Readonly<SeamRec>>;
  readonly policy?: NonInterferencePolicy;
  readonly evaluate: (args: {
    readonly publicInput: SeamRec;
    readonly privateInput: SeamRec;
  }) => PublicExecutionOutput;
}

const ALLOWED_PUBLIC_OUTPUT_KEYS = new Set<string>([
  "onChainState",
  "amounts",
  "events",
  "channels",
]);

const ALLOWED_AMOUNTS_KEYS = new Set<string>(["cut", "fee", "additional"]);

const ALLOWED_EVENT_KEYS = new Set<string>(["seq", "name", "payload"]);

const CORE_CHANNEL_SET = new Set<string>(CORE_PUBLIC_CHANNELS);

const formatChildPath = (parent: string, key: string): string => {
  if (!IDENT_RE.test(key)) return `${parent}[${canonicalJson(key)}]`;
  return parent === "" ? key : `${parent}.${key}`;
};

const witnessSortKey = (w: NonInterferenceWitness): string =>
  canonicalJson([
    w.code,
    w.channel,
    w.baselineRunId,
    w.perturbedRunId,
    w.fieldPath,
    w.eventIndex ?? -1,
    w.eventName ?? "",
    w.message,
  ]);

const buildVerdict = (input: {
  readonly seamId: string;
  readonly assetId: string;
  readonly evaluatedRuns: number;
  readonly baselineRunId: string;
  readonly comparedPerturbations: number;
  readonly publicOutputDigest: H | null;
  readonly witnesses: ReadonlyArray<NonInterferenceWitness>;
}): NonInterferenceVerdict => {
  const seamId = isNonBlankWellFormed(input.seamId) ? input.seamId : "<input>";
  const assetId = isNonBlankWellFormed(input.assetId)
    ? input.assetId
    : "<input>";
  const baselineRunId = isNonBlankWellFormed(input.baselineRunId)
    ? input.baselineRunId
    : "<none>";
  const evaluatedRuns = isSafeNat(input.evaluatedRuns)
    ? input.evaluatedRuns
    : 0;
  const comparedPerturbations = isSafeNat(input.comparedPerturbations)
    ? input.comparedPerturbations
    : 0;
  const witnesses = kit.sortBy(input.witnesses, witnessSortKey);
  const accepted = witnesses.length === 0 && input.publicOutputDigest !== null;
  const publicOutputDigest = accepted ? input.publicOutputDigest : null;
  const verdictDigest = digestOf(NON_INTERFERENCE_SCHEMA_VERSION, [
    EQUITY_NON_INTERFERENCE_LAW,
    seamId,
    assetId,
    accepted,
    evaluatedRuns,
    baselineRunId,
    comparedPerturbations,
    publicOutputDigest,
    canonicalJson(witnesses),
  ]);
  return {
    schemaVersion: NON_INTERFERENCE_SCHEMA_VERSION,
    law: EQUITY_NON_INTERFERENCE_LAW,
    seamId,
    assetId,
    accepted,
    evaluatedRuns,
    baselineRunId,
    comparedPerturbations,
    publicOutputDigest,
    witnesses,
    verdictDigest,
  };
};

const refuseInput = (
  seamId: string,
  assetId: string,
  witnesses: ReadonlyArray<NonInterferenceWitness>
): NonInterferenceVerdict =>
  buildVerdict({
    seamId,
    assetId,
    evaluatedRuns: 0,
    baselineRunId: "<none>",
    comparedPerturbations: 0,
    publicOutputDigest: null,
    witnesses,
  });

const isCanonicalUint128String = (raw: string): boolean => {
  if (!UINT_RE.test(raw) || raw.length > 39) return false;
  return BigInt(raw) <= MAX_U128;
};

const canonicalDecimal = (lexeme: string): string => {
  const negative = Str.startsWith("-")(lexeme);
  const unsigned = negative ? Str.slice(1)(lexeme) : lexeme;
  const [mantissa, exponent = "0"] = Str.split(Str.toLowerCase(unsigned), "e");
  const [whole, fraction = ""] = Str.split(mantissa, ".");
  const digits = `${whole}${fraction}`;
  let start = 0;
  while (start < digits.length && digits[start] === "0") start += 1;
  if (start === digits.length) return "0";
  let end = digits.length;
  while (digits[end - 1] === "0") end -= 1;
  const scale = Number(exponent) - fraction.length + (digits.length - end);
  return `${negative ? "-" : ""}${Str.slice(start, end)(digits)}e${String(scale)}`;
};

const isExactJsonNumber = (lexeme: string): boolean => {
  const value = Number(lexeme);
  if (Number.isInteger(value) && !Number.isSafeInteger(value)) return false;
  return canonicalDecimal(lexeme) === canonicalDecimal(String(value));
};

const findInexactJsonNumber = (raw: string): string | undefined => {
  for (const [token] of Str.matchAll(JSON_STRING_OR_NUMBER_RE)(raw)) {
    if (!Str.startsWith('"')(token) && !isExactJsonNumber(token)) return token;
  }
  return undefined;
};

const isNanValue = (v: unknown): boolean => {
  if (typeof v === "number") return Number.isNaN(v);
  if (isIeee754BitsTag(v)) {
    const dec = decodeIeee754Bits(v);
    return Result.isSuccess(dec) && classifyIeee754Bits(dec.success) === "nan";
  }
  return false;
};

const checkPublicValueCanonical = (args: {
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
}): void => {
  const {
    value,
    channel,
    path,
    baselineRunId,
    runId,
    eventIndex,
    eventName,
    depth,
    seen,
    push,
  } = args;
  const baseEvent = {
    ...(eventIndex === undefined ? {} : { eventIndex }),
    ...(eventName === undefined ? {} : { eventName }),
  };

  if (depth > MAX_SEAM_VALUE_DEPTH) {
    push({
      code: "non-canonical-public-value",
      channel,
      baselineRunId,
      perturbedRunId: runId,
      fieldPath: path,
      ...baseEvent,
      baselineValue: "",
      perturbedValue: '["err","max-depth"]',
      privateDeltaFields: [],
      message: `Public value at ${path} exceeds maximum depth ${String(MAX_SEAM_VALUE_DEPTH)}`,
    });
    return;
  }

  if (value === undefined) {
    push({
      code: "missing-public-field",
      channel,
      baselineRunId,
      perturbedRunId: runId,
      fieldPath: path,
      ...baseEvent,
      baselineValue: "",
      perturbedValue: "<undefined>",
      privateDeltaFields: [],
      message: `Public field ${path} has missing/undefined value`,
    });
    return;
  }

  if (value === null || typeof value === "boolean") return;

  if (typeof value === "number") {
    if (Number.isNaN(value))
      push({
        code: "nan-public-value",
        channel,
        baselineRunId,
        perturbedRunId: runId,
        fieldPath: path,
        ...baseEvent,
        baselineValue: "",
        perturbedValue: '["n","NaN"]',
        privateDeltaFields: [],
        message: `NaN encountered in public output at ${path}`,
      });
    else if (!Number.isFinite(value))
      push({
        code: "non-canonical-public-value",
        channel,
        baselineRunId,
        perturbedRunId: runId,
        fieldPath: path,
        ...baseEvent,
        baselineValue: "",
        perturbedValue: encodeSeamValue(value),
        privateDeltaFields: [],
        message: `Non-finite number encountered in public output at ${path}`,
      });
    else if (Object.is(value, -0))
      push({
        code: "non-canonical-public-value",
        channel,
        baselineRunId,
        perturbedRunId: runId,
        fieldPath: path,
        ...baseEvent,
        baselineValue: "",
        perturbedValue: '["n","-0"]',
        privateDeltaFields: [],
        message: `Non-canonical negative zero (-0) encountered in public output at ${path}`,
      });
    return;
  }

  if (typeof value === "string") {
    if (!value.isWellFormed() || Str.includes("\0")(value))
      push({
        code: "non-canonical-public-value",
        channel,
        baselineRunId,
        perturbedRunId: runId,
        fieldPath: path,
        ...baseEvent,
        baselineValue: "",
        perturbedValue: encodeSeamValue(value),
        privateDeltaFields: [],
        message: `Ill-formed UTF-16 or NUL character in public output string at ${path}`,
      });
    return;
  }

  if (typeof value !== "object") {
    push({
      code: "non-canonical-public-value",
      channel,
      baselineRunId,
      perturbedRunId: runId,
      fieldPath: path,
      ...baseEvent,
      baselineValue: "",
      perturbedValue: encodeSeamValue(value),
      privateDeltaFields: [],
      message: `Unsupported non-canonical ${typeof value} value in public output at ${path}`,
    });
    return;
  }

  if (seen.has(value)) {
    push({
      code: "non-canonical-public-value",
      channel,
      baselineRunId,
      perturbedRunId: runId,
      fieldPath: path,
      ...baseEvent,
      baselineValue: "",
      perturbedValue: '["err","cycle"]',
      privateDeltaFields: [],
      message: `Cyclic object reference in public output at ${path}`,
    });
    return;
  }

  if (Arr.isArray(value)) {
    seen.add(value);
    for (let i = 0; i < value.length; i += 1) {
      checkPublicValueCanonical({
        ...args,
        value: value[i],
        path: `${path}[${String(i)}]`,
        depth: depth + 1,
      });
    }
    seen.delete(value);
    return;
  }

  if (!isPlainRecord(value)) {
    push({
      code: "non-canonical-public-value",
      channel,
      baselineRunId,
      perturbedRunId: runId,
      fieldPath: path,
      ...baseEvent,
      baselineValue: "",
      perturbedValue: encodeSeamValue(value),
      privateDeltaFields: [],
      message: `Non-plain object value in public output at ${path}`,
    });
    return;
  }

  if (isIeee754BitsTag(value)) {
    const dec = decodeIeee754Bits(value);
    if (Result.isFailure(dec)) {
      push({
        code: "non-canonical-public-value",
        channel,
        baselineRunId,
        perturbedRunId: runId,
        fieldPath: path,
        ...baseEvent,
        baselineValue: "",
        perturbedValue: encodeSeamValue(value),
        privateDeltaFields: [],
        message: `Malformed IEEE-754 bit encoding at ${path}: ${dec.failure}`,
      });
      return;
    }
    if (dec.success.display !== undefined) {
      push({
        code: "non-canonical-public-value",
        channel,
        baselineRunId,
        perturbedRunId: runId,
        fieldPath: `${path}.display`,
        ...baseEvent,
        baselineValue: "",
        perturbedValue: encodeSeamValue(dec.success.display),
        privateDeltaFields: [],
        message: `Auxiliary display field is forbidden on public IEEE-754 bit value at ${path}`,
      });
      return;
    }
    const cls = classifyIeee754Bits(dec.success);
    if (cls === "nan")
      push({
        code: "nan-public-value",
        channel,
        baselineRunId,
        perturbedRunId: runId,
        fieldPath: path,
        ...baseEvent,
        baselineValue: "",
        perturbedValue: encodeSeamValue(dec.success),
        privateDeltaFields: [],
        message: `IEEE-754 NaN (${dec.success.bits}) encountered in public output at ${path}`,
      });
    else if (cls === "pos-inf" || cls === "neg-inf" || cls === "neg-zero")
      push({
        code: "non-canonical-public-value",
        channel,
        baselineRunId,
        perturbedRunId: runId,
        fieldPath: path,
        ...baseEvent,
        baselineValue: "",
        perturbedValue: encodeSeamValue(dec.success),
        privateDeltaFields: [],
        message: `Non-canonical IEEE-754 ${cls} (${dec.success.bits}) encountered in public output at ${path}`,
      });
    return;
  }

  seen.add(value);
  for (const key of ownKeysSorted(value)) {
    const childPath = formatChildPath(path, key);
    if (!isNonBlankWellFormed(key))
      push({
        code: "non-canonical-public-value",
        channel,
        baselineRunId,
        perturbedRunId: runId,
        fieldPath: childPath,
        ...baseEvent,
        baselineValue: "",
        perturbedValue: encodeSeamValue(key),
        privateDeltaFields: [],
        message: `Blank or ill-formed object key in public output at ${childPath}`,
      });
    checkPublicValueCanonical({
      ...args,
      value: value[key],
      path: childPath,
      depth: depth + 1,
    });
  }
  seen.delete(value);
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

const collectPrivateDeltaPaths = (
  left: unknown,
  right: unknown,
  path: string,
  depth: number,
  leftSeen: Set<object>,
  rightSeen: Set<object>,
  out: Array<string>
): void => {
  if (depth > MAX_SEAM_VALUE_DEPTH) {
    out.push(path);
    return;
  }
  if (
    isPlainRecord(left) &&
    isPlainRecord(right) &&
    !isIeee754BitsTag(left) &&
    !isIeee754BitsTag(right)
  ) {
    if (leftSeen.has(left) || rightSeen.has(right)) {
      out.push(path);
      return;
    }
    leftSeen.add(left);
    rightSeen.add(right);
    const allKeys = Arr.sort(
      Arr.dedupe([...Rec.keys(left), ...Rec.keys(right)]),
      Order.String
    );
    for (const key of allKeys) {
      const childPath = formatChildPath(path, key);
      const hasL = Rec.has(left, key);
      const hasR = Rec.has(right, key);
      if (hasL !== hasR) {
        out.push(childPath);
        continue;
      }
      collectPrivateDeltaPaths(
        left[key],
        right[key],
        childPath,
        depth + 1,
        leftSeen,
        rightSeen,
        out
      );
    }
    leftSeen.delete(left);
    rightSeen.delete(right);
    return;
  }
  if (encodeSeamValue(left) !== encodeSeamValue(right))
    out.push(path === "" ? "<privateInput>" : path);
};

const privateDeltaFieldsOf = (
  basePrivate: Readonly<SeamRec>,
  perturbedPrivate: Readonly<SeamRec>
): ReadonlyArray<string> => {
  const out: Array<string> = [];
  collectPrivateDeltaPaths(
    basePrivate,
    perturbedPrivate,
    "",
    0,
    new Set<object>(),
    new Set<object>(),
    out
  );
  return Arr.sort(
    Arr.dedupe(Arr.filter(out, isNonBlankWellFormed)),
    Order.String
  );
};

const matchesFieldPrefix = (
  deltaPath: string,
  requiredField: string
): boolean =>
  deltaPath === requiredField ||
  Str.startsWith(`${requiredField}.`)(deltaPath) ||
  Str.startsWith(`${requiredField}[`)(deltaPath);

interface ParsedPolicy {
  readonly declaredChannels: ReadonlySet<string>;
  readonly requiredPublicStateFields: ReadonlyArray<string>;
  readonly allowedPublicStateFields: ReadonlySet<string> | undefined;
  readonly requiredAmountFields: ReadonlyArray<string>;
  readonly allowedAmountFields: ReadonlySet<string> | undefined;
  readonly declaredEventNames: ReadonlySet<string> | undefined;
  readonly requiredPerturbedPrivateFields: ReadonlyArray<string>;
}

const uniqueListCheck = (
  items: ReadonlyArray<string>,
  fieldName: string,
  baselineRunId: string,
  push: (w: NonInterferenceWitness) => void
): ReadonlySet<string> => {
  const seen = new Set<string>();
  for (const item of items) {
    if (seen.has(item))
      push({
        code: "invalid-policy",
        channel: "policy",
        baselineRunId,
        perturbedRunId: baselineRunId,
        fieldPath: `policy.${fieldName}`,
        baselineValue: item,
        perturbedValue: item,
        privateDeltaFields: [],
        message: `Duplicate entry ${item} in policy.${fieldName}`,
      });
    else seen.add(item);
  }
  return seen;
};

const parsePolicy = (
  raw: NonInterferencePolicy | undefined,
  baselineRunId: string,
  push: (w: NonInterferenceWitness) => void
): ParsedPolicy => {
  const declaredChannels = new Set<string>(CORE_PUBLIC_CHANNELS);
  if (raw?.declaredChannels !== undefined) {
    const extra = uniqueListCheck(
      raw.declaredChannels,
      "declaredChannels",
      baselineRunId,
      push
    );
    for (const ch of extra) declaredChannels.add(ch);
  }
  const requiredPublicStateFields = raw?.requiredPublicStateFields ?? [];
  const reqStateSet = uniqueListCheck(
    requiredPublicStateFields,
    "requiredPublicStateFields",
    baselineRunId,
    push
  );
  const allowedPublicStateFields =
    raw?.allowedPublicStateFields === undefined
      ? undefined
      : uniqueListCheck(
          raw.allowedPublicStateFields,
          "allowedPublicStateFields",
          baselineRunId,
          push
        );
  if (allowedPublicStateFields !== undefined) {
    for (const reqField of reqStateSet) {
      if (!allowedPublicStateFields.has(reqField))
        push({
          code: "invalid-policy",
          channel: "policy",
          baselineRunId,
          perturbedRunId: baselineRunId,
          fieldPath: "policy.requiredPublicStateFields",
          baselineValue: reqField,
          perturbedValue: "<not-in-allowedPublicStateFields>",
          privateDeltaFields: [],
          message: `Required public state field ${reqField} is excluded from policy.allowedPublicStateFields`,
        });
    }
  }
  const requiredAmountFields = raw?.requiredAmountFields ?? [];
  const reqAmountSet = uniqueListCheck(
    requiredAmountFields,
    "requiredAmountFields",
    baselineRunId,
    push
  );
  const allowedAmountFields =
    raw?.allowedAmountFields === undefined
      ? undefined
      : uniqueListCheck(
          raw.allowedAmountFields,
          "allowedAmountFields",
          baselineRunId,
          push
        );
  if (allowedAmountFields !== undefined) {
    for (const reqAmt of reqAmountSet) {
      if (!allowedAmountFields.has(reqAmt))
        push({
          code: "invalid-policy",
          channel: "policy",
          baselineRunId,
          perturbedRunId: baselineRunId,
          fieldPath: "policy.requiredAmountFields",
          baselineValue: reqAmt,
          perturbedValue: "<not-in-allowedAmountFields>",
          privateDeltaFields: [],
          message: `Required amount field ${reqAmt} is excluded from policy.allowedAmountFields`,
        });
    }
  }
  const declaredEventNames =
    raw?.declaredEventNames === undefined
      ? undefined
      : uniqueListCheck(
          raw.declaredEventNames,
          "declaredEventNames",
          baselineRunId,
          push
        );
  const requiredPerturbedPrivateFields =
    raw?.requiredPerturbedPrivateFields ?? [];
  uniqueListCheck(
    requiredPerturbedPrivateFields,
    "requiredPerturbedPrivateFields",
    baselineRunId,
    push
  );
  return {
    declaredChannels,
    requiredPublicStateFields,
    allowedPublicStateFields,
    requiredAmountFields,
    allowedAmountFields,
    declaredEventNames,
    requiredPerturbedPrivateFields,
  };
};

const validateSingleRun = (
  run: NonInterferenceRun,
  baselineRunId: string,
  policy: ParsedPolicy,
  push: (w: NonInterferenceWitness) => void
): void => {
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
    checkPublicValueCanonical({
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
      checkPublicValueCanonical({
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

  if (pub.channels !== undefined) {
    for (const ch of ownKeysSorted(pub.channels)) {
      const chPath = formatChildPath("channels", ch);
      if (CORE_CHANNEL_SET.has(ch) || !policy.declaredChannels.has(ch))
        push({
          code: "undeclared-channel",
          channel: ch,
          baselineRunId,
          perturbedRunId: run.runId,
          fieldPath: chPath,
          baselineValue: "",
          perturbedValue: encodeSeamValue(pub.channels[ch]),
          privateDeltaFields: [],
          message: `Run ${run.runId} wrote to undeclared public channel ${ch}`,
        });
      checkPublicValueCanonical({
        value: pub.channels[ch],
        channel: ch,
        path: chPath,
        baselineRunId,
        runId: run.runId,
        depth: 0,
        seen: new Set<object>(),
        push,
      });
    }
  }
};

const compareRunsBitIdentical = (args: {
  readonly baseline: NonInterferenceRun;
  readonly perturbed: NonInterferenceRun;
  readonly privateDeltaFields: ReadonlyArray<string>;
  readonly push: (w: NonInterferenceWitness) => void;
}): void => {
  const { baseline, perturbed, privateDeltaFields, push } = args;
  const baseOut = baseline.publicOutput;
  const pertOut = perturbed.publicOutput;

  if (baseOut.amounts.cut !== pertOut.amounts.cut)
    push({
      code: "cut-amount-divergence",
      channel: "amounts",
      baselineRunId: baseline.runId,
      perturbedRunId: perturbed.runId,
      fieldPath: "amounts.cut",
      baselineValue: baseOut.amounts.cut,
      perturbedValue: pertOut.amounts.cut,
      privateDeltaFields,
      message: `Public cut amount diverged across private input perturbation (${baseOut.amounts.cut} vs ${pertOut.amounts.cut})`,
    });

  if (baseOut.amounts.fee !== pertOut.amounts.fee)
    push({
      code: "fee-amount-divergence",
      channel: "amounts",
      baselineRunId: baseline.runId,
      perturbedRunId: perturbed.runId,
      fieldPath: "amounts.fee",
      baselineValue: baseOut.amounts.fee,
      perturbedValue: pertOut.amounts.fee,
      privateDeltaFields,
      message: `Public fee amount diverged across private input perturbation (${baseOut.amounts.fee} vs ${pertOut.amounts.fee})`,
    });

  const checkPresence = (
    left: Readonly<SeamRec> | undefined,
    right: Readonly<SeamRec> | undefined,
    channel: string,
    fieldPath: string,
    divergence: NonInterferenceViolationCode
  ): void => {
    if ((left === undefined) === (right === undefined)) return;
    for (const code of ["missing-public-field", divergence] as const)
      push({
        code,
        channel,
        baselineRunId: baseline.runId,
        perturbedRunId: perturbed.runId,
        fieldPath,
        baselineValue: left === undefined ? "<missing>" : encodeSeamValue(left),
        perturbedValue:
          right === undefined ? "<missing>" : encodeSeamValue(right),
        privateDeltaFields,
        message: `Optional public field ${fieldPath} presence diverged across private input perturbation`,
      });
  };

  checkPresence(
    baseOut.amounts.additional,
    pertOut.amounts.additional,
    "amounts",
    "amounts.additional",
    "amount-divergence"
  );
  const baseExtra = baseOut.amounts.additional ?? {};
  const pertExtra = pertOut.amounts.additional ?? {};
  const extraKeys = Arr.sort(
    Arr.dedupe([...Rec.keys(baseExtra), ...Rec.keys(pertExtra)]),
    Order.String
  );
  for (const key of extraKeys) {
    const fieldPath = formatChildPath("amounts.additional", key);
    const hasB = Rec.has(baseExtra, key);
    const hasP = Rec.has(pertExtra, key);
    if (hasB !== hasP) {
      push({
        code: "missing-public-field",
        channel: "amounts",
        baselineRunId: baseline.runId,
        perturbedRunId: perturbed.runId,
        fieldPath,
        baselineValue: hasB ? (baseExtra[key] ?? "") : "<missing>",
        perturbedValue: hasP ? (pertExtra[key] ?? "") : "<missing>",
        privateDeltaFields,
        message: `Additional amount field ${key} presence diverged across private input perturbation`,
      });
      push({
        code: "amount-divergence",
        channel: "amounts",
        baselineRunId: baseline.runId,
        perturbedRunId: perturbed.runId,
        fieldPath,
        baselineValue: hasB ? (baseExtra[key] ?? "") : "<missing>",
        perturbedValue: hasP ? (pertExtra[key] ?? "") : "<missing>",
        privateDeltaFields,
        message: `Additional amount field ${key} diverged across private input perturbation`,
      });
      continue;
    }
    if (baseExtra[key] !== pertExtra[key])
      push({
        code: "amount-divergence",
        channel: "amounts",
        baselineRunId: baseline.runId,
        perturbedRunId: perturbed.runId,
        fieldPath,
        baselineValue: baseExtra[key] ?? "",
        perturbedValue: pertExtra[key] ?? "",
        privateDeltaFields,
        message: `Additional amount ${key} diverged across private input perturbation`,
      });
  }

  const stateKeys = Arr.sort(
    Arr.dedupe([
      ...Rec.keys(baseOut.onChainState),
      ...Rec.keys(pertOut.onChainState),
    ]),
    Order.String
  );
  for (const key of stateKeys) {
    const fieldPath = formatChildPath("onChainState", key);
    const hasB = Rec.has(baseOut.onChainState, key);
    const hasP = Rec.has(pertOut.onChainState, key);
    if (hasB !== hasP) {
      push({
        code: "missing-public-field",
        channel: "onChainState",
        baselineRunId: baseline.runId,
        perturbedRunId: perturbed.runId,
        fieldPath,
        baselineValue: hasB
          ? encodeSeamValue(baseOut.onChainState[key])
          : "<missing>",
        perturbedValue: hasP
          ? encodeSeamValue(pertOut.onChainState[key])
          : "<missing>",
        privateDeltaFields,
        message: `Public onChainState field ${key} presence diverged across private input perturbation`,
      });
      push({
        code: "public-state-divergence",
        channel: "onChainState",
        baselineRunId: baseline.runId,
        perturbedRunId: perturbed.runId,
        fieldPath,
        baselineValue: hasB
          ? encodeSeamValue(baseOut.onChainState[key])
          : "<missing>",
        perturbedValue: hasP
          ? encodeSeamValue(pertOut.onChainState[key])
          : "<missing>",
        privateDeltaFields,
        message: `Public onChainState field ${key} diverged across private input perturbation`,
      });
      continue;
    }
    const leftVal = baseOut.onChainState[key];
    const rightVal = pertOut.onChainState[key];
    if (isNanValue(leftVal) && isNanValue(rightVal)) continue;
    const diff = compareSeamValues({
      left: leftVal,
      right: rightVal,
      policy: EXACT_SEAM_FLOAT_POLICY,
      rootPath: fieldPath,
    });
    if (diff !== undefined)
      push({
        code: "public-state-divergence",
        channel: "onChainState",
        baselineRunId: baseline.runId,
        perturbedRunId: perturbed.runId,
        fieldPath: diff.path,
        baselineValue: diff.leftEncoded,
        perturbedValue: diff.rightEncoded,
        privateDeltaFields,
        message: `Public onChainState diverged at ${diff.path}: ${diff.message}`,
      });
  }

  if (baseOut.events.length !== pertOut.events.length)
    push({
      code: "event-count-mismatch",
      channel: "events",
      baselineRunId: baseline.runId,
      perturbedRunId: perturbed.runId,
      fieldPath: "events.length",
      baselineValue: String(baseOut.events.length),
      perturbedValue: String(pertOut.events.length),
      privateDeltaFields,
      message: `Emitted public event count diverged (${String(baseOut.events.length)} vs ${String(pertOut.events.length)})`,
    });

  const minEvents = Math.min(baseOut.events.length, pertOut.events.length);
  for (let ei = 0; ei < minEvents; ei += 1) {
    const bEv = baseOut.events[ei];
    const pEv = pertOut.events[ei];
    if (bEv === undefined || pEv === undefined) continue;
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
    const payloadKeys = Arr.sort(
      Arr.dedupe([...Rec.keys(bEv.payload), ...Rec.keys(pEv.payload)]),
      Order.String
    );
    for (const pk of payloadKeys) {
      const pPath = formatChildPath(`events[${String(ei)}].payload`, pk);
      const hasB = Rec.has(bEv.payload, pk);
      const hasP = Rec.has(pEv.payload, pk);
      if (hasB !== hasP) {
        push({
          code: "event-divergence",
          channel: "events",
          baselineRunId: baseline.runId,
          perturbedRunId: perturbed.runId,
          fieldPath: pPath,
          eventIndex: ei,
          eventName: bEv.name,
          baselineValue: hasB ? encodeSeamValue(bEv.payload[pk]) : "<missing>",
          perturbedValue: hasP ? encodeSeamValue(pEv.payload[pk]) : "<missing>",
          privateDeltaFields,
          message: `Event ${String(ei)} payload key ${pk} presence diverged`,
        });
        continue;
      }
      const leftVal = bEv.payload[pk];
      const rightVal = pEv.payload[pk];
      if (isNanValue(leftVal) && isNanValue(rightVal)) continue;
      const diff = compareSeamValues({
        left: leftVal,
        right: rightVal,
        policy: EXACT_SEAM_FLOAT_POLICY,
        rootPath: pPath,
      });
      if (diff !== undefined)
        push({
          code: "event-divergence",
          channel: "events",
          baselineRunId: baseline.runId,
          perturbedRunId: perturbed.runId,
          fieldPath: diff.path,
          eventIndex: ei,
          eventName: bEv.name,
          baselineValue: diff.leftEncoded,
          perturbedValue: diff.rightEncoded,
          privateDeltaFields,
          message: `Event ${String(ei)} (${bEv.name}) diverged at ${diff.path}: ${diff.message}`,
        });
    }
  }

  checkPresence(
    baseOut.channels,
    pertOut.channels,
    "channels",
    "channels",
    "channel-divergence"
  );
  const baseChannels = baseOut.channels ?? {};
  const pertChannels = pertOut.channels ?? {};
  const chKeys = Arr.sort(
    Arr.dedupe([...Rec.keys(baseChannels), ...Rec.keys(pertChannels)]),
    Order.String
  );
  for (const ch of chKeys) {
    const chPath = formatChildPath("channels", ch);
    const hasB = Rec.has(baseChannels, ch);
    const hasP = Rec.has(pertChannels, ch);
    if (hasB !== hasP) {
      push({
        code: "missing-public-field",
        channel: ch,
        baselineRunId: baseline.runId,
        perturbedRunId: perturbed.runId,
        fieldPath: chPath,
        baselineValue: hasB ? encodeSeamValue(baseChannels[ch]) : "<missing>",
        perturbedValue: hasP ? encodeSeamValue(pertChannels[ch]) : "<missing>",
        privateDeltaFields,
        message: `Declared public channel ${ch} presence diverged across private input perturbation`,
      });
      push({
        code: "channel-divergence",
        channel: ch,
        baselineRunId: baseline.runId,
        perturbedRunId: perturbed.runId,
        fieldPath: chPath,
        baselineValue: hasB ? encodeSeamValue(baseChannels[ch]) : "<missing>",
        perturbedValue: hasP ? encodeSeamValue(pertChannels[ch]) : "<missing>",
        privateDeltaFields,
        message: `Declared public channel ${ch} diverged across private input perturbation`,
      });
      continue;
    }
    const leftVal = baseChannels[ch];
    const rightVal = pertChannels[ch];
    if (isNanValue(leftVal) && isNanValue(rightVal)) continue;
    const diff = compareSeamValues({
      left: leftVal,
      right: rightVal,
      policy: EXACT_SEAM_FLOAT_POLICY,
      rootPath: chPath,
    });
    if (diff !== undefined)
      push({
        code: "channel-divergence",
        channel: ch,
        baselineRunId: baseline.runId,
        perturbedRunId: perturbed.runId,
        fieldPath: diff.path,
        baselineValue: diff.leftEncoded,
        perturbedValue: diff.rightEncoded,
        privateDeltaFields,
        message: `Public channel ${ch} diverged at ${diff.path}: ${diff.message}`,
      });
  }
};

const evaluateDecoded = (
  input: NonInterferenceSeamInput
): NonInterferenceVerdict => {
  const witnesses: Array<NonInterferenceWitness> = [];
  const push = (w: NonInterferenceWitness): void => {
    witnesses.push(w);
  };

  const baseline = input.runs[0];
  const baselineRunId = baseline?.runId ?? "<none>";
  const policy = parsePolicy(input.policy, baselineRunId, push);

  if (input.runs.length < 2 || baseline === undefined) {
    push({
      code: "insufficient-runs",
      channel: "runs",
      baselineRunId,
      perturbedRunId: baselineRunId,
      fieldPath: "runs",
      baselineValue: ">= 2 runs (baseline + >= 1 private perturbation)",
      perturbedValue: String(input.runs.length),
      privateDeltaFields: [],
      message: `equity_non_interference requires at least 2 runs, got ${String(input.runs.length)}`,
    });
    if (baseline !== undefined)
      validateSingleRun(baseline, baselineRunId, policy, push);
    return buildVerdict({
      seamId: input.seamId,
      assetId: input.assetId,
      evaluatedRuns: input.runs.length,
      baselineRunId,
      comparedPerturbations: 0,
      publicOutputDigest: null,
      witnesses,
    });
  }

  const seenRunIds = new Set<string>();
  for (const run of input.runs) {
    if (seenRunIds.has(run.runId))
      push({
        code: "duplicate-run-id",
        channel: "runs",
        baselineRunId,
        perturbedRunId: run.runId,
        fieldPath: "runId",
        baselineValue: "unique runId",
        perturbedValue: run.runId,
        privateDeltaFields: [],
        message: `Duplicate runId ${run.runId} in non-interference trace`,
      });
    else seenRunIds.add(run.runId);
    validateSingleRun(run, baselineRunId, policy, push);
  }

  const basePrivateDigest = digestSeamValue(
    "ni-private/1",
    baseline.privateInput
  );
  const seenPerturbedPrivateDigests = new Map<string, string>();
  const allPerturbedDeltaPaths = new Set<string>();
  let comparedPerturbations = 0;

  for (let i = 1; i < input.runs.length; i += 1) {
    const pert = input.runs[i];
    if (pert === undefined) continue;
    comparedPerturbations += 1;

    const pubDiff = compareSeamValues({
      left: baseline.publicInput,
      right: pert.publicInput,
      policy: EXACT_SEAM_FLOAT_POLICY,
      rootPath: "publicInput",
    });
    if (pubDiff !== undefined)
      push({
        code: "public-input-mismatch",
        channel: "publicInput",
        baselineRunId,
        perturbedRunId: pert.runId,
        fieldPath: pubDiff.path,
        baselineValue: pubDiff.leftEncoded,
        perturbedValue: pubDiff.rightEncoded,
        privateDeltaFields: [],
        message: `Perturbed run ${pert.runId} altered publicInput at ${pubDiff.path}: ${pubDiff.message}`,
      });

    const deltaFields = privateDeltaFieldsOf(
      baseline.privateInput,
      pert.privateInput
    );
    for (const d of deltaFields) allPerturbedDeltaPaths.add(d);

    const pertPrivateDigest = digestSeamValue(
      "ni-private/1",
      pert.privateInput
    );
    if (deltaFields.length === 0 || pertPrivateDigest === basePrivateDigest) {
      push({
        code: "unperturbed-private-input",
        channel: "privateInput",
        baselineRunId,
        perturbedRunId: pert.runId,
        fieldPath: "privateInput",
        baselineValue: basePrivateDigest,
        perturbedValue: pertPrivateDigest,
        privateDeltaFields: [],
        message: `Perturbed run ${pert.runId} did not perturb privateInput relative to baseline ${baselineRunId}`,
      });
    } else {
      const priorRun = seenPerturbedPrivateDigests.get(pertPrivateDigest);
      if (priorRun !== undefined)
        push({
          code: "duplicate-private-input",
          channel: "privateInput",
          baselineRunId: priorRun,
          perturbedRunId: pert.runId,
          fieldPath: "privateInput",
          baselineValue: pertPrivateDigest,
          perturbedValue: pertPrivateDigest,
          privateDeltaFields: deltaFields,
          message: `Perturbed run ${pert.runId} repeats the exact privateInput already tested in ${priorRun}`,
        });
      else seenPerturbedPrivateDigests.set(pertPrivateDigest, pert.runId);
    }

    compareRunsBitIdentical({
      baseline,
      perturbed: pert,
      privateDeltaFields: deltaFields,
      push,
    });
  }

  for (const reqPrivateField of policy.requiredPerturbedPrivateFields) {
    const covered = Arr.some(Array.from(allPerturbedDeltaPaths), (p) =>
      matchesFieldPrefix(p, reqPrivateField)
    );
    if (!covered)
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
      });
  }

  const publicOutputDigest =
    witnesses.length === 0
      ? digestSeamValue(
          "non-interference-public-output/1",
          baseline.publicOutput
        )
      : null;

  return buildVerdict({
    seamId: input.seamId,
    assetId: input.assetId,
    evaluatedRuns: input.runs.length,
    baselineRunId,
    comparedPerturbations,
    publicOutputDigest,
    witnesses,
  });
};

const evaluateUnknownNonInterference = (
  raw: unknown
): NonInterferenceVerdict => {
  const pre = checkRawPublicShape(raw);
  if (pre.witnesses.length > 0)
    return refuseInput(pre.seamId, pre.assetId, pre.witnesses);
  const decoded = S.decodeUnknownResult(NonInterferenceSeamInput)(raw, strict);
  if (Result.isFailure(decoded))
    return refuseInput(pre.seamId, pre.assetId, [
      {
        code: "invalid-input",
        channel: "<input>",
        baselineRunId: "<none>",
        perturbedRunId: "<none>",
        fieldPath: "<input>",
        baselineValue: "valid NonInterferenceSeamInput",
        perturbedValue: decoded.failure.message,
        privateDeltaFields: [],
        message: `Invalid non-interference seam input: ${decoded.failure.message}`,
      },
    ]);
  return evaluateDecoded(decoded.success);
};

export const evaluateNonInterferenceSeam = (
  input: NonInterferenceSeamInput
): NonInterferenceVerdict => evaluateUnknownNonInterference(input);

export const evaluateNonInterferenceSeamJson = (
  raw: string
): NonInterferenceVerdict => {
  const parsed = parseStrictJson(raw);
  const scannedPrefix = Result.match(parsed, {
    onSuccess: () => raw,
    onFailure: ({ message, offset }) =>
      message === "Non-finite JSON number" ? Str.slice(0, offset)(raw) : "",
  });
  const inexactNumber = findInexactJsonNumber(
    Result.isFailure(parsed) && parsed.failure.code === "inexact-json-number"
      ? Str.slice(0, parsed.failure.offset)(raw)
      : scannedPrefix
  );
  if (inexactNumber !== undefined)
    return refuseInput("<input>", "<input>", [
      {
        code: "invalid-input",
        channel: "<json>",
        baselineRunId: "<none>",
        perturbedRunId: "<none>",
        fieldPath: "<json>",
        baselineValue:
          "JSON number exactly representable as a safe integer or shortest round-trip decimal",
        perturbedValue: inexactNumber,
        privateDeltaFields: [],
        message: `JSON number ${inexactNumber} loses precision; encode it as a string or IEEE-754 bits`,
      },
    ]);
  if (Result.isFailure(parsed))
    return refuseInput("<input>", "<input>", [
      {
        code: "invalid-input",
        channel: "<json>",
        baselineRunId: "<none>",
        perturbedRunId: "<none>",
        fieldPath: "<json>",
        baselineValue: "strict RFC 8259 JSON",
        perturbedValue: parsed.failure.message,
        privateDeltaFields: [],
        message: parsed.failure.message,
      },
    ]);
  return evaluateUnknownNonInterference(parsed.success);
};

export const verifyEquityNonInterference = (
  input: VerifyEquityNonInterferenceInput
): NonInterferenceVerdict => {
  const seamId = isNonBlankWellFormed(input.seamId) ? input.seamId : "<input>";
  const assetId = isNonBlankWellFormed(input.assetId)
    ? input.assetId
    : "<input>";
  const allPrivateInputs: ReadonlyArray<{
    readonly runId: string;
    readonly privateInput: Readonly<SeamRec>;
  }> = [
    { runId: "baseline", privateInput: input.baselinePrivateInput },
    ...Arr.map(input.perturbedPrivateInputs, (priv, i) => ({
      runId: `perturbed-${String(i + 1)}`,
      privateInput: priv,
    })),
  ];

  const runs: Array<{
    readonly runId: string;
    readonly publicInput: Readonly<SeamRec>;
    readonly privateInput: Readonly<SeamRec>;
    readonly publicOutput: unknown;
  }> = [];
  const runtimeWitnesses: Array<NonInterferenceWitness> = [];
  const expectedPublicEncoded = encodeSeamValue(input.publicInput);

  for (const entry of allPrivateInputs) {
    const expectedPrivateEncoded = encodeSeamValue(entry.privateInput);
    const pubClone = cloneSeamValue(input.publicInput);
    const privClone = cloneSeamValue(entry.privateInput);
    if (!isPlainRecord(pubClone) || !isPlainRecord(privClone))
      return refuseInput(seamId, assetId, [
        {
          code: "invalid-input",
          channel: "<input>",
          baselineRunId: "baseline",
          perturbedRunId: entry.runId,
          fieldPath: "<input>",
          baselineValue: "plain object publicInput and privateInput",
          perturbedValue: "non-plain object",
          privateDeltaFields: [],
          message: "publicInput and privateInput must be plain records",
        },
      ]);

    const res = Result.try(() =>
      input.evaluate({ publicInput: pubClone, privateInput: privClone })
    );
    if (Result.isFailure(res)) {
      runtimeWitnesses.push({
        code: "runtime-error",
        channel: "<runtime>",
        baselineRunId: "baseline",
        perturbedRunId: entry.runId,
        fieldPath: "<evaluate>",
        baselineValue: "successful PublicExecutionOutput",
        perturbedValue: safeErrorText(res.failure),
        privateDeltaFields: [],
        message: `Evaluator threw during ${entry.runId}: ${safeErrorText(res.failure)}`,
      });
      continue;
    }

    if (encodeSeamValue(pubClone) !== expectedPublicEncoded)
      runtimeWitnesses.push({
        code: "input-mutated",
        channel: "publicInput",
        baselineRunId: "baseline",
        perturbedRunId: entry.runId,
        fieldPath: "publicInput",
        baselineValue: expectedPublicEncoded,
        perturbedValue: encodeSeamValue(pubClone),
        privateDeltaFields: [],
        message: `Evaluator mutated publicInput during ${entry.runId}`,
      });

    if (encodeSeamValue(privClone) !== expectedPrivateEncoded)
      runtimeWitnesses.push({
        code: "input-mutated",
        channel: "privateInput",
        baselineRunId: "baseline",
        perturbedRunId: entry.runId,
        fieldPath: "privateInput",
        baselineValue: expectedPrivateEncoded,
        perturbedValue: encodeSeamValue(privClone),
        privateDeltaFields: [],
        message: `Evaluator mutated privateInput during ${entry.runId}`,
      });

    runs.push({
      runId: entry.runId,
      publicInput: input.publicInput,
      privateInput: entry.privateInput,
      publicOutput: cloneSeamValue(res.success),
    });
  }

  if (runtimeWitnesses.length > 0)
    return refuseInput(seamId, assetId, runtimeWitnesses);

  return evaluateUnknownNonInterference({
    schemaVersion: NON_INTERFERENCE_SCHEMA_VERSION,
    law: EQUITY_NON_INTERFERENCE_LAW,
    seamId: input.seamId,
    assetId: input.assetId,
    ...(input.policy === undefined ? {} : { policy: input.policy }),
    runs,
  });
};
