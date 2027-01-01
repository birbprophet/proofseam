import * as Arr from "effect/Array";
import * as Order from "effect/Order";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { canonicalJson } from "./receipt.ts";
import {
  classifyIeee754Bits,
  decodeIeee754Bits,
  encodeSeamValue,
  isIeee754BitsTag,
  isNonBlankWellFormed,
  isPlainRecord,
  isSafeNat,
  MAX_SEAM_VALUE_DEPTH,
  NonBlankWellFormedString as NB,
} from "./seam-value.ts";
import {
  decodeStrict,
  digestOf,
  Sha256Digest as H,
  kit,
  Nat,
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
  readonly publicInput: Record<string, unknown>;
  readonly baselinePrivateInput: Record<string, unknown>;
  readonly perturbedPrivateInputs: ReadonlyArray<Record<string, unknown>>;
  readonly policy?: NonInterferencePolicy;
  readonly evaluate: (args: {
    readonly publicInput: Record<string, unknown>;
    readonly privateInput: Record<string, unknown>;
  }) => PublicExecutionOutput;
}

export interface ParsedPolicy {
  readonly declaredChannels: ReadonlySet<string>;
  readonly requiredPublicStateFields: ReadonlyArray<string>;
  readonly allowedPublicStateFields: ReadonlySet<string> | undefined;
  readonly requiredAmountFields: ReadonlyArray<string>;
  readonly allowedAmountFields: ReadonlySet<string> | undefined;
  readonly declaredEventNames: ReadonlySet<string> | undefined;
  readonly requiredPerturbedPrivateFields: ReadonlyArray<string>;
}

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

const isNanValue = (v: unknown): boolean => {
  if (typeof v === "number") return Number.isNaN(v);
  if (isIeee754BitsTag(v)) {
    const dec = decodeIeee754Bits(v);
    return Result.isSuccess(dec) && classifyIeee754Bits(dec.success) === "nan";
  }
  return false;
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
  basePrivate: Record<string, unknown>,
  perturbedPrivate: Record<string, unknown>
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

export const niSchemaOps = {
  CORE_CHANNEL_SET,
  JSON_STRING_OR_NUMBER_RE,
  NAN_TEXT_RE,
  formatChildPath,
  buildVerdict,
  refuseInput,
  isCanonicalUint128String,
  canonicalDecimal,
  isNanValue,
  privateDeltaFieldsOf,
  matchesFieldPrefix,
  parsePolicy,
};
