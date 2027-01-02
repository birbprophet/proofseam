import * as Arr from "effect/Array";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as S from "effect/Schema";

import {
  AssuranceRung,
  Sha256Digest as H,
  WellFormedString as NE,
  by,
  digestOf,
  satisfiesRung,
  strictlySorted,
} from "../text.ts";
import { AssuranceManifest, solidSpecHash } from "./manifest.ts";

const { Struct: St, Array: A, makeFilter: F, Union: U } = S;
const { Literals: Lit, optionalKey: Opt, Literal: L } = S;
const [WITNESS_VERSION, VERDICT_VERSION, MAX_BOUNDARY_WITNESSES] = [
  "seam-witness/1",
  "seam-verdict/1",
  5,
] as const;
export const GATE_EXIT_CODES = {
  PASS_SEALED: 0,
  INFRA_ERROR: 1,
  IMPL_VIOLATION: 2,
  BOUNDARY_CHANGE: 3,
  VACUOUS_CHECK: 2,
  TRANSLATION_MISMATCH: 4,
} as const;
const isJsonArray = (v: S.Json): v is S.JsonArray => Arr.isArray(v);
const encodeScalar = S.encodeResult(S.fromJsonString(S.Json));
const encodeFallback = (v: S.Json): string =>
  Result.getOrElse(encodeScalar(v), () => "!non-json");
const SAFE_JSON_STRING_RE = /^[ !#-[\]-~]*$/u;
const quoteJsonString = (s: string): string =>
  SAFE_JSON_STRING_RE.test(s) ? `"${s}"` : encodeFallback(s);
const scalarText = (v: S.Json): string => {
  if (typeof v === "string") return quoteJsonString(v);
  if (typeof v === "number")
    return Number.isFinite(v) ? String(v) : "!non-json";
  if (typeof v === "boolean") return v ? "true" : "false";
  if (v === null) return "null";
  return "!non-json";
};
export const canonicalJson = (v: S.Json): string => {
  if (isJsonArray(v)) {
    let out = "[";
    for (let i = 0; i < v.length; i += 1) {
      if (i > 0) out += ",";
      const item = v[i];
      out += item === undefined ? "!non-json" : canonicalJson(item);
    }
    return `${out}]`;
  }
  if (v === null || typeof v !== "object") return scalarText(v);
  const keys = Rec.keys<string, S.Json | undefined>(v);
  if (keys.length > 1) keys.sort();
  let out = "{";
  for (let i = 0; i < keys.length; i += 1) {
    if (i > 0) out += ",";
    const k = keys[i] ?? "";
    const x = v[k];
    out += `${quoteJsonString(k)}:${x === undefined ? "!non-json" : canonicalJson(x)}`;
  }
  return `${out}}`;
};
const optionalJson = (v: S.Json | undefined) =>
  v === undefined ? [] : [canonicalJson(v)];
const witnessHeader = {
  schemaVersion: L(WITNESS_VERSION),
  seamId: NE,
  property: NE,
};
const WitnessShape = U([
  St({
    ...witnessHeader,
    kind: L("counterexample"),
    input: S.Json,
    expected: Opt(S.Json),
    observed: Opt(S.Json),
    witnessDigest: H,
  }),
  St({
    ...witnessHeader,
    kind: L("trace"),
    initialState: S.Json,
    events: S.NonEmptyArray(S.Json),
    witnessDigest: H,
  }),
]);
type Unsealed<T> = T extends unknown
  ? Omit<T, "schemaVersion" | "witnessDigest" | "verdictDigest">
  : never;
export type WitnessEnvelopeInput = Unsealed<typeof WitnessShape.Type>;
const witnessEnvelopeDigest = (w: WitnessEnvelopeInput) =>
  digestOf(WITNESS_VERSION, [
    w.seamId,
    w.property,
    w.kind,
    ...(w.kind === "counterexample"
      ? [
          canonicalJson(w.input),
          optionalJson(w.expected),
          optionalJson(w.observed),
        ]
      : [canonicalJson(w.initialState), Arr.map(w.events, canonicalJson)]),
  ]);
export const WitnessEnvelope = WitnessShape.check(
  F(
    (w) =>
      w.witnessDigest === witnessEnvelopeDigest(w) || "witness digest mismatch"
  )
);
export type WitnessEnvelope = typeof WitnessEnvelope.Type;
export const makeWitnessEnvelope = (
  input: WitnessEnvelopeInput
): Result.Result<WitnessEnvelope, S.SchemaError> =>
  S.decodeResult(WitnessEnvelope)({
    ...input,
    schemaVersion: WITNESS_VERSION,
    witnessDigest: witnessEnvelopeDigest(input),
  });
const vh = { schemaVersion: L(VERDICT_VERSION) };
const sp = { baseSolidSpecHash: H, headSolidSpecHash: H };
const VerdictShape = U([
  St({
    ...vh,
    verdict: L("PASS_SEALED"),
    ...sp,
    manifestDigest: H,
    rung: AssuranceRung,
    requiredRung: AssuranceRung,
    verdictDigest: H,
  }),
  St({
    ...vh,
    verdict: Lit(["INFRA_ERROR", "VACUOUS_CHECK"]),
    reason: NE,
    verdictDigest: H,
  }),
  St({
    ...vh,
    verdict: L("IMPL_VIOLATION"),
    ...sp,
    counterexample: WitnessEnvelope,
    verdictDigest: H,
  }),
  St({
    ...vh,
    verdict: L("BOUNDARY_CHANGE"),
    ...sp,
    witnesses: A(WitnessEnvelope).check(
      S.isMinLength(1),
      S.isMaxLength(MAX_BOUNDARY_WITNESSES)
    ),
    verdictDigest: H,
  }),
]);
export type GateVerdictInput = Unsealed<typeof VerdictShape.Type>;
const byWitnessDigest = by((w: WitnessEnvelope) => w.witnessDigest);
const verdictParts = (v: GateVerdictInput): ReadonlyArray<S.Json> => {
  switch (v.verdict) {
    case "INFRA_ERROR":
    case "VACUOUS_CHECK":
      return [v.reason];
    case "PASS_SEALED":
      return [
        v.baseSolidSpecHash,
        v.headSolidSpecHash,
        v.manifestDigest,
        v.rung,
        v.requiredRung,
      ];
    case "IMPL_VIOLATION":
      return [
        v.baseSolidSpecHash,
        v.headSolidSpecHash,
        v.counterexample.witnessDigest,
      ];
    case "BOUNDARY_CHANGE":
      return [
        v.baseSolidSpecHash,
        v.headSolidSpecHash,
        Arr.map(v.witnesses, (w) => w.witnessDigest),
      ];
  }
};
const gateVerdictDigest = (v: GateVerdictInput) =>
  digestOf(VERDICT_VERSION, [v.verdict, ...verdictParts(v)]);
const verdictProblem = (v: GateVerdictInput): string | undefined => {
  switch (v.verdict) {
    case "INFRA_ERROR":
    case "VACUOUS_CHECK":
      return undefined;
    case "PASS_SEALED":
      if (v.baseSolidSpecHash !== v.headSolidSpecHash)
        return "PASS_SEALED requires an unchanged solid spec hash";
      return satisfiesRung(v.rung, v.requiredRung)
        ? undefined
        : "PASS_SEALED rung below required rung";
    case "IMPL_VIOLATION":
      return v.baseSolidSpecHash === v.headSolidSpecHash
        ? undefined
        : "IMPL_VIOLATION requires an unchanged solid spec hash";
    case "BOUNDARY_CHANGE":
      if (v.baseSolidSpecHash === v.headSolidSpecHash)
        return "BOUNDARY_CHANGE requires a changed solid spec hash";
      return strictlySorted(v.witnesses, byWitnessDigest)
        ? undefined
        : "non-canonical boundary witnesses";
  }
};
export const GateVerdict = VerdictShape.check(
  F(
    (v) =>
      verdictProblem(v) ??
      (v.verdictDigest === gateVerdictDigest(v) || "verdict digest mismatch")
  )
);
export type GateVerdict = typeof GateVerdict.Type;
export const makeGateVerdict = (
  input: GateVerdictInput
): Result.Result<GateVerdict, S.SchemaError> => {
  const body =
    input.verdict === "BOUNDARY_CHANGE" &&
    Arr.every(input.witnesses, S.is(WitnessEnvelope))
      ? {
          ...input,
          witnesses: Arr.dedupeWith(
            Arr.sort(input.witnesses, byWitnessDigest),
            (a: WitnessEnvelope, b: WitnessEnvelope) =>
              a.witnessDigest === b.witnessDigest
          ),
        }
      : input;
  return S.decodeResult(GateVerdict)({
    ...body,
    schemaVersion: VERDICT_VERSION,
    verdictDigest: gateVerdictDigest(body),
  });
};
export const gateExitCode = (v: GateVerdict): 0 | 1 | 2 | 3 =>
  GATE_EXIT_CODES[v.verdict];
export interface GateEvidence {
  readonly baseSolidSpecHash: H;
  readonly requiredRung: AssuranceRung;
  readonly manifest?: unknown;
  readonly infraError?: string;
  readonly counterexample?: WitnessEnvelope;
  readonly boundaryWitnesses?: ReadonlyArray<WitnessEnvelope>;
}
const infra = (reason: string): GateVerdict => {
  const body = {
    verdict: "INFRA_ERROR" as const,
    reason: S.is(NE)(reason) ? reason : "unspecified-infra-error",
  };
  return {
    ...body,
    schemaVersion: VERDICT_VERSION,
    verdictDigest: gateVerdictDigest(body),
  };
};
const orInfra = (
  r: Result.Result<GateVerdict, S.SchemaError>,
  reason: string
) => (Result.isSuccess(r) ? r.success : infra(reason));
export const decideGate = (e: GateEvidence): GateVerdict => {
  if (e.infraError !== undefined) return infra(e.infraError);
  if (!S.is(H)(e.baseSolidSpecHash) || !S.is(AssuranceRung)(e.requiredRung))
    return infra("invalid-gate-request");
  const decoded = S.decodeUnknownResult(AssuranceManifest)(e.manifest);
  if (Result.isFailure(decoded)) return infra("invalid-manifest");
  const manifest = decoded.success;
  const pair = {
    baseSolidSpecHash: e.baseSolidSpecHash,
    headSolidSpecHash: solidSpecHash(manifest),
  };
  const witnesses = e.boundaryWitnesses ?? [];
  if (!Arr.every(witnesses, S.is(WitnessEnvelope)))
    return infra("invalid-boundary-witness");
  if (pair.baseSolidSpecHash !== pair.headSolidSpecHash)
    return witnesses.length === 0
      ? infra("boundary-witnesses-required")
      : orInfra(
          makeGateVerdict({ verdict: "BOUNDARY_CHANGE", ...pair, witnesses }),
          "boundary-witness-budget-exceeded"
        );
  if (witnesses.length > 0) return infra("unexpected-boundary-witnesses");
  if (e.counterexample !== undefined)
    return !S.is(WitnessEnvelope)(e.counterexample)
      ? infra("invalid-counterexample")
      : orInfra(
          makeGateVerdict({
            verdict: "IMPL_VIOLATION",
            ...pair,
            counterexample: e.counterexample,
          }),
          "invalid-counterexample"
        );
  if (
    manifest.rung === undefined ||
    !satisfiesRung(manifest.rung, e.requiredRung)
  )
    return infra("rung-below-required");
  return orInfra(
    makeGateVerdict({
      verdict: "PASS_SEALED",
      ...pair,
      manifestDigest: manifest.manifestDigest,
      rung: manifest.rung,
      requiredRung: e.requiredRung,
    }),
    "invalid-pass-verdict"
  );
};
