import * as Arr from "effect/Array";
import * as Order from "effect/Order";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as S from "effect/Schema";

import { AssuranceManifest, solidSpecHash } from "./assurance.ts";
import { digestOf, strictlySorted } from "./internal.ts";
import { Sha256Digest } from "./merkle.ts";
import { AssuranceRung, satisfiesRung } from "./rung.ts";
import { WellFormedString as NE } from "./text.ts";

const St = S.Struct;
const WITNESS_VERSION = "seam-witness/1";
const VERDICT_VERSION = "seam-verdict/1";

export const MAX_BOUNDARY_WITNESSES = 5;
export const GATE_EXIT_CODES = {
  PASS_SEALED: 0,
  INFRA_ERROR: 1,
  IMPL_VIOLATION: 2,
  BOUNDARY_CHANGE: 3,
} as const;
export const GateVerdictKind = S.Literals([
  "PASS_SEALED",
  "INFRA_ERROR",
  "IMPL_VIOLATION",
  "BOUNDARY_CHANGE",
]);
export type GateVerdictKind = typeof GateVerdictKind.Type;

const isJsonArray = (value: S.Json): value is S.JsonArray => Arr.isArray(value);
const byKey = Order.mapInput(
  Order.String,
  (e: readonly [string, S.Json]) => e[0]
);

const encodeScalar = S.encodeResult(S.fromJsonString(S.Json));
const scalarText = (value: S.Json): string =>
  Result.getOrElse(encodeScalar(value), () => "!non-json");

export const canonicalJson = (value: S.Json): string => {
  if (isJsonArray(value))
    return `[${Arr.join(Arr.map(value, canonicalJson), ",")}]`;
  if (value === null || typeof value !== "object") return scalarText(value);
  const fields = Arr.map(
    Arr.sort(Rec.toEntries(value), byKey),
    ([k, v]) => `${scalarText(k)}:${canonicalJson(v)}`
  );
  return `{${Arr.join(fields, ",")}}`;
};

const optionalJson = (v: S.Json | undefined): ReadonlyArray<string> =>
  v === undefined ? [] : [canonicalJson(v)];

const witnessHeader = {
  schemaVersion: S.Literal(WITNESS_VERSION),
  seamId: NE,
  property: NE,
};
const CounterexampleWitness = St({
  ...witnessHeader,
  kind: S.Literal("counterexample"),
  input: S.Json,
  expected: S.optionalKey(S.Json),
  observed: S.optionalKey(S.Json),
  witnessDigest: Sha256Digest,
});
const TraceWitness = St({
  ...witnessHeader,
  kind: S.Literal("trace"),
  initialState: S.Json,
  events: S.NonEmptyArray(S.Json),
  witnessDigest: Sha256Digest,
});
const WitnessShape = S.Union([CounterexampleWitness, TraceWitness]);
type Unsealed<T> = T extends unknown
  ? Omit<T, "schemaVersion" | "witnessDigest" | "verdictDigest">
  : never;
export type WitnessEnvelopeInput = Unsealed<typeof WitnessShape.Type>;

export const witnessEnvelopeDigest = (w: WitnessEnvelopeInput): Sha256Digest =>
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
  S.makeFilter(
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

const verdictHeader = { schemaVersion: S.Literal(VERDICT_VERSION) };
const specPair = {
  baseSolidSpecHash: Sha256Digest,
  headSolidSpecHash: Sha256Digest,
};
const PassSealed = St({
  ...verdictHeader,
  verdict: S.Literal("PASS_SEALED"),
  ...specPair,
  manifestDigest: Sha256Digest,
  rung: AssuranceRung,
  requiredRung: AssuranceRung,
  verdictDigest: Sha256Digest,
});
const InfraError = St({
  ...verdictHeader,
  verdict: S.Literal("INFRA_ERROR"),
  reason: NE,
  verdictDigest: Sha256Digest,
});
const ImplViolation = St({
  ...verdictHeader,
  verdict: S.Literal("IMPL_VIOLATION"),
  ...specPair,
  counterexample: WitnessEnvelope,
  verdictDigest: Sha256Digest,
});
const BoundaryChange = St({
  ...verdictHeader,
  verdict: S.Literal("BOUNDARY_CHANGE"),
  ...specPair,
  witnesses: S.Array(WitnessEnvelope).check(
    S.isMinLength(1),
    S.isMaxLength(MAX_BOUNDARY_WITNESSES)
  ),
  verdictDigest: Sha256Digest,
});
const VerdictShape = S.Union([
  PassSealed,
  InfraError,
  ImplViolation,
  BoundaryChange,
]);
export type GateVerdictInput = Unsealed<typeof VerdictShape.Type>;

const byWitnessDigest = Order.mapInput(
  Order.String,
  (w: WitnessEnvelope) => w.witnessDigest
);

const verdictParts = (v: GateVerdictInput): ReadonlyArray<S.Json> => {
  switch (v.verdict) {
    case "INFRA_ERROR":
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

export const gateVerdictDigest = (v: GateVerdictInput): Sha256Digest =>
  digestOf(VERDICT_VERSION, [v.verdict, ...verdictParts(v)]);

const verdictProblem = (v: GateVerdictInput): string | undefined => {
  switch (v.verdict) {
    case "INFRA_ERROR":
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
  S.makeFilter(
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
  readonly baseSolidSpecHash: Sha256Digest;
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
): GateVerdict => (Result.isSuccess(r) ? r.success : infra(reason));

export const decideGate = (e: GateEvidence): GateVerdict => {
  if (e.infraError !== undefined) return infra(e.infraError);
  if (
    !S.is(Sha256Digest)(e.baseSolidSpecHash) ||
    !S.is(AssuranceRung)(e.requiredRung)
  )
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
  if (pair.baseSolidSpecHash !== pair.headSolidSpecHash) {
    if (witnesses.length === 0) return infra("boundary-witnesses-required");
    return orInfra(
      makeGateVerdict({ verdict: "BOUNDARY_CHANGE", ...pair, witnesses }),
      "boundary-witness-budget-exceeded"
    );
  }
  if (witnesses.length > 0) return infra("unexpected-boundary-witnesses");
  if (e.counterexample !== undefined) {
    if (!S.is(WitnessEnvelope)(e.counterexample))
      return infra("invalid-counterexample");
    return orInfra(
      makeGateVerdict({
        verdict: "IMPL_VIOLATION",
        ...pair,
        counterexample: e.counterexample,
      }),
      "invalid-counterexample"
    );
  }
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
