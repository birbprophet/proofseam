import * as Arr from "effect/Array";
import * as Option from "effect/Option";
import * as Order from "effect/Order";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { canonicalJson, STANDARD_KERNEL_AXIOMS } from "./receipt.ts";
import {
  isNonBlankWellFormed,
  isPlainRecord,
  NonBlankWellFormedString as NB,
} from "./seam-value.ts";
import { isConfinedPath } from "./source-glob.ts";
import { parseStrictJson } from "./strict-json.ts";
import {
  decodeStrict,
  digestOf,
  Sha256Digest as H,
  kit,
  Nat,
  sha256Digest,
} from "./text.ts";

export const HOST_PREMISE_WITNESS_SCHEMA_VERSION =
  "host-premise-witness-seam/1" as const;

export const MAX_HOST_PREMISE_SYMBOL_LENGTH = 512;
export const MAX_HOST_PREMISE_SOURCE_PATH_LENGTH = 1024;
export const MAX_HOST_PREMISE_SOURCE_CHARS = 1_048_576;
export const MAX_HOST_PREMISE_RAW_ITEMS = 256;
export const MAX_HOST_PREMISE_SOURCES = 64;
export const MAX_HOST_PREMISE_DECIMAL_CHARS = 128;
export const MAX_HOST_PREMISE_JSON_DEPTH = 32;

const ZERO_SHA256: H = `sha256:${Str.repeat(64)("0")}`;
const FORBIDDEN_KEYS: ReadonlySet<string> = new Set([
  "__proto__",
  "constructor",
  "prototype",
]);
const STANDARD_AXIOM_SET: ReadonlySet<string> = new Set(STANDARD_KERNEL_AXIOMS);
const DECIMAL_RE = /^(-?)(0|[1-9]\d*)(?:\.(\d+))?$/u;
const RATIONAL_RE = /^(-?)(0|[1-9]\d*)\/([1-9]\d*)$/u;
const PATH_PART = /^(?!\.{1,2}$)[A-Za-z0-9_@.+-]+$/u;
const VIEW_EXPR_RE =
  /(?<![A-Za-z0-9_'])view\s+([A-Za-z_][A-Za-z0-9_']*)\s+(after|before)(?![A-Za-z0-9_'])/gu;
const IDENT_CHAR_RE = /^[A-Za-z0-9_'.]$/u;

interface ExactRational {
  readonly num: bigint;
  readonly den: bigint;
}

const absBigInt = (n: bigint): bigint => (n < 0n ? -n : n);

const gcdBigInt = (a: bigint, b: bigint): bigint => {
  let x = absBigInt(a);
  let y = absBigInt(b);
  while (y !== 0n) {
    const r = x % y;
    x = y;
    y = r;
  }
  return x === 0n ? 1n : x;
};

const reduceRational = (num: bigint, den: bigint): ExactRational => {
  if (den === 0n) return { num: 0n, den: 1n };
  if (num === 0n) return { num: 0n, den: 1n };
  const sign = den < 0n ? -1n : 1n;
  const n = num * sign;
  const d = den * sign;
  const g = gcdBigInt(n, d);
  return { num: n / g, den: d / g };
};

const pow10 = (exp: number): bigint => {
  let out = 1n;
  for (let i = 0; i < exp; i += 1) out *= 10n;
  return out;
};

const parseExactRational = (raw: string): ExactRational | null => {
  if (
    typeof raw !== "string" ||
    raw.length === 0 ||
    raw.length > MAX_HOST_PREMISE_DECIMAL_CHARS
  )
    return null;
  const dec = DECIMAL_RE.exec(raw);
  if (dec !== null) {
    const sign = dec[1] === "-" ? -1n : 1n;
    const whole = dec[2] ?? "0";
    const frac = dec[3] ?? "";
    const magnitude = BigInt(`${whole}${frac}`);
    if (magnitude === 0n && sign < 0n) return null;
    return reduceRational(sign * magnitude, pow10(frac.length));
  }
  const rat = RATIONAL_RE.exec(raw);
  if (rat !== null) {
    const sign = rat[1] === "-" ? -1n : 1n;
    const num = BigInt(rat[2] ?? "0");
    const den = BigInt(rat[3] ?? "1");
    if (den === 0n) return null;
    if (num === 0n && sign < 0n) return null;
    return reduceRational(sign * num, den);
  }
  return null;
};

const compareRationals = (a: ExactRational, b: ExactRational): number => {
  const lhs = a.num * b.den;
  const rhs = b.num * a.den;
  if (lhs < rhs) return -1;
  if (lhs > rhs) return 1;
  return 0;
};

const canonicalRationalKey = (r: ExactRational): string =>
  `${String(r.num)}/${String(r.den)}`;

const { Struct: St, Array: A, Literal: L, Literals: Lit, Union: U } = S;
const { optionalKey: Opt, Boolean: B } = S;

const StrictNat = Nat.check(
  S.makeFilter((n: number) => !Object.is(n, -0) || "count cannot be -0")
);

export const HostExactNumber = NB.check(
  S.makeFilter(
    (s: string) =>
      parseExactRational(s) !== null ||
      "value must be a canonical exact decimal or rational string"
  )
);
export type HostExactNumber = typeof HostExactNumber.Type;

export const HostPremiseSymbol = NB.check(
  S.makeFilter(
    (s: string) =>
      s.length <= MAX_HOST_PREMISE_SYMBOL_LENGTH ||
      `symbol length must not exceed ${String(MAX_HOST_PREMISE_SYMBOL_LENGTH)} characters`
  )
);
export type HostPremiseSymbol = typeof HostPremiseSymbol.Type;

export const HostPremiseRepoPath = NB.check(
  S.makeFilter((p: string) => {
    if (p.length > MAX_HOST_PREMISE_SOURCE_PATH_LENGTH)
      return `path length must not exceed ${String(MAX_HOST_PREMISE_SOURCE_PATH_LENGTH)} characters`;
    return (
      (isConfinedPath(p) &&
        Arr.every(Str.split("/")(p), (part) => PATH_PART.test(part))) ||
      "path must be a normalized repo-relative file"
    );
  })
);
export type HostPremiseRepoPath = typeof HostPremiseRepoPath.Type;

export const HostParameterValue = U([
  St({ kind: L("number"), value: HostExactNumber }),
  St({ kind: L("string"), value: NB }),
  St({ kind: L("boolean"), value: B }),
]);
export type HostParameterValue = typeof HostParameterValue.Type;

export const HostPremiseConstraint = U([
  St({ kind: L("eq"), expected: HostParameterValue }),
  St({ kind: L("gte"), bound: HostExactNumber }),
  St({ kind: L("gt"), bound: HostExactNumber }),
  St({ kind: L("lte"), bound: HostExactNumber }),
  St({ kind: L("lt"), bound: HostExactNumber }),
  St({
    kind: L("range"),
    min: HostExactNumber,
    max: HostExactNumber,
    minInclusive: B,
    maxInclusive: B,
  }),
  St({ kind: L("one-of"), values: S.NonEmptyArray(HostParameterValue) }),
]);
export type HostPremiseConstraint = typeof HostPremiseConstraint.Type;

export const HostParameterFixture = St({
  fixtureId: NB,
  parameter: NB,
  cluster: NB,
  slotOrBlock: StrictNat,
  snapshotHash: H,
  recordedValue: HostParameterValue,
  sourceUrl: Opt(NB),
  maxAgeSlots: Opt(StrictNat),
});
export type HostParameterFixture = typeof HostParameterFixture.Type;

export const HostPremiseDeclaration = St({
  premiseId: NB,
  parameter: NB,
  constraint: HostPremiseConstraint,
  assumedExpression: NB,
  witnessFixtureId: Opt(NB),
});
export type HostPremiseDeclaration = typeof HostPremiseDeclaration.Type;

export const CompletenessPremiseDeclaration = St({
  premiseId: NB,
  predicate: NB,
  topLevelInvariant: NB,
  dischargingTheorem: Opt(NB),
});
export type CompletenessPremiseDeclaration =
  typeof CompletenessPremiseDeclaration.Type;

export const DischargingTheoremRecord = St({
  theorem: HostPremiseSymbol,
  premise: NB,
  conclusion: NB,
  verified: B,
  usesSorry: B,
  axioms: A(NB),
  dependsOn: Opt(A(HostPremiseSymbol)),
  sourcePath: Opt(HostPremiseRepoPath),
});
export type DischargingTheoremRecord = typeof DischargingTheoremRecord.Type;

export const HostStateRole = Lit(["lowered", "abstract", "pre-state"]);
export type HostStateRole = typeof HostStateRole.Type;

export const HostObservationPhase = Lit(["after", "before", "dropped"]);
export type HostObservationPhase = typeof HostObservationPhase.Type;

export const RefinementObservationSpec = St({
  stateRole: HostStateRole,
  stateVar: NB,
  phase: HostObservationPhase,
  expression: NB,
});
export type RefinementObservationSpec = typeof RefinementObservationSpec.Type;

export const RefinementTargetSpec = St({
  expectedLoweredVar: NB,
  abstractVar: NB,
  observedLhs: Opt(RefinementObservationSpec),
  observedRhs: Opt(RefinementObservationSpec),
  conclusionSignature: NB,
});
export type RefinementTargetSpec = typeof RefinementTargetSpec.Type;

export const RefinementTheoremEntry = St({
  theorem: HostPremiseSymbol,
  sourcePath: Opt(HostPremiseRepoPath),
  hostPremises: A(HostPremiseDeclaration),
  assumedHostConstants: Opt(A(NB)),
  completenessPremises: A(CompletenessPremiseDeclaration),
  target: Opt(RefinementTargetSpec),
});
export type RefinementTheoremEntry = typeof RefinementTheoremEntry.Type;

export const HostPremiseWitnessInput = St({
  schemaVersion: L(HOST_PREMISE_WITNESS_SCHEMA_VERSION),
  seamId: NB,
  referenceSlot: Opt(StrictNat),
  maxFixtureAgeSlots: Opt(StrictNat),
  fixtures: A(HostParameterFixture),
  theoremCatalog: A(DischargingTheoremRecord),
  theorems: A(RefinementTheoremEntry),
});
export type HostPremiseWitnessInput = typeof HostPremiseWitnessInput.Type;

export interface HostPremiseWitnessSource {
  readonly path: string;
  readonly content: string | null;
}

export const HostPremiseWitnessViolationCode = Lit([
  "invalid-input",
  "empty-theorems",
  "empty-fixtures",
  "empty-theorem-catalog",
  "duplicate-fixture",
  "duplicate-theorem",
  "duplicate-host-premise",
  "duplicate-completeness-premise",
  "malformed-constraint",
  "host-fixture-unhashed",
  "host-fixture-stale",
  "host-premise-missing-witness",
  "host-premise-parameter-mismatch",
  "host-premise-type-mismatch",
  "host-premise-unsatisfied",
  "host-constant-unwitnessed",
  "completeness-discharge-missing",
  "completeness-discharge-unverified",
  "completeness-discharge-sorry",
  "completeness-discharge-axiom",
  "completeness-discharge-premise-mismatch",
  "completeness-discharge-conclusion-mismatch",
  "completeness-discharge-circular",
  "refinement-target-missing",
  "refinement-target-weakened",
  "refinement-target-dropped-post-state",
  "refinement-target-tautological",
  "refinement-target-signature-mismatch",
  "unresolved-source",
  "unwired-theorem-symbol",
]);
export type HostPremiseWitnessViolationCode =
  typeof HostPremiseWitnessViolationCode.Type;

export const HostPremiseWitnessFinding = St({
  code: HostPremiseWitnessViolationCode,
  theorem: NB,
  subject: NB,
  message: NB,
});
export type HostPremiseWitnessFinding = typeof HostPremiseWitnessFinding.Type;

export const HostPremiseWitnessTotals = St({
  theorems: StrictNat,
  hostPremises: StrictNat,
  witnessedHostPremises: StrictNat,
  completenessPremises: StrictNat,
  dischargedCompletenessPremises: StrictNat,
  targetsChecked: StrictNat,
  targetsIntact: StrictNat,
});
export type HostPremiseWitnessTotals = typeof HostPremiseWitnessTotals.Type;

export const HostPremiseWitnessVerdict = St({
  schemaVersion: L(HOST_PREMISE_WITNESS_SCHEMA_VERSION),
  seamId: NB,
  accepted: B,
  inputDigest: S.NullOr(H),
  sourcesDigest: S.NullOr(H),
  checkedTheorems: A(NB),
  checkedFixtures: A(NB),
  checkedCatalogTheorems: A(NB),
  totals: HostPremiseWitnessTotals,
  violations: A(HostPremiseWitnessFinding),
  verdictDigest: H,
}).check(
  S.makeFilter((v) =>
    v.accepted === (v.violations.length === 0)
      ? undefined
      : "accepted iff zero violations"
  )
);
export type HostPremiseWitnessVerdict = typeof HostPremiseWitnessVerdict.Type;

const checkRawValueGuard = (
  value: unknown,
  depth: number,
  pathLabel: string
): string | null => {
  if (depth > MAX_HOST_PREMISE_JSON_DEPTH)
    return `nesting depth exceeds ${String(MAX_HOST_PREMISE_JSON_DEPTH)} at ${pathLabel}`;
  if (Arr.isArray(value)) {
    if (value.length > MAX_HOST_PREMISE_RAW_ITEMS)
      return `array length ${String(value.length)} exceeds cap ${String(MAX_HOST_PREMISE_RAW_ITEMS)} at ${pathLabel}`;
    for (let i = 0; i < value.length; i += 1) {
      const err = checkRawValueGuard(
        value[i],
        depth + 1,
        `${pathLabel}[${String(i)}]`
      );
      if (err !== null) return err;
    }
    return null;
  }
  if (typeof value === "object" && value !== null) {
    if (!isPlainRecord(value)) return `non-plain object at ${pathLabel}`;
    const keys = Object.getOwnPropertyNames(value);
    for (const key of keys) {
      if (FORBIDDEN_KEYS.has(key))
        return `forbidden prototype-pollution key "${key}" at ${pathLabel}`;
      const err = checkRawValueGuard(
        value[key],
        depth + 1,
        `${pathLabel}.${key}`
      );
      if (err !== null) return err;
    }
    return null;
  }
  if (
    typeof value === "number" &&
    (!Number.isFinite(value) || Object.is(value, -0))
  )
    return `non-exact or non-finite number at ${pathLabel}`;
  return null;
};

const checkRawSourcesBounds = (
  sources: ReadonlyArray<HostPremiseWitnessSource>
): string | null => {
  if (!Arr.isArray(sources)) return "Sources must be an array";
  if (sources.length > MAX_HOST_PREMISE_SOURCES)
    return `Sources count ${String(sources.length)} exceeds cap ${String(MAX_HOST_PREMISE_SOURCES)}`;
  for (let i = 0; i < sources.length; i += 1) {
    const s: unknown = sources[i];
    if (!isPlainRecord(s)) return `Source entry ${String(i)} must be an object`;
    if (typeof s["path"] !== "string")
      return `Source entry ${String(i)} path must be a string`;
    if (s["path"].length > MAX_HOST_PREMISE_SOURCE_PATH_LENGTH)
      return `Source entry ${String(i)} path exceeds cap ${String(MAX_HOST_PREMISE_SOURCE_PATH_LENGTH)}`;
    if (s["content"] !== null && typeof s["content"] !== "string")
      return `Source entry ${String(i)} content must be a string or null`;
    if (
      typeof s["content"] === "string" &&
      s["content"].length > MAX_HOST_PREMISE_SOURCE_CHARS
    )
      return `Source entry ${String(i)} content exceeds cap ${String(MAX_HOST_PREMISE_SOURCE_CHARS)}`;
  }
  return null;
};

export const decodeHostPremiseWitnessInput = decodeStrict(
  HostPremiseWitnessInput
);

export const decodeHostPremiseWitnessInputJson = (
  raw: string
): Result.Result<HostPremiseWitnessInput, string> => {
  const parsed = parseStrictJson(raw);
  if (Result.isFailure(parsed)) return Result.fail(parsed.failure.message);
  const guardErr = checkRawValueGuard(parsed.success, 0, "$");
  if (guardErr !== null)
    return Result.fail(`Invalid host-premise-witness input: ${guardErr}`);
  return Result.mapError(
    decodeHostPremiseWitnessInput(parsed.success),
    (e) => `Invalid host-premise-witness input: ${e.message}`
  );
};

const sortStrings = (xs: ReadonlyArray<string>): ReadonlyArray<string> =>
  Arr.sort(xs, Order.String);

const canonicalValue = (v: HostParameterValue) => {
  if (v.kind === "number") {
    const r = parseExactRational(v.value);
    return {
      kind: "number" as const,
      value: r === null ? v.value : canonicalRationalKey(r),
    };
  }
  return { kind: v.kind, value: v.value };
};

const canonicalConstraint = (c: HostPremiseConstraint) => {
  switch (c.kind) {
    case "eq":
      return { kind: c.kind, expected: canonicalValue(c.expected) };
    case "gte":
    case "gt":
    case "lte":
    case "lt": {
      const r = parseExactRational(c.bound);
      return {
        kind: c.kind,
        bound: r === null ? c.bound : canonicalRationalKey(r),
      };
    }
    case "range": {
      const minR = parseExactRational(c.min);
      const maxR = parseExactRational(c.max);
      return {
        kind: c.kind,
        min: minR === null ? c.min : canonicalRationalKey(minR),
        max: maxR === null ? c.max : canonicalRationalKey(maxR),
        minInclusive: c.minInclusive,
        maxInclusive: c.maxInclusive,
      };
    }
    case "one-of":
      return {
        kind: c.kind,
        values: kit.sortBy(Arr.map(c.values, canonicalValue), (v) =>
          canonicalJson(v)
        ),
      };
  }
};

const canonicalFixture = (f: HostParameterFixture) => ({
  fixtureId: f.fixtureId,
  parameter: f.parameter,
  cluster: f.cluster,
  slotOrBlock: f.slotOrBlock,
  snapshotHash: f.snapshotHash,
  recordedValue: canonicalValue(f.recordedValue),
  ...(f.sourceUrl === undefined ? {} : { sourceUrl: f.sourceUrl }),
  ...(f.maxAgeSlots === undefined ? {} : { maxAgeSlots: f.maxAgeSlots }),
});

const canonicalFixtureKey = (f: HostParameterFixture): string =>
  canonicalJson([f.fixtureId, canonicalJson(canonicalFixture(f))]);

const canonicalHostPremise = (p: HostPremiseDeclaration) => ({
  premiseId: p.premiseId,
  parameter: p.parameter,
  constraint: canonicalConstraint(p.constraint),
  assumedExpression: p.assumedExpression,
  ...(p.witnessFixtureId === undefined
    ? {}
    : { witnessFixtureId: p.witnessFixtureId }),
});

const canonicalHostPremiseKey = (p: HostPremiseDeclaration): string =>
  canonicalJson([p.premiseId, canonicalJson(canonicalHostPremise(p))]);

const canonicalCompleteness = (p: CompletenessPremiseDeclaration) => ({
  premiseId: p.premiseId,
  predicate: p.predicate,
  topLevelInvariant: p.topLevelInvariant,
  ...(p.dischargingTheorem === undefined
    ? {}
    : { dischargingTheorem: p.dischargingTheorem }),
});

const canonicalCompletenessKey = (p: CompletenessPremiseDeclaration): string =>
  canonicalJson([p.premiseId, canonicalJson(canonicalCompleteness(p))]);

const canonicalCatalogEntry = (e: DischargingTheoremRecord) => ({
  theorem: e.theorem,
  premise: e.premise,
  conclusion: e.conclusion,
  verified: e.verified,
  usesSorry: e.usesSorry,
  axioms: sortStrings(Arr.dedupe(e.axioms)),
  ...(e.dependsOn === undefined
    ? {}
    : { dependsOn: sortStrings(Arr.dedupe(e.dependsOn)) }),
  ...(e.sourcePath === undefined ? {} : { sourcePath: e.sourcePath }),
});

const canonicalCatalogKey = (e: DischargingTheoremRecord): string =>
  canonicalJson([e.theorem, canonicalJson(canonicalCatalogEntry(e))]);

const canonicalObservation = (o: RefinementObservationSpec) => ({
  stateRole: o.stateRole,
  stateVar: o.stateVar,
  phase: o.phase,
  expression: o.expression,
});

const canonicalTarget = (t: RefinementTargetSpec) => ({
  expectedLoweredVar: t.expectedLoweredVar,
  abstractVar: t.abstractVar,
  ...(t.observedLhs === undefined
    ? {}
    : { observedLhs: canonicalObservation(t.observedLhs) }),
  ...(t.observedRhs === undefined
    ? {}
    : { observedRhs: canonicalObservation(t.observedRhs) }),
  conclusionSignature: t.conclusionSignature,
});

const canonicalTheorem = (t: RefinementTheoremEntry) => ({
  theorem: t.theorem,
  ...(t.sourcePath === undefined ? {} : { sourcePath: t.sourcePath }),
  hostPremises: kit.sortBy(Arr.map(t.hostPremises, canonicalHostPremise), (p) =>
    canonicalJson([p.premiseId, canonicalJson(p)])
  ),
  ...(t.assumedHostConstants === undefined
    ? {}
    : {
        assumedHostConstants: sortStrings(Arr.dedupe(t.assumedHostConstants)),
      }),
  completenessPremises: kit.sortBy(
    Arr.map(t.completenessPremises, canonicalCompleteness),
    (p) => canonicalJson([p.premiseId, canonicalJson(p)])
  ),
  ...(t.target === undefined ? {} : { target: canonicalTarget(t.target) }),
});

const canonicalTheoremKey = (t: RefinementTheoremEntry): string =>
  canonicalJson([t.theorem, canonicalJson(canonicalTheorem(t))]);

export const computeHostPremiseWitnessInputDigest = (
  input: HostPremiseWitnessInput
): H =>
  digestOf("host-premise-witness-input/1", [
    canonicalJson({
      schemaVersion: input.schemaVersion,
      seamId: input.seamId,
      ...(input.referenceSlot === undefined
        ? {}
        : { referenceSlot: input.referenceSlot }),
      ...(input.maxFixtureAgeSlots === undefined
        ? {}
        : { maxFixtureAgeSlots: input.maxFixtureAgeSlots }),
      fixtures: kit.sortBy(Arr.map(input.fixtures, canonicalFixture), (f) =>
        canonicalJson([f.fixtureId, canonicalJson(f)])
      ),
      theoremCatalog: kit.sortBy(
        Arr.map(input.theoremCatalog, canonicalCatalogEntry),
        (c) => canonicalJson([c.theorem, canonicalJson(c)])
      ),
      theorems: kit.sortBy(Arr.map(input.theorems, canonicalTheorem), (t) =>
        canonicalJson([t.theorem, canonicalJson(t)])
      ),
    }),
  ]);

const digestSourceContent = (content: string): H => {
  if (content.isWellFormed()) return sha256Digest(content);
  const units: Array<number> = [];
  for (let idx = 0; idx < content.length; idx += 1) {
    units.push(Option.getOrElse(Str.charCodeAt(idx)(content), () => -1));
  }
  return digestOf("host-premise-witness-malformed-utf16/1", units);
};

export const computeHostPremiseWitnessSourcesDigest = (
  sources: ReadonlyArray<HostPremiseWitnessSource>
): H =>
  digestOf(
    "host-premise-witness-sources/1",
    Arr.map(
      kit.sortBy(sources, (s) =>
        canonicalJson([
          s.path,
          s.content === null ? null : digestSourceContent(s.content),
        ])
      ),
      (s) => [
        s.path,
        s.content === null ? null : digestSourceContent(s.content),
      ]
    )
  );

export const hostPremiseWitnessSourcePaths = (
  input: HostPremiseWitnessInput
): ReadonlyArray<string> =>
  sortStrings(
    Arr.dedupe([
      ...Arr.flatMap(input.theorems, (t) =>
        t.sourcePath === undefined ? [] : [t.sourcePath]
      ),
      ...Arr.flatMap(input.theoremCatalog, (c) =>
        c.sourcePath === undefined ? [] : [c.sourcePath]
      ),
    ])
  );

const EMPTY_TOTALS: HostPremiseWitnessTotals = {
  theorems: 0,
  hostPremises: 0,
  witnessedHostPremises: 0,
  completenessPremises: 0,
  dischargedCompletenessPremises: 0,
  targetsChecked: 0,
  targetsIntact: 0,
};

const findingSortKey = (f: HostPremiseWitnessFinding): string =>
  canonicalJson([f.code, f.theorem, f.subject, f.message]);

const buildVerdict = (body: {
  readonly seamId: string;
  readonly inputDigest: H | null;
  readonly sourcesDigest: H | null;
  readonly checkedTheorems: ReadonlyArray<string>;
  readonly checkedFixtures: ReadonlyArray<string>;
  readonly checkedCatalogTheorems: ReadonlyArray<string>;
  readonly totals: HostPremiseWitnessTotals;
  readonly violations: ReadonlyArray<HostPremiseWitnessFinding>;
}): HostPremiseWitnessVerdict => {
  const seamId = isNonBlankWellFormed(body.seamId) ? body.seamId : "<input>";
  const checkedTheorems = sortStrings(Arr.dedupe(body.checkedTheorems));
  const checkedFixtures = sortStrings(Arr.dedupe(body.checkedFixtures));
  const checkedCatalogTheorems = sortStrings(
    Arr.dedupe(body.checkedCatalogTheorems)
  );
  const violations = kit.sortBy(body.violations, findingSortKey);
  const sealed = {
    schemaVersion: HOST_PREMISE_WITNESS_SCHEMA_VERSION,
    seamId,
    accepted: violations.length === 0,
    inputDigest: body.inputDigest,
    sourcesDigest: body.sourcesDigest,
    checkedTheorems,
    checkedFixtures,
    checkedCatalogTheorems,
    totals: body.totals,
    violations,
  };
  return {
    ...sealed,
    verdictDigest: digestOf("host-premise-witness-verdict/1", [
      canonicalJson({
        ...sealed,
        totals: { ...sealed.totals },
        violations: Arr.map(violations, (v) => ({ ...v })),
      }),
    ]),
  };
};

const refuseWithSeamId = (
  message: string,
  seamId: string
): HostPremiseWitnessVerdict =>
  buildVerdict({
    seamId,
    inputDigest: null,
    sourcesDigest: null,
    checkedTheorems: [],
    checkedFixtures: [],
    checkedCatalogTheorems: [],
    totals: EMPTY_TOTALS,
    violations: [
      {
        code: "invalid-input",
        theorem: "<input>",
        subject: "<input>",
        message: isNonBlankWellFormed(message)
          ? message
          : "Host premise witness input was refused",
      },
    ],
  });

export const refuseHostPremiseWitness = (
  message: string
): HostPremiseWitnessVerdict => refuseWithSeamId(message, "<input>");

const hostValuesEqual = (
  a: HostParameterValue,
  b: HostParameterValue
): boolean => {
  if (a.kind !== b.kind) return false;
  if (a.kind === "number" && b.kind === "number") {
    const ar = parseExactRational(a.value);
    const br = parseExactRational(b.value);
    return ar !== null && br !== null && compareRationals(ar, br) === 0;
  }
  return a.value === b.value;
};

const valueCanonicalKey = (v: HostParameterValue): string =>
  canonicalJson(canonicalValue(v));

const checkConstraintWellFormed = (c: HostPremiseConstraint): string | null => {
  if (c.kind === "range") {
    const minR = parseExactRational(c.min);
    const maxR = parseExactRational(c.max);
    if (minR === null || maxR === null)
      return "Range constraint bounds must be exact decimal or rational strings";
    const cmp = compareRationals(minR, maxR);
    if (cmp > 0)
      return `Range constraint lower bound ${c.min} exceeds upper bound ${c.max}`;
    if (cmp === 0 && (!c.minInclusive || !c.maxInclusive))
      return `Degenerate range constraint [${c.min}, ${c.max}] must be inclusive on both ends`;
    return null;
  }
  if (c.kind === "one-of") {
    if (!kit.uniqueBy(c.values, valueCanonicalKey))
      return "one-of constraint contains duplicate values";
    return null;
  }
  return null;
};

type ConstraintEvalOutcome =
  | { readonly _tag: "satisfied" }
  | { readonly _tag: "type-mismatch"; readonly message: string }
  | { readonly _tag: "unsatisfied"; readonly message: string };

const evaluateConstraint = (
  constraint: HostPremiseConstraint,
  recorded: HostParameterValue
): ConstraintEvalOutcome => {
  switch (constraint.kind) {
    case "eq":
      if (recorded.kind !== constraint.expected.kind)
        return {
          _tag: "type-mismatch",
          message: `Fixture kind ${recorded.kind} does not match expected kind ${constraint.expected.kind}`,
        };
      return hostValuesEqual(recorded, constraint.expected)
        ? { _tag: "satisfied" }
        : {
            _tag: "unsatisfied",
            message: `Recorded value ${String(recorded.value)} does not equal expected ${String(constraint.expected.value)}`,
          };
    case "gte":
    case "gt":
    case "lte":
    case "lt": {
      if (recorded.kind !== "number")
        return {
          _tag: "type-mismatch",
          message: `Numeric constraint ${constraint.kind} requires numeric fixture value, got ${recorded.kind}`,
        };
      const val = parseExactRational(recorded.value);
      const bound = parseExactRational(constraint.bound);
      if (val === null || bound === null)
        return {
          _tag: "unsatisfied",
          message: "Unable to parse exact rational value",
        };
      const cmp = compareRationals(val, bound);
      let ok = false;
      if (constraint.kind === "gte") ok = cmp >= 0;
      else if (constraint.kind === "gt") ok = cmp > 0;
      else if (constraint.kind === "lte") ok = cmp <= 0;
      else ok = cmp < 0;
      return ok
        ? { _tag: "satisfied" }
        : {
            _tag: "unsatisfied",
            message: `Recorded value ${recorded.value} fails constraint ${constraint.kind} ${constraint.bound}`,
          };
    }
    case "range": {
      if (recorded.kind !== "number")
        return {
          _tag: "type-mismatch",
          message: `Range constraint requires numeric fixture value, got ${recorded.kind}`,
        };
      const val = parseExactRational(recorded.value);
      const minR = parseExactRational(constraint.min);
      const maxR = parseExactRational(constraint.max);
      if (val === null || minR === null || maxR === null)
        return {
          _tag: "unsatisfied",
          message: "Unable to parse exact rational range value",
        };
      const cmpMin = compareRationals(val, minR);
      const cmpMax = compareRationals(val, maxR);
      const okMin = constraint.minInclusive ? cmpMin >= 0 : cmpMin > 0;
      const okMax = constraint.maxInclusive ? cmpMax <= 0 : cmpMax < 0;
      return okMin && okMax
        ? { _tag: "satisfied" }
        : {
            _tag: "unsatisfied",
            message: `Recorded value ${recorded.value} falls outside range ${constraint.minInclusive ? "[" : "("}${constraint.min}, ${constraint.max}${constraint.maxInclusive ? "]" : ")"}`,
          };
    }
    case "one-of": {
      const hasKind = Arr.some(
        constraint.values,
        (candidate) => candidate.kind === recorded.kind
      );
      if (!hasKind)
        return {
          _tag: "type-mismatch",
          message: `Fixture kind ${recorded.kind} does not match any allowed one-of value kind`,
        };
      return Arr.some(constraint.values, (candidate) =>
        hostValuesEqual(candidate, recorded)
      )
        ? { _tag: "satisfied" }
        : {
            _tag: "unsatisfied",
            message: `Recorded value ${String(recorded.value)} is not in allowed one-of set`,
          };
    }
  }
};

const hasCircularDependency = (
  startTheorem: string,
  refinementTheorem: string,
  catalogMap: ReadonlyMap<string, DischargingTheoremRecord>
): boolean => {
  if (startTheorem === refinementTheorem) return true;
  const visited = new Set<string>();
  const active = new Set<string>();
  const stack: Array<{ readonly name: string; readonly exit: boolean }> = [
    { name: startTheorem, exit: false },
  ];
  while (stack.length > 0) {
    const frame = stack.pop();
    if (frame === undefined) break;
    if (frame.exit) {
      active.delete(frame.name);
      visited.add(frame.name);
      continue;
    }
    if (frame.name === refinementTheorem) return true;
    if (active.has(frame.name)) return true;
    if (visited.has(frame.name)) continue;
    active.add(frame.name);
    stack.push({ name: frame.name, exit: true });
    const entry = catalogMap.get(frame.name);
    const deps = entry?.dependsOn;
    if (deps !== undefined) {
      for (const dep of deps) {
        if (dep === refinementTheorem || active.has(dep)) return true;
        if (!visited.has(dep)) stack.push({ name: dep, exit: false });
      }
    }
  }
  return false;
};

const normalizeWs = (s: string): string =>
  Str.trim(Str.replace(/\s+/gu, " ")(s));

const containsNormalizedExpr = (haystack: string, needle: string): boolean => {
  const h = normalizeWs(haystack);
  const n = normalizeWs(needle);
  if (n.length === 0) return false;
  let from = 0;
  while (from <= h.length - n.length) {
    const found = Str.indexOf(n)(Str.slice(from)(h));
    if (Option.isNone(found)) return false;
    const idx = from + found.value;
    const before = idx > 0 ? h[idx - 1] : undefined;
    const after = idx + n.length < h.length ? h[idx + n.length] : undefined;
    const leftOk = before === undefined || !IDENT_CHAR_RE.test(before);
    const rightOk = after === undefined || !IDENT_CHAR_RE.test(after);
    if (leftOk && rightOk) return true;
    from = idx + 1;
  }
  return false;
};

const splitTopLevelEquality = (
  sig: string
): readonly [string, string] | null => {
  let depth = 0;
  let eqIndex = -1;
  for (let i = 0; i < sig.length; i += 1) {
    const ch = sig[i];
    if (ch === "(" || ch === "[" || ch === "{") depth += 1;
    else if (ch === ")" || ch === "]" || ch === "}")
      depth = Math.max(0, depth - 1);
    else if (
      ch === "=" &&
      depth === 0 &&
      sig[i - 1] !== "=" &&
      sig[i + 1] !== "=" &&
      sig[i - 1] !== "!" &&
      sig[i - 1] !== "<" &&
      sig[i - 1] !== ">" &&
      sig[i - 1] !== ":"
    ) {
      if (eqIndex >= 0) return null;
      eqIndex = i;
    }
  }
  if (eqIndex < 0) return null;
  const lhs = normalizeWs(Str.slice(0, eqIndex)(sig));
  const rhs = normalizeWs(Str.slice(eqIndex + 1)(sig));
  if (lhs.length === 0 || rhs.length === 0) return null;
  return [lhs, rhs];
};

const extractViewMatches = (
  text: string
): ReadonlyArray<{ readonly variable: string; readonly phase: string }> => {
  const matches: Array<{ readonly variable: string; readonly phase: string }> =
    [];
  const re = new RegExp(VIEW_EXPR_RE.source, VIEW_EXPR_RE.flags);
  let m: RegExpExecArray | null = re.exec(text);
  while (m !== null) {
    matches.push({
      variable: m[1] ?? "",
      phase: m[2] ?? "",
    });
    m = re.exec(text);
  }
  return matches;
};

const verifyRefinementTarget = (
  theoremName: string,
  target: RefinementTargetSpec | undefined,
  violations: Array<HostPremiseWitnessFinding>
): boolean => {
  if (target === undefined) {
    violations.push({
      code: "refinement-target-missing",
      theorem: theoremName,
      subject: "<target>",
      message: `Refinement theorem ${theoremName} omits its target observation specification`,
    });
    return false;
  }
  let intact = true;
  const { expectedLoweredVar, abstractVar, observedLhs, observedRhs } = target;
  if (expectedLoweredVar === abstractVar) {
    intact = false;
    violations.push({
      code: "refinement-target-weakened",
      theorem: theoremName,
      subject: "target",
      message: `Lowered variable ${expectedLoweredVar} must be distinct from abstract variable ${abstractVar}`,
    });
  }
  if (observedLhs === undefined) {
    intact = false;
    violations.push({
      code: "refinement-target-missing",
      theorem: theoremName,
      subject: "observedLhs",
      message: `Refinement theorem ${theoremName} omits observedLhs on the lowered state`,
    });
  } else {
    if (
      observedLhs.stateRole !== "lowered" ||
      observedLhs.stateVar === abstractVar ||
      observedLhs.stateVar !== expectedLoweredVar
    ) {
      intact = false;
      violations.push({
        code: "refinement-target-weakened",
        theorem: theoremName,
        subject: "observedLhs",
        message: `Refinement theorem ${theoremName} weakens observedLhs to ${observedLhs.stateRole} state '${observedLhs.stateVar}' instead of lowered state '${expectedLoweredVar}'`,
      });
    }
    if (observedLhs.phase !== "after") {
      intact = false;
      violations.push({
        code: "refinement-target-dropped-post-state",
        theorem: theoremName,
        subject: "observedLhs",
        message: `Refinement theorem ${theoremName} drops post-state observation on observedLhs (phase '${observedLhs.phase}')`,
      });
    }
    if (
      !containsNormalizedExpr(
        target.conclusionSignature,
        observedLhs.expression
      )
    ) {
      intact = false;
      violations.push({
        code: "refinement-target-signature-mismatch",
        theorem: theoremName,
        subject: "observedLhs",
        message: `Conclusion signature does not contain declared observedLhs '${observedLhs.expression}'`,
      });
    }
    for (const vm of extractViewMatches(observedLhs.expression)) {
      if (
        vm.variable !== observedLhs.stateVar ||
        vm.variable === abstractVar ||
        vm.variable !== expectedLoweredVar
      ) {
        intact = false;
        violations.push({
          code: "refinement-target-weakened",
          theorem: theoremName,
          subject: "observedLhs.expression",
          message: `observedLhs expression observes 'view ${vm.variable} ${vm.phase}' instead of lowered state '${expectedLoweredVar}'`,
        });
      }
      if (vm.phase !== observedLhs.phase || vm.phase !== "after") {
        intact = false;
        violations.push({
          code: "refinement-target-dropped-post-state",
          theorem: theoremName,
          subject: "observedLhs.expression",
          message: `observedLhs expression observes phase '${vm.phase}' instead of 'after'`,
        });
      }
    }
  }

  if (observedRhs !== undefined) {
    if (observedRhs.phase === "dropped" || observedRhs.phase === "before") {
      intact = false;
      violations.push({
        code: "refinement-target-dropped-post-state",
        theorem: theoremName,
        subject: "observedRhs",
        message: `Refinement theorem ${theoremName} drops post-state observation on observedRhs (phase '${observedRhs.phase}')`,
      });
    }
    if (
      !containsNormalizedExpr(
        target.conclusionSignature,
        observedRhs.expression
      )
    ) {
      intact = false;
      violations.push({
        code: "refinement-target-signature-mismatch",
        theorem: theoremName,
        subject: "observedRhs",
        message: `Conclusion signature does not contain declared observedRhs '${observedRhs.expression}'`,
      });
    }
    if (
      observedLhs !== undefined &&
      (normalizeWs(observedLhs.expression) ===
        normalizeWs(observedRhs.expression) ||
        (observedLhs.stateRole === observedRhs.stateRole &&
          observedLhs.stateVar === observedRhs.stateVar &&
          observedLhs.phase === observedRhs.phase))
    ) {
      intact = false;
      violations.push({
        code: "refinement-target-tautological",
        theorem: theoremName,
        subject: "target",
        message: `Refinement theorem ${theoremName} tautologically equates '${observedLhs.expression}' with '${observedRhs.expression}'`,
      });
    }
  }

  const eqSides = splitTopLevelEquality(target.conclusionSignature);
  if (eqSides !== null) {
    const [lhs, rhs] = eqSides;
    if (lhs === rhs) {
      intact = false;
      violations.push({
        code: "refinement-target-tautological",
        theorem: theoremName,
        subject: "conclusionSignature",
        message: `Conclusion signature tautologically equates '${lhs}' to itself`,
      });
    }
    const lhsViews = extractViewMatches(lhs);
    for (const vm of lhsViews) {
      if (vm.variable === abstractVar || vm.variable !== expectedLoweredVar) {
        intact = false;
        violations.push({
          code: "refinement-target-weakened",
          theorem: theoremName,
          subject: "conclusionSignature",
          message: `Conclusion LHS weakens target from '${expectedLoweredVar}' to 'view ${vm.variable} ${vm.phase}'`,
        });
      }
      if (vm.phase !== "after") {
        intact = false;
        violations.push({
          code: "refinement-target-dropped-post-state",
          theorem: theoremName,
          subject: "conclusionSignature",
          message: `Conclusion LHS drops 'after' phase ('view ${vm.variable} ${vm.phase}')`,
        });
      }
    }
    if (
      observedLhs !== undefined &&
      !containsNormalizedExpr(lhs, observedLhs.expression)
    ) {
      intact = false;
      violations.push({
        code: "refinement-target-signature-mismatch",
        theorem: theoremName,
        subject: "conclusionSignature",
        message: `Conclusion LHS '${lhs}' does not match declared observedLhs '${observedLhs.expression}'`,
      });
    }
  }

  return intact;
};

const stripLeanCommentsAndStrings = (content: string): string => {
  const out: Array<string> = [];
  const n = content.length;
  let blockDepth = 0;
  let i = 0;
  while (i < n) {
    const ch = content[i];
    const next = content[i + 1];
    if (blockDepth > 0) {
      if (ch === "/" && next === "-") {
        blockDepth += 1;
        out.push(" ", " ");
        i += 2;
      } else if (ch === "-" && next === "/") {
        blockDepth -= 1;
        out.push(" ", " ");
        i += 2;
      } else {
        out.push(ch === "\n" ? "\n" : " ");
        i += 1;
      }
      continue;
    }
    if (ch === "/" && next === "-") {
      blockDepth = 1;
      out.push(" ", " ");
      i += 2;
      continue;
    }
    if (ch === "-" && next === "-") {
      while (i < n && content[i] !== "\n") {
        out.push(" ");
        i += 1;
      }
      continue;
    }
    if (ch === '"') {
      out.push(" ");
      i += 1;
      while (i < n) {
        if (content[i] === "\\" && i + 1 < n) {
          out.push(" ", content[i + 1] === "\n" ? "\n" : " ");
          i += 2;
          continue;
        }
        if (content[i] === '"') {
          out.push(" ");
          i += 1;
          break;
        }
        out.push(content[i] === "\n" ? "\n" : " ");
        i += 1;
      }
      continue;
    }
    out.push(ch ?? "");
    i += 1;
  }
  return Arr.join(out, "");
};

const containsLeanSymbol = (sanitized: string, symbol: string): boolean => {
  const parts = Str.split(".")(symbol);
  const shortName = parts[parts.length - 1] ?? symbol;
  const candidates = Arr.dedupe([symbol, shortName]);
  for (const cand of candidates) {
    let from = 0;
    while (from <= sanitized.length - cand.length) {
      const found = Str.indexOf(cand)(Str.slice(from)(sanitized));
      if (Option.isNone(found)) break;
      const idx = from + found.value;
      const before = idx > 0 ? sanitized[idx - 1] : undefined;
      const after =
        idx + cand.length < sanitized.length
          ? sanitized[idx + cand.length]
          : undefined;
      const leftOk = before === undefined || !IDENT_CHAR_RE.test(before);
      const rightOk = after === undefined || !IDENT_CHAR_RE.test(after);
      if (leftOk && rightOk) return true;
      from = idx + 1;
    }
  }
  return false;
};

const verifySources = (
  theorems: ReadonlyArray<RefinementTheoremEntry>,
  catalog: ReadonlyArray<DischargingTheoremRecord>,
  sources: ReadonlyArray<HostPremiseWitnessSource>,
  violations: Array<HostPremiseWitnessFinding>
): void => {
  const sourceMap = new Map<string, string | null>();
  for (const src of sources) sourceMap.set(src.path, src.content);
  const sanitizedCache = new Map<string, string>();
  const sanitize = (file: string, text: string): string => {
    const cached = sanitizedCache.get(file);
    if (cached !== undefined) return cached;
    const stripped = stripLeanCommentsAndStrings(text);
    sanitizedCache.set(file, stripped);
    return stripped;
  };
  const checkOne = (theorem: string, sourcePath: string | undefined): void => {
    if (sourcePath === undefined) return;
    const content = sourceMap.get(sourcePath);
    if (content === undefined || content === null) {
      violations.push({
        code: "unresolved-source",
        theorem,
        subject: sourcePath,
        message: `Declared Lean source file ${sourcePath} is missing, unreadable, or escaped cwd`,
      });
      return;
    }
    if (!content.isWellFormed()) {
      violations.push({
        code: "unresolved-source",
        theorem,
        subject: sourcePath,
        message: `Declared Lean source file ${sourcePath} contains malformed UTF-16`,
      });
      return;
    }
    if (!containsLeanSymbol(sanitize(sourcePath, content), theorem)) {
      violations.push({
        code: "unwired-theorem-symbol",
        theorem,
        subject: sourcePath,
        message: `Theorem symbol ${theorem} not found outside comments and strings in ${sourcePath}`,
      });
    }
  };
  for (const t of theorems) checkOne(t.theorem, t.sourcePath);
  for (const c of catalog) checkOne(c.theorem, c.sourcePath);
};

const evaluateDecoded = (
  input: HostPremiseWitnessInput,
  sources?: ReadonlyArray<HostPremiseWitnessSource>
): HostPremiseWitnessVerdict => {
  const violations: Array<HostPremiseWitnessFinding> = [];
  const sortedFixtures = kit.sortBy(input.fixtures, canonicalFixtureKey);
  const sortedCatalog = kit.sortBy(input.theoremCatalog, canonicalCatalogKey);
  const sortedTheorems = kit.sortBy(input.theorems, canonicalTheoremKey);

  if (sortedTheorems.length === 0) {
    violations.push({
      code: "empty-theorems",
      theorem: "<input>",
      subject: "theorems",
      message: "Refinement theorems list must not be empty",
    });
  }
  if (sortedFixtures.length === 0) {
    violations.push({
      code: "empty-fixtures",
      theorem: "<input>",
      subject: "fixtures",
      message: "Live-chain host parameter fixtures list must not be empty",
    });
  }
  if (sortedCatalog.length === 0) {
    violations.push({
      code: "empty-theorem-catalog",
      theorem: "<input>",
      subject: "theoremCatalog",
      message: "Discharging theorem catalog must not be empty",
    });
  }

  const fixtureGroups = new Map<string, Array<HostParameterFixture>>();
  for (const f of sortedFixtures) {
    const g = fixtureGroups.get(f.fixtureId);
    if (g === undefined) fixtureGroups.set(f.fixtureId, [f]);
    else g.push(f);
  }
  const fixtureMap = new Map<string, HostParameterFixture>();
  const duplicateFixtureIds = new Set<string>();
  const checkedFixtureIds = new Set<string>();
  for (const [id, group] of fixtureGroups) {
    checkedFixtureIds.add(id);
    if (group.length > 1) {
      duplicateFixtureIds.add(id);
      violations.push({
        code: "duplicate-fixture",
        theorem: "<fixture>",
        subject: id,
        message: `Duplicate live-chain fixture id: ${id}`,
      });
      continue;
    }
    const f = group[0];
    if (f === undefined) continue;
    fixtureMap.set(id, f);
    if (f.snapshotHash === ZERO_SHA256) {
      violations.push({
        code: "host-fixture-unhashed",
        theorem: "<fixture>",
        subject: id,
        message: `Fixture ${id} uses a degenerate all-zero snapshotHash`,
      });
    }
    if (input.referenceSlot !== undefined) {
      const ref = input.referenceSlot;
      const maxAge = f.maxAgeSlots ?? input.maxFixtureAgeSlots;
      if (f.slotOrBlock > ref) {
        violations.push({
          code: "host-fixture-stale",
          theorem: "<fixture>",
          subject: id,
          message: `Fixture ${id} slot ${String(f.slotOrBlock)} is ahead of referenceSlot ${String(ref)}`,
        });
      } else if (maxAge !== undefined && ref - f.slotOrBlock > maxAge) {
        violations.push({
          code: "host-fixture-stale",
          theorem: "<fixture>",
          subject: id,
          message: `Fixture ${id} slot ${String(f.slotOrBlock)} is stale relative to referenceSlot ${String(ref)} (age ${String(ref - f.slotOrBlock)} > max ${String(maxAge)})`,
        });
      }
    }
  }

  const catalogGroups = new Map<string, Array<DischargingTheoremRecord>>();
  for (const c of sortedCatalog) {
    const g = catalogGroups.get(c.theorem);
    if (g === undefined) catalogGroups.set(c.theorem, [c]);
    else g.push(c);
  }
  const catalogMap = new Map<string, DischargingTheoremRecord>();
  const duplicateCatalogIds = new Set<string>();
  const checkedCatalogIds = new Set<string>();
  for (const [name, group] of catalogGroups) {
    checkedCatalogIds.add(name);
    if (group.length > 1) {
      duplicateCatalogIds.add(name);
      violations.push({
        code: "duplicate-theorem",
        theorem: name,
        subject: "theoremCatalog",
        message: `Duplicate discharging theorem in catalog: ${name}`,
      });
      continue;
    }
    const c = group[0];
    if (c !== undefined) catalogMap.set(name, c);
  }

  const theoremGroups = new Map<string, Array<RefinementTheoremEntry>>();
  for (const t of sortedTheorems) {
    const g = theoremGroups.get(t.theorem);
    if (g === undefined) theoremGroups.set(t.theorem, [t]);
    else g.push(t);
  }

  const checkedTheoremIds = new Set<string>();
  let totalHostPremises = 0;
  let witnessedHostPremises = 0;
  let totalCompletenessPremises = 0;
  let dischargedCompletenessPremises = 0;
  let targetsChecked = 0;
  let targetsIntact = 0;

  for (const [tName, tGroup] of theoremGroups) {
    checkedTheoremIds.add(tName);
    if (tGroup.length > 1) {
      violations.push({
        code: "duplicate-theorem",
        theorem: tName,
        subject: "theorems",
        message: `Duplicate refinement theorem declaration: ${tName}`,
      });
      continue;
    }
    const t = tGroup[0];
    if (t === undefined) continue;

    const sortedHostPremises = kit.sortBy(
      t.hostPremises,
      canonicalHostPremiseKey
    );
    const hpGroups = new Map<string, Array<HostPremiseDeclaration>>();
    for (const hp of sortedHostPremises) {
      const g = hpGroups.get(hp.premiseId);
      if (g === undefined) hpGroups.set(hp.premiseId, [hp]);
      else g.push(hp);
    }
    const witnessedParameters = new Set<string>();

    for (const [hpId, group] of hpGroups) {
      if (group.length > 1) {
        violations.push({
          code: "duplicate-host-premise",
          theorem: tName,
          subject: hpId,
          message: `Duplicate host premise ${hpId} on theorem ${tName}`,
        });
        continue;
      }
      const hp = group[0];
      if (hp === undefined) continue;
      totalHostPremises += 1;

      const constraintErr = checkConstraintWellFormed(hp.constraint);
      if (constraintErr !== null) {
        violations.push({
          code: "malformed-constraint",
          theorem: tName,
          subject: hpId,
          message: `Host premise ${hpId} has malformed constraint: ${constraintErr}`,
        });
        continue;
      }

      if (hp.witnessFixtureId === undefined) {
        violations.push({
          code: "host-premise-missing-witness",
          theorem: tName,
          subject: hpId,
          message: `Host premise ${hpId} (${hp.parameter}) has no witnessFixtureId`,
        });
        continue;
      }

      if (duplicateFixtureIds.has(hp.witnessFixtureId)) continue;
      const fixture = fixtureMap.get(hp.witnessFixtureId);
      if (fixture === undefined) {
        violations.push({
          code: "host-premise-missing-witness",
          theorem: tName,
          subject: hpId,
          message: `Host premise ${hpId} references missing live-chain fixture ${hp.witnessFixtureId}`,
        });
        continue;
      }

      if (fixture.parameter !== hp.parameter) {
        violations.push({
          code: "host-premise-parameter-mismatch",
          theorem: tName,
          subject: hpId,
          message: `Fixture ${fixture.fixtureId} records parameter '${fixture.parameter}', expected '${hp.parameter}'`,
        });
        continue;
      }

      const evalRes = evaluateConstraint(hp.constraint, fixture.recordedValue);
      if (evalRes._tag === "type-mismatch") {
        violations.push({
          code: "host-premise-type-mismatch",
          theorem: tName,
          subject: hpId,
          message: evalRes.message,
        });
        continue;
      }
      if (evalRes._tag === "unsatisfied") {
        violations.push({
          code: "host-premise-unsatisfied",
          theorem: tName,
          subject: hpId,
          message: `Live-chain fixture ${fixture.fixtureId} (${fixture.cluster}@${String(fixture.slotOrBlock)}) refutes premise ${hpId}: ${evalRes.message}`,
        });
        continue;
      }

      witnessedHostPremises += 1;
      witnessedParameters.add(hp.parameter);
    }

    if (t.assumedHostConstants !== undefined) {
      for (const constant of sortStrings(Arr.dedupe(t.assumedHostConstants))) {
        if (!witnessedParameters.has(constant)) {
          violations.push({
            code: "host-constant-unwitnessed",
            theorem: tName,
            subject: constant,
            message: `Assumed host constant '${constant}' on theorem ${tName} lacks a satisfied live-chain witness`,
          });
        }
      }
    }

    const sortedCompleteness = kit.sortBy(
      t.completenessPremises,
      canonicalCompletenessKey
    );
    const cpGroups = new Map<string, Array<CompletenessPremiseDeclaration>>();
    for (const cp of sortedCompleteness) {
      const g = cpGroups.get(cp.premiseId);
      if (g === undefined) cpGroups.set(cp.premiseId, [cp]);
      else g.push(cp);
    }

    for (const [cpId, group] of cpGroups) {
      if (group.length > 1) {
        violations.push({
          code: "duplicate-completeness-premise",
          theorem: tName,
          subject: cpId,
          message: `Duplicate completeness premise ${cpId} on theorem ${tName}`,
        });
        continue;
      }
      const cp = group[0];
      if (cp === undefined) continue;
      totalCompletenessPremises += 1;

      if (cp.dischargingTheorem === undefined) {
        violations.push({
          code: "completeness-discharge-missing",
          theorem: tName,
          subject: cpId,
          message: `Completeness premise ${cpId} (${cp.predicate}) has no discharging theorem from ${cp.topLevelInvariant}`,
        });
        continue;
      }

      if (duplicateCatalogIds.has(cp.dischargingTheorem)) continue;
      const dt = catalogMap.get(cp.dischargingTheorem);
      if (dt === undefined) {
        violations.push({
          code: "completeness-discharge-missing",
          theorem: tName,
          subject: cpId,
          message: `Completeness premise ${cpId} references missing discharging theorem ${cp.dischargingTheorem}`,
        });
        continue;
      }

      let dischargeOk = true;
      if (!dt.verified) {
        dischargeOk = false;
        violations.push({
          code: "completeness-discharge-unverified",
          theorem: tName,
          subject: cpId,
          message: `Discharging theorem ${dt.theorem} is marked unverified`,
        });
      }
      const hasSorryAxiom = Arr.some(
        dt.axioms,
        (ax) => ax === "sorryAx" || ax === "admit"
      );
      if (dt.usesSorry || hasSorryAxiom) {
        dischargeOk = false;
        violations.push({
          code: "completeness-discharge-sorry",
          theorem: tName,
          subject: cpId,
          message: `Discharging theorem ${dt.theorem} uses sorry/admit`,
        });
      }
      const badAxioms = sortStrings(
        Arr.dedupe(
          Arr.filter(
            dt.axioms,
            (ax) =>
              ax !== "sorryAx" && ax !== "admit" && !STANDARD_AXIOM_SET.has(ax)
          )
        )
      );
      if (badAxioms.length > 0) {
        dischargeOk = false;
        violations.push({
          code: "completeness-discharge-axiom",
          theorem: tName,
          subject: cpId,
          message: `Discharging theorem ${dt.theorem} depends on non-standard axiom(s): ${Arr.join(badAxioms, ", ")}`,
        });
      }
      if (dt.premise !== cp.topLevelInvariant) {
        dischargeOk = false;
        violations.push({
          code: "completeness-discharge-premise-mismatch",
          theorem: tName,
          subject: cpId,
          message: `Discharging theorem ${dt.theorem} assumes '${dt.premise}', expected top-level invariant '${cp.topLevelInvariant}'`,
        });
      }
      if (dt.conclusion !== cp.predicate) {
        dischargeOk = false;
        violations.push({
          code: "completeness-discharge-conclusion-mismatch",
          theorem: tName,
          subject: cpId,
          message: `Discharging theorem ${dt.theorem} proves '${dt.conclusion}', expected completeness premise '${cp.predicate}'`,
        });
      }
      if (hasCircularDependency(dt.theorem, tName, catalogMap)) {
        dischargeOk = false;
        violations.push({
          code: "completeness-discharge-circular",
          theorem: tName,
          subject: cpId,
          message: `Discharging theorem ${dt.theorem} forms a circular discharge with ${tName}`,
        });
      }
      if (dischargeOk) dischargedCompletenessPremises += 1;
    }

    targetsChecked += 1;
    if (verifyRefinementTarget(tName, t.target, violations)) targetsIntact += 1;
  }

  if (sources !== undefined) {
    verifySources(sortedTheorems, sortedCatalog, sources, violations);
  }

  return buildVerdict({
    seamId: input.seamId,
    inputDigest: computeHostPremiseWitnessInputDigest(input),
    sourcesDigest:
      sources === undefined
        ? null
        : computeHostPremiseWitnessSourcesDigest(sources),
    checkedTheorems: Arr.fromIterable(checkedTheoremIds),
    checkedFixtures: Arr.fromIterable(checkedFixtureIds),
    checkedCatalogTheorems: Arr.fromIterable(checkedCatalogIds),
    totals: {
      theorems: checkedTheoremIds.size,
      hostPremises: totalHostPremises,
      witnessedHostPremises,
      completenessPremises: totalCompletenessPremises,
      dischargedCompletenessPremises,
      targetsChecked,
      targetsIntact,
    },
    violations,
  });
};

const extractSeamId = (raw: unknown): string =>
  isPlainRecord(raw) &&
  Rec.has(raw, "seamId") &&
  isNonBlankWellFormed(raw["seamId"])
    ? raw["seamId"]
    : "<input>";

export const evaluateHostPremiseWitnessSeam = (
  raw: unknown
): HostPremiseWitnessVerdict => {
  const guardErr = checkRawValueGuard(raw, 0, "$");
  if (guardErr !== null)
    return refuseWithSeamId(
      `Invalid host-premise-witness input: ${guardErr}`,
      extractSeamId(raw)
    );
  const decoded = decodeHostPremiseWitnessInput(raw);
  if (Result.isFailure(decoded))
    return refuseWithSeamId(
      `Invalid host-premise-witness input: ${decoded.failure.message}`,
      extractSeamId(raw)
    );
  return evaluateDecoded(decoded.success);
};

export const evaluateHostPremiseWitnessSeamWithSources = (input: {
  readonly input: unknown;
  readonly sources: ReadonlyArray<HostPremiseWitnessSource>;
}): HostPremiseWitnessVerdict => {
  const guardErr = checkRawValueGuard(input.input, 0, "$");
  if (guardErr !== null)
    return refuseWithSeamId(
      `Invalid host-premise-witness input: ${guardErr}`,
      extractSeamId(input.input)
    );
  const sourcesErr = checkRawSourcesBounds(input.sources);
  if (sourcesErr !== null)
    return refuseWithSeamId(
      `Invalid host-premise-witness sources: ${sourcesErr}`,
      extractSeamId(input.input)
    );
  const decoded = decodeHostPremiseWitnessInput(input.input);
  if (Result.isFailure(decoded))
    return refuseWithSeamId(
      `Invalid host-premise-witness input: ${decoded.failure.message}`,
      extractSeamId(input.input)
    );
  return evaluateDecoded(decoded.success, input.sources);
};

export const evaluateHostPremiseWitnessSeamJson = (
  raw: string
): HostPremiseWitnessVerdict => {
  const parsed = parseStrictJson(raw);
  if (Result.isFailure(parsed))
    return refuseHostPremiseWitness(parsed.failure.message);
  return evaluateHostPremiseWitnessSeam(parsed.success);
};
