import * as Arr from "effect/Array";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";
import * as Toml from "smol-toml";

import { isPlainRecord } from "../seam-value.ts";
import { NonBlankWellFormedString as NB } from "../seam-value.ts";
import { strict } from "../text.ts";
import { WellFormedText as Txt } from "../text.ts";
import { encodeTraceJson } from "../transcript.ts";
import {
  CheckLabel,
  FORBIDDEN_KEYS,
  MAX_MUTATION_UNIQUENESS_JSON_CHARS,
  MUTATION_UNIQUENESS_SCHEMA_VERSION,
  type MutationUniquenessInput,
  type OneSidedSeamMutationEntry,
  OracleKind,
  type ProofClaimEntry,
  ProofScopeKind,
  SeamSide,
  TheoremSymbol,
  UniquenessId,
  UniquenessRepoPath,
} from "./schema.ts";

const JSON_OWNED_SETTINGS: ReadonlySet<string> = new Set([
  "version",
  "mode",
  "witness",
  "realize",
  "verifier",
  "gates",
  "contractLocks",
  "traceChecks",
  "coverage",
]);

const ALLOWED_TOML_SECTIONS: ReadonlySet<string> = new Set([
  "trace-diff",
  "seam-mutation",
  "proof-claim",
]);

const { Struct: St, optionalKey: Opt, Boolean: B } = S;

const SafeNat = S.Int.check(
  S.makeFilter(
    (n: number) =>
      (Number.isSafeInteger(n) && n >= 0 && !Object.is(n, -0)) ||
      "expected a non-negative safe integer"
  )
);

const SafeInt = S.Int.check(
  S.makeFilter(
    (n: number) =>
      (Number.isSafeInteger(n) && !Object.is(n, -0)) ||
      "expected a safe integer"
  )
);

const PositiveInt = S.Int.check(
  S.makeFilter(
    (n: number) =>
      (Number.isSafeInteger(n) &&
        n >= 1 &&
        n <= 2147483647 &&
        !Object.is(n, -0)) ||
      "expected a positive 32-bit safe integer"
  )
);

const wireFloat = (x: unknown): x is number =>
  typeof x === "number" &&
  Number.isFinite(x) &&
  !Object.is(x, -0) &&
  (!Number.isInteger(x) || Number.isSafeInteger(x));

const TraceName = S.String.check(S.isPattern(/^[a-zA-Z][a-zA-Z0-9_]*$/u));
const TraceArgv = S.NonEmptyArray(
  S.String.check(S.isPattern(/^[^\0]*$/u))
).check(
  S.makeFilter((args) => Str.trim(args[0]) !== "" || "missing executable")
);
const TraceEndpoint = S.Union([S.Finite, S.String]);
const TraceField = St({
  range: Opt(St({ min: TraceEndpoint, max: TraceEndpoint })),
  name: TraceName,
  type: S.Literals(["u64", "i64", "float", "quaternion", "boolean", "string"]),
  comparator: Opt(S.Literals(["exact", "abs", "rel", "angle"])),
  epsilon: Opt(S.Finite),
});
type TraceField = typeof TraceField.Type;
const TraceValue = S.Union([
  S.String,
  S.Finite,
  B,
  S.Tuple([S.Finite, S.Finite, S.Finite, S.Finite]),
]);
const traceBinding = { name: TraceName, field: TraceName, value: TraceValue };
const TomlTraceDiff = St({
  name: TraceName,
  reference: TraceArgv,
  candidate: TraceArgv,
  rows: S.Union([PositiveInt, St({ min: PositiveInt, max: PositiveInt })]),
  timeout_ms: PositiveInt,
  max_bytes: PositiveInt,
  fields: S.NonEmptyArray(TraceField),
  must_hit: S.NonEmptyArray(
    St({
      ...traceBinding,
      op: Opt(S.Literals(["eq", "gte", "lte"])),
    })
  ),
  faults: Opt(
    S.NonEmptyArray(
      St({
        ...traceBinding,
        tick: SafeNat,
      })
    )
  ),
});
type TomlTraceDiff = typeof TomlTraceDiff.Type;

const SCALE = 1n << 1074n;
const NORM_TOLERANCE = 1e-6;
const magnitude = (n: bigint): bigint => (n < 0n ? -n : n);
const binaryFloat = (value: number): bigint => {
  const bytes = new DataView(new ArrayBuffer(8));
  bytes.setFloat64(0, Math.abs(value));
  const bits = bytes.getBigUint64(0);
  const exponent = bits >> 52n;
  const fraction = bits & ((1n << 52n) - 1n);
  const units =
    exponent === 0n ? fraction : ((1n << 52n) | fraction) << (exponent - 1n);
  return value < 0 ? -units : units;
};
const square = (x: bigint): bigint => x * x;
const withinNorm = (v: ReadonlyArray<number>): boolean => {
  const n = Arr.reduce(v, 0n, (sum, x) => sum + square(binaryFloat(x)));
  const tol = binaryFloat(NORM_TOLERANCE);
  return square(SCALE - tol) <= n && n <= square(SCALE + tol);
};
const absRangeCoveredByEpsilon = (
  min: string | number,
  max: string | number,
  epsilon: number
): boolean => {
  if (min === max) return true;
  if (typeof min === "number" && typeof max === "number") {
    return (
      magnitude(binaryFloat(min) - binaryFloat(max)) <= binaryFloat(epsilon)
    );
  }
  return false;
};

const TRACE_BOUNDS = {
  u64: { min: "0", max: "18446744073709551615" },
  i64: { min: "-9223372036854775808", max: "9223372036854775807" },
  float: { min: Number.MIN_SAFE_INTEGER, max: Number.MAX_SAFE_INTEGER },
} as const;

const effectiveAbsFloatBounds = (
  f: TraceField,
  mustHits: TomlTraceDiff["must_hit"],
  maxRows: number
): { readonly min: bigint; readonly max: bigint } | undefined => {
  const range = f.range ?? TRACE_BOUNDS.float;
  if (typeof range.min !== "number" || typeof range.max !== "number")
    return undefined;
  const baseMin = binaryFloat(range.min);
  const baseMax = binaryFloat(range.max);
  const eqs: Array<bigint> = [];
  const seenEqs = new Set<bigint>();
  let gMax: bigint | undefined = undefined;
  let lMin: bigint | undefined = undefined;
  for (const hit of mustHits) {
    if (hit.field !== f.name || typeof hit.value !== "number") continue;
    const v = binaryFloat(hit.value);
    if (hit.op === "gte") {
      if (gMax === undefined || v > gMax) gMax = v;
    } else if (hit.op === "lte") {
      if (lMin === undefined || v < lMin) lMin = v;
    } else if (!seenEqs.has(v)) {
      seenEqs.add(v);
      eqs.push(v);
    }
  }
  if (maxRows === 1) {
    let lo = baseMin;
    let hi = baseMax;
    for (const v of eqs) {
      if (v > lo) lo = v;
      if (v < hi) hi = v;
    }
    if (gMax !== undefined && gMax > lo) lo = gMax;
    if (lMin !== undefined && lMin < hi) hi = lMin;
    return lo <= hi ? { min: lo, max: hi } : undefined;
  }
  if (eqs.length > maxRows) return undefined;
  let eqMin: bigint | undefined = undefined;
  let eqMax: bigint | undefined = undefined;
  for (const v of eqs) {
    if (eqMin === undefined || v < eqMin) eqMin = v;
    if (eqMax === undefined || v > eqMax) eqMax = v;
  }
  const unsatGte =
    gMax !== undefined && (eqMax === undefined || eqMax < gMax)
      ? gMax
      : undefined;
  const unsatLte =
    lMin !== undefined && (eqMin === undefined || eqMin > lMin)
      ? lMin
      : undefined;
  if (eqs.length === maxRows) {
    if (
      unsatGte !== undefined ||
      unsatLte !== undefined ||
      eqMin === undefined ||
      eqMax === undefined
    )
      return undefined;
    return { min: eqMin, max: eqMax };
  }
  let extraNeeded = 0;
  if (unsatGte !== undefined && unsatLte !== undefined) {
    extraNeeded = unsatGte <= unsatLte ? 1 : 2;
  } else if (unsatGte !== undefined || unsatLte !== undefined) {
    extraNeeded = 1;
  }
  if (eqs.length + extraNeeded > maxRows) return undefined;
  if (eqs.length + extraNeeded < maxRows) return { min: baseMin, max: baseMax };
  if (unsatGte !== undefined && unsatLte !== undefined) {
    if (unsatGte <= unsatLte) {
      const lo = eqMin !== undefined && eqMin < unsatGte ? eqMin : unsatGte;
      const hi = eqMax !== undefined && eqMax > unsatLte ? eqMax : unsatLte;
      return { min: lo, max: hi };
    }
    return { min: baseMin, max: baseMax };
  }
  if (unsatGte !== undefined) {
    const lo = eqMin !== undefined && eqMin < unsatGte ? eqMin : unsatGte;
    return { min: lo, max: baseMax };
  }
  if (unsatLte !== undefined) {
    const hi = eqMax !== undefined && eqMax > unsatLte ? eqMax : unsatLte;
    return { min: baseMin, max: hi };
  }
  return { min: baseMin, max: baseMax };
};

const absFaultCanExceedTolerance = (
  f: TraceField,
  faultValue: unknown,
  mustHits: TomlTraceDiff["must_hit"],
  maxRows: number
): boolean => {
  if (f.comparator !== "abs" || f.type !== "float") return false;
  if (f.epsilon === undefined || typeof faultValue !== "number") return false;
  const bounds = effectiveAbsFloatBounds(f, mustHits, maxRows);
  if (bounds === undefined) return false;
  const faultUnits = binaryFloat(faultValue);
  const distMin = magnitude(bounds.min - faultUnits);
  const distMax = magnitude(bounds.max - faultUnits);
  const maxDist = distMin > distMax ? distMin : distMax;
  return maxDist > binaryFloat(f.epsilon);
};

const isOrderedField = (
  f: TraceField
): f is TraceField & { readonly type: keyof typeof TRACE_BOUNDS } =>
  f.type === "u64" || f.type === "i64" || f.type === "float";

const isTypedTraceValue = (f: TraceField, v: unknown): boolean => {
  switch (f.type) {
    case "u64":
    case "i64": {
      if (
        typeof v !== "string" ||
        v.length > 20 ||
        !/^(?:0|-?[1-9][0-9]*)$/u.test(v)
      )
        return false;
      const n = BigInt(v);
      return f.type === "u64"
        ? BigInt.asUintN(64, n) === n
        : BigInt.asIntN(64, n) === n;
    }
    case "quaternion":
      return (
        Arr.isArray(v) &&
        v.length === 4 &&
        Arr.every(v, wireFloat) &&
        withinNorm(v)
      );
    case "float":
      return wireFloat(v);
    case "boolean":
    case "string":
      return typeof v === f.type;
  }
};

const numericValue = (x: string | number): bigint | number =>
  typeof x === "string" ? BigInt(x) : x;

const isValidTraceValue = (f: TraceField, v: unknown): boolean => {
  if (!isTypedTraceValue(f, v)) return false;
  if (!f.range) return true;
  if (typeof v !== "string" && typeof v !== "number") return false;
  const n = numericValue(v);
  return n >= numericValue(f.range.min) && n <= numericValue(f.range.max);
};

const isDomainWideHit = (
  f: TraceField,
  hit: TomlTraceDiff["must_hit"][number]
): boolean => {
  if (!isOrderedField(f)) return false;
  const range = f.range ?? TRACE_BOUNDS[f.type];
  return (
    (hit.op === "gte" && hit.value === range.min) ||
    (hit.op === "lte" && hit.value === range.max)
  );
};

const isComparatorValid = (f: TraceField): boolean => {
  const mode = f.comparator ?? "exact";
  if (mode === "exact") return f.epsilon === undefined;
  if (
    f.epsilon === undefined ||
    !wireFloat(f.epsilon) ||
    f.epsilon < 0 ||
    Object.is(f.epsilon, -0)
  )
    return false;
  if (mode === "angle") return f.type === "quaternion" && f.epsilon < Math.PI;
  return f.type === "float" && (mode === "abs" || f.epsilon < 1);
};

const traceDiffProblem = (d: TomlTraceDiff): string | undefined => {
  if (typeof d.rows !== "number" && d.rows.min > d.rows.max)
    return "rows: min exceeds max";
  const maxRows = typeof d.rows === "number" ? d.rows : d.rows.max;
  const fields = new Map(Arr.map(d.fields, (f) => [f.name, f] as const));
  const targets = new Map<string, Set<string>>();
  for (const hit of d.must_hit) {
    const f = fields.get(hit.field);
    if (hit.op !== undefined && hit.op !== "eq") {
      if (!f || !isOrderedField(f))
        return `must_hit: ${hit.op} requires a numeric field for ${hit.name}`;
      continue;
    }
    const values = targets.get(hit.field) ?? new Set<string>();
    values.add(encodeTraceJson(hit.value));
    if (values.size > maxRows)
      return `must_hit: too many distinct targets for ${hit.field}`;
    targets.set(hit.field, values);
  }
  const fieldNames = new Set<string>();
  for (const item of d.fields) {
    if (fieldNames.has(item.name)) return `fields: duplicate ${item.name}`;
    fieldNames.add(item.name);
    if (item.range) {
      const { min, max } = item.range;
      if (
        !isOrderedField(item) ||
        !isTypedTraceValue(item, min) ||
        !isTypedTraceValue(item, max) ||
        numericValue(min) >= numericValue(max)
      )
        return `fields: invalid range for ${item.name}`;
      if (
        item.comparator === "abs" &&
        absRangeCoveredByEpsilon(min, max, item.epsilon ?? 0)
      )
        return `fields: abs tolerance must be smaller than the range of ${item.name}`;
    }
    if (
      !isComparatorValid(item) ||
      /^(?:constructor|prototype)$/u.test(item.name)
    )
      return `fields: invalid name, type or ${item.comparator ?? "exact"} tolerance for ${item.name}`;
  }
  const hitNames = new Set<string>();
  for (const hit of d.must_hit) {
    if (hitNames.has(hit.name)) return `must_hit: duplicate ${hit.name}`;
    hitNames.add(hit.name);
    const f = fields.get(hit.field);
    if (f === undefined || !isValidTraceValue(f, hit.value))
      return `must_hit: unbound field or invalid value for ${hit.name}`;
  }
  const faultNames = new Set<string>();
  for (const fault of d.faults ?? []) {
    if (faultNames.has(fault.name)) return `faults: duplicate ${fault.name}`;
    faultNames.add(fault.name);
    const f = fields.get(fault.field);
    if (f === undefined || !isValidTraceValue(f, fault.value))
      return `faults: unbound field or invalid value for ${fault.name}`;
    if (fault.tick >= maxRows)
      return `faults: unreachable tick for ${fault.name}`;
  }
  if (
    Arr.every(d.must_hit, (hit) => {
      const f = fields.get(hit.field);
      return f !== undefined && isDomainWideHit(f, hit);
    })
  )
    return "must_hit: at least one condition must be able to fail";
  for (const f of d.fields) {
    if (
      f.comparator === "abs" &&
      !Arr.some(
        d.faults ?? [],
        (fault) =>
          fault.field === f.name &&
          fault.tick < maxRows &&
          absFaultCanExceedTolerance(f, fault.value, d.must_hit, maxRows)
      )
    )
      return `faults: abs field ${f.name} requires a fault outside its tolerance`;
  }
  return undefined;
};

const TomlOracle = St({
  kind: OracleKind,
  target: UniquenessRepoPath,
  check: CheckLabel,
});

const TomlObservation = St({
  killed: B,
  exit_code: SafeInt,
  timed_out: Opt(B),
  killed_by: Opt(CheckLabel),
});

const TomlSeamMutation = St({
  name: UniquenessId,
  seam: UniquenessId,
  side: SeamSide,
  file: UniquenessRepoPath,
  reference_file: Opt(UniquenessRepoPath),
  candidate_file: Opt(UniquenessRepoPath),
  find: NB,
  replace: Txt,
  occurrence: Opt(SafeNat),
  oracle: TomlOracle,
  observation: Opt(TomlObservation),
});

const TomlProofClaim = St({
  name: UniquenessId,
  file: UniquenessRepoPath,
  theorem: TheoremSymbol,
  claimed_scope: ProofScopeKind,
  statement: Opt(NB),
  proof_body: Opt(Txt),
});

const decodeTraceDiff = S.decodeUnknownResult(TomlTraceDiff);
const decodeSeamMutation = S.decodeUnknownResult(TomlSeamMutation);
const decodeProofClaim = S.decodeUnknownResult(TomlProofClaim);

const hasForbiddenKeyDeep = (value: unknown, depth = 0): string | undefined => {
  if (depth > 32 || value === null || typeof value !== "object")
    return undefined;
  if (Arr.isArray(value)) {
    for (const item of value) {
      const hit = hasForbiddenKeyDeep(item, depth + 1);
      if (hit !== undefined) return hit;
    }
    return undefined;
  }
  if (!isPlainRecord(value)) return undefined;
  for (const key of Rec.keys(value)) {
    if (FORBIDDEN_KEYS.has(key)) return key;
    const hit = hasForbiddenKeyDeep(value[key], depth + 1);
    if (hit !== undefined) return hit;
  }
  return undefined;
};

const toSeamMutationEntry = (
  entry: typeof TomlSeamMutation.Type
): OneSidedSeamMutationEntry => ({
  id: entry.name,
  seam: entry.seam,
  side: entry.side,
  file: entry.file,
  ...(entry.reference_file === undefined
    ? {}
    : { referenceFile: entry.reference_file }),
  ...(entry.candidate_file === undefined
    ? {}
    : { candidateFile: entry.candidate_file }),
  find: entry.find,
  replace: entry.replace,
  ...(entry.occurrence === undefined ? {} : { occurrence: entry.occurrence }),
  oracle: entry.oracle,
  ...(entry.observation === undefined
    ? {}
    : {
        observation: {
          killed: entry.observation.killed,
          exitCode: entry.observation.exit_code,
          ...(entry.observation.timed_out === undefined
            ? {}
            : { timedOut: entry.observation.timed_out }),
          ...(entry.observation.killed_by === undefined
            ? {}
            : { killedBy: entry.observation.killed_by }),
        },
      }),
});

const toProofClaimEntry = (
  entry: typeof TomlProofClaim.Type
): ProofClaimEntry => ({
  id: entry.name,
  file: entry.file,
  theorem: entry.theorem,
  claimedScope: entry.claimed_scope,
  ...(entry.statement === undefined ? {} : { statement: entry.statement }),
  ...(entry.proof_body === undefined ? {} : { proofBody: entry.proof_body }),
});

const decodeTraceDiffSeamsUnknown = (
  entries: unknown
): Result.Result<ReadonlySet<string>, string> => {
  if (!Arr.isArray(entries) || entries.length === 0) {
    return Result.fail("expected non-empty [[trace-diff]] declarations");
  }
  const seen = new Set<string>();
  for (const [i, raw] of entries.entries()) {
    const decoded = decodeTraceDiff(raw, strict);
    if (Result.isFailure(decoded)) {
      return Result.fail(
        `trace-diff[${String(i)}]: ${decoded.failure.message}`
      );
    }
    const item = decoded.success;
    if (seen.has(item.name)) {
      return Result.fail(
        `trace-diff[${String(i)}]: duplicate name ${item.name}`
      );
    }
    const issue = traceDiffProblem(item);
    if (issue !== undefined) {
      return Result.fail(`trace-diff[${String(i)}]: ${issue}`);
    }
    seen.add(item.name);
  }
  return Result.succeed(seen);
};

export const decodeSeamMutationEntriesUnknown = (
  entries: unknown
): Result.Result<ReadonlyArray<OneSidedSeamMutationEntry>, string> => {
  if (!Arr.isArray(entries) || entries.length === 0) {
    return Result.fail("expected non-empty [[seam-mutation]] declarations");
  }
  const out: Array<OneSidedSeamMutationEntry> = [];
  const seen = new Set<string>();
  for (const [i, raw] of entries.entries()) {
    const decoded = decodeSeamMutation(raw, strict);
    if (Result.isFailure(decoded)) {
      return Result.fail(
        `seam-mutation[${String(i)}]: ${decoded.failure.message}`
      );
    }
    const item = decoded.success;
    if (seen.has(item.name)) {
      return Result.fail(
        `seam-mutation[${String(i)}]: duplicate name ${item.name}`
      );
    }
    seen.add(item.name);
    out.push(toSeamMutationEntry(item));
  }
  return Result.succeed(out);
};

export const decodeProofClaimEntriesUnknown = (
  entries: unknown
): Result.Result<ReadonlyArray<ProofClaimEntry>, string> => {
  if (!Arr.isArray(entries) || entries.length === 0) {
    return Result.fail("expected non-empty [[proof-claim]] declarations");
  }
  const out: Array<ProofClaimEntry> = [];
  const seen = new Set<string>();
  for (const [i, raw] of entries.entries()) {
    const decoded = decodeProofClaim(raw, strict);
    if (Result.isFailure(decoded)) {
      return Result.fail(
        `proof-claim[${String(i)}]: ${decoded.failure.message}`
      );
    }
    const item = decoded.success;
    if (seen.has(item.name)) {
      return Result.fail(
        `proof-claim[${String(i)}]: duplicate name ${item.name}`
      );
    }
    seen.add(item.name);
    out.push(toProofClaimEntry(item));
  }
  return Result.succeed(out);
};

export const decodeMutationUniquenessToml = (
  source: string
): Result.Result<MutationUniquenessInput, string> => {
  if (source.length > MAX_MUTATION_UNIQUENESS_JSON_CHARS) {
    return Result.fail(
      `mutation-uniqueness TOML exceeds ${String(MAX_MUTATION_UNIQUENESS_JSON_CHARS)} characters`
    );
  }
  const parsed = Result.try({
    try: () =>
      Toml.parse(source, {
        unsafeKeyBehaviour: "throw",
        integersAsBigInt: "asNeeded",
        maxDepth: 16,
      }),
    catch: (e) =>
      `Invalid proofseam.toml: ${e instanceof Error ? e.message : String(e)}`,
  });
  if (Result.isFailure(parsed)) return Result.fail(parsed.failure);
  const root = parsed.success;
  const forbidden = hasForbiddenKeyDeep(root);
  if (forbidden !== undefined) {
    return Result.fail(
      `Disallowed prototype key in proofseam.toml: ${forbidden}`
    );
  }
  for (const key of Rec.keys(root)) {
    if (JSON_OWNED_SETTINGS.has(key)) {
      return Result.fail(`${key} belongs in proofseam.json`);
    }
    if (!ALLOWED_TOML_SECTIONS.has(key)) {
      return Result.fail(`unknown section ${key}`);
    }
  }

  let declaredTraceSeams: ReadonlySet<string> | undefined;
  if (Rec.has(root, "trace-diff")) {
    const decodedTraces = decodeTraceDiffSeamsUnknown(root["trace-diff"]);
    if (Result.isFailure(decodedTraces)) {
      return Result.fail(decodedTraces.failure);
    }
    declaredTraceSeams = decodedTraces.success;
  }

  let seamMutations: ReadonlyArray<OneSidedSeamMutationEntry> | undefined;
  if (Rec.has(root, "seam-mutation")) {
    const decoded = decodeSeamMutationEntriesUnknown(root["seam-mutation"]);
    if (Result.isFailure(decoded)) return Result.fail(decoded.failure);
    if (declaredTraceSeams !== undefined) {
      for (const sm of decoded.success) {
        if (!declaredTraceSeams.has(sm.seam)) {
          return Result.fail(
            `seam-mutation ${sm.id} references undeclared trace-diff seam ${sm.seam}`
          );
        }
      }
    }
    seamMutations = decoded.success;
  }

  let proofs: ReadonlyArray<ProofClaimEntry> | undefined;
  if (Rec.has(root, "proof-claim")) {
    const decoded = decodeProofClaimEntriesUnknown(root["proof-claim"]);
    if (Result.isFailure(decoded)) return Result.fail(decoded.failure);
    proofs = decoded.success;
  }

  if (
    (seamMutations === undefined || seamMutations.length === 0) &&
    (proofs === undefined || proofs.length === 0)
  ) {
    return Result.fail(
      "proofseam.toml contains no [[seam-mutation]] or [[proof-claim]] declarations"
    );
  }

  return Result.succeed({
    schemaVersion: MUTATION_UNIQUENESS_SCHEMA_VERSION,
    ...(seamMutations === undefined ? {} : { seamMutations }),
    ...(proofs === undefined ? {} : { proofs }),
  });
};

export const isTomlPath = (filePath: string | undefined): boolean =>
  filePath !== undefined && Str.endsWith(".toml")(Str.toLowerCase(filePath));
