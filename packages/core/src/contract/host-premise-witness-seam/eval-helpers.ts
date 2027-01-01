import * as Arr from "effect/Array";
import * as Result from "effect/Result";
import * as S from "effect/Schema";

import { parseStrictJson } from "../strict-json.ts";
import { type Sha256Digest as H } from "../text.ts";
import { sortStrings, STANDARD_AXIOM_SET } from "./constants.ts";
import {
  type CatalogEntryShape,
  computeHostPremiseWitnessSourcesDigest,
  type ConstraintEvalOutcome,
  type FixtureShape,
  type InputShape,
  type TheoremEntryShape,
} from "./constraints.ts";
import type { LeanProofDecl } from "./lean-parser.ts";
import {
  buildVerdict,
  extractSeamId,
  type HostPremiseWitnessFinding,
  type HostPremiseWitnessSource,
  type HostPremiseWitnessViolationCode,
  refuseHostPremiseWitness,
  schemaOps,
  type VerdictShape,
} from "./schema.ts";

const { formatCanonicalSchemaError, refuseWithSeamId } = schemaOps;

const pushV = (
  violations: Array<HostPremiseWitnessFinding>,
  code: HostPremiseWitnessViolationCode,
  theorem: string,
  subject: string,
  message: string
): void => {
  violations.push({ code, theorem, subject, message });
};

const groupByKey = <T>(
  items: ReadonlyArray<T>,
  keyOf: (item: T) => string
): Map<string, Array<T>> => {
  const groups = new Map<string, Array<T>>();
  for (const item of items) {
    const key = keyOf(item);
    const g = groups.get(key);
    if (g === undefined) groups.set(key, [item]);
    else g.push(item);
  }
  return groups;
};

const buildCatalogIndex = (
  sortedCatalog: ReadonlyArray<CatalogEntryShape>,
  violations: Array<HostPremiseWitnessFinding>
) => {
  const catalogGroups = groupByKey(sortedCatalog, (c) => c.theorem);
  const catalogMap = new Map<string, CatalogEntryShape>();
  const duplicateCatalogIds = new Set<string>();
  const checkedCatalogIds = new Set<string>();
  for (const [name, group] of catalogGroups) {
    checkedCatalogIds.add(name);
    if (group.length > 1) {
      duplicateCatalogIds.add(name);
      pushV(
        violations,
        "duplicate-theorem",
        name,
        "theoremCatalog",
        `Duplicate discharging theorem in catalog: ${name}`
      );
      continue;
    }
    const c = group[0];
    if (c !== undefined) catalogMap.set(name, c);
  }
  return { catalogMap, duplicateCatalogIds, checkedCatalogIds };
};

const pushEvalOutcomeViolation = (
  evalRes: ConstraintEvalOutcome,
  tName: string,
  hpId: string,
  fixture: FixtureShape,
  violations: Array<HostPremiseWitnessFinding>
): boolean => {
  if (evalRes._tag === "type-mismatch") {
    pushV(
      violations,
      "host-premise-type-mismatch",
      tName,
      hpId,
      evalRes.message
    );
    return false;
  }
  if (evalRes._tag === "unsatisfied") {
    pushV(
      violations,
      "host-premise-unsatisfied",
      tName,
      hpId,
      `Live-chain fixture ${fixture.fixtureId} (${fixture.cluster}@${String(fixture.slotOrBlock)}) refutes premise ${hpId}: ${evalRes.message}`
    );
    return false;
  }
  return true;
};

const nonStandardAxioms = (
  axioms: ReadonlyArray<string>
): ReadonlyArray<string> =>
  sortStrings(
    Arr.dedupe(
      Arr.filter(
        axioms,
        (ax) =>
          ax !== "sorryAx" && ax !== "admit" && !STANDARD_AXIOM_SET.has(ax)
      )
    )
  );

const hasSorryAxiomFn = (axioms: ReadonlyArray<string>): boolean =>
  Arr.some(axioms, (ax) => ax === "sorryAx" || ax === "admit");

const evalReporter = (violations: Array<HostPremiseWitnessFinding>) => ({
  emptyTheorems: () =>
    pushV(
      violations,
      "empty-theorems",
      "<input>",
      "theorems",
      "Refinement theorems list must not be empty"
    ),
  emptyFixtures: () =>
    pushV(
      violations,
      "empty-fixtures",
      "<input>",
      "fixtures",
      "Live-chain host parameter fixtures list must not be empty"
    ),
  emptyCatalog: () =>
    pushV(
      violations,
      "empty-theorem-catalog",
      "<input>",
      "theoremCatalog",
      "Discharging theorem catalog must not be empty"
    ),
  missingRefSlot: () =>
    pushV(
      violations,
      "host-fixture-stale",
      "<input>",
      "referenceSlot",
      "referenceSlot is required whenever maxFixtureAgeSlots or any fixture maxAgeSlots is declared"
    ),
  dupFixture: (id: string) =>
    pushV(
      violations,
      "duplicate-fixture",
      "<fixture>",
      id,
      `Duplicate live-chain fixture id: ${id}`
    ),
  unhashed: (id: string) =>
    pushV(
      violations,
      "host-fixture-unhashed",
      "<fixture>",
      id,
      `Fixture ${id} uses a degenerate all-zero snapshotHash`
    ),
  ahead: (id: string, slot: number, ref: number) =>
    pushV(
      violations,
      "host-fixture-stale",
      "<fixture>",
      id,
      `Fixture ${id} slot ${String(slot)} is ahead of referenceSlot ${String(ref)}`
    ),
  stale: (id: string, slot: number, ref: number, maxAge: number) =>
    pushV(
      violations,
      "host-fixture-stale",
      "<fixture>",
      id,
      `Fixture ${id} slot ${String(slot)} is stale relative to referenceSlot ${String(ref)} (age ${String(ref - slot)} > max ${String(maxAge)})`
    ),
  dupTheorem: (tName: string) =>
    pushV(
      violations,
      "duplicate-theorem",
      tName,
      "theorems",
      `Duplicate refinement theorem declaration: ${tName}`
    ),
  noHostPremises: (tName: string) =>
    pushV(
      violations,
      "host-premise-missing-witness",
      tName,
      "hostPremises",
      `Refinement theorem ${tName} declares no host premises`
    ),
  dupHp: (tName: string, hpId: string) =>
    pushV(
      violations,
      "duplicate-host-premise",
      tName,
      hpId,
      `Duplicate host premise ${hpId} on theorem ${tName}`
    ),
  malformedConstraint: (tName: string, hpId: string, err: string) =>
    pushV(
      violations,
      "malformed-constraint",
      tName,
      hpId,
      `Host premise ${hpId} has malformed constraint: ${err}`
    ),
  inconsistentExpr: (tName: string, hpId: string, err: string) =>
    pushV(
      violations,
      "malformed-constraint",
      tName,
      hpId,
      `Host premise ${hpId} has inconsistent assumedExpression: ${err}`
    ),
  noWitnessId: (tName: string, hpId: string, param: string) =>
    pushV(
      violations,
      "host-premise-missing-witness",
      tName,
      hpId,
      `Host premise ${hpId} (${param}) has no witnessFixtureId`
    ),
  missingFixture: (tName: string, hpId: string, fixId: string) =>
    pushV(
      violations,
      "host-premise-missing-witness",
      tName,
      hpId,
      `Host premise ${hpId} references missing live-chain fixture ${fixId}`
    ),
  paramMismatch: (
    tName: string,
    hpId: string,
    fixId: string,
    recParam: string,
    expParam: string
  ) =>
    pushV(
      violations,
      "host-premise-parameter-mismatch",
      tName,
      hpId,
      `Fixture ${fixId} records parameter '${recParam}', expected '${expParam}'`
    ),
  unwitnessedConst: (tName: string, constant: string) =>
    pushV(
      violations,
      "host-constant-unwitnessed",
      tName,
      constant,
      `Assumed host constant '${constant}' on theorem ${tName} lacks a satisfied live-chain witness`
    ),
  noCompleteness: (tName: string) =>
    pushV(
      violations,
      "completeness-discharge-missing",
      tName,
      "completenessPremises",
      `Refinement theorem ${tName} declares no completeness premises`
    ),
  dupCp: (tName: string, cpId: string) =>
    pushV(
      violations,
      "duplicate-completeness-premise",
      tName,
      cpId,
      `Duplicate completeness premise ${cpId} on theorem ${tName}`
    ),
  noDischarging: (tName: string, cpId: string, pred: string, inv: string) =>
    pushV(
      violations,
      "completeness-discharge-missing",
      tName,
      cpId,
      `Completeness premise ${cpId} (${pred}) has no discharging theorem from ${inv}`
    ),
  missingDischarging: (tName: string, cpId: string, thm: string) =>
    pushV(
      violations,
      "completeness-discharge-missing",
      tName,
      cpId,
      `Completeness premise ${cpId} references missing discharging theorem ${thm}`
    ),
  forHp: (tName: string, hpId: string) => ({
    malformed: (err: string) =>
      pushV(
        violations,
        "malformed-constraint",
        tName,
        hpId,
        `Host premise ${hpId} has malformed constraint: ${err}`
      ),
    inconsistent: (err: string) =>
      pushV(
        violations,
        "malformed-constraint",
        tName,
        hpId,
        `Host premise ${hpId} has inconsistent assumedExpression: ${err}`
      ),
    noWitness: (param: string) =>
      pushV(
        violations,
        "host-premise-missing-witness",
        tName,
        hpId,
        `Host premise ${hpId} (${param}) has no witnessFixtureId`
      ),
    missingFixture: (fixId: string) =>
      pushV(
        violations,
        "host-premise-missing-witness",
        tName,
        hpId,
        `Host premise ${hpId} references missing live-chain fixture ${fixId}`
      ),
    paramMismatch: (fixId: string, recParam: string, expParam: string) =>
      pushV(
        violations,
        "host-premise-parameter-mismatch",
        tName,
        hpId,
        `Fixture ${fixId} records parameter '${recParam}', expected '${expParam}'`
      ),
  }),
});

const hasFreshnessBound = (
  input: InputShape,
  fixtures: ReadonlyArray<FixtureShape>
): boolean =>
  input.maxFixtureAgeSlots !== undefined ||
  Arr.some(fixtures, (f) => f.maxAgeSlots !== undefined);

const runVerifySources = (args: {
  readonly theorems: ReadonlyArray<TheoremEntryShape>;
  readonly catalog: ReadonlyArray<CatalogEntryShape>;
  readonly sources: ReadonlyArray<HostPremiseWitnessSource>;
  readonly violations: Array<HostPremiseWitnessFinding>;
  readonly parseDecls: (content: string) => ReadonlyArray<LeanProofDecl>;
  readonly checkMatching: (
    theorem: string,
    sourcePath: string,
    matching: ReadonlyArray<LeanProofDecl>
  ) => void;
}): void => {
  const sourceMap = new Map(
    Arr.map(args.sources, (s) => [s.path, s.content] as const)
  );
  const declCache = new Map<string, ReadonlyArray<LeanProofDecl>>();
  const declsOf = (file: string, text: string) => {
    const hit = declCache.get(file);
    if (hit !== undefined) return hit;
    const decls = args.parseDecls(text);
    declCache.set(file, decls);
    return decls;
  };
  const checkOne = (theorem: string, sourcePath: string | undefined): void => {
    if (sourcePath === undefined) return;
    const content = sourceMap.get(sourcePath);
    if (content === undefined || content === null) {
      pushV(
        args.violations,
        "unresolved-source",
        theorem,
        sourcePath,
        `Declared Lean source file ${sourcePath} is missing, unreadable, or escaped cwd`
      );
      return;
    }
    if (!content.isWellFormed()) {
      pushV(
        args.violations,
        "unresolved-source",
        theorem,
        sourcePath,
        `Declared Lean source file ${sourcePath} contains malformed UTF-16`
      );
      return;
    }
    const matching = Arr.filter(
      declsOf(sourcePath, content),
      (d) => d.qualifiedName === theorem
    );
    args.checkMatching(theorem, sourcePath, matching);
    if (matching.length > 0 && Arr.some(matching, (d) => !d.hasProof)) {
      pushV(
        args.violations,
        "unwired-theorem-symbol",
        theorem,
        sourcePath,
        `Lean theorem declaration ${theorem} in ${sourcePath} has no proof body`
      );
    }
  };
  for (const t of args.theorems) checkOne(t.theorem, t.sourcePath);
  for (const c of args.catalog) checkOne(c.theorem, c.sourcePath);
};

const sourceUnwired = (
  violations: Array<HostPremiseWitnessFinding>,
  theorem: string,
  sourcePath: string
): void =>
  pushV(
    violations,
    "unwired-theorem-symbol",
    theorem,
    sourcePath,
    `Lean theorem/lemma declaration ${theorem} not found outside comments and strings in ${sourcePath}`
  );

const sourceSorry = (
  violations: Array<HostPremiseWitnessFinding>,
  theorem: string,
  sourcePath: string
): void =>
  pushV(
    violations,
    "completeness-discharge-sorry",
    theorem,
    sourcePath,
    `Lean theorem declaration ${theorem} in ${sourcePath} uses sorry/admit in its proof body`
  );

export interface EvalCounters {
  hostPremises: number;
  witnessedHostPremises: number;
  completenessPremises: number;
  dischargedCompletenessPremises: number;
  targetsChecked: number;
  targetsIntact: number;
}

const newCounters = (): EvalCounters => ({
  hostPremises: 0,
  witnessedHostPremises: 0,
  completenessPremises: 0,
  dischargedCompletenessPremises: 0,
  targetsChecked: 0,
  targetsIntact: 0,
});

const forEachUnique = <T>(
  items: ReadonlyArray<T>,
  keyOf: (item: T) => string,
  onDup: (id: string) => void,
  onItem: (id: string, item: T) => void
): void => {
  for (const [id, group] of groupByKey(items, keyOf)) {
    if (group.length > 1) {
      onDup(id);
      continue;
    }
    const item = group[0];
    if (item !== undefined) onItem(id, item);
  }
};

const finishVerdict = (args: {
  readonly input: InputShape;
  readonly inputDigest: H;
  readonly sources: ReadonlyArray<HostPremiseWitnessSource> | undefined;
  readonly checkedTheoremIds: ReadonlySet<string>;
  readonly checkedFixtureIds: ReadonlySet<string>;
  readonly checkedCatalogIds: ReadonlySet<string>;
  readonly counters: EvalCounters;
  readonly violations: ReadonlyArray<HostPremiseWitnessFinding>;
}): VerdictShape =>
  buildVerdict({
    seamId: args.input.seamId,
    inputDigest: args.inputDigest,
    sourcesDigest:
      args.sources === undefined
        ? null
        : computeHostPremiseWitnessSourcesDigest(args.sources),
    checkedTheorems: Arr.fromIterable(args.checkedTheoremIds),
    checkedFixtures: Arr.fromIterable(args.checkedFixtureIds),
    checkedCatalogTheorems: Arr.fromIterable(args.checkedCatalogIds),
    totals: {
      theorems: args.checkedTheoremIds.size,
      ...args.counters,
    },
    violations: args.violations,
  });

const makeEntrypoints = <A, I>(args: {
  readonly schema: S.Codec<A, I>;
  readonly decodeStrictFn: (
    raw: unknown
  ) => Result.Result<A, { readonly message: string }>;
  readonly canonicalizePath: (text: string) => string;
  readonly checkGuard: (v: unknown, d: number, p: string) => string | null;
  readonly checkSources: (
    s: ReadonlyArray<HostPremiseWitnessSource>
  ) => string | null;
  readonly evaluateDecoded: (
    input: A,
    sources?: ReadonlyArray<HostPremiseWitnessSource>
  ) => VerdictShape;
}) => {
  const decodeCanonical = (raw: unknown): Result.Result<A, string> => {
    const decoded = args.decodeStrictFn(raw);
    if (Result.isSuccess(decoded)) return Result.succeed(decoded.success);
    const allDecoded = S.decodeUnknownResult(args.schema)(raw, {
      onExcessProperty: "error",
      errors: "all",
    });
    const rawMessage = Result.isFailure(allDecoded)
      ? allDecoded.failure.message
      : decoded.failure.message;
    return Result.fail(
      formatCanonicalSchemaError(rawMessage, args.canonicalizePath)
    );
  };
  const decodeJson = (raw: string): Result.Result<A, string> => {
    const parsed = parseStrictJson(raw);
    if (Result.isFailure(parsed)) return Result.fail(parsed.failure.message);
    const guardErr = args.checkGuard(parsed.success, 0, "$");
    if (guardErr !== null)
      return Result.fail(`Invalid host-premise-witness input: ${guardErr}`);
    return Result.mapError(
      decodeCanonical(parsed.success),
      (msg) => `Invalid host-premise-witness input: ${msg}`
    );
  };
  const evaluateSeam = (raw: unknown): VerdictShape => {
    const guardErr = args.checkGuard(raw, 0, "$");
    if (guardErr !== null)
      return refuseWithSeamId(
        `Invalid host-premise-witness input: ${guardErr}`,
        extractSeamId(raw)
      );
    const decoded = decodeCanonical(raw);
    if (Result.isFailure(decoded))
      return refuseWithSeamId(
        `Invalid host-premise-witness input: ${decoded.failure}`,
        extractSeamId(raw)
      );
    return args.evaluateDecoded(decoded.success);
  };
  const evaluateSeamWithSources = (input: {
    readonly input: unknown;
    readonly sources: ReadonlyArray<HostPremiseWitnessSource>;
  }): VerdictShape => {
    const guardErr = args.checkGuard(input.input, 0, "$");
    if (guardErr !== null)
      return refuseWithSeamId(
        `Invalid host-premise-witness input: ${guardErr}`,
        extractSeamId(input.input)
      );
    const sourcesErr = args.checkSources(input.sources);
    if (sourcesErr !== null)
      return refuseWithSeamId(
        `Invalid host-premise-witness sources: ${sourcesErr}`,
        extractSeamId(input.input)
      );
    const decoded = decodeCanonical(input.input);
    if (Result.isFailure(decoded))
      return refuseWithSeamId(
        `Invalid host-premise-witness input: ${decoded.failure}`,
        extractSeamId(input.input)
      );
    return args.evaluateDecoded(decoded.success, input.sources);
  };
  const evaluateSeamJson = (raw: string): VerdictShape => {
    const parsed = parseStrictJson(raw);
    if (Result.isFailure(parsed))
      return refuseHostPremiseWitness(parsed.failure.message);
    return evaluateSeam(parsed.success);
  };
  return {
    decodeJson,
    evaluateSeam,
    evaluateSeamJson,
    evaluateSeamWithSources,
  };
};

export const evalOps = {
  buildCatalogIndex,
  evalReporter,
  finishVerdict,
  forEachUnique,
  groupByKey,
  hasFreshnessBound,
  hasSorryAxiomFn,
  makeEntrypoints,
  newCounters,
  nonStandardAxioms,
  pushEvalOutcomeViolation,
  pushV,
  runVerifySources,
  sourceSorry,
  sourceUnwired,
};
