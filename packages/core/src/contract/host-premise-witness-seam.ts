import * as Arr from "effect/Array";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import * as Ct from "./host-premise-witness-seam/constants.ts";
import {
  type CatalogEntryShape,
  constraintOps,
  type ConstraintShape,
  type FixtureShape,
  type TheoremEntryShape,
} from "./host-premise-witness-seam/constraints.ts";
import { evalOps as Eh } from "./host-premise-witness-seam/eval-helpers.ts";
import {
  type LeanProofDecl,
  leanParserOps as Lp,
} from "./host-premise-witness-seam/lean-parser.ts";
import {
  type DischargeClosureReport,
  refinementOps as Rf,
} from "./host-premise-witness-seam/refinement.ts";
import * as Sc from "./host-premise-witness-seam/schema.ts";
import { NonBlankWellFormedString as NB } from "./seam-value.ts";
import { isConfinedPath } from "./source-glob.ts";
import { decodeStrict, Sha256Digest as H, kit } from "./text.ts";

export {
  HOST_PREMISE_WITNESS_SCHEMA_VERSION,
  MAX_HOST_PREMISE_DECIMAL_CHARS,
  MAX_HOST_PREMISE_JSON_DEPTH,
  MAX_HOST_PREMISE_RAW_ITEMS,
  MAX_HOST_PREMISE_SOURCE_CHARS,
  MAX_HOST_PREMISE_SOURCE_PATH_LENGTH,
  MAX_HOST_PREMISE_SOURCES,
  MAX_HOST_PREMISE_SYMBOL_LENGTH,
} from "./host-premise-witness-seam/constants.ts";
export {
  computeHostPremiseWitnessSourcesDigest,
  hostPremiseWitnessSourcePaths,
} from "./host-premise-witness-seam/constraints.ts";
export {
  CompletenessPremiseDeclaration,
  HostObservationPhase,
  HostPremiseWitnessFinding,
  type HostPremiseWitnessSource,
  HostPremiseWitnessTotals,
  HostPremiseWitnessViolationCode,
  HostStateRole,
  RefinementObservationSpec,
  RefinementTargetSpec,
  refuseHostPremiseWitness,
} from "./host-premise-witness-seam/schema.ts";

const { Struct: St, Array: A, Literal: L, Boolean: B } = S;
const {
  FORBIDDEN_KEYS,
  LEAN_PROOF_DECL_KINDS,
  MAX_HOST_PREMISE_SYMBOL_LENGTH,
  normalizeWs,
  PATH_PART,
  SCHEMA_INDEX_RE,
  sortStrings,
  stripBalancedOuterParens,
  ZERO_SHA256,
} = Ct;

const parseExactRational = (raw: string): Ct.ExactRational | null => {
  if (
    typeof raw !== "string" ||
    raw.length === 0 ||
    raw.length > Ct.MAX_HOST_PREMISE_DECIMAL_CHARS
  )
    return null;
  const dec = Ct.DECIMAL_RE.exec(raw);
  if (dec !== null) {
    const sign = dec[1] === "-" ? -1n : 1n;
    const whole = dec[2] ?? "0";
    const frac = dec[3] ?? "";
    const magnitude = BigInt(`${whole}${frac}`);
    if (magnitude === 0n && sign < 0n) return null;
    return Ct.constantOps.reduceRational(
      sign * magnitude,
      Ct.pow10(frac.length)
    );
  }
  return Ct.parseRationalSlash(raw);
};

const compareRationals = (a: Ct.ExactRational, b: Ct.ExactRational): number => {
  const lhs = a.num * b.den;
  const rhs = b.num * a.den;
  if (lhs < rhs) return -1;
  if (lhs > rhs) return 1;
  return 0;
};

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
    if (p.length > Ct.MAX_HOST_PREMISE_SOURCE_PATH_LENGTH)
      return `path length must not exceed ${String(Ct.MAX_HOST_PREMISE_SOURCE_PATH_LENGTH)} characters`;
    return (
      (isConfinedPath(p) &&
        Arr.every(Str.split("/")(p), (part) => PATH_PART.test(part))) ||
      "path must be a normalized repo-relative file"
    );
  })
);
export type HostPremiseRepoPath = typeof HostPremiseRepoPath.Type;

export const {
  HostParameterValue,
  HostPremiseConstraint,
  HostParameterFixture,
  HostPremiseDeclaration,
  DischargingTheoremRecord,
  RefinementTheoremEntry,
  HostPremiseWitnessInput,
} = Sc.schemaOps.buildDomainSchemas(
  HostExactNumber,
  HostPremiseSymbol,
  HostPremiseRepoPath
);
export type HostParameterValue = typeof HostParameterValue.Type;
export type HostPremiseConstraint = typeof HostPremiseConstraint.Type;
export type HostParameterFixture = typeof HostParameterFixture.Type;
export type HostPremiseDeclaration = typeof HostPremiseDeclaration.Type;
export type DischargingTheoremRecord = typeof DischargingTheoremRecord.Type;
export type RefinementTheoremEntry = typeof RefinementTheoremEntry.Type;
export type HostPremiseWitnessInput = typeof HostPremiseWitnessInput.Type;

export const HostPremiseWitnessVerdict = St({
  schemaVersion: L(Ct.HOST_PREMISE_WITNESS_SCHEMA_VERSION),
  seamId: NB,
  accepted: B,
  inputDigest: S.NullOr(H),
  sourcesDigest: S.NullOr(H),
  checkedTheorems: A(NB),
  checkedFixtures: A(NB),
  checkedCatalogTheorems: A(NB),
  totals: Sc.HostPremiseWitnessTotals,
  violations: A(Sc.HostPremiseWitnessFinding),
  verdictDigest: H,
}).check(
  S.makeFilter((v) =>
    v.accepted === (v.violations.length === 0)
      ? undefined
      : "accepted iff zero violations"
  )
);
export type HostPremiseWitnessVerdict = typeof HostPremiseWitnessVerdict.Type;

const canonicalizeSchemaPath = (text: string): string =>
  Str.replace(
    Ct.SOURCE_ENTRY_INDEX_RE,
    "Source entry *"
  )(Str.replace(SCHEMA_INDEX_RE, "[*]")(text));

const formatCanonicalMessages = (messages: ReadonlyArray<string>): string =>
  Sc.schemaOps.formatCanonicalMessages(messages, canonicalizeSchemaPath);

const checkRawValueGuard = (
  v: unknown,
  d: number,
  p: string
): string | null => {
  const errors: Array<string> = [];
  Rf.walkRawValueGuard(v, d, p, errors, (key) => {
    if (FORBIDDEN_KEYS.has(key)) return true;
    return false;
  });
  return errors.length === 0 ? null : formatCanonicalMessages(errors);
};

const checkRawSourcesBounds = (
  sources: ReadonlyArray<Sc.HostPremiseWitnessSource>
): string | null =>
  Rf.walkSourcesBounds(
    sources,
    formatCanonicalMessages,
    (seenPaths, srcPath, errors) => {
      if (seenPaths.has(srcPath))
        errors.push(`Duplicate source path "${srcPath}"`);
      else seenPaths.add(srcPath);
    }
  );

export const decodeHostPremiseWitnessInput = decodeStrict(
  HostPremiseWitnessInput
);

const canonicalCatalogEntry = (e: CatalogEntryShape): S.JsonObject => ({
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

const cOps = constraintOps.makeConstraintOps(
  parseExactRational,
  compareRationals,
  canonicalCatalogEntry
);
const {
  checkAssumedExpressionMatchesConstraint,
  evaluateConstraint,
  valueCanonicalKey,
} = cOps;

export const computeHostPremiseWitnessInputDigest = (
  input: HostPremiseWitnessInput
): H => cOps.computeInputDigest(input);

const checkConstraintWellFormed = (c: ConstraintShape): string | null => {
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

const normalizeExprForCompare = (raw: string): string =>
  stripBalancedOuterParens(raw);

const analyzeDischargeClosure = (
  startTheorem: string,
  refinementTheorem: string,
  catalogMap: ReadonlyMap<string, CatalogEntryShape>,
  duplicateCatalogIds: ReadonlySet<string>
): DischargeClosureReport =>
  Rf.walkDischargeClosure(
    startTheorem,
    refinementTheorem,
    catalogMap,
    duplicateCatalogIds,
    (deps, onDep) => {
      for (const dep of deps) onDep(dep);
    }
  );

const verifyRefinementTarget = (
  theoremName: string,
  target: Sc.RefinementTargetSpec | undefined,
  violations: Array<Sc.HostPremiseWitnessFinding>
): boolean => {
  const rv = Rf.refReporter(violations, theoremName);
  if (target === undefined) {
    rv.missingTarget();
    return false;
  }
  let intact = true;
  const bad = (fn: () => void) => {
    intact = false;
    fn();
  };
  const { expectedLoweredVar, abstractVar, observedLhs, observedRhs } = target;
  if (expectedLoweredVar === abstractVar)
    bad(() => rv.sameVar(expectedLoweredVar, abstractVar));
  const lhsExprNorm =
    observedLhs === undefined
      ? ""
      : normalizeExprForCompare(observedLhs.expression);
  const rhsExprNorm =
    observedRhs === undefined
      ? ""
      : normalizeExprForCompare(observedRhs.expression);
  if (observedLhs === undefined) bad(() => rv.missingLhs());
  else {
    if (
      observedLhs.stateRole !== "lowered" ||
      observedLhs.stateVar === abstractVar ||
      observedLhs.stateVar !== expectedLoweredVar
    )
      bad(() => rv.weakLhs(observedLhs, expectedLoweredVar));
    if (observedLhs.phase !== "after") bad(() => rv.dropLhs(observedLhs.phase));
    if (
      !Rf.checkLhsExprDetails(
        theoremName,
        expectedLoweredVar,
        abstractVar,
        observedLhs,
        lhsExprNorm,
        violations
      )
    )
      intact = false;
  }
  if (observedRhs !== undefined) {
    if (observedRhs.stateRole !== "abstract")
      bad(() => rv.weakRhsRole(observedRhs, abstractVar));
    if (observedRhs.stateVar !== abstractVar)
      bad(() => rv.weakRhsVar(observedRhs.stateVar, abstractVar));
    if (
      !Rf.checkRhsExprDetails(
        theoremName,
        abstractVar,
        observedLhs,
        observedRhs,
        lhsExprNorm,
        rhsExprNorm,
        violations
      )
    )
      intact = false;
  }
  const eqSides = Ct.constantOps.splitTopLevelEquality(
    stripBalancedOuterParens(target.conclusionSignature),
    normalizeWs
  );
  if (eqSides === null) {
    rv.badEqSig(target.conclusionSignature);
    return false;
  }
  const [rawLhs, rawRhs] = eqSides;
  const lhsNorm = normalizeExprForCompare(rawLhs);
  const rhsNorm = normalizeExprForCompare(rawRhs);
  const isTautology = lhsNorm === rhsNorm;
  if (isTautology) bad(() => rv.tautSig(lhsNorm));
  let lhsViewViolation = false;
  for (const vm of Ct.extractViewMatches(rawLhs)) {
    if (vm.variable === abstractVar || vm.variable !== expectedLoweredVar) {
      lhsViewViolation = true;
      bad(() => rv.weakView(expectedLoweredVar, vm.variable, vm.phase));
    }
    if (vm.phase !== "after") {
      lhsViewViolation = true;
      bad(() => rv.dropView(vm.variable, vm.phase));
    }
  }
  const tailOk = Rf.checkConclusionTail({
    theoremName,
    abstractVar,
    observedLhs,
    observedRhs,
    rawLhs,
    rawRhs,
    lhsNorm,
    rhsNorm,
    lhsExprNorm,
    rhsExprNorm,
    isTautology,
    lhsViewViolation,
    violations,
  });
  return intact && tailOk;
};

const stripLeanCommentsAndStrings = (content: string): string =>
  Lp.stripLeanStep(content, (blockDepth) => {
    if (blockDepth > 0) return true;
    return false;
  });

const parseLeanProofDeclarations = (
  sanitized: string
): ReadonlyArray<LeanProofDecl> =>
  Lp.walkLeanDecls(
    sanitized,
    (kw) => {
      const isProofDecl = LEAN_PROOF_DECL_KINDS.has(kw);
      return isProofDecl;
    },
    (kw) => {
      if (kw === "namespace") return true;
      return false;
    }
  );

const verifySources = (
  theorems: ReadonlyArray<TheoremEntryShape>,
  catalog: ReadonlyArray<CatalogEntryShape>,
  sources: ReadonlyArray<Sc.HostPremiseWitnessSource>,
  violations: Array<Sc.HostPremiseWitnessFinding>
): void =>
  Eh.runVerifySources({
    theorems,
    catalog,
    sources,
    violations,
    parseDecls: (text) =>
      parseLeanProofDeclarations(stripLeanCommentsAndStrings(text)),
    checkMatching: (theorem, sourcePath, matching) => {
      if (matching.length === 0) {
        Eh.sourceUnwired(violations, theorem, sourcePath);
        return;
      }
      if (Arr.some(matching, (d) => d.hasSorry))
        Eh.sourceSorry(violations, theorem, sourcePath);
    },
  });

const evaluateDecoded = (
  input: HostPremiseWitnessInput,
  sources?: ReadonlyArray<Sc.HostPremiseWitnessSource>
): HostPremiseWitnessVerdict => {
  const violations: Array<Sc.HostPremiseWitnessFinding> = [];
  const r = Eh.evalReporter(violations);
  const { sortedFixtures, sortedCatalog, sortedTheorems } =
    cOps.sortInput(input);
  if (sortedTheorems.length === 0) r.emptyTheorems();
  if (sortedFixtures.length === 0) r.emptyFixtures();
  if (sortedCatalog.length === 0) r.emptyCatalog();
  const hasAnyFreshnessBound = Eh.hasFreshnessBound(input, sortedFixtures);
  if (hasAnyFreshnessBound && input.referenceSlot === undefined)
    r.missingRefSlot();

  const fixtureMap = new Map<string, FixtureShape>();
  const duplicateFixtureIds = new Set<string>();
  const checkedFixtureIds = new Set<string>();
  Eh.forEachUnique(
    sortedFixtures,
    (f) => f.fixtureId,
    (id) => {
      checkedFixtureIds.add(id);
      duplicateFixtureIds.add(id);
      r.dupFixture(id);
    },
    (id, f) => {
      checkedFixtureIds.add(id);
      fixtureMap.set(id, f);
      if (f.snapshotHash === ZERO_SHA256) r.unhashed(id);
      if (input.referenceSlot !== undefined) {
        const ref = input.referenceSlot;
        const maxAge = f.maxAgeSlots ?? input.maxFixtureAgeSlots;
        if (f.slotOrBlock > ref) r.ahead(id, f.slotOrBlock, ref);
        else if (maxAge !== undefined && ref - f.slotOrBlock > maxAge)
          r.stale(id, f.slotOrBlock, ref, maxAge);
      }
    }
  );
  const { catalogMap, duplicateCatalogIds, checkedCatalogIds } =
    Eh.buildCatalogIndex(sortedCatalog, violations);
  const checkedTheoremIds = new Set<string>();
  const counters = Eh.newCounters();

  Eh.forEachUnique(
    sortedTheorems,
    (t) => t.theorem,
    (tName) => {
      checkedTheoremIds.add(tName);
      r.dupTheorem(tName);
    },
    (tName, t) => {
      checkedTheoremIds.add(tName);
      const sortedHostPremises = cOps.sortHp(t);
      if (sortedHostPremises.length === 0) r.noHostPremises(tName);
      const witnessedParameters = new Set<string>();
      Eh.forEachUnique(
        sortedHostPremises,
        (h) => h.premiseId,
        (hpId) => r.dupHp(tName, hpId),
        (hpId, hp) => {
          counters.hostPremises += 1;
          const hr = r.forHp(tName, hpId);
          const constraintErr = checkConstraintWellFormed(hp.constraint);
          if (constraintErr !== null) return hr.malformed(constraintErr);
          const assumedExprErr = checkAssumedExpressionMatchesConstraint(hp);
          if (assumedExprErr !== null) return hr.inconsistent(assumedExprErr);
          if (hp.witnessFixtureId === undefined)
            return hr.noWitness(hp.parameter);
          if (duplicateFixtureIds.has(hp.witnessFixtureId)) return;
          const fixture = fixtureMap.get(hp.witnessFixtureId);
          if (fixture === undefined)
            return hr.missingFixture(hp.witnessFixtureId);
          if (fixture.parameter !== hp.parameter)
            return hr.paramMismatch(
              fixture.fixtureId,
              fixture.parameter,
              hp.parameter
            );
          const evalRes = evaluateConstraint(
            hp.constraint,
            fixture.recordedValue
          );
          if (
            !Eh.pushEvalOutcomeViolation(
              evalRes,
              tName,
              hpId,
              fixture,
              violations
            )
          )
            return;
          counters.witnessedHostPremises += 1;
          witnessedParameters.add(hp.parameter);
        }
      );
      if (t.assumedHostConstants !== undefined) {
        for (const constant of sortStrings(Arr.dedupe(t.assumedHostConstants)))
          if (!witnessedParameters.has(constant))
            r.unwitnessedConst(tName, constant);
      }
      const sortedCompleteness = cOps.sortCp(t);
      if (sortedCompleteness.length === 0) r.noCompleteness(tName);
      Eh.forEachUnique(
        sortedCompleteness,
        (c) => c.premiseId,
        (cpId) => r.dupCp(tName, cpId),
        (cpId, cp) => {
          counters.completenessPremises += 1;
          if (cp.dischargingTheorem === undefined) {
            r.noDischarging(tName, cpId, cp.predicate, cp.topLevelInvariant);
            return;
          }
          if (duplicateCatalogIds.has(cp.dischargingTheorem)) return;
          const dt = catalogMap.get(cp.dischargingTheorem);
          if (dt === undefined) {
            r.missingDischarging(tName, cpId, cp.dischargingTheorem);
            return;
          }
          const cf = Sc.schemaOps.makeCpFailReporter(
            violations,
            tName,
            cpId,
            dt.theorem
          );
          if (!dt.verified) cf.unverified();
          const hasSorryAxiom = Eh.hasSorryAxiomFn(dt.axioms);
          if (dt.usesSorry || hasSorryAxiom) cf.sorry();
          const badAxioms = Eh.nonStandardAxioms(dt.axioms);
          if (badAxioms.length > 0) cf.badAxiom(badAxioms);
          if (dt.premise !== cp.topLevelInvariant)
            cf.premiseMismatch(dt.premise, cp.topLevelInvariant);
          if (dt.conclusion !== cp.predicate)
            cf.conclusionMismatch(dt.conclusion, cp.predicate);
          const closure = analyzeDischargeClosure(
            dt.theorem,
            tName,
            catalogMap,
            duplicateCatalogIds
          );
          if (closure.circular) cf.circular();
          for (const miss of closure.missing) cf.transMissing(miss);
          for (const unv of closure.unverified) cf.transUnverified(unv);
          for (const sry of closure.sorry) cf.transSorry(sry);
          for (const [depName, depBadAxioms] of closure.badAxioms)
            cf.transBadAxiom(depName, depBadAxioms);
          if (cf.isOk()) counters.dischargedCompletenessPremises += 1;
        }
      );
      counters.targetsChecked += 1;
      if (verifyRefinementTarget(tName, t.target, violations))
        counters.targetsIntact += 1;
    }
  );
  if (sources !== undefined)
    verifySources(sortedTheorems, sortedCatalog, sources, violations);
  return Eh.finishVerdict({
    input,
    inputDigest: computeHostPremiseWitnessInputDigest(input),
    sources,
    checkedTheoremIds,
    checkedFixtureIds,
    checkedCatalogIds,
    counters,
    violations,
  });
};

const ep = Eh.makeEntrypoints({
  schema: HostPremiseWitnessInput,
  decodeStrictFn: decodeHostPremiseWitnessInput,
  canonicalizePath: canonicalizeSchemaPath,
  checkGuard: checkRawValueGuard,
  checkSources: checkRawSourcesBounds,
  evaluateDecoded,
});

export const decodeHostPremiseWitnessInputJson = ep.decodeJson;
export const evaluateHostPremiseWitnessSeam = ep.evaluateSeam;
export const evaluateHostPremiseWitnessSeamWithSources =
  ep.evaluateSeamWithSources;
export const evaluateHostPremiseWitnessSeamJson = ep.evaluateSeamJson;
