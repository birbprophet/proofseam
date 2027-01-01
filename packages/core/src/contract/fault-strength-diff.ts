import * as Arr from "effect/Array";
import * as Predicate from "effect/Predicate";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { faultEvalOps as evalOps } from "./fault-strength-diff-eval.ts";
import {
  AttributionToken,
  buildVerdict,
  FAULT_STRENGTH_DIFF_SCHEMA_VERSION,
  faultSchemaOps as sOps,
  type FaultStrengthDiffVerdict,
  type FaultStrengthFinding,
  type FaultStrengthKind,
  type FaultStrengthProfile,
  FaultStrengthWaiver,
  FORBIDDEN_KEYS,
  type IndexedFault,
  NonBlankText,
  PLACEHOLDER_SIGNERS,
  refuse,
  RepoFile,
  SafeText,
  sortedStrings,
  type ValidatedWaiver,
  type WaiverPinInput,
} from "./fault-strength-diff-schema.ts";
import {
  type AnalyzedExpr,
  COMPLEMENT_CMP,
  countConjuncts,
  CRASH_PATTERN,
  faultTokenOps as tokOps,
  findTopLevelComparison,
  hasTopLevelSpanDelimiter,
  isPureLiteralTokens,
  stripOuterParens,
  tokenize,
  withoutFlat,
} from "./fault-strength-diff-tokens.ts";
import { canonicalJson } from "./receipt.ts";
import { parseStrictJson } from "./strict-json.ts";
import { digestOf, type Sha256Digest as H, strict } from "./text.ts";

export {
  FAULT_STRENGTH_DIFF_SCHEMA_VERSION,
  FaultStrengthDiffVerdict,
  FaultStrengthFinding,
  FaultStrengthKind,
  type FaultStrengthProfile,
  FaultStrengthViolationCode,
  FaultStrengthWaiver,
} from "./fault-strength-diff-schema.ts";

const { Struct: St, Array: A, Literal: L, optionalKey: Opt } = S;
const { Boolean: B, Record: R } = S;

export const PlantedFault = St({
  file: SafeText,
  find: SafeText,
  replace: SafeText,
  expectCompileError: Opt(B),
  killedBy: Opt(NonBlankText),
  expectedInvariantId: Opt(AttributionToken),
  expectedErrorCode: Opt(AttributionToken),
});
export type PlantedFault = typeof PlantedFault.Type;

const Json = S.Json;

export const FaultStrengthSuite = S.StructWithRest(
  St({
    covers: Opt(A(SafeText)),
    breaks: A(PlantedFault),
    tests: Opt(A(SafeText)),
  }),
  [R(S.String, Json)]
);
export type FaultStrengthSuite = typeof FaultStrengthSuite.Type;

const ModelSpec = S.StructWithRest(St({ covers: Opt(A(SafeText)) }), [
  R(S.String, Json),
]);

export const FaultStrengthSpecsManifest = St({
  critical: Opt(A(SafeText)),
  arithmetic: Opt(A(SafeText)),
  specs: Opt(R(S.String, ModelSpec)),
  kani: Opt(R(S.String, ModelSpec)),
  proofs: Opt(R(S.String, FaultStrengthSuite)),
  mbt: Opt(R(S.String, FaultStrengthSuite)),
  security: Opt(R(S.String, FaultStrengthSuite)),
});
export type FaultStrengthSpecsManifest = typeof FaultStrengthSpecsManifest.Type;

export const FaultStrengthDiffInput = St({
  schemaVersion: L(FAULT_STRENGTH_DIFF_SCHEMA_VERSION),
  baseSpecs: FaultStrengthSpecsManifest,
  headSpecs: FaultStrengthSpecsManifest,
  waivers: Opt(A(FaultStrengthWaiver)),
});
export type FaultStrengthDiffInput = typeof FaultStrengthDiffInput.Type;

const isBoundaryMutation = (
  removed: ReadonlyArray<string>,
  added: ReadonlyArray<string>
): boolean => tokOps.isBoundaryMutation(removed, added);

const analyzeExpr = (
  rawTokens: ReadonlyArray<string>,
  depth = 0
): AnalyzedExpr => {
  const empty: AnalyzedExpr = {
    norm: "",
    negated: false,
    baseNorm: "",
    constant: undefined,
    taut: false,
  };
  if (depth > 32) return empty;
  const tokens = stripOuterParens(rawTokens);
  if (tokens.length === 0) return empty;

  if (hasTopLevelSpanDelimiter(tokens))
    return evalOps.analyzeSpanDelimited(tokens, depth, analyzeExpr);

  for (const logicOp of ["||", "&&"] as const) {
    const parts = tokOps.splitTopLevel(tokens, logicOp);
    if (parts.length >= 2) {
      const children: Array<AnalyzedExpr> = [];
      const flatItems: Array<AnalyzedExpr> = [];
      let taut = false;
      const posAtoms = new Set<string>();
      const negAtoms = new Set<string>();
      const cmpKeys = new Set<string>();
      const recordItem = (child: AnalyzedExpr): void => {
        if (child.taut || child.constant !== undefined) taut = true;
        if (child.baseNorm !== "") {
          if (child.negated) {
            if (posAtoms.has(child.baseNorm)) taut = true;
            negAtoms.add(child.baseNorm);
          } else {
            if (negAtoms.has(child.baseNorm)) taut = true;
            posAtoms.add(child.baseNorm);
          }
        }
        if (
          child.cmp !== undefined &&
          sOps.checkCmpKeyTaut(
            child.cmp,
            cmpKeys,
            COMPLEMENT_CMP,
            tokOps.canonicalCmpKey
          )
        )
          taut = true;
      };
      for (const part of parts) {
        if (part.length === 0) continue;
        const child = analyzeExpr(part, depth + 1);
        children.push(child);
        recordItem(child);
        if (child.flatOp === logicOp && child.flatItems !== undefined) {
          flatItems.push(withoutFlat(child));
          for (const nested of child.flatItems) {
            flatItems.push(nested);
            recordItem(nested);
          }
        } else {
          flatItems.push(child);
        }
      }
      const norm = Arr.join(
        Arr.map(children, (ch) => ch.norm),
        ` ${logicOp} `
      );
      return {
        norm,
        negated: false,
        baseNorm: norm,
        flatOp: logicOp,
        flatItems,
        constant: undefined,
        taut,
      };
    }
  }

  const cmpHit = findTopLevelComparison(tokens);
  if (
    cmpHit !== undefined &&
    cmpHit.idx > 0 &&
    cmpHit.idx < tokens.length - 1
  ) {
    const lhsTokens = tokens.slice(0, cmpHit.idx);
    const rhsTokens = tokens.slice(cmpHit.idx + 1);
    const lhs = analyzeExpr(lhsTokens, depth + 1);
    const rhs = analyzeExpr(rhsTokens, depth + 1);
    const reflexive = lhs.norm !== "" && lhs.norm === rhs.norm;
    const bothLit =
      isPureLiteralTokens(lhsTokens) && isPureLiteralTokens(rhsTokens);
    const norm = `${lhs.norm} ${cmpHit.op} ${rhs.norm}`;
    return {
      norm,
      negated: false,
      baseNorm: norm,
      cmp: { op: cmpHit.op, lhs: lhs.norm, rhs: rhs.norm },
      constant: sOps.cmpReflexiveConst(cmpHit.op, reflexive, bothLit),
      taut: lhs.taut || rhs.taut || reflexive || bothLit,
    };
  }

  return evalOps.analyzeExprTail(tokens, depth, analyzeExpr);
};

export const classifyPlantedFaultStrength = (
  fault: Pick<PlantedFault, "find" | "replace" | "expectCompileError">
): FaultStrengthProfile => {
  const findTokens = tokenize(fault.find);
  const replaceTokens = tokenize(fault.replace);
  const selectivity = tokOps.computeSelectivity(fault.find, findTokens);
  const shared = tokOps.tokenMultisetOverlap(findTokens, replaceTokens);
  const preservedRatioPct =
    findTokens.length === 0
      ? 0
      : Math.floor((shared * 100) / findTokens.length);

  let kind: FaultStrengthKind;
  let tier: number;

  if (fault.expectCompileError === true) {
    kind = "compile-error-only";
    tier = 0;
  } else if (
    CRASH_PATTERN.test(fault.replace) &&
    !CRASH_PATTERN.test(fault.find)
  ) {
    kind = "unconditional-crash";
    tier = 1;
  } else if (Str.trim(fault.replace) === "") {
    kind = tokOps.isNarrowClauseFragment(fault.find, findTokens)
      ? "narrow-clause-deletion"
      : "unconditional-deletion";
    tier = kind === "narrow-clause-deletion" ? 4 : 2;
  } else if (
    tokOps.introducesCoarseConstantInSlot({
      findTokens,
      replaceTokens,
      find: fault.find,
      replace: fault.replace,
      analyzeExpr,
    })
  ) {
    kind = "coarse-constant";
    tier = 2;
  } else {
    const { removed, added } = tokOps.diffTokens(findTokens, replaceTokens);
    if (isBoundaryMutation(removed, added)) {
      kind = "boundary-operator";
      tier = 7;
    } else {
      ({ kind, tier } = evalOps.classifyNonBoundary({
        find: fault.find,
        findTokens,
        replaceTokens,
        removed,
        added,
      }));
    }
  }

  const preservedConjuncts = tier <= 2 ? 0 : countConjuncts(replaceTokens);
  return sOps.makeProfile({
    kind,
    tier,
    selectivity,
    preservedRatioPct,
    preservedConjuncts,
  });
};

export const computeFaultWaiverPin = (pin: WaiverPinInput): H =>
  digestOf("fault-strength-waiver-pin/1", [
    pin.suite,
    pin.file,
    pin.baseFind,
    pin.baseReplace,
    pin.baseExpectCompileError ?? false,
    pin.headFind,
    pin.headReplace,
    pin.headFind === null ? null : (pin.headExpectCompileError ?? false),
  ]);

const hasForbiddenKeyDeep = (value: unknown, depth = 0): string | undefined => {
  if (depth > 64 || value === null || typeof value !== "object")
    return undefined;
  if (Arr.isArray(value)) {
    for (const item of value) {
      const hit = hasForbiddenKeyDeep(item, depth + 1);
      if (hit !== undefined) return hit;
    }
    return undefined;
  }
  if (!Predicate.isObject(value)) return undefined;
  for (const [key, child] of Rec.toEntries(value)) {
    if (FORBIDDEN_KEYS.has(key)) return key;
    const hit = hasForbiddenKeyDeep(child, depth + 1);
    if (hit !== undefined) return hit;
  }
  return undefined;
};

const baseExactKey = (b: PlantedFault): string =>
  canonicalJson([b.file, b.find, b.replace, b.expectCompileError ?? false]);

const exactKey = (b: PlantedFault): string => sOps.exactKey(b, baseExactKey(b));

const validateFaultEntry = (
  suite: string,
  side: "base" | "head",
  b: PlantedFault
): FaultStrengthFinding | undefined => {
  const pre = sOps.checkFaultPre(suite, side, b);
  if (pre !== undefined) return pre;
  if (b.find === b.replace || Str.trim(b.find) === Str.trim(b.replace))
    return sOps.makeFaultFinding(
      suite,
      side,
      b,
      `Malformed ${side} fault in ${b.file}: find and replace are identical or whitespace-equivalent`
    );
  if (sOps.checkWhitespaceOnlyReplace(b))
    return sOps.makeFaultFinding(
      suite,
      side,
      b,
      `Malformed ${side} fault in ${b.file}: replace is whitespace-only without matching boundary delimiter in find`
    );
  return undefined;
};

const waiverIdentityKey = (w: WaiverPinInput): string =>
  canonicalJson([
    w.suite,
    w.file,
    w.baseFind,
    w.baseReplace,
    w.baseExpectCompileError ?? false,
    w.headFind,
    w.headReplace,
    w.headFind === null ? null : (w.headExpectCompileError ?? false),
  ]);

const validateWaivers = (
  waivers: ReadonlyArray<FaultStrengthWaiver>,
  findings: Array<FaultStrengthFinding>
): ReadonlyMap<string, ValidatedWaiver> => {
  const out = new Map<string, ValidatedWaiver>();
  const shaRe = /^sha256:[0-9a-f]{64}$/u;
  for (const w of evalOps.sortWaivers(waivers)) {
    const fail = sOps.makeWaiverFail(w, findings);
    if (!evalOps.checkWaiverBasicFields(w, fail)) continue;
    if (
      w.headFind === null &&
      w.headExpectCompileError !== undefined &&
      w.headExpectCompileError !== null
    ) {
      fail(
        "invalid-waiver",
        "Removal waiver must not specify a boolean headExpectCompileError"
      );
      continue;
    }
    if (!evalOps.checkWaiverModFields(w, fail)) continue;
    const reasonTrim = Str.trim(w.reason);
    if (reasonTrim.length < 8) {
      fail(
        "invalid-waiver",
        "Waiver reason must be non-blank and at least 8 characters after trimming"
      );
      continue;
    }
    const signerTrim = Str.trim(w.signedOffBy);
    if (
      signerTrim.length < 2 ||
      PLACEHOLDER_SIGNERS.has(Str.toLowerCase(signerTrim))
    ) {
      fail(
        "invalid-waiver",
        "Waiver signedOffBy must name a real non-placeholder approver"
      );
      continue;
    }
    if (w.reason !== reasonTrim || w.signedOffBy !== signerTrim) {
      fail(
        "invalid-waiver",
        "Waiver reason and signedOffBy must not contain leading or trailing whitespace padding"
      );
      continue;
    }
    if (!shaRe.test(w.faultPinDigest)) {
      fail(
        "forged-waiver",
        "Waiver faultPinDigest must be a valid sha256 digest"
      );
      continue;
    }
    const expectedPin = computeFaultWaiverPin(w);
    if (w.faultPinDigest !== expectedPin) {
      fail(
        "forged-waiver",
        `Waiver faultPinDigest mismatch: expected ${expectedPin}`
      );
      continue;
    }
    const key = waiverIdentityKey(w);
    if (out.has(key)) {
      fail("duplicate-waiver", "Duplicate waiver for the same pinned fault");
      continue;
    }
    out.set(key, { waiver: w, key, used: false });
  }
  return out;
};

const isSelectivityWeakened = (
  base: IndexedFault,
  head: IndexedFault
): boolean => {
  if (base.fault.find === head.fault.find) return false;
  const baseTrim = Str.trim(base.fault.find);
  const headTrim = Str.trim(head.fault.find);
  if (Str.includes(headTrim)(baseTrim) && headTrim.length < baseTrim.length)
    return true;
  return head.profile.selectivity < base.profile.selectivity;
};

const isStrengthWeakened = (
  base: IndexedFault,
  head: IndexedFault
): boolean => {
  if (
    base.fault.expectedInvariantId !== undefined &&
    head.fault.expectedInvariantId !== base.fault.expectedInvariantId
  )
    return true;
  if (
    base.fault.expectedErrorCode !== undefined &&
    head.fault.expectedErrorCode !== base.fault.expectedErrorCode
  )
    return true;
  if (head.profile.tier < base.profile.tier) return true;
  return sOps.isStrengthWeakenedTail(
    base,
    head,
    isSelectivityWeakened(base, head)
  );
};

const checkDuplicateTriples = (
  suites: ReadonlyMap<string, ReadonlyArray<IndexedFault>>,
  side: "base" | "head",
  findings: Array<FaultStrengthFinding>
): void => {
  const seenTriples = new Map<string, string>();
  for (const suite of sortedStrings(suites.keys())) {
    const faults = suites.get(suite) ?? [];
    for (const entry of faults) {
      const tk = sOps.tripleKey(entry.fault);
      const prevSuite = seenTriples.get(tk);
      if (prevSuite !== undefined) {
        sOps.pushDuplicateTriple(findings, suite, side, entry.fault, prevSuite);
      } else seenTriples.set(tk, suite);
    }
  }
};

const evaluateDecodedFaultStrengthDiff = (
  input: FaultStrengthDiffInput
): FaultStrengthDiffVerdict => {
  const findings: Array<FaultStrengthFinding> = [];

  const baseSuites = evalOps.extractSuites({
    manifest: input.baseSpecs,
    side: "base",
    findings,
    validateFaultEntry,
    classifyPlantedFaultStrength,
  });
  const headSuites = evalOps.extractSuites({
    manifest: input.headSpecs,
    side: "head",
    findings,
    validateFaultEntry,
    classifyPlantedFaultStrength,
  });
  const validatedWaivers = validateWaivers(input.waivers ?? [], findings);

  const baseFaultCount = sOps.countSuiteFaults(baseSuites);
  const headFaultCount = sOps.countSuiteFaults(headSuites);

  if (baseFaultCount === 0) sOps.pushVacuous(findings, "base", baseFaultCount);
  if (headFaultCount === 0) sOps.pushVacuous(findings, "head", baseFaultCount);

  checkDuplicateTriples(baseSuites, "base", findings);
  checkDuplicateTriples(headSuites, "head", findings);

  const waiverConsumer = sOps.makeWaiverConsumer(
    validatedWaivers,
    waiverIdentityKey
  );
  const tryConsumeWaiver = waiverConsumer.consume;

  for (const suite of sortedStrings(baseSuites.keys())) {
    const baseFaults = baseSuites.get(suite) ?? [];
    const headFaults = headSuites.get(suite);
    if (headFaults === undefined) {
      const unwaivedInSuite = evalOps.pushRemovedSuiteFaults({
        suite,
        baseFaults,
        tryConsumeWaiver,
        findings,
      });
      if (unwaivedInSuite > 0 || baseFaults.length === 0) {
        sOps.pushSuiteRemoved(findings, suite, baseFaults);
      }
      continue;
    }

    const baseByFile = evalOps.groupByFile(baseFaults);
    const headByFile = evalOps.groupByFile(headFaults);

    for (const file of sortedStrings(baseByFile.keys())) {
      const { baseList, headList, baseMatched, paired } =
        evalOps.pairFileFaults({
          baseRaw: baseByFile.get(file) ?? [],
          headRaw: headByFile.get(file) ?? [],
          exactKey,
        });

      for (const [bi, hi] of paired) {
        const b = baseList[bi];
        const h = headList[hi];
        if (b === undefined || h === undefined) continue;
        const weakened = isStrengthWeakened(b, h);
        const selWeakened = isSelectivityWeakened(b, h);
        const findChanged = b.fault.find !== h.fault.find;
        if (!weakened && !selWeakened && !findChanged) continue;
        evalOps.pushPairedDiffFinding({
          suite,
          file,
          b,
          h,
          weakened,
          selWeakened,
          findChanged,
          tryConsumeWaiver,
          findings,
        });
      }

      evalOps.pushUnmatchedBaseFindings({
        suite,
        file,
        baseList,
        headList,
        baseMatched,
        tryConsumeWaiver,
        findings,
      });
    }
  }

  for (const v of validatedWaivers.values()) {
    if (v.used) continue;
    sOps.pushStaleWaiver(findings, v.waiver);
  }

  return buildVerdict({
    baseFaultCount,
    headFaultCount,
    checkedSuites: [...baseSuites.keys(), ...headSuites.keys()],
    waivedFaultCount: waiverConsumer.getCount(),
    findings,
  });
};

const decodeDiffInput = S.decodeResult(FaultStrengthDiffInput);
const decodeUnknownDiffInput = S.decodeUnknownResult(FaultStrengthDiffInput);
const decodeUnknownSpecsManifest = S.decodeUnknownResult(
  FaultStrengthSpecsManifest
);
const decodeWaivers = S.decodeResult(S.Array(FaultStrengthWaiver));

export const evaluateFaultStrengthDiff = (
  raw: FaultStrengthDiffInput
): FaultStrengthDiffVerdict => {
  const forbidden = hasForbiddenKeyDeep(raw);
  if (forbidden !== undefined)
    return refuse(`Disallowed prototype key in input: ${forbidden}`);
  const decoded = decodeDiffInput(raw, strict);
  if (Result.isFailure(decoded)) return refuse(decoded.failure.message);
  return evaluateDecodedFaultStrengthDiff(decoded.success);
};

export const decodeFaultStrengthSpecsJson = (
  raw: string
): Result.Result<FaultStrengthSpecsManifest, string> => {
  const parsed = parseStrictJson(raw);
  if (Result.isFailure(parsed)) return Result.fail(parsed.failure.message);
  const forbidden = hasForbiddenKeyDeep(parsed.success);
  if (forbidden !== undefined)
    return Result.fail(`Disallowed prototype key in specs JSON: ${forbidden}`);
  const decoded = decodeUnknownSpecsManifest(parsed.success, strict);
  return Result.isFailure(decoded)
    ? Result.fail(`Invalid specs manifest JSON: ${decoded.failure.message}`)
    : Result.succeed(decoded.success);
};

export const evaluateFaultStrengthDiffJson = (
  raw: string
): FaultStrengthDiffVerdict => {
  const parsed = parseStrictJson(raw);
  if (Result.isFailure(parsed)) return refuse(parsed.failure.message);
  const forbidden = hasForbiddenKeyDeep(parsed.success);
  if (forbidden !== undefined)
    return refuse(`Disallowed prototype key in input JSON: ${forbidden}`);
  const decoded = decodeUnknownDiffInput(parsed.success, strict);
  return Result.isFailure(decoded)
    ? refuse(`Invalid fault-strength-diff input: ${decoded.failure.message}`)
    : evaluateDecodedFaultStrengthDiff(decoded.success);
};

export const evaluateFaultStrengthDiffSpecsJson = (input: {
  readonly baseSpecsJson: string;
  readonly headSpecsJson: string;
  readonly waivers?: ReadonlyArray<FaultStrengthWaiver>;
}): FaultStrengthDiffVerdict =>
  sOps.evaluateSpecsJsonWith({
    ...input,
    decodeSpecs: decodeFaultStrengthSpecsJson,
    hasForbidden: hasForbiddenKeyDeep,
    decodeWaivers: (w) => decodeWaivers(w, strict),
    evaluate: evaluateDecodedFaultStrengthDiff,
  });

export const FaultStrengthRepoFile = RepoFile;
export const FaultStrengthNonBlankText = NonBlankText;
