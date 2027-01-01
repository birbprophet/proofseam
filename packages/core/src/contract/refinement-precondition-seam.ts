import * as Arr from "effect/Array";
import * as Option from "effect/Option";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { canonicalJson } from "./receipt.ts";
import {
  type FormalTransitionEntry,
  refinementEvalOps,
} from "./refinement-precondition-helpers.ts";
import { refinementScanOps } from "./refinement-precondition-scan.ts";
import {
  type DisjointAccountPair,
  type DisjointPairRequirement,
  type FormalRefinementTransition,
  MAX_MISSING_DISJOINT_PAIRS,
  MAX_REFINEMENT_SYMBOL_LENGTH,
  type ProofPreconditionObligation,
  REFINEMENT_PRECONDITION_SCHEMA_VERSION,
  RefinementPreconditionFinding,
  type RefinementPreconditionSource,
  RefinementPreconditionTotals,
  type RefinementPreconditionViolationCode,
  refinementSchemaOps,
  type RefinementTargetKind,
  refuseRefinementPrecondition,
} from "./refinement-precondition-schema.ts";
import { refinementSourceOps } from "./refinement-precondition-sources.ts";
import {
  isNonBlankWellFormed,
  NonBlankWellFormedString as NB,
} from "./seam-value.ts";
import { isConfinedPath } from "./source-glob.ts";
import { parseStrictJson } from "./strict-json.ts";
import {
  decodeStrict,
  digestOf,
  Sha256Digest as H,
  kit,
  sha256Digest,
} from "./text.ts";

export {
  DisjointAccountPair,
  FormalRefinementTransition,
  MAX_MISSING_DISJOINT_PAIRS,
  MAX_REFINEMENT_SYMBOL_LENGTH,
  ProofPreconditionObligation,
  REFINEMENT_PRECONDITION_SCHEMA_VERSION,
  RefinementDischargeStatus,
  RefinementPreconditionFinding,
  RefinementPreconditionKind,
  type RefinementPreconditionSource,
  RefinementPreconditionTotals,
  RefinementPreconditionViolationCode,
  RefinementTargetKind,
  refuseRefinementPrecondition,
} from "./refinement-precondition-schema.ts";

const ev = refinementEvalOps;
const sc = refinementScanOps;
const sh = refinementSchemaOps;
const src = refinementSourceOps;
const { sortStrings, pairKey, collectMissingImplicitPairs } = sh;
const { isIdentChar, hasTrailingUnicodeEscape, codePointAt } = sc;

const RefinementSymbol = NB.check(
  S.makeFilter(
    (s: string) =>
      s.length <= MAX_REFINEMENT_SYMBOL_LENGTH ||
      `symbol length must not exceed ${String(MAX_REFINEMENT_SYMBOL_LENGTH)} characters`
  )
);

const PATH_PART = /^(?!\.{1,2}$)[A-Za-z0-9_@.+-]+$/u;
export const RefinementRepoPath = NB.check(
  S.makeFilter(
    (p: string) =>
      (isConfinedPath(p) &&
        Arr.every(Str.split("/")(p), (part) => PATH_PART.test(part))) ||
      "path must be a normalized repo-relative file"
  )
);
export type RefinementRepoPath = typeof RefinementRepoPath.Type;

export const {
  RuntimePreconditionDischarge,
  RuntimeEntrypointRecord,
  RefinementPreconditionInput,
} = sh.makeRuntimeSchemas(RefinementSymbol, RefinementRepoPath);
export type RuntimePreconditionDischarge =
  typeof RuntimePreconditionDischarge.Type;
export type RuntimeEntrypointRecord = typeof RuntimeEntrypointRecord.Type;
export type RefinementPreconditionInput =
  typeof RefinementPreconditionInput.Type;

export const RefinementPreconditionVerdict = S.Struct({
  schemaVersion: S.Literal(REFINEMENT_PRECONDITION_SCHEMA_VERSION),
  seamId: NB,
  accepted: S.Boolean,
  inputDigest: S.NullOr(H),
  sourcesDigest: S.NullOr(H),
  checkedTransitions: S.Array(NB),
  checkedEntrypoints: S.Array(NB),
  totals: RefinementPreconditionTotals,
  violations: S.Array(RefinementPreconditionFinding),
  verdictDigest: H,
}).check(
  S.makeFilter((v) =>
    v.accepted === (v.violations.length === 0)
      ? undefined
      : "accepted iff zero violations"
  )
);
export type RefinementPreconditionVerdict =
  typeof RefinementPreconditionVerdict.Type;

export const decodeRefinementPreconditionInput = decodeStrict(
  RefinementPreconditionInput
);

export const decodeRefinementPreconditionInputJson = (
  raw: string
): Result.Result<RefinementPreconditionInput, string> => {
  const parsed = parseStrictJson(raw);
  if (Result.isFailure(parsed)) return Result.fail(parsed.failure.message);
  return Result.mapError(
    decodeRefinementPreconditionInput(parsed.success),
    (e) => `Invalid refinement-precondition input: ${e.message}`
  );
};

const missingDisjointPairsFor = (
  req: DisjointPairRequirement,
  verifiedDisjointPairs: ReadonlyArray<DisjointAccountPair> | undefined,
  verifiedSet: ReadonlySet<string> | undefined
): ReadonlyArray<DisjointAccountPair> => {
  if (req._tag === "none") return [];
  if (req._tag === "explicit")
    return ev.missingExplicitPairs(
      req.pairs,
      verifiedDisjointPairs,
      verifiedSet
    );
  const verifiedPairKeys = sh.verifiedPairKeySet(
    verifiedDisjointPairs,
    verifiedSet,
    req.accountSet
  );
  if (verifiedPairKeys.size === req.totalPairs) return [];
  return collectMissingImplicitPairs(
    req.uniqueAccounts,
    verifiedPairKeys,
    MAX_MISSING_DISJOINT_PAIRS
  );
};

const canonicalObligation = (ob: ProofPreconditionObligation) => ({
  id: ob.id,
  kind: ob.kind,
  predicate: ob.predicate,
  requiredChecks: sortStrings(ob.requiredChecks),
  ...src.canonicalObligationExtras(ob),
});

const canonicalDischarge = (d: RuntimePreconditionDischarge) => ({
  obligationId: d.obligationId,
  kind: d.kind,
  status: d.status,
  unconditional: d.unconditional,
  checkedAtEntrypoint: d.checkedAtEntrypoint,
  dischargedChecks: sortStrings(d.dischargedChecks),
  ...src.canonicalDischargeExtras(d),
});

const canonicalDischargeKey = (d: RuntimePreconditionDischarge): string =>
  canonicalJson([d.obligationId, canonicalJson(canonicalDischarge(d))]);

const canonicalEntrypoint = (ep: RuntimeEntrypointRecord) => ({
  entrypoint: ep.entrypoint,
  transition: ep.transition,
  target: ep.target,
  ...(ep.sourcePath === undefined ? {} : { sourcePath: ep.sourcePath }),
  ...(ep.symbol === undefined ? {} : { symbol: ep.symbol }),
  discharges: kit.sortBy(Arr.map(ep.discharges, canonicalDischarge), (d) =>
    canonicalJson([d.obligationId, canonicalJson(d)])
  ),
});

export const computeRefinementPreconditionInputDigest = (
  input: RefinementPreconditionInput
): H =>
  src.computeInputDigest({
    schemaVersion: input.schemaVersion,
    seamId: input.seamId,
    transitions: input.transitions,
    entrypoints: input.entrypoints,
    canonOb: canonicalObligation,
    canonEp: (ep) => canonicalEntrypoint(ep as RuntimeEntrypointRecord),
  });

const digestSourceContent = (content: string): H => {
  if (content.isWellFormed()) return sha256Digest(content);
  const units: Array<number> = [];
  for (let idx = 0; idx < content.length; idx += 1) {
    units.push(Option.getOrElse(Str.charCodeAt(idx)(content), () => -1));
  }
  return digestOf("refinement-precondition-malformed-utf16/1", units);
};

export const computeRefinementPreconditionSourcesDigest = (
  sources: ReadonlyArray<RefinementPreconditionSource>
): H => src.computeSourcesDigest(sources, digestSourceContent);

export const refinementPreconditionSourcePaths = (
  input: RefinementPreconditionInput
): ReadonlyArray<string> => src.collectSourcePaths(input.entrypoints);

const stripCommentsAndStrings = (
  content: string,
  target: RefinementTargetKind
): string => {
  const st = sc.createStripState(content, target);
  while (st.i < st.n) {
    if (sc.stepBeforeRegex(st)) continue;
    const ch = content[st.i];
    const { isTs, regexAllowed } = st;
    if (isTs && ch === "/" && regexAllowed) {
      sc.consumeTsRegex(st);
      continue;
    }
    sc.stepAfterRegex(st);
  }
  return sc.finishStrip(st);
};

const containsSymbol = (
  content: string,
  symbol: string,
  target: RefinementTargetKind
): boolean => {
  const stripped = stripCommentsAndStrings(content, target);
  const startsIdent = isIdentChar(sc.firstCodePoint(symbol));
  const endsIdent = isIdentChar(sc.lastCodePoint(symbol));
  let offset = 0;
  while (offset <= stripped.length) {
    const found = Str.indexOf(symbol)(Str.slice(offset)(stripped));
    if (Option.isNone(found)) return false;
    const pos = offset + found.value;
    const end = pos + symbol.length;
    const leftOk =
      !startsIdent ||
      (!isIdentChar(sc.codePointBefore(stripped, pos)) &&
        !hasTrailingUnicodeEscape(stripped, pos));
    const rightOk =
      !endsIdent ||
      (!isIdentChar(codePointAt(stripped, end)) &&
        !Str.startsWith("\\u", end)(stripped));
    if (leftOk && rightOk) return true;
    offset = pos + 1;
  }
  return false;
};

const verifySources = (
  entrypoints: ReadonlyArray<RuntimeEntrypointRecord>,
  sources: ReadonlyArray<RefinementPreconditionSource>,
  violations: Array<RefinementPreconditionFinding>
): void => {
  const sv = src.makeSourceVerifier(sources, containsSymbol, violations);
  for (const ep of entrypoints) {
    if (ep.sourcePath !== undefined) {
      sv.epPath(ep, ep.sourcePath);
    } else if (ep.symbol !== undefined) {
      sv.epNoPath(ep, ep.symbol);
    }
    for (const d of kit.sortBy(ep.discharges, canonicalDischargeKey)) {
      const sp = d.sourcePath ?? ep.sourcePath;
      if (d.sourcePath !== undefined) sv.dPath(ep, d, d.sourcePath);
      else if (d.guardSymbol !== undefined) {
        if (sp === undefined) {
          sv.dNoPath(ep, d, d.guardSymbol);
        } else sv.dFallback(ep, d, sp, d.guardSymbol);
      }
    }
  }
};

const evaluateDecoded = (
  input: RefinementPreconditionInput,
  sources?: ReadonlyArray<RefinementPreconditionSource>
): RefinementPreconditionVerdict => {
  if (sources !== undefined && !kit.uniqueBy(sources, (s) => s.path))
    return sh.refuseWithSeamId("Source paths must be unique", input.seamId);
  if (
    sources !== undefined &&
    Arr.some(
      sources,
      (s) =>
        !isNonBlankWellFormed(s.path) ||
        (s.content !== null && !s.content.isWellFormed())
    )
  )
    return sh.refuseWithSeamId(
      "Source paths and contents must be well-formed UTF-16",
      input.seamId
    );
  const violations: Array<RefinementPreconditionFinding> = [];
  const ctx = ev.createEvalCtx(violations);
  if (input.transitions.length === 0) ctx.empty("empty-transitions");
  if (input.entrypoints.length === 0) ctx.empty("empty-entrypoints");

  const sortedTransitions = src.sortTransitions(
    input.transitions,
    canonicalObligation
  );
  const sortedEntrypoints = src.sortEntrypoints(
    input.entrypoints,
    canonicalEntrypoint
  );
  const duplicateTransitionIds = new Set<string>();
  const checkedTransitionIds = new Set<string>();
  const transitionMap = new Map<string, FormalTransitionEntry>();
  let totalObligations = 0;

  for (const [transitionName, group] of sh.groupByKey(
    sortedTransitions,
    (t) => t.transition
  )) {
    checkedTransitionIds.add(transitionName);
    if (group.length > 1) {
      duplicateTransitionIds.add(transitionName);
      ctx.dupTrans(transitionName);
      continue;
    }
    const t = group[0];
    if (t === undefined) continue;
    const obMap = new Map<string, ProofPreconditionObligation>();
    const duplicateObligationIds = new Set<string>();
    for (const [obId, obGroup] of sh.groupByKey(
      src.sortObligations(t.preconditions, canonicalObligation),
      (ob) => ob.id
    )) {
      const ob = obGroup[0];
      if (ob === undefined) continue;
      if (obGroup.length > 1) {
        duplicateObligationIds.add(obId);
        ctx.obFail(t.transition, ob, "duplicate-obligation", "dup-ob");
        continue;
      }
      obMap.set(ob.id, ob);
      totalObligations += 1;
      if (!kit.uniqueBy(ob.requiredChecks, (c) => c))
        ctx.obFail(t.transition, ob, "malformed-obligation", "dup-req");
      if (ob.accounts !== undefined && !kit.uniqueBy(ob.accounts, (a) => a))
        ctx.obFail(t.transition, ob, "malformed-obligation", "dup-acc");
      if (
        ob.kind === "account-aliasing-disjointness" &&
        (ob.accounts === undefined || new Set(ob.accounts).size < 2)
      )
        ctx.obFail(
          t.transition,
          ob,
          "insufficient-aliasing-accounts",
          "insuff-acc"
        );
      if (ob.disjointPairs !== undefined) {
        if (Arr.some(ob.disjointPairs, ([a, b]) => a === b))
          ctx.obFail(t.transition, ob, "malformed-obligation", "self-pair");
        if (!kit.uniqueBy(ob.disjointPairs, pairKey))
          ctx.obFail(t.transition, ob, "malformed-obligation", "dup-pair");
      }
      ev.checkObligationExtra(ob, (code, msg) =>
        violations.push(
          sh.makeFinding(code, t.transition, "<formal>", obId, msg, ob.kind)
        )
      );
    }
    transitionMap.set(t.transition, {
      record: t,
      obligations: obMap,
      duplicateObligationIds,
    });
  }

  const seenEntrypoints = new Set<string>();
  const handledTransitions = new Set<string>();
  let checkedPairs = 0;
  let dischargedPairs = 0;

  for (const [epName, epGroup] of sh.groupByKey(
    sortedEntrypoints,
    (ep) => ep.entrypoint
  )) {
    seenEntrypoints.add(epName);
    const ep = epGroup[0];
    if (ep === undefined) continue;
    if (epGroup.length > 1) {
      for (const dupEp of epGroup) handledTransitions.add(dupEp.transition);
      ctx.dupEp(ep, epName);
      continue;
    }
    if (duplicateTransitionIds.has(ep.transition)) {
      handledTransitions.add(ep.transition);
      continue;
    }
    const formal = transitionMap.get(ep.transition);
    if (formal === undefined) {
      ctx.unmatchedTrans(ep);
      continue;
    }
    handledTransitions.add(ep.transition);

    const dischargeMap = new Map<string, RuntimePreconditionDischarge>();
    const duplicateDischargeIds = new Set<string>();
    for (const [obId, dGroup] of sh.groupByKey(
      kit.sortBy(ep.discharges, canonicalDischargeKey),
      (d) => d.obligationId
    )) {
      const d = dGroup[0];
      if (d === undefined) continue;
      if (dGroup.length > 1) {
        duplicateDischargeIds.add(obId);
        ctx.dupDischarge(
          ep,
          obId,
          formal.obligations.get(obId)?.kind ?? d.kind
        );
        if (
          !formal.obligations.has(obId) &&
          !formal.duplicateObligationIds.has(obId)
        )
          ctx.unmatchedOb(ep, obId, d.kind);
        continue;
      }
      dischargeMap.set(obId, d);
      if (
        !formal.obligations.has(obId) &&
        !formal.duplicateObligationIds.has(obId)
      )
        ctx.unmatchedOb(ep, d.obligationId, d.kind);
    }

    for (const ob of formal.obligations.values()) {
      checkedPairs += 1;
      if (duplicateDischargeIds.has(ob.id)) continue;
      const pairRequirement = sh.disjointPairRequirementOf(ob);
      const d = dischargeMap.get(ob.id);
      if (d === undefined) {
        violations.push({
          code: "precondition-missing",
          transition: ep.transition,
          entrypoint: ep.entrypoint,
          obligationId: ob.id,
          kind: ob.kind,
          ...ev.missingFindingFields(
            ob,
            missingDisjointPairsFor(pairRequirement, undefined, undefined)
          ),
          message: `Missing runtime discharge for precondition ${ob.id} (${ob.kind}) at ${ep.entrypoint}`,
        });
        continue;
      }

      let pairOk = true;
      const mark = (
        code: RefinementPreconditionViolationCode,
        tag: Parameters<typeof ctx.dFail>[3],
        extra?: string
      ) => {
        pairOk = false;
        ctx.dFail(ep, ob, code, tag, extra);
      };

      if (d.kind !== ob.kind)
        mark("precondition-kind-mismatch", "kind-mismatch", d.kind);
      if (
        d.verifiedAccounts !== undefined &&
        !kit.uniqueBy(d.verifiedAccounts, (a) => a)
      )
        mark("malformed-discharge", "dup-acc");
      if (
        ob.kind === "account-aliasing-disjointness" &&
        ob.accounts !== undefined &&
        d.verifiedAccounts !== undefined
      ) {
        const declaredAccounts = new Set(ob.accounts);
        if (Arr.some(d.verifiedAccounts, (a) => !declaredAccounts.has(a)))
          mark("malformed-discharge", "undecl-acc");
      }
      if (d.verifiedDisjointPairs !== undefined) {
        if (Arr.some(d.verifiedDisjointPairs, ([a, b]) => a === b))
          mark("malformed-discharge", "self-pair");
        if (!kit.uniqueBy(d.verifiedDisjointPairs, pairKey))
          mark("malformed-discharge", "dup-pair");
      }
      ev.checkDischargeExtra({
        ep,
        ob,
        d,
        failD: (code, msg) => {
          pairOk = false;
          violations.push(
            sh.makeFinding(
              code,
              ep.transition,
              ep.entrypoint,
              ob.id,
              msg,
              ob.kind
            )
          );
        },
      });
      if (d.status === "missing") {
        pairOk = false;
        ctx.dMissing(
          ep,
          ob,
          missingDisjointPairsFor(pairRequirement, undefined, undefined)
        );
      }
      if (d.status === "conditional" || !d.unconditional)
        mark("precondition-conditionally-skipped", "cond");
      if (d.status === "unverified")
        mark("precondition-unverified", "unverified");
      if (!d.checkedAtEntrypoint)
        mark("discharge-not-at-entrypoint", "not-at-ep");
      if (d.status !== "missing") {
        const {
          missingChecks,
          missingAccounts,
          missingDisjointPairs,
          pdaSeedsMismatch,
          programIdMismatch,
        } = ev.computePartialGaps({
          ob,
          d,
          pairRequirement,
          missingPairsFn: missingDisjointPairsFor,
        });
        if (
          d.status === "partial" ||
          missingChecks.length > 0 ||
          missingAccounts.length > 0 ||
          missingDisjointPairs.length > 0 ||
          pdaSeedsMismatch ||
          programIdMismatch
        ) {
          pairOk = false;
          ctx.dPartial({
            ep,
            ob,
            missingChecks,
            missingAccounts,
            missingDisjointPairs,
          });
        }
      }
      if (pairOk) dischargedPairs += 1;
    }
  }

  for (const t of transitionMap.values()) {
    if (!handledTransitions.has(t.record.transition))
      ctx.unhandledTrans(t.record.transition);
  }

  if (sources !== undefined)
    verifySources(sortedEntrypoints, sources, violations);

  return ctx.finish({
    seamId: input.seamId,
    inputDigest: computeRefinementPreconditionInputDigest(input),
    sourcesDigest:
      sources === undefined
        ? null
        : computeRefinementPreconditionSourcesDigest(sources),
    checkedTransitionIds,
    seenEntrypoints,
    totalObligations,
    checkedPairs,
    dischargedPairs,
  });
};

const decodeAndEvaluate = (
  raw: unknown,
  sources?: ReadonlyArray<RefinementPreconditionSource>
): RefinementPreconditionVerdict => {
  const decoded = decodeRefinementPreconditionInput(raw);
  if (Result.isFailure(decoded))
    return sh.refuseWithSeamId(
      `Invalid refinement-precondition input: ${decoded.failure.message}`,
      sh.extractSeamId(raw)
    );
  return evaluateDecoded(decoded.success, sources);
};

export const evaluateRefinementPreconditionSeam = (
  raw: unknown
): RefinementPreconditionVerdict => decodeAndEvaluate(raw);

export const evaluateRefinementPreconditionSeamWithSources = (input: {
  readonly input: unknown;
  readonly sources: ReadonlyArray<RefinementPreconditionSource>;
}): RefinementPreconditionVerdict =>
  decodeAndEvaluate(input.input, input.sources);

export const evaluateRefinementPreconditionSeamJson = (
  raw: string
): RefinementPreconditionVerdict => {
  const parsed = parseStrictJson(raw);
  if (Result.isFailure(parsed))
    return refuseRefinementPrecondition(parsed.failure.message);
  return evaluateRefinementPreconditionSeam(parsed.success);
};
