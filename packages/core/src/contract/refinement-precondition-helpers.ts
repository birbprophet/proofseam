import * as Arr from "effect/Array";

import {
  type DisjointAccountPair,
  type DisjointPairRequirement,
  type FormalRefinementTransition,
  MAX_MISSING_DISJOINT_PAIRS,
  type ProofPreconditionObligation,
  type RefinementPreconditionFinding,
  type RefinementPreconditionKind,
  type RefinementPreconditionViolationCode,
  refinementSchemaOps,
} from "./refinement-precondition-schema.ts";
import {
  type DischargeShape,
  type EntrypointShape,
} from "./refinement-precondition-sources.ts";
import { type Sha256Digest as H } from "./text.ts";

const {
  sortStrings,
  pairKey,
  missingDisjointPairsField,
  verifiedPairKeySet,
  pdaSeedsMismatched,
  makeFinding,
  emptyFinding,
  obMsg,
  dischargeMsg,
  partialFinding,
  buildVerdict,
} = refinementSchemaOps;

export interface FormalTransitionEntry {
  readonly record: FormalRefinementTransition;
  readonly obligations: ReadonlyMap<string, ProofPreconditionObligation>;
  readonly duplicateObligationIds: ReadonlySet<string>;
}

const missingExplicitPairs = (
  pairs: ReadonlyArray<DisjointAccountPair>,
  verifiedDisjointPairs: ReadonlyArray<DisjointAccountPair> | undefined,
  verifiedSet: ReadonlySet<string> | undefined
): ReadonlyArray<DisjointAccountPair> => {
  const verifiedPairKeys = verifiedPairKeySet(
    verifiedDisjointPairs,
    verifiedSet
  );
  const out: Array<DisjointAccountPair> = [];
  for (const pair of pairs) {
    if (!verifiedPairKeys.has(pairKey(pair))) {
      out.push(pair);
      if (out.length >= MAX_MISSING_DISJOINT_PAIRS) break;
    }
  }
  return out;
};

const checkObligationExtra = (
  ob: ProofPreconditionObligation,
  failOb: (code: RefinementPreconditionViolationCode, message: string) => void
): void => {
  if (ob.disjointPairs !== undefined) {
    if (ob.kind !== "account-aliasing-disjointness")
      failOb(
        "malformed-obligation",
        `Precondition ${ob.id} specifies disjointPairs for non-aliasing obligation kind ${ob.kind}`
      );
    const declaredAccounts = new Set(ob.accounts ?? []);
    if (
      Arr.some(
        ob.disjointPairs,
        ([a, b]) => !declaredAccounts.has(a) || !declaredAccounts.has(b)
      )
    )
      failOb(
        "malformed-obligation",
        `Precondition ${ob.id} declares disjointPairs referencing an undeclared account`
      );
  }
  if (
    (ob.pdaSeeds !== undefined || ob.programId !== undefined) &&
    ob.kind !== "canonical-pda-derivation"
  )
    failOb(
      "malformed-obligation",
      `Precondition ${ob.id} specifies PDA derivation metadata for non-PDA obligation kind ${ob.kind}`
    );
};

const checkDischargeExtra = (args: {
  readonly ep: EntrypointShape;
  readonly ob: ProofPreconditionObligation;
  readonly d: DischargeShape;
  readonly failD: (
    code: RefinementPreconditionViolationCode,
    message: string
  ) => void;
}): void => {
  const { ep, ob, d, failD } = args;
  if (d.verifiedDisjointPairs !== undefined) {
    if (d.kind !== "account-aliasing-disjointness")
      failD(
        "malformed-discharge",
        `Runtime discharge for ${ob.id} specifies verifiedDisjointPairs for non-aliasing kind ${d.kind}`
      );
    if (ob.accounts !== undefined) {
      const allowedAccounts = new Set(ob.accounts);
      if (
        Arr.some(
          d.verifiedDisjointPairs,
          ([a, b]) => !allowedAccounts.has(a) || !allowedAccounts.has(b)
        )
      )
        failD(
          "malformed-discharge",
          `Runtime discharge for ${ob.id} references an undeclared account in verifiedDisjointPairs at ${ep.entrypoint}`
        );
    }
  }
  if (
    (d.verifiedPdaSeeds !== undefined || d.verifiedProgramId !== undefined) &&
    d.kind !== "canonical-pda-derivation"
  )
    failD(
      "malformed-discharge",
      `Runtime discharge for ${ob.id} specifies PDA derivation metadata for non-PDA kind ${d.kind}`
    );
};

const missingFindingFields = (
  ob: ProofPreconditionObligation,
  missingPairs: ReadonlyArray<DisjointAccountPair>
) => ({
  missingChecks: sortStrings(ob.requiredChecks),
  ...(ob.accounts === undefined
    ? {}
    : { missingAccounts: sortStrings(ob.accounts) }),
  ...missingDisjointPairsField(missingPairs),
});

const computePartialGaps = (args: {
  readonly ob: ProofPreconditionObligation;
  readonly d: DischargeShape;
  readonly pairRequirement: DisjointPairRequirement;
  readonly missingPairsFn: (
    req: DisjointPairRequirement,
    verifiedDisjointPairs: ReadonlyArray<DisjointAccountPair> | undefined,
    verifiedSet: ReadonlySet<string> | undefined
  ) => ReadonlyArray<DisjointAccountPair>;
}) => {
  const { ob, d, pairRequirement, missingPairsFn } = args;
  const dischargedSet = new Set(d.dischargedChecks);
  const missingChecks = sortStrings(
    Arr.filter(ob.requiredChecks, (c) => !dischargedSet.has(c))
  );
  const verifiedSet = new Set(d.verifiedAccounts ?? []);
  const missingAccounts =
    ob.accounts === undefined
      ? []
      : sortStrings(Arr.filter(ob.accounts, (a) => !verifiedSet.has(a)));
  const missingDisjointPairs = missingPairsFn(
    pairRequirement,
    d.verifiedDisjointPairs,
    verifiedSet
  );
  const pdaSeedsMismatch = pdaSeedsMismatched(ob, d.verifiedPdaSeeds);
  const programIdMismatch =
    ob.kind === "canonical-pda-derivation" &&
    ob.programId !== undefined &&
    d.verifiedProgramId !== ob.programId;
  return {
    missingChecks,
    missingAccounts,
    missingDisjointPairs,
    pdaSeedsMismatch,
    programIdMismatch,
  };
};

const createEvalCtx = (violations: Array<RefinementPreconditionFinding>) => {
  const push = (f: RefinementPreconditionFinding) => {
    violations.push(f);
  };
  return {
    empty: (code: "empty-transitions" | "empty-entrypoints") =>
      push(emptyFinding(code)),
    dupTrans: (name: string) =>
      push(
        makeFinding(
          "duplicate-transition",
          name,
          "<formal>",
          "<transition>",
          `Duplicate formal transition declaration: ${name}`
        )
      ),
    obFail: (
      transition: string,
      ob: ProofPreconditionObligation,
      code: RefinementPreconditionViolationCode,
      tag:
        | "dup-ob"
        | "dup-req"
        | "dup-acc"
        | "insuff-acc"
        | "self-pair"
        | "dup-pair"
    ) =>
      push(
        makeFinding(
          code,
          transition,
          "<formal>",
          ob.id,
          obMsg(tag, ob.id, transition),
          ob.kind
        )
      ),
    dupEp: (ep: EntrypointShape, name: string) =>
      push(
        makeFinding(
          "duplicate-entrypoint",
          ep.transition,
          name,
          "<entrypoint>",
          `Duplicate runtime entrypoint declaration: ${name}`
        )
      ),
    unmatchedTrans: (ep: EntrypointShape) =>
      push(
        makeFinding(
          "unmatched-runtime-transition",
          ep.transition,
          ep.entrypoint,
          "<transition>",
          `Runtime entrypoint ${ep.entrypoint} handles undeclared formal transition ${ep.transition}`
        )
      ),
    unmatchedOb: (
      ep: EntrypointShape,
      id: string,
      kind: RefinementPreconditionKind
    ) =>
      push(
        makeFinding(
          "unmatched-discharge-obligation",
          ep.transition,
          ep.entrypoint,
          id,
          `Runtime discharge references undeclared obligation ${id} for transition ${ep.transition}`,
          kind
        )
      ),
    dupDischarge: (
      ep: EntrypointShape,
      obId: string,
      kind: RefinementPreconditionKind
    ) =>
      push(
        makeFinding(
          "duplicate-discharge",
          ep.transition,
          ep.entrypoint,
          obId,
          `Duplicate runtime discharge for obligation ${obId} at ${ep.entrypoint}`,
          kind
        )
      ),
    dFail: (
      ep: EntrypointShape,
      ob: ProofPreconditionObligation,
      code: RefinementPreconditionViolationCode,
      tag:
        | "kind-mismatch"
        | "dup-acc"
        | "undecl-acc"
        | "self-pair"
        | "dup-pair"
        | "cond"
        | "unverified"
        | "not-at-ep",
      extra?: string
    ) =>
      push(
        makeFinding(
          code,
          ep.transition,
          ep.entrypoint,
          ob.id,
          dischargeMsg(
            tag,
            ob.id,
            tag === "kind-mismatch" ? ob.kind : ep.entrypoint,
            extra
          ),
          ob.kind
        )
      ),
    dMissing: (
      ep: EntrypointShape,
      ob: ProofPreconditionObligation,
      missingPairs: ReadonlyArray<DisjointAccountPair>
    ) =>
      push({
        ...makeFinding(
          "precondition-missing",
          ep.transition,
          ep.entrypoint,
          ob.id,
          dischargeMsg("missing", ob.id, ep.entrypoint),
          ob.kind
        ),
        ...missingFindingFields(ob, missingPairs),
      }),
    dPartial: (args: {
      readonly ep: EntrypointShape;
      readonly ob: ProofPreconditionObligation;
      readonly missingChecks: ReadonlyArray<string>;
      readonly missingAccounts: ReadonlyArray<string>;
      readonly missingDisjointPairs: ReadonlyArray<DisjointAccountPair>;
    }) =>
      push(
        partialFinding({
          transition: args.ep.transition,
          entrypoint: args.ep.entrypoint,
          ob: args.ob,
          missingChecks: args.missingChecks,
          missingAccounts: args.missingAccounts,
          missingDisjointPairs: args.missingDisjointPairs,
        })
      ),
    unhandledTrans: (transition: string) =>
      push(
        makeFinding(
          "unhandled-formal-transition",
          transition,
          "<missing>",
          "<transition>",
          `Formal transition ${transition} has no runtime entrypoint witness`
        )
      ),
    finish: (args: {
      readonly seamId: string;
      readonly inputDigest: H;
      readonly sourcesDigest: H | null;
      readonly checkedTransitionIds: ReadonlySet<string>;
      readonly seenEntrypoints: ReadonlySet<string>;
      readonly totalObligations: number;
      readonly checkedPairs: number;
      readonly dischargedPairs: number;
    }) =>
      buildVerdict({
        seamId: args.seamId,
        inputDigest: args.inputDigest,
        sourcesDigest: args.sourcesDigest,
        checkedTransitions: Arr.fromIterable(args.checkedTransitionIds),
        checkedEntrypoints: Arr.fromIterable(args.seenEntrypoints),
        totals: {
          transitions: args.checkedTransitionIds.size,
          obligations: args.totalObligations,
          entrypoints: args.seenEntrypoints.size,
          checkedPairs: args.checkedPairs,
          dischargedPairs: args.dischargedPairs,
        },
        violations,
      }),
  };
};

export const refinementEvalOps = {
  missingExplicitPairs,
  checkObligationExtra,
  checkDischargeExtra,
  missingFindingFields,
  computePartialGaps,
  createEvalCtx,
};
