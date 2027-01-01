import * as Arr from "effect/Array";
import * as Order from "effect/Order";
import * as Rec from "effect/Record";
import * as S from "effect/Schema";

import { canonicalJson } from "./receipt.ts";
import {
  isNonBlankWellFormed,
  isPlainRecord,
  NonBlankWellFormedString as NB,
} from "./seam-value.ts";
import { digestOf, Sha256Digest as H, kit, Nat } from "./text.ts";

export const REFINEMENT_PRECONDITION_SCHEMA_VERSION =
  "refinement-precondition-seam/1" as const;

export const MAX_REFINEMENT_SYMBOL_LENGTH = 512;

export const MAX_MISSING_DISJOINT_PAIRS = 64;

const { Struct: St, Array: A, Literals: Lit, optionalKey: Opt } = S;

const StrictNat = Nat.check(
  S.makeFilter((n: number) => !Object.is(n, -0) || "count cannot be -0")
);

export const DisjointAccountPair = S.Tuple([NB, NB]);
export type DisjointAccountPair = typeof DisjointAccountPair.Type;

export const RefinementPreconditionKind = Lit([
  "canonical-pda-derivation",
  "account-aliasing-disjointness",
  "state-binding-invariant",
  "signer-authority",
  "custom",
]);
export type RefinementPreconditionKind = typeof RefinementPreconditionKind.Type;

export const RefinementTargetKind = Lit([
  "rust",
  "solana",
  "ts",
  "wasm",
  "ffi",
]);
export type RefinementTargetKind = typeof RefinementTargetKind.Type;

export const RefinementDischargeStatus = Lit([
  "discharged",
  "partial",
  "conditional",
  "missing",
  "unverified",
]);
export type RefinementDischargeStatus = typeof RefinementDischargeStatus.Type;

export const ProofPreconditionObligation = St({
  id: NB,
  kind: RefinementPreconditionKind,
  predicate: NB,
  requiredChecks: S.NonEmptyArray(NB),
  accounts: Opt(S.NonEmptyArray(NB)),
  disjointPairs: Opt(S.NonEmptyArray(DisjointAccountPair)),
  pdaSeeds: Opt(S.NonEmptyArray(NB)),
  programId: Opt(NB),
  statementDigest: Opt(H),
});
export type ProofPreconditionObligation =
  typeof ProofPreconditionObligation.Type;

export const FormalRefinementTransition = St({
  transition: NB,
  theorem: NB,
  moduleName: Opt(NB),
  statementHash: Opt(H),
  preconditions: S.NonEmptyArray(ProofPreconditionObligation),
});
export type FormalRefinementTransition = typeof FormalRefinementTransition.Type;

export interface RefinementPreconditionSource {
  readonly path: string;
  readonly content: string | null;
}

export const RefinementPreconditionViolationCode = Lit([
  "invalid-input",
  "empty-transitions",
  "empty-entrypoints",
  "duplicate-transition",
  "duplicate-obligation",
  "duplicate-entrypoint",
  "duplicate-discharge",
  "malformed-obligation",
  "malformed-discharge",
  "insufficient-aliasing-accounts",
  "unhandled-formal-transition",
  "unmatched-runtime-transition",
  "unmatched-discharge-obligation",
  "precondition-missing",
  "precondition-conditionally-skipped",
  "precondition-partially-discharged",
  "precondition-unverified",
  "precondition-kind-mismatch",
  "discharge-not-at-entrypoint",
  "unresolved-source",
  "unwired-guard-symbol",
]);
export type RefinementPreconditionViolationCode =
  typeof RefinementPreconditionViolationCode.Type;

export const RefinementPreconditionFinding = St({
  code: RefinementPreconditionViolationCode,
  transition: NB,
  entrypoint: NB,
  obligationId: NB,
  kind: Opt(RefinementPreconditionKind),
  missingChecks: Opt(A(NB)),
  missingAccounts: Opt(A(NB)),
  missingDisjointPairs: Opt(A(DisjointAccountPair)),
  message: NB,
});
export type RefinementPreconditionFinding =
  typeof RefinementPreconditionFinding.Type;

export const RefinementPreconditionTotals = St({
  transitions: StrictNat,
  obligations: StrictNat,
  entrypoints: StrictNat,
  checkedPairs: StrictNat,
  dischargedPairs: StrictNat,
});
export type RefinementPreconditionTotals =
  typeof RefinementPreconditionTotals.Type;

const sortStrings = (xs: ReadonlyArray<string>): ReadonlyArray<string> =>
  Arr.sort(xs, Order.String);

const normalizePair = (pair: DisjointAccountPair): DisjointAccountPair =>
  Order.String(pair[0], pair[1]) <= 0 ? [pair[0], pair[1]] : [pair[1], pair[0]];

const pairKey = (pair: DisjointAccountPair): string =>
  canonicalJson(normalizePair(pair));

const canonicalPairs = (
  pairs: ReadonlyArray<DisjointAccountPair>
): ReadonlyArray<DisjointAccountPair> =>
  kit.sortBy(Arr.map(pairs, normalizePair), (p) => canonicalJson(p));

const EMPTY_PAIR_KEYS: ReadonlySet<string> = new Set();

export type DisjointPairRequirement =
  | { readonly _tag: "none" }
  | {
      readonly _tag: "explicit";
      readonly pairs: ReadonlyArray<DisjointAccountPair>;
    }
  | {
      readonly _tag: "implicit-all";
      readonly uniqueAccounts: ReadonlyArray<string>;
      readonly accountSet: ReadonlySet<string>;
      readonly totalPairs: number;
    };

const disjointPairRequirementOf = (
  ob: ProofPreconditionObligation
): DisjointPairRequirement => {
  if (ob.kind !== "account-aliasing-disjointness") return { _tag: "none" };
  if (ob.disjointPairs !== undefined) {
    const valid = Arr.filter(ob.disjointPairs, ([a, b]) => a !== b);
    return {
      _tag: "explicit",
      pairs: kit.sortBy(
        Arr.dedupeWith(
          Arr.map(valid, normalizePair),
          (x, y) => x[0] === y[0] && x[1] === y[1]
        ),
        (p) => canonicalJson(p)
      ),
    };
  }
  if (ob.accounts === undefined) return { _tag: "none" };
  const uniqueAccounts = sortStrings(Arr.dedupe(ob.accounts));
  if (uniqueAccounts.length < 2) return { _tag: "none" };
  return {
    _tag: "implicit-all",
    uniqueAccounts,
    accountSet: new Set(uniqueAccounts),
    totalPairs: (uniqueAccounts.length * (uniqueAccounts.length - 1)) / 2,
  };
};

const collectMissingImplicitPairs = (
  uniqueAccounts: ReadonlyArray<string>,
  verifiedPairKeys: ReadonlySet<string>,
  limit: number
): ReadonlyArray<DisjointAccountPair> => {
  const out: Array<DisjointAccountPair> = [];
  for (let i = 0; i < uniqueAccounts.length && out.length < limit; i += 1) {
    const a = uniqueAccounts[i];
    if (a === undefined) continue;
    for (
      let j = i + 1;
      j < uniqueAccounts.length && out.length < limit;
      j += 1
    ) {
      const b = uniqueAccounts[j];
      if (b === undefined) continue;
      const pair: DisjointAccountPair = [a, b];
      if (!verifiedPairKeys.has(pairKey(pair))) {
        out.push(pair);
      }
    }
  }
  return out;
};

const missingDisjointPairsField = (
  pairs: ReadonlyArray<DisjointAccountPair>
): { readonly missingDisjointPairs?: ReadonlyArray<DisjointAccountPair> } =>
  pairs.length === 0 ? {} : { missingDisjointPairs: pairs };

const EMPTY_TOTALS: RefinementPreconditionTotals = {
  transitions: 0,
  obligations: 0,
  entrypoints: 0,
  checkedPairs: 0,
  dischargedPairs: 0,
};

const findingSortKey = (f: RefinementPreconditionFinding): string =>
  canonicalJson([
    f.code,
    f.transition,
    f.entrypoint,
    f.obligationId,
    f.kind ?? "",
    f.missingChecks ?? [],
    f.missingAccounts ?? [],
    f.missingDisjointPairs ?? [],
    f.message,
  ]);

const buildVerdict = (body: {
  readonly seamId: string;
  readonly inputDigest: H | null;
  readonly sourcesDigest: H | null;
  readonly checkedTransitions: ReadonlyArray<string>;
  readonly checkedEntrypoints: ReadonlyArray<string>;
  readonly totals: RefinementPreconditionTotals;
  readonly violations: ReadonlyArray<RefinementPreconditionFinding>;
}) => {
  const seamId = isNonBlankWellFormed(body.seamId) ? body.seamId : "<input>";
  const checkedTransitions = sortStrings(Arr.dedupe(body.checkedTransitions));
  const checkedEntrypoints = sortStrings(Arr.dedupe(body.checkedEntrypoints));
  const violations = kit.sortBy(body.violations, findingSortKey);
  const accepted = violations.length === 0;
  const sealed = {
    schemaVersion: REFINEMENT_PRECONDITION_SCHEMA_VERSION,
    seamId,
    accepted,
    inputDigest: body.inputDigest,
    sourcesDigest: body.sourcesDigest,
    checkedTransitions,
    checkedEntrypoints,
    totals: body.totals,
    violations,
  };
  return {
    ...sealed,
    verdictDigest: digestOf("refinement-precondition-verdict/1", [
      canonicalJson({
        ...sealed,
        totals: { ...sealed.totals },
        violations: Arr.map(violations, (v) => ({
          ...v,
          ...(v.missingChecks === undefined
            ? {}
            : { missingChecks: [...v.missingChecks] }),
          ...(v.missingAccounts === undefined
            ? {}
            : { missingAccounts: [...v.missingAccounts] }),
          ...(v.missingDisjointPairs === undefined
            ? {}
            : {
                missingDisjointPairs: Arr.map(v.missingDisjointPairs, (p) => [
                  p[0],
                  p[1],
                ]),
              }),
        })),
      }),
    ]),
  };
};

const refuseWithSeamId = (message: string, seamId: string) =>
  buildVerdict({
    seamId,
    inputDigest: null,
    sourcesDigest: null,
    checkedTransitions: [],
    checkedEntrypoints: [],
    totals: EMPTY_TOTALS,
    violations: [
      {
        code: "invalid-input",
        transition: "<input>",
        entrypoint: "<input>",
        obligationId: "<input>",
        message: isNonBlankWellFormed(message)
          ? message
          : "Refinement precondition input was refused",
      },
    ],
  });

export const refuseRefinementPrecondition = (message: string) =>
  refuseWithSeamId(message, "<input>");

const extractSeamId = (raw: unknown): string =>
  isPlainRecord(raw) &&
  Rec.has(raw, "seamId") &&
  isNonBlankWellFormed(raw["seamId"])
    ? raw["seamId"]
    : "<input>";

const groupByKey = <T>(
  items: ReadonlyArray<T>,
  keyOf: (item: T) => string
): Map<string, Array<T>> => {
  const groups = new Map<string, Array<T>>();
  for (const item of items) {
    const k = keyOf(item);
    const existing = groups.get(k);
    if (existing === undefined) groups.set(k, [item]);
    else existing.push(item);
  }
  return groups;
};

const verifiedPairKeySet = (
  verifiedDisjointPairs: ReadonlyArray<DisjointAccountPair> | undefined,
  verifiedSet: ReadonlySet<string> | undefined,
  accountSet?: ReadonlySet<string>
): ReadonlySet<string> =>
  verifiedDisjointPairs === undefined || verifiedSet === undefined
    ? EMPTY_PAIR_KEYS
    : new Set(
        Arr.map(
          Arr.filter(
            verifiedDisjointPairs,
            ([a, b]) =>
              a !== b &&
              verifiedSet.has(a) &&
              verifiedSet.has(b) &&
              (accountSet === undefined ||
                (accountSet.has(a) && accountSet.has(b)))
          ),
          pairKey
        )
      );

const pdaSeedsMismatched = (
  ob: ProofPreconditionObligation,
  verifiedPdaSeeds: ReadonlyArray<string> | undefined
): boolean =>
  ob.kind === "canonical-pda-derivation" &&
  ob.pdaSeeds !== undefined &&
  (verifiedPdaSeeds === undefined ||
    verifiedPdaSeeds.length !== ob.pdaSeeds.length ||
    !Arr.every(ob.pdaSeeds, (seed, idx) => verifiedPdaSeeds[idx] === seed));

const makeFinding = (
  code: RefinementPreconditionViolationCode,
  transition: string,
  entrypoint: string,
  obligationId: string,
  message: string,
  kind?: RefinementPreconditionKind
): RefinementPreconditionFinding => ({
  code,
  transition,
  entrypoint,
  obligationId,
  ...(kind === undefined ? {} : { kind }),
  message,
});

const emptyFinding = (
  code: "empty-transitions" | "empty-entrypoints"
): RefinementPreconditionFinding =>
  makeFinding(
    code,
    "<none>",
    "<none>",
    "<none>",
    code === "empty-transitions"
      ? "At least one formal refinement transition is required"
      : "At least one runtime entrypoint record is required"
  );

const obMsg = (
  tag:
    | "dup-ob"
    | "dup-req"
    | "dup-acc"
    | "insuff-acc"
    | "self-pair"
    | "dup-pair",
  obId: string,
  transition?: string
): string => {
  switch (tag) {
    case "dup-ob":
      return `Duplicate precondition obligation ${obId} on transition ${transition ?? ""}`;
    case "dup-req":
      return `Precondition ${obId} declares duplicate requiredChecks`;
    case "dup-acc":
      return `Precondition ${obId} declares duplicate accounts`;
    case "insuff-acc":
      return `Account aliasing disjointness obligation ${obId} requires at least two distinct accounts`;
    case "self-pair":
      return `Precondition ${obId} declares a self-pair in disjointPairs`;
    case "dup-pair":
      return `Precondition ${obId} declares duplicate disjointPairs`;
  }
};

const dischargeMsg = (
  tag:
    | "kind-mismatch"
    | "dup-acc"
    | "undecl-acc"
    | "self-pair"
    | "dup-pair"
    | "missing"
    | "cond"
    | "unverified"
    | "not-at-ep"
    | "partial",
  obId: string,
  epName: string,
  extra?: string
): string => {
  switch (tag) {
    case "kind-mismatch":
      return `Discharge kind ${extra ?? ""} does not match formal obligation kind ${epName}`;
    case "dup-acc":
      return `Runtime discharge for ${obId} declares duplicate verifiedAccounts at ${epName}`;
    case "undecl-acc":
      return `Runtime discharge for ${obId} references an undeclared account in verifiedAccounts at ${epName}`;
    case "self-pair":
      return `Runtime discharge for ${obId} declares a self-pair in verifiedDisjointPairs at ${epName}`;
    case "dup-pair":
      return `Runtime discharge for ${obId} declares duplicate verifiedDisjointPairs at ${epName}`;
    case "missing":
      return `Runtime discharge marks precondition ${obId} as missing at ${epName}`;
    case "cond":
      return `Precondition ${obId} is conditionally skipped at ${epName}`;
    case "unverified":
      return `Precondition ${obId} is unverified at ${epName}`;
    case "not-at-ep":
      return `Precondition ${obId} is not discharged at the runtime entrypoint ${epName}`;
    case "partial":
      return `Precondition ${obId} is only partially discharged at ${epName}`;
  }
};

const partialFinding = (args: {
  readonly transition: string;
  readonly entrypoint: string;
  readonly ob: ProofPreconditionObligation;
  readonly missingChecks: ReadonlyArray<string>;
  readonly missingAccounts: ReadonlyArray<string>;
  readonly missingDisjointPairs: ReadonlyArray<DisjointAccountPair>;
}): RefinementPreconditionFinding => ({
  code: "precondition-partially-discharged",
  transition: args.transition,
  entrypoint: args.entrypoint,
  obligationId: args.ob.id,
  kind: args.ob.kind,
  ...(args.missingChecks.length === 0
    ? {}
    : { missingChecks: args.missingChecks }),
  ...(args.missingAccounts.length === 0
    ? {}
    : { missingAccounts: args.missingAccounts }),
  ...(args.missingDisjointPairs.length === 0
    ? {}
    : { missingDisjointPairs: args.missingDisjointPairs }),
  message: dischargeMsg("partial", args.ob.id, args.entrypoint),
});

const makeRuntimeSchemas = <
  Sym extends S.Top,
  Path extends S.Top,
>(
  RefinementSymbol: Sym,
  RefinementRepoPath: Path
) => {
  const RuntimePreconditionDischarge = St({
    obligationId: NB,
    kind: RefinementPreconditionKind,
    status: RefinementDischargeStatus,
    unconditional: S.Boolean,
    checkedAtEntrypoint: S.Boolean,
    dischargedChecks: A(NB),
    verifiedAccounts: Opt(A(NB)),
    verifiedDisjointPairs: Opt(A(DisjointAccountPair)),
    verifiedPdaSeeds: Opt(A(NB)),
    verifiedProgramId: Opt(NB),
    guardSymbol: Opt(RefinementSymbol),
    sourcePath: Opt(RefinementRepoPath),
    evidenceDigest: Opt(H),
  });
  const RuntimeEntrypointRecord = St({
    entrypoint: NB,
    transition: NB,
    target: RefinementTargetKind,
    sourcePath: Opt(RefinementRepoPath),
    symbol: Opt(RefinementSymbol),
    discharges: A(RuntimePreconditionDischarge),
  });
  const RefinementPreconditionInput = St({
    schemaVersion: S.Literal(REFINEMENT_PRECONDITION_SCHEMA_VERSION),
    seamId: NB,
    transitions: A(FormalRefinementTransition),
    entrypoints: A(RuntimeEntrypointRecord),
  });
  return {
    RuntimePreconditionDischarge,
    RuntimeEntrypointRecord,
    RefinementPreconditionInput,
  };
};

export const refinementSchemaOps = {
  makeRuntimeSchemas,
  sortStrings,
  pairKey,
  canonicalPairs,
  disjointPairRequirementOf,
  collectMissingImplicitPairs,
  missingDisjointPairsField,
  buildVerdict,
  refuseWithSeamId,
  extractSeamId,
  groupByKey,
  verifiedPairKeySet,
  pdaSeedsMismatched,
  makeFinding,
  emptyFinding,
  obMsg,
  dischargeMsg,
  partialFinding,
};
