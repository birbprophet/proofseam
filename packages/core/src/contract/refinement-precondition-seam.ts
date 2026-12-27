import * as Arr from "effect/Array";
import * as Order from "effect/Order";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { canonicalJson } from "./receipt.ts";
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

export const REFINEMENT_PRECONDITION_SCHEMA_VERSION =
  "refinement-precondition-seam/1" as const;

const { Struct: St, Array: A, Literal: L, Literals: Lit, optionalKey: Opt } = S;

const StrictNat = Nat.check(
  S.makeFilter((n: number) => !Object.is(n, -0) || "count cannot be -0")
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

export const RuntimePreconditionDischarge = St({
  obligationId: NB,
  kind: RefinementPreconditionKind,
  status: RefinementDischargeStatus,
  unconditional: S.Boolean,
  checkedAtEntrypoint: S.Boolean,
  dischargedChecks: A(NB),
  verifiedAccounts: Opt(A(NB)),
  guardSymbol: Opt(NB),
  sourcePath: Opt(RefinementRepoPath),
  evidenceDigest: Opt(H),
});
export type RuntimePreconditionDischarge =
  typeof RuntimePreconditionDischarge.Type;

export const RuntimeEntrypointRecord = St({
  entrypoint: NB,
  transition: NB,
  target: RefinementTargetKind,
  sourcePath: Opt(RefinementRepoPath),
  symbol: Opt(NB),
  discharges: A(RuntimePreconditionDischarge),
});
export type RuntimeEntrypointRecord = typeof RuntimeEntrypointRecord.Type;

export const RefinementPreconditionInput = St({
  schemaVersion: L(REFINEMENT_PRECONDITION_SCHEMA_VERSION),
  seamId: NB,
  transitions: A(FormalRefinementTransition),
  entrypoints: A(RuntimeEntrypointRecord),
});
export type RefinementPreconditionInput =
  typeof RefinementPreconditionInput.Type;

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

export const RefinementPreconditionVerdict = St({
  schemaVersion: L(REFINEMENT_PRECONDITION_SCHEMA_VERSION),
  seamId: NB,
  accepted: S.Boolean,
  inputDigest: S.NullOr(H),
  sourcesDigest: S.NullOr(H),
  checkedTransitions: A(NB),
  checkedEntrypoints: A(NB),
  totals: RefinementPreconditionTotals,
  violations: A(RefinementPreconditionFinding),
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

const sortStrings = (xs: ReadonlyArray<string>): ReadonlyArray<string> =>
  Arr.sort(xs, Order.String);

const canonicalObligation = (ob: ProofPreconditionObligation) => ({
  id: ob.id,
  kind: ob.kind,
  predicate: ob.predicate,
  requiredChecks: sortStrings(ob.requiredChecks),
  ...(ob.accounts === undefined ? {} : { accounts: sortStrings(ob.accounts) }),
  ...(ob.statementDigest === undefined
    ? {}
    : { statementDigest: ob.statementDigest }),
});

const canonicalTransition = (t: FormalRefinementTransition) => ({
  transition: t.transition,
  theorem: t.theorem,
  ...(t.moduleName === undefined ? {} : { moduleName: t.moduleName }),
  ...(t.statementHash === undefined ? {} : { statementHash: t.statementHash }),
  preconditions: kit.sortBy(
    Arr.map(t.preconditions, canonicalObligation),
    (o) => canonicalJson([o.id, o.kind, o.predicate])
  ),
});

const canonicalDischarge = (d: RuntimePreconditionDischarge) => ({
  obligationId: d.obligationId,
  kind: d.kind,
  status: d.status,
  unconditional: d.unconditional,
  checkedAtEntrypoint: d.checkedAtEntrypoint,
  dischargedChecks: sortStrings(d.dischargedChecks),
  ...(d.verifiedAccounts === undefined
    ? {}
    : { verifiedAccounts: sortStrings(d.verifiedAccounts) }),
  ...(d.guardSymbol === undefined ? {} : { guardSymbol: d.guardSymbol }),
  ...(d.sourcePath === undefined ? {} : { sourcePath: d.sourcePath }),
  ...(d.evidenceDigest === undefined
    ? {}
    : { evidenceDigest: d.evidenceDigest }),
});

const canonicalEntrypoint = (ep: RuntimeEntrypointRecord) => ({
  entrypoint: ep.entrypoint,
  transition: ep.transition,
  target: ep.target,
  ...(ep.sourcePath === undefined ? {} : { sourcePath: ep.sourcePath }),
  ...(ep.symbol === undefined ? {} : { symbol: ep.symbol }),
  discharges: kit.sortBy(Arr.map(ep.discharges, canonicalDischarge), (d) =>
    canonicalJson([d.obligationId, d.kind, d.status])
  ),
});

export const computeRefinementPreconditionInputDigest = (
  input: RefinementPreconditionInput
): H =>
  digestOf("refinement-precondition-input/1", [
    canonicalJson({
      schemaVersion: input.schemaVersion,
      seamId: input.seamId,
      transitions: kit.sortBy(
        Arr.map(input.transitions, canonicalTransition),
        (t) => canonicalJson([t.transition, t.theorem])
      ),
      entrypoints: kit.sortBy(
        Arr.map(input.entrypoints, canonicalEntrypoint),
        (ep) => canonicalJson([ep.entrypoint, ep.transition, ep.target])
      ),
    }),
  ]);

export const computeRefinementPreconditionSourcesDigest = (
  sources: ReadonlyArray<RefinementPreconditionSource>
): H =>
  digestOf(
    "refinement-precondition-sources/1",
    Arr.map(
      kit.sortBy(sources, (s) => s.path),
      (s) => [s.path, s.content === null ? null : sha256Digest(s.content)]
    )
  );

export const refinementPreconditionSourcePaths = (
  input: RefinementPreconditionInput
): ReadonlyArray<string> =>
  sortStrings(
    Arr.dedupe(
      Arr.flatMap(input.entrypoints, (ep) => [
        ...(ep.sourcePath === undefined ? [] : [ep.sourcePath]),
        ...Arr.flatMap(ep.discharges, (d) =>
          d.sourcePath === undefined ? [] : [d.sourcePath]
        ),
      ])
    )
  );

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
}): RefinementPreconditionVerdict => {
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
        })),
      }),
    ]),
  };
};

const refuseWithSeamId = (
  message: string,
  seamId: string
): RefinementPreconditionVerdict =>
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

export const refuseRefinementPrecondition = (
  message: string
): RefinementPreconditionVerdict => refuseWithSeamId(message, "<input>");

const IDENT_CHAR = String.raw`[\p{ID_Continue}$_]`;
const WORD_START = new RegExp(`^${IDENT_CHAR}`, "u");
const WORD_END = new RegExp(`${IDENT_CHAR}$`, "u");
const SYNTAX = /[\\^$.*+?()[\]{}|/]/gu;

const symbolPattern = (symbol: string): RegExp =>
  new RegExp(
    `${WORD_START.test(symbol) ? `(?<!${IDENT_CHAR})` : ""}${Str.replace(SYNTAX, "\\$&")(symbol)}${WORD_END.test(symbol) ? `(?!${IDENT_CHAR})` : ""}`,
    "u"
  );

const verifySources = (
  input: RefinementPreconditionInput,
  sources: ReadonlyArray<RefinementPreconditionSource>,
  violations: Array<RefinementPreconditionFinding>
): void => {
  const sourceMap = new Map(
    Arr.map(sources, (s) => [s.path, s.content] as const)
  );
  for (const ep of input.entrypoints) {
    if (ep.sourcePath !== undefined) {
      const content = sourceMap.get(ep.sourcePath) ?? null;
      if (content === null) {
        violations.push({
          code: "unresolved-source",
          transition: ep.transition,
          entrypoint: ep.entrypoint,
          obligationId: "<entrypoint>",
          message: `Entrypoint source ${ep.sourcePath} is missing or unreadable`,
        });
      } else if (
        ep.symbol !== undefined &&
        !symbolPattern(ep.symbol).test(content)
      ) {
        violations.push({
          code: "unwired-guard-symbol",
          transition: ep.transition,
          entrypoint: ep.entrypoint,
          obligationId: "<entrypoint>",
          message: `Entrypoint symbol ${ep.symbol} is not present in ${ep.sourcePath}`,
        });
      }
    } else if (ep.symbol !== undefined) {
      violations.push({
        code: "unresolved-source",
        transition: ep.transition,
        entrypoint: ep.entrypoint,
        obligationId: "<entrypoint>",
        message: `Entrypoint symbol ${ep.symbol} has no sourcePath to verify`,
      });
    }
    for (const d of ep.discharges) {
      const sp = d.sourcePath ?? ep.sourcePath;
      if (d.sourcePath !== undefined) {
        const content = sourceMap.get(d.sourcePath) ?? null;
        if (content === null) {
          violations.push({
            code: "unresolved-source",
            transition: ep.transition,
            entrypoint: ep.entrypoint,
            obligationId: d.obligationId,
            kind: d.kind,
            message: `Discharge source ${d.sourcePath} is missing or unreadable`,
          });
          continue;
        }
        if (
          d.guardSymbol !== undefined &&
          !symbolPattern(d.guardSymbol).test(content)
        ) {
          violations.push({
            code: "unwired-guard-symbol",
            transition: ep.transition,
            entrypoint: ep.entrypoint,
            obligationId: d.obligationId,
            kind: d.kind,
            message: `Guard symbol ${d.guardSymbol} is not present in ${d.sourcePath}`,
          });
        }
      } else if (d.guardSymbol !== undefined) {
        if (sp === undefined) {
          violations.push({
            code: "unresolved-source",
            transition: ep.transition,
            entrypoint: ep.entrypoint,
            obligationId: d.obligationId,
            kind: d.kind,
            message: `Guard symbol ${d.guardSymbol} has no sourcePath to verify`,
          });
        } else {
          const content = sourceMap.get(sp) ?? null;
          if (content !== null && !symbolPattern(d.guardSymbol).test(content)) {
            violations.push({
              code: "unwired-guard-symbol",
              transition: ep.transition,
              entrypoint: ep.entrypoint,
              obligationId: d.obligationId,
              kind: d.kind,
              message: `Guard symbol ${d.guardSymbol} is not present in ${sp}`,
            });
          }
        }
      }
    }
  }
};

const evaluateDecoded = (
  input: RefinementPreconditionInput,
  sources?: ReadonlyArray<RefinementPreconditionSource>
): RefinementPreconditionVerdict => {
  if (sources !== undefined && !kit.uniqueBy(sources, (s) => s.path))
    return refuseWithSeamId("Source paths must be unique", input.seamId);
  const violations: Array<RefinementPreconditionFinding> = [];
  if (input.transitions.length === 0)
    violations.push({
      code: "empty-transitions",
      transition: "<none>",
      entrypoint: "<none>",
      obligationId: "<none>",
      message: "At least one formal refinement transition is required",
    });
  if (input.entrypoints.length === 0)
    violations.push({
      code: "empty-entrypoints",
      transition: "<none>",
      entrypoint: "<none>",
      obligationId: "<none>",
      message: "At least one runtime entrypoint record is required",
    });

  const transitionMap = new Map<
    string,
    {
      readonly record: FormalRefinementTransition;
      readonly obligations: ReadonlyMap<string, ProofPreconditionObligation>;
    }
  >();
  let totalObligations = 0;

  for (const t of input.transitions) {
    if (transitionMap.has(t.transition)) {
      violations.push({
        code: "duplicate-transition",
        transition: t.transition,
        entrypoint: "<formal>",
        obligationId: "<transition>",
        message: `Duplicate formal transition declaration: ${t.transition}`,
      });
      continue;
    }
    const obMap = new Map<string, ProofPreconditionObligation>();
    for (const ob of t.preconditions) {
      if (obMap.has(ob.id)) {
        violations.push({
          code: "duplicate-obligation",
          transition: t.transition,
          entrypoint: "<formal>",
          obligationId: ob.id,
          kind: ob.kind,
          message: `Duplicate precondition obligation ${ob.id} on transition ${t.transition}`,
        });
        continue;
      }
      obMap.set(ob.id, ob);
      totalObligations += 1;
      if (!kit.uniqueBy(ob.requiredChecks, (c) => c)) {
        violations.push({
          code: "malformed-obligation",
          transition: t.transition,
          entrypoint: "<formal>",
          obligationId: ob.id,
          kind: ob.kind,
          message: `Precondition ${ob.id} declares duplicate requiredChecks`,
        });
      }
      if (ob.accounts !== undefined && !kit.uniqueBy(ob.accounts, (a) => a)) {
        violations.push({
          code: "malformed-obligation",
          transition: t.transition,
          entrypoint: "<formal>",
          obligationId: ob.id,
          kind: ob.kind,
          message: `Precondition ${ob.id} declares duplicate accounts`,
        });
      }
      if (
        ob.kind === "account-aliasing-disjointness" &&
        (ob.accounts === undefined || new Set(ob.accounts).size < 2)
      ) {
        violations.push({
          code: "insufficient-aliasing-accounts",
          transition: t.transition,
          entrypoint: "<formal>",
          obligationId: ob.id,
          kind: ob.kind,
          message: `Account aliasing disjointness obligation ${ob.id} requires at least two distinct accounts`,
        });
      }
    }
    transitionMap.set(t.transition, { record: t, obligations: obMap });
  }

  const seenEntrypoints = new Set<string>();
  const handledTransitions = new Set<string>();
  let checkedPairs = 0;
  let dischargedPairs = 0;

  for (const ep of input.entrypoints) {
    if (seenEntrypoints.has(ep.entrypoint)) {
      violations.push({
        code: "duplicate-entrypoint",
        transition: ep.transition,
        entrypoint: ep.entrypoint,
        obligationId: "<entrypoint>",
        message: `Duplicate runtime entrypoint declaration: ${ep.entrypoint}`,
      });
      continue;
    }
    seenEntrypoints.add(ep.entrypoint);

    const formal = transitionMap.get(ep.transition);
    if (formal === undefined) {
      violations.push({
        code: "unmatched-runtime-transition",
        transition: ep.transition,
        entrypoint: ep.entrypoint,
        obligationId: "<transition>",
        message: `Runtime entrypoint ${ep.entrypoint} handles undeclared formal transition ${ep.transition}`,
      });
      continue;
    }
    handledTransitions.add(ep.transition);

    const dischargeMap = new Map<string, RuntimePreconditionDischarge>();
    const duplicateDischargeIds = new Set<string>();
    for (const d of ep.discharges) {
      if (dischargeMap.has(d.obligationId)) {
        duplicateDischargeIds.add(d.obligationId);
        violations.push({
          code: "duplicate-discharge",
          transition: ep.transition,
          entrypoint: ep.entrypoint,
          obligationId: d.obligationId,
          kind: d.kind,
          message: `Duplicate runtime discharge for obligation ${d.obligationId} at ${ep.entrypoint}`,
        });
        continue;
      }
      dischargeMap.set(d.obligationId, d);
      if (!formal.obligations.has(d.obligationId)) {
        violations.push({
          code: "unmatched-discharge-obligation",
          transition: ep.transition,
          entrypoint: ep.entrypoint,
          obligationId: d.obligationId,
          kind: d.kind,
          message: `Runtime discharge references undeclared obligation ${d.obligationId} for transition ${ep.transition}`,
        });
      }
    }

    for (const ob of formal.obligations.values()) {
      checkedPairs += 1;
      const d = dischargeMap.get(ob.id);
      if (d === undefined) {
        violations.push({
          code: "precondition-missing",
          transition: ep.transition,
          entrypoint: ep.entrypoint,
          obligationId: ob.id,
          kind: ob.kind,
          missingChecks: sortStrings(ob.requiredChecks),
          ...(ob.accounts === undefined
            ? {}
            : { missingAccounts: sortStrings(ob.accounts) }),
          message: `Missing runtime discharge for precondition ${ob.id} (${ob.kind}) at ${ep.entrypoint}`,
        });
        continue;
      }

      let pairOk = !duplicateDischargeIds.has(ob.id);

      if (d.kind !== ob.kind) {
        pairOk = false;
        violations.push({
          code: "precondition-kind-mismatch",
          transition: ep.transition,
          entrypoint: ep.entrypoint,
          obligationId: ob.id,
          kind: ob.kind,
          message: `Discharge kind ${d.kind} does not match formal obligation kind ${ob.kind}`,
        });
      }

      if (d.status === "missing") {
        pairOk = false;
        violations.push({
          code: "precondition-missing",
          transition: ep.transition,
          entrypoint: ep.entrypoint,
          obligationId: ob.id,
          kind: ob.kind,
          missingChecks: sortStrings(ob.requiredChecks),
          ...(ob.accounts === undefined
            ? {}
            : { missingAccounts: sortStrings(ob.accounts) }),
          message: `Runtime discharge marks precondition ${ob.id} as missing at ${ep.entrypoint}`,
        });
      }

      if (d.status === "conditional" || !d.unconditional) {
        pairOk = false;
        violations.push({
          code: "precondition-conditionally-skipped",
          transition: ep.transition,
          entrypoint: ep.entrypoint,
          obligationId: ob.id,
          kind: ob.kind,
          message: `Precondition ${ob.id} is conditionally skipped at ${ep.entrypoint}`,
        });
      }

      if (d.status === "unverified") {
        pairOk = false;
        violations.push({
          code: "precondition-unverified",
          transition: ep.transition,
          entrypoint: ep.entrypoint,
          obligationId: ob.id,
          kind: ob.kind,
          message: `Precondition ${ob.id} is unverified at ${ep.entrypoint}`,
        });
      }

      if (!d.checkedAtEntrypoint) {
        pairOk = false;
        violations.push({
          code: "discharge-not-at-entrypoint",
          transition: ep.transition,
          entrypoint: ep.entrypoint,
          obligationId: ob.id,
          kind: ob.kind,
          message: `Precondition ${ob.id} is not discharged at the runtime entrypoint ${ep.entrypoint}`,
        });
      }

      if (d.status !== "missing") {
        const dischargedSet = new Set(d.dischargedChecks);
        const missingChecks = sortStrings(
          Arr.filter(ob.requiredChecks, (c) => !dischargedSet.has(c))
        );
        const verifiedSet = new Set(d.verifiedAccounts ?? []);
        const missingAccounts =
          ob.accounts === undefined
            ? []
            : sortStrings(Arr.filter(ob.accounts, (a) => !verifiedSet.has(a)));
        if (
          d.status === "partial" ||
          missingChecks.length > 0 ||
          missingAccounts.length > 0
        ) {
          pairOk = false;
          violations.push({
            code: "precondition-partially-discharged",
            transition: ep.transition,
            entrypoint: ep.entrypoint,
            obligationId: ob.id,
            kind: ob.kind,
            ...(missingChecks.length === 0 ? {} : { missingChecks }),
            ...(missingAccounts.length === 0 ? {} : { missingAccounts }),
            message: `Precondition ${ob.id} is only partially discharged at ${ep.entrypoint}`,
          });
        }
      }

      if (pairOk) dischargedPairs += 1;
    }
  }

  for (const t of transitionMap.values()) {
    if (!handledTransitions.has(t.record.transition)) {
      violations.push({
        code: "unhandled-formal-transition",
        transition: t.record.transition,
        entrypoint: "<missing>",
        obligationId: "<transition>",
        message: `Formal transition ${t.record.transition} has no runtime entrypoint witness`,
      });
    }
  }

  if (sources !== undefined) verifySources(input, sources, violations);

  return buildVerdict({
    seamId: input.seamId,
    inputDigest: computeRefinementPreconditionInputDigest(input),
    sourcesDigest:
      sources === undefined
        ? null
        : computeRefinementPreconditionSourcesDigest(sources),
    checkedTransitions: Arr.fromIterable(transitionMap.keys()),
    checkedEntrypoints: Arr.fromIterable(seenEntrypoints),
    totals: {
      transitions: transitionMap.size,
      obligations: totalObligations,
      entrypoints: seenEntrypoints.size,
      checkedPairs,
      dischargedPairs,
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

export const evaluateRefinementPreconditionSeam = (
  raw: unknown
): RefinementPreconditionVerdict => {
  const decoded = decodeRefinementPreconditionInput(raw);
  if (Result.isFailure(decoded))
    return refuseWithSeamId(
      `Invalid refinement-precondition input: ${decoded.failure.message}`,
      extractSeamId(raw)
    );
  return evaluateDecoded(decoded.success);
};

export const evaluateRefinementPreconditionSeamWithSources = (input: {
  readonly input: unknown;
  readonly sources: ReadonlyArray<RefinementPreconditionSource>;
}): RefinementPreconditionVerdict => {
  const decoded = decodeRefinementPreconditionInput(input.input);
  if (Result.isFailure(decoded))
    return refuseWithSeamId(
      `Invalid refinement-precondition input: ${decoded.failure.message}`,
      extractSeamId(input.input)
    );
  return evaluateDecoded(decoded.success, input.sources);
};

export const evaluateRefinementPreconditionSeamJson = (
  raw: string
): RefinementPreconditionVerdict => {
  const parsed = parseStrictJson(raw);
  if (Result.isFailure(parsed))
    return refuseRefinementPrecondition(parsed.failure.message);
  return evaluateRefinementPreconditionSeam(parsed.success);
};
