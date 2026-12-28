import * as Arr from "effect/Array";
import * as Num from "effect/Number";
import * as Option from "effect/Option";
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

export const MAX_REFINEMENT_SYMBOL_LENGTH = 512;

export const MAX_MISSING_DISJOINT_PAIRS = 64;

const { Struct: St, Array: A, Literal: L, Literals: Lit, optionalKey: Opt } = S;

const StrictNat = Nat.check(
  S.makeFilter((n: number) => !Object.is(n, -0) || "count cannot be -0")
);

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

export const RuntimePreconditionDischarge = St({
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
export type RuntimePreconditionDischarge =
  typeof RuntimePreconditionDischarge.Type;

export const RuntimeEntrypointRecord = St({
  entrypoint: NB,
  transition: NB,
  target: RefinementTargetKind,
  sourcePath: Opt(RefinementRepoPath),
  symbol: Opt(RefinementSymbol),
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

const normalizePair = (pair: DisjointAccountPair): DisjointAccountPair =>
  Order.String(pair[0], pair[1]) <= 0 ? [pair[0], pair[1]] : [pair[1], pair[0]];

const pairKey = (pair: DisjointAccountPair): string =>
  canonicalJson(normalizePair(pair));

const canonicalPairs = (
  pairs: ReadonlyArray<DisjointAccountPair>
): ReadonlyArray<DisjointAccountPair> =>
  kit.sortBy(Arr.map(pairs, normalizePair), (p) => canonicalJson(p));

const EMPTY_PAIR_KEYS: ReadonlySet<string> = new Set();

type DisjointPairRequirement =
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

const missingDisjointPairsFor = (
  req: DisjointPairRequirement,
  verifiedDisjointPairs: ReadonlyArray<DisjointAccountPair> | undefined,
  verifiedSet: ReadonlySet<string> | undefined
): ReadonlyArray<DisjointAccountPair> => {
  if (req._tag === "none") return [];
  if (req._tag === "explicit") {
    const verifiedPairKeys =
      verifiedDisjointPairs === undefined || verifiedSet === undefined
        ? EMPTY_PAIR_KEYS
        : new Set(
            Arr.map(
              Arr.filter(
                verifiedDisjointPairs,
                ([a, b]) => a !== b && verifiedSet.has(a) && verifiedSet.has(b)
              ),
              pairKey
            )
          );
    const out: Array<DisjointAccountPair> = [];
    for (const pair of req.pairs) {
      if (!verifiedPairKeys.has(pairKey(pair))) {
        out.push(pair);
        if (out.length >= MAX_MISSING_DISJOINT_PAIRS) break;
      }
    }
    return out;
  }
  const verifiedPairKeys =
    verifiedDisjointPairs === undefined || verifiedSet === undefined
      ? EMPTY_PAIR_KEYS
      : new Set(
          Arr.map(
            Arr.filter(
              verifiedDisjointPairs,
              ([a, b]) =>
                a !== b &&
                req.accountSet.has(a) &&
                req.accountSet.has(b) &&
                verifiedSet.has(a) &&
                verifiedSet.has(b)
            ),
            pairKey
          )
        );
  if (verifiedPairKeys.size === req.totalPairs) return [];
  return collectMissingImplicitPairs(
    req.uniqueAccounts,
    verifiedPairKeys,
    MAX_MISSING_DISJOINT_PAIRS
  );
};

const missingDisjointPairsField = (
  pairs: ReadonlyArray<DisjointAccountPair>
): { readonly missingDisjointPairs?: ReadonlyArray<DisjointAccountPair> } =>
  pairs.length === 0 ? {} : { missingDisjointPairs: pairs };

const canonicalObligation = (ob: ProofPreconditionObligation) => ({
  id: ob.id,
  kind: ob.kind,
  predicate: ob.predicate,
  requiredChecks: sortStrings(ob.requiredChecks),
  ...(ob.accounts === undefined ? {} : { accounts: sortStrings(ob.accounts) }),
  ...(ob.disjointPairs === undefined
    ? {}
    : { disjointPairs: canonicalPairs(ob.disjointPairs) }),
  ...(ob.pdaSeeds === undefined ? {} : { pdaSeeds: [...ob.pdaSeeds] }),
  ...(ob.programId === undefined ? {} : { programId: ob.programId }),
  ...(ob.statementDigest === undefined
    ? {}
    : { statementDigest: ob.statementDigest }),
});

const canonicalObligationKey = (ob: ProofPreconditionObligation): string =>
  canonicalJson([ob.id, canonicalJson(canonicalObligation(ob))]);

const canonicalTransition = (t: FormalRefinementTransition) => ({
  transition: t.transition,
  theorem: t.theorem,
  ...(t.moduleName === undefined ? {} : { moduleName: t.moduleName }),
  ...(t.statementHash === undefined ? {} : { statementHash: t.statementHash }),
  preconditions: kit.sortBy(
    Arr.map(t.preconditions, canonicalObligation),
    (o) => canonicalJson([o.id, canonicalJson(o)])
  ),
});

const canonicalTransitionKey = (t: FormalRefinementTransition): string =>
  canonicalJson([t.transition, canonicalJson(canonicalTransition(t))]);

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
  ...(d.verifiedDisjointPairs === undefined
    ? {}
    : { verifiedDisjointPairs: canonicalPairs(d.verifiedDisjointPairs) }),
  ...(d.verifiedPdaSeeds === undefined
    ? {}
    : { verifiedPdaSeeds: [...d.verifiedPdaSeeds] }),
  ...(d.verifiedProgramId === undefined
    ? {}
    : { verifiedProgramId: d.verifiedProgramId }),
  ...(d.guardSymbol === undefined ? {} : { guardSymbol: d.guardSymbol }),
  ...(d.sourcePath === undefined ? {} : { sourcePath: d.sourcePath }),
  ...(d.evidenceDigest === undefined
    ? {}
    : { evidenceDigest: d.evidenceDigest }),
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

const canonicalEntrypointKey = (ep: RuntimeEntrypointRecord): string =>
  canonicalJson([ep.entrypoint, canonicalJson(canonicalEntrypoint(ep))]);

export const computeRefinementPreconditionInputDigest = (
  input: RefinementPreconditionInput
): H =>
  digestOf("refinement-precondition-input/1", [
    canonicalJson({
      schemaVersion: input.schemaVersion,
      seamId: input.seamId,
      transitions: kit.sortBy(
        Arr.map(input.transitions, canonicalTransition),
        (t) => canonicalJson([t.transition, canonicalJson(t)])
      ),
      entrypoints: kit.sortBy(
        Arr.map(input.entrypoints, canonicalEntrypoint),
        (ep) => canonicalJson([ep.entrypoint, canonicalJson(ep)])
      ),
    }),
  ]);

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
): H =>
  digestOf(
    "refinement-precondition-sources/1",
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

const IDENT_CHAR_RE = /^[\p{ID_Continue}$_]$/u;

const TS_REGEX_PRECEDING_KEYWORDS: ReadonlySet<string> = new Set([
  "return",
  "throw",
  "case",
  "delete",
  "void",
  "typeof",
  "yield",
  "await",
  "in",
  "instanceof",
  "of",
  "new",
  "else",
  "do",
  "default",
]);

const TS_CONTROL_HEADER_KEYWORDS: ReadonlySet<string> = new Set([
  "if",
  "while",
  "for",
  "with",
]);

const isIdentChar = (ch: string | undefined): boolean =>
  ch !== undefined && IDENT_CHAR_RE.test(ch);

const isAsciiHex = (ch: string | undefined): boolean =>
  ch !== undefined &&
  ((ch >= "0" && ch <= "9") ||
    (ch >= "a" && ch <= "f") ||
    (ch >= "A" && ch <= "F"));

const isLexWhitespace = (ch: string | undefined): boolean =>
  ch === " " ||
  ch === "\t" ||
  ch === "\r" ||
  ch === "\n" ||
  ch === "\v" ||
  ch === "\f" ||
  ch === "\u00a0" ||
  ch === "\ufeff";

const hasTrailingUnicodeEscape = (s: string, pos: number): boolean => {
  if (pos >= 6 && s[pos - 6] === "\\" && s[pos - 5] === "u") {
    if (
      isAsciiHex(s[pos - 4]) &&
      isAsciiHex(s[pos - 3]) &&
      isAsciiHex(s[pos - 2]) &&
      isAsciiHex(s[pos - 1])
    ) {
      return true;
    }
  }
  if (pos >= 4 && s[pos - 1] === "}") {
    let j = pos - 2;
    let hexCount = 0;
    while (j >= 0 && isAsciiHex(s[j])) {
      hexCount += 1;
      j -= 1;
    }
    if (
      hexCount > 0 &&
      j >= 2 &&
      s[j] === "{" &&
      s[j - 1] === "u" &&
      s[j - 2] === "\\"
    ) {
      return true;
    }
  }
  return false;
};

const isHighSurrogate = (code: number | undefined): boolean =>
  code !== undefined && Num.between({ minimum: 0xd800, maximum: 0xdbff })(code);

const isLowSurrogate = (code: number | undefined): boolean =>
  code !== undefined && Num.between({ minimum: 0xdc00, maximum: 0xdfff })(code);

const charCode = (s: string, index: number): number | undefined =>
  Option.getOrUndefined(Str.charCodeAt(index)(s));

const codePointNum = (s: string, index: number): number | undefined =>
  Option.getOrUndefined(Str.codePointAt(index)(s));

const firstCodePoint = (s: string): string | undefined => {
  const cp = codePointNum(s, 0);
  return cp === undefined ? undefined : String.fromCodePoint(cp);
};

const lastCodePoint = (s: string): string | undefined => {
  if (s.length === 0) return undefined;
  if (
    s.length >= 2 &&
    isLowSurrogate(charCode(s, s.length - 1)) &&
    isHighSurrogate(charCode(s, s.length - 2))
  ) {
    const cp = codePointNum(s, s.length - 2);
    return cp === undefined ? undefined : String.fromCodePoint(cp);
  }
  return s[s.length - 1];
};

const codePointBefore = (s: string, index: number): string | undefined => {
  if (index <= 0) return undefined;
  if (
    index >= 2 &&
    isLowSurrogate(charCode(s, index - 1)) &&
    isHighSurrogate(charCode(s, index - 2))
  ) {
    const cp = codePointNum(s, index - 2);
    return cp === undefined ? undefined : String.fromCodePoint(cp);
  }
  return s[index - 1];
};

const codePointAt = (s: string, index: number): string | undefined => {
  if (index < 0 || index >= s.length) return undefined;
  const cp = codePointNum(s, index);
  return cp === undefined ? undefined : String.fromCodePoint(cp);
};

const rustRawStringPrefixOffset = (
  ch: string | undefined,
  next: string | undefined
): number => {
  if (ch === "r") return 0;
  if ((ch === "b" || ch === "c") && next === "r") return 1;
  return -1;
};

const stripCommentsAndStrings = (
  content: string,
  target: RefinementTargetKind
): string => {
  const out: Array<string> = [];
  const n = content.length;
  const isRustLike = target === "rust" || target === "solana";
  const isTs = target === "ts";
  const isWasm = target === "wasm";
  const templateBraceDepths: Array<number> = [];
  const parenStack: Array<boolean> = [];
  let inTemplate = false;
  let regexAllowed = true;
  let prevWasDot = false;
  let lastKeyword = "";
  let i = 0;

  const pushBlank = (ch: string | undefined): void => {
    out.push(ch === "\n" ? "\n" : " ");
  };

  while (i < n) {
    if (inTemplate) {
      const ch = content[i];
      if (ch === "\\" && i + 1 < n) {
        pushBlank(ch);
        if (content[i + 1] === "\r" && content[i + 2] === "\n") {
          pushBlank("\r");
          pushBlank("\n");
          i += 3;
        } else {
          pushBlank(content[i + 1]);
          i += 2;
        }
        continue;
      }
      if (ch === "`") {
        pushBlank(ch);
        i += 1;
        inTemplate = false;
        regexAllowed = false;
        prevWasDot = false;
        lastKeyword = "";
        continue;
      }
      if (ch === "$" && content[i + 1] === "{") {
        pushBlank(ch);
        pushBlank(content[i + 1]);
        i += 2;
        templateBraceDepths.push(0);
        inTemplate = false;
        regexAllowed = true;
        prevWasDot = false;
        lastKeyword = "";
        continue;
      }
      pushBlank(ch);
      i += 1;
      continue;
    }

    const ch = content[i];
    const next = content[i + 1];

    if (isTs && templateBraceDepths.length > 0) {
      if (ch === "{") {
        const lastIdx = templateBraceDepths.length - 1;
        const depth = templateBraceDepths[lastIdx];
        if (depth !== undefined) templateBraceDepths[lastIdx] = depth + 1;
        out.push("{");
        i += 1;
        regexAllowed = true;
        prevWasDot = false;
        lastKeyword = "";
        continue;
      }
      if (ch === "}") {
        const lastIdx = templateBraceDepths.length - 1;
        const depth = templateBraceDepths[lastIdx];
        if (depth !== undefined && depth > 0) {
          templateBraceDepths[lastIdx] = depth - 1;
          out.push("}");
          i += 1;
          regexAllowed = true;
          prevWasDot = false;
          lastKeyword = "";
          continue;
        }
        templateBraceDepths.pop();
        pushBlank(ch);
        i += 1;
        inTemplate = true;
        continue;
      }
    }

    if (
      (ch === "/" && next === "/") ||
      (isWasm && ch === ";" && next === ";")
    ) {
      pushBlank(ch);
      pushBlank(next);
      i += 2;
      while (i < n && content[i] !== "\n" && content[i] !== "\r") {
        pushBlank(content[i]);
        i += 1;
      }
      continue;
    }

    if (ch === "/" && next === "*") {
      pushBlank(ch);
      pushBlank(next);
      i += 2;
      let depth = 1;
      while (i < n && depth > 0) {
        if (isRustLike && content[i] === "/" && content[i + 1] === "*") {
          depth += 1;
          pushBlank(content[i]);
          pushBlank(content[i + 1]);
          i += 2;
        } else if (content[i] === "*" && content[i + 1] === "/") {
          depth -= 1;
          pushBlank(content[i]);
          pushBlank(content[i + 1]);
          i += 2;
        } else {
          pushBlank(content[i]);
          i += 1;
        }
      }
      continue;
    }

    if (isTs && ch === "/" && regexAllowed) {
      pushBlank(ch);
      i += 1;
      let inCharClass = false;
      while (i < n) {
        const c = content[i];
        if (c === "\\" && i + 1 < n) {
          const esc = content[i + 1];
          if (
            esc === "\n" ||
            esc === "\r" ||
            esc === "\u2028" ||
            esc === "\u2029"
          ) {
            break;
          }
          pushBlank(c);
          pushBlank(esc);
          i += 2;
          continue;
        }
        if (c === "\n" || c === "\r" || c === "\u2028" || c === "\u2029") {
          pushBlank(c);
          i += 1;
          break;
        }
        if (inCharClass) {
          if (c === "]") inCharClass = false;
          pushBlank(c);
          i += 1;
          continue;
        }
        if (c === "[") {
          inCharClass = true;
          pushBlank(c);
          i += 1;
          continue;
        }
        if (c === "/") {
          pushBlank(c);
          i += 1;
          while (i < n && isIdentChar(codePointAt(content, i))) {
            const cp = codePointNum(content, i);
            const cpLen = cp !== undefined && cp > 0xffff ? 2 : 1;
            for (let k = 0; k < cpLen; k += 1) pushBlank(content[i + k]);
            i += cpLen;
          }
          break;
        }
        pushBlank(c);
        i += 1;
      }
      regexAllowed = false;
      prevWasDot = false;
      lastKeyword = "";
      continue;
    }

    if (isWasm && ch === "(" && next === ";") {
      pushBlank(ch);
      pushBlank(next);
      i += 2;
      let depth = 1;
      while (i < n && depth > 0) {
        if (content[i] === "(" && content[i + 1] === ";") {
          depth += 1;
          pushBlank(content[i]);
          pushBlank(content[i + 1]);
          i += 2;
        } else if (content[i] === ";" && content[i + 1] === ")") {
          depth -= 1;
          pushBlank(content[i]);
          pushBlank(content[i + 1]);
          i += 2;
        } else {
          pushBlank(content[i]);
          i += 1;
        }
      }
      continue;
    }

    if (isRustLike && !isIdentChar(codePointBefore(content, i))) {
      const rOffset = rustRawStringPrefixOffset(ch, next);
      if (rOffset >= 0) {
        let j = i + rOffset + 1;
        let hashes = 0;
        while (j < n && content[j] === "#") {
          hashes += 1;
          j += 1;
        }
        if (j < n && content[j] === '"') {
          while (i <= j) {
            pushBlank(content[i]);
            i += 1;
          }
          while (i < n) {
            if (content[i] === '"') {
              let k = 0;
              while (k < hashes && content[i + 1 + k] === "#") k += 1;
              if (k === hashes) {
                for (let m = 0; m <= hashes; m += 1) {
                  pushBlank(content[i + m]);
                }
                i += hashes + 1;
                break;
              }
            }
            pushBlank(content[i]);
            i += 1;
          }
          continue;
        }
      }
    }

    if (ch === '"') {
      pushBlank(ch);
      i += 1;
      while (i < n) {
        const c = content[i];
        if (c === "\\" && i + 1 < n) {
          pushBlank(c);
          if (content[i + 1] === "\r" && content[i + 2] === "\n") {
            pushBlank("\r");
            pushBlank("\n");
            i += 3;
          } else {
            pushBlank(content[i + 1]);
            i += 2;
          }
          continue;
        }
        if (c === '"') {
          pushBlank(c);
          i += 1;
          break;
        }
        if (!isRustLike && (c === "\n" || c === "\r")) {
          pushBlank(c);
          i += 1;
          break;
        }
        pushBlank(c);
        i += 1;
      }
      regexAllowed = false;
      prevWasDot = false;
      lastKeyword = "";
      continue;
    }

    if (isTs && ch === "`") {
      pushBlank(ch);
      i += 1;
      inTemplate = true;
      continue;
    }

    if (ch === "'") {
      if (isRustLike) {
        if (next === "\\") {
          let j = i + 2;
          while (
            j < n &&
            j - i <= 16 &&
            content[j] !== "'" &&
            content[j] !== "\n"
          ) {
            j += 1;
          }
          if (j < n && content[j] === "'") {
            while (i <= j) {
              pushBlank(content[i]);
              i += 1;
            }
            continue;
          }
        } else if (i + 1 < n && next !== "\n" && next !== "'") {
          const cp = codePointNum(content, i + 1);
          const cpLen = cp !== undefined && cp > 0xffff ? 2 : 1;
          if (content[i + 1 + cpLen] === "'") {
            const endIdx = i + 1 + cpLen;
            while (i <= endIdx) {
              pushBlank(content[i]);
              i += 1;
            }
            continue;
          }
        }
        out.push("'");
        i += 1;
        continue;
      }
      if (isTs || target === "ffi") {
        pushBlank(ch);
        i += 1;
        while (i < n) {
          const c = content[i];
          if (c === "\\" && i + 1 < n) {
            pushBlank(c);
            if (content[i + 1] === "\r" && content[i + 2] === "\n") {
              pushBlank("\r");
              pushBlank("\n");
              i += 3;
            } else {
              pushBlank(content[i + 1]);
              i += 2;
            }
            continue;
          }
          if (c === "'" || c === "\n" || c === "\r") {
            pushBlank(c);
            i += 1;
            break;
          }
          pushBlank(c);
          i += 1;
        }
        regexAllowed = false;
        prevWasDot = false;
        lastKeyword = "";
        continue;
      }
    }

    if (isTs) {
      if (isLexWhitespace(ch)) {
        if (ch !== undefined) out.push(ch);
        i += 1;
        continue;
      }
      if (isIdentChar(codePointAt(content, i))) {
        const start = i;
        while (i < n && isIdentChar(codePointAt(content, i))) {
          const cp = codePointNum(content, i);
          const cpLen = cp !== undefined && cp > 0xffff ? 2 : 1;
          for (let k = 0; k < cpLen; k += 1) {
            const unit = content[i + k];
            if (unit !== undefined) out.push(unit);
          }
          i += cpLen;
        }
        const word = Str.slice(start, i)(content);
        regexAllowed = !prevWasDot && TS_REGEX_PRECEDING_KEYWORDS.has(word);
        if (prevWasDot) lastKeyword = "";
        else if (lastKeyword === "for" && word === "await") lastKeyword = "for";
        else lastKeyword = word;
        prevWasDot = false;
        continue;
      }
      if (ch === "(") {
        parenStack.push(TS_CONTROL_HEADER_KEYWORDS.has(lastKeyword));
        regexAllowed = true;
        prevWasDot = false;
        lastKeyword = "";
        out.push(ch);
        i += 1;
        continue;
      }
      if (ch === ")") {
        regexAllowed = parenStack.pop() ?? false;
        prevWasDot = false;
        lastKeyword = "";
        out.push(ch);
        i += 1;
        continue;
      }
      if (ch === "]") {
        regexAllowed = false;
        prevWasDot = false;
        lastKeyword = "";
        out.push(ch);
        i += 1;
        continue;
      }
      if (ch === ".") {
        if (content[i + 1] === "." && content[i + 2] === ".") {
          out.push(".", ".", ".");
          i += 3;
          regexAllowed = true;
          prevWasDot = false;
          lastKeyword = "";
          continue;
        }
        out.push(".");
        i += 1;
        regexAllowed = false;
        prevWasDot = next === undefined || next < "0" || next > "9";
        lastKeyword = "";
        continue;
      }
      if ((ch === "+" || ch === "-") && next === ch) {
        out.push(ch, next);
        i += 2;
        prevWasDot = false;
        lastKeyword = "";
        continue;
      }
      if (ch === "!" && next !== "=") {
        out.push(ch);
        i += 1;
        prevWasDot = false;
        lastKeyword = "";
        continue;
      }
      if (ch === "\\") {
        out.push(ch);
        i += 1;
        regexAllowed = false;
        prevWasDot = false;
        lastKeyword = "";
        continue;
      }
      if (ch !== undefined) out.push(ch);
      i += 1;
      regexAllowed = true;
      prevWasDot = false;
      lastKeyword = "";
      continue;
    }

    if (ch !== undefined) out.push(ch);
    i += 1;
  }

  return Arr.join("")(out);
};

const containsSymbol = (
  content: string,
  symbol: string,
  target: RefinementTargetKind
): boolean => {
  const stripped = stripCommentsAndStrings(content, target);
  const startsIdent = isIdentChar(firstCodePoint(symbol));
  const endsIdent = isIdentChar(lastCodePoint(symbol));
  let offset = 0;
  while (offset <= stripped.length) {
    const found = Str.indexOf(symbol)(Str.slice(offset)(stripped));
    if (Option.isNone(found)) return false;
    const pos = offset + found.value;
    const end = pos + symbol.length;
    const leftOk =
      !startsIdent ||
      (!isIdentChar(codePointBefore(stripped, pos)) &&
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
  const sourceMap = new Map(
    Arr.map(sources, (s) => [s.path, s.content] as const)
  );
  for (const ep of entrypoints) {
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
        !containsSymbol(content, ep.symbol, ep.target)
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
    const sortedDischarges = kit.sortBy(ep.discharges, canonicalDischargeKey);
    for (const d of sortedDischarges) {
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
          !containsSymbol(content, d.guardSymbol, ep.target)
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
          if (
            content !== null &&
            !containsSymbol(content, d.guardSymbol, ep.target)
          ) {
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
  if (
    sources !== undefined &&
    Arr.some(
      sources,
      (s) =>
        !isNonBlankWellFormed(s.path) ||
        (s.content !== null && !s.content.isWellFormed())
    )
  )
    return refuseWithSeamId(
      "Source paths and contents must be well-formed UTF-16",
      input.seamId
    );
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

  const sortedTransitions = kit.sortBy(
    input.transitions,
    canonicalTransitionKey
  );
  const sortedEntrypoints = kit.sortBy(
    input.entrypoints,
    canonicalEntrypointKey
  );

  const transitionGroups = new Map<string, Array<FormalRefinementTransition>>();
  for (const t of sortedTransitions) {
    const existing = transitionGroups.get(t.transition);
    if (existing === undefined) transitionGroups.set(t.transition, [t]);
    else existing.push(t);
  }

  const duplicateTransitionIds = new Set<string>();
  const checkedTransitionIds = new Set<string>();
  const transitionMap = new Map<
    string,
    {
      readonly record: FormalRefinementTransition;
      readonly obligations: ReadonlyMap<string, ProofPreconditionObligation>;
      readonly duplicateObligationIds: ReadonlySet<string>;
    }
  >();
  let totalObligations = 0;

  for (const [transitionName, group] of transitionGroups) {
    checkedTransitionIds.add(transitionName);
    if (group.length > 1) {
      duplicateTransitionIds.add(transitionName);
      violations.push({
        code: "duplicate-transition",
        transition: transitionName,
        entrypoint: "<formal>",
        obligationId: "<transition>",
        message: `Duplicate formal transition declaration: ${transitionName}`,
      });
      continue;
    }
    const t = group[0];
    if (t === undefined) continue;
    const sortedObligations = kit.sortBy(
      t.preconditions,
      canonicalObligationKey
    );
    const obligationGroups = new Map<
      string,
      Array<ProofPreconditionObligation>
    >();
    for (const ob of sortedObligations) {
      const existing = obligationGroups.get(ob.id);
      if (existing === undefined) obligationGroups.set(ob.id, [ob]);
      else existing.push(ob);
    }
    const obMap = new Map<string, ProofPreconditionObligation>();
    const duplicateObligationIds = new Set<string>();
    for (const [obId, obGroup] of obligationGroups) {
      const ob = obGroup[0];
      if (ob === undefined) continue;
      if (obGroup.length > 1) {
        duplicateObligationIds.add(obId);
        violations.push({
          code: "duplicate-obligation",
          transition: t.transition,
          entrypoint: "<formal>",
          obligationId: obId,
          kind: ob.kind,
          message: `Duplicate precondition obligation ${obId} on transition ${t.transition}`,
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
      if (ob.disjointPairs !== undefined) {
        if (ob.kind !== "account-aliasing-disjointness") {
          violations.push({
            code: "malformed-obligation",
            transition: t.transition,
            entrypoint: "<formal>",
            obligationId: ob.id,
            kind: ob.kind,
            message: `Precondition ${ob.id} specifies disjointPairs for non-aliasing obligation kind ${ob.kind}`,
          });
        }
        if (Arr.some(ob.disjointPairs, ([a, b]) => a === b)) {
          violations.push({
            code: "malformed-obligation",
            transition: t.transition,
            entrypoint: "<formal>",
            obligationId: ob.id,
            kind: ob.kind,
            message: `Precondition ${ob.id} declares a self-pair in disjointPairs`,
          });
        }
        const declaredAccounts = new Set(ob.accounts ?? []);
        if (
          Arr.some(
            ob.disjointPairs,
            ([a, b]) => !declaredAccounts.has(a) || !declaredAccounts.has(b)
          )
        ) {
          violations.push({
            code: "malformed-obligation",
            transition: t.transition,
            entrypoint: "<formal>",
            obligationId: ob.id,
            kind: ob.kind,
            message: `Precondition ${ob.id} declares disjointPairs referencing an undeclared account`,
          });
        }
        if (!kit.uniqueBy(ob.disjointPairs, pairKey)) {
          violations.push({
            code: "malformed-obligation",
            transition: t.transition,
            entrypoint: "<formal>",
            obligationId: ob.id,
            kind: ob.kind,
            message: `Precondition ${ob.id} declares duplicate disjointPairs`,
          });
        }
      }
      if (
        (ob.pdaSeeds !== undefined || ob.programId !== undefined) &&
        ob.kind !== "canonical-pda-derivation"
      ) {
        violations.push({
          code: "malformed-obligation",
          transition: t.transition,
          entrypoint: "<formal>",
          obligationId: ob.id,
          kind: ob.kind,
          message: `Precondition ${ob.id} specifies PDA derivation metadata for non-PDA obligation kind ${ob.kind}`,
        });
      }
    }
    transitionMap.set(t.transition, {
      record: t,
      obligations: obMap,
      duplicateObligationIds,
    });
  }

  const entrypointGroups = new Map<string, Array<RuntimeEntrypointRecord>>();
  for (const ep of sortedEntrypoints) {
    const existing = entrypointGroups.get(ep.entrypoint);
    if (existing === undefined) entrypointGroups.set(ep.entrypoint, [ep]);
    else existing.push(ep);
  }

  const seenEntrypoints = new Set<string>();
  const handledTransitions = new Set<string>();
  let checkedPairs = 0;
  let dischargedPairs = 0;

  for (const [epName, epGroup] of entrypointGroups) {
    seenEntrypoints.add(epName);
    const ep = epGroup[0];
    if (ep === undefined) continue;
    if (epGroup.length > 1) {
      for (const dupEp of epGroup) handledTransitions.add(dupEp.transition);
      violations.push({
        code: "duplicate-entrypoint",
        transition: ep.transition,
        entrypoint: epName,
        obligationId: "<entrypoint>",
        message: `Duplicate runtime entrypoint declaration: ${epName}`,
      });
      continue;
    }

    if (duplicateTransitionIds.has(ep.transition)) {
      handledTransitions.add(ep.transition);
      continue;
    }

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

    const sortedDischarges = kit.sortBy(ep.discharges, canonicalDischargeKey);
    const dischargeGroups = new Map<
      string,
      Array<RuntimePreconditionDischarge>
    >();
    for (const d of sortedDischarges) {
      const existing = dischargeGroups.get(d.obligationId);
      if (existing === undefined) dischargeGroups.set(d.obligationId, [d]);
      else existing.push(d);
    }

    const dischargeMap = new Map<string, RuntimePreconditionDischarge>();
    const duplicateDischargeIds = new Set<string>();
    for (const [obId, dGroup] of dischargeGroups) {
      const d = dGroup[0];
      if (d === undefined) continue;
      if (dGroup.length > 1) {
        duplicateDischargeIds.add(obId);
        violations.push({
          code: "duplicate-discharge",
          transition: ep.transition,
          entrypoint: ep.entrypoint,
          obligationId: obId,
          kind: formal.obligations.get(obId)?.kind ?? d.kind,
          message: `Duplicate runtime discharge for obligation ${obId} at ${ep.entrypoint}`,
        });
        if (
          !formal.obligations.has(obId) &&
          !formal.duplicateObligationIds.has(obId)
        ) {
          violations.push({
            code: "unmatched-discharge-obligation",
            transition: ep.transition,
            entrypoint: ep.entrypoint,
            obligationId: obId,
            kind: d.kind,
            message: `Runtime discharge references undeclared obligation ${obId} for transition ${ep.transition}`,
          });
        }
        continue;
      }
      dischargeMap.set(obId, d);
      if (
        !formal.obligations.has(obId) &&
        !formal.duplicateObligationIds.has(obId)
      ) {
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
      if (duplicateDischargeIds.has(ob.id)) continue;
      const pairRequirement = disjointPairRequirementOf(ob);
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
          ...missingDisjointPairsField(
            missingDisjointPairsFor(pairRequirement, undefined, undefined)
          ),
          message: `Missing runtime discharge for precondition ${ob.id} (${ob.kind}) at ${ep.entrypoint}`,
        });
        continue;
      }

      let pairOk = true;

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

      if (
        d.verifiedAccounts !== undefined &&
        !kit.uniqueBy(d.verifiedAccounts, (a) => a)
      ) {
        pairOk = false;
        violations.push({
          code: "malformed-discharge",
          transition: ep.transition,
          entrypoint: ep.entrypoint,
          obligationId: ob.id,
          kind: ob.kind,
          message: `Runtime discharge for ${ob.id} declares duplicate verifiedAccounts at ${ep.entrypoint}`,
        });
      }

      if (
        ob.kind === "account-aliasing-disjointness" &&
        ob.accounts !== undefined &&
        d.verifiedAccounts !== undefined
      ) {
        const declaredAccounts = new Set(ob.accounts);
        if (Arr.some(d.verifiedAccounts, (a) => !declaredAccounts.has(a))) {
          pairOk = false;
          violations.push({
            code: "malformed-discharge",
            transition: ep.transition,
            entrypoint: ep.entrypoint,
            obligationId: ob.id,
            kind: ob.kind,
            message: `Runtime discharge for ${ob.id} references an undeclared account in verifiedAccounts at ${ep.entrypoint}`,
          });
        }
      }

      if (d.verifiedDisjointPairs !== undefined) {
        if (d.kind !== "account-aliasing-disjointness") {
          pairOk = false;
          violations.push({
            code: "malformed-discharge",
            transition: ep.transition,
            entrypoint: ep.entrypoint,
            obligationId: ob.id,
            kind: ob.kind,
            message: `Runtime discharge for ${ob.id} specifies verifiedDisjointPairs for non-aliasing kind ${d.kind}`,
          });
        }
        if (Arr.some(d.verifiedDisjointPairs, ([a, b]) => a === b)) {
          pairOk = false;
          violations.push({
            code: "malformed-discharge",
            transition: ep.transition,
            entrypoint: ep.entrypoint,
            obligationId: ob.id,
            kind: ob.kind,
            message: `Runtime discharge for ${ob.id} declares a self-pair in verifiedDisjointPairs at ${ep.entrypoint}`,
          });
        }
        if (!kit.uniqueBy(d.verifiedDisjointPairs, pairKey)) {
          pairOk = false;
          violations.push({
            code: "malformed-discharge",
            transition: ep.transition,
            entrypoint: ep.entrypoint,
            obligationId: ob.id,
            kind: ob.kind,
            message: `Runtime discharge for ${ob.id} declares duplicate verifiedDisjointPairs at ${ep.entrypoint}`,
          });
        }
        if (ob.accounts !== undefined) {
          const allowedAccounts = new Set(ob.accounts);
          if (
            Arr.some(
              d.verifiedDisjointPairs,
              ([a, b]) => !allowedAccounts.has(a) || !allowedAccounts.has(b)
            )
          ) {
            pairOk = false;
            violations.push({
              code: "malformed-discharge",
              transition: ep.transition,
              entrypoint: ep.entrypoint,
              obligationId: ob.id,
              kind: ob.kind,
              message: `Runtime discharge for ${ob.id} references an undeclared account in verifiedDisjointPairs at ${ep.entrypoint}`,
            });
          }
        }
      }

      if (
        (d.verifiedPdaSeeds !== undefined ||
          d.verifiedProgramId !== undefined) &&
        d.kind !== "canonical-pda-derivation"
      ) {
        pairOk = false;
        violations.push({
          code: "malformed-discharge",
          transition: ep.transition,
          entrypoint: ep.entrypoint,
          obligationId: ob.id,
          kind: ob.kind,
          message: `Runtime discharge for ${ob.id} specifies PDA derivation metadata for non-PDA kind ${d.kind}`,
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
          ...missingDisjointPairsField(
            missingDisjointPairsFor(pairRequirement, undefined, undefined)
          ),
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
        const missingDisjointPairs = missingDisjointPairsFor(
          pairRequirement,
          d.verifiedDisjointPairs,
          verifiedSet
        );
        const pdaSeedsMismatch =
          ob.kind === "canonical-pda-derivation" &&
          ob.pdaSeeds !== undefined &&
          (d.verifiedPdaSeeds === undefined ||
            d.verifiedPdaSeeds.length !== ob.pdaSeeds.length ||
            !Arr.every(
              ob.pdaSeeds,
              (seed, idx) => d.verifiedPdaSeeds?.[idx] === seed
            ));
        const programIdMismatch =
          ob.kind === "canonical-pda-derivation" &&
          ob.programId !== undefined &&
          d.verifiedProgramId !== ob.programId;
        if (
          d.status === "partial" ||
          missingChecks.length > 0 ||
          missingAccounts.length > 0 ||
          missingDisjointPairs.length > 0 ||
          pdaSeedsMismatch ||
          programIdMismatch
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
            ...(missingDisjointPairs.length === 0
              ? {}
              : { missingDisjointPairs }),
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

  if (sources !== undefined)
    verifySources(sortedEntrypoints, sources, violations);

  return buildVerdict({
    seamId: input.seamId,
    inputDigest: computeRefinementPreconditionInputDigest(input),
    sourcesDigest:
      sources === undefined
        ? null
        : computeRefinementPreconditionSourcesDigest(sources),
    checkedTransitions: Arr.fromIterable(checkedTransitionIds),
    checkedEntrypoints: Arr.fromIterable(seenEntrypoints),
    totals: {
      transitions: checkedTransitionIds.size,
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
