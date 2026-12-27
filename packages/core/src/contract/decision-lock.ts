import * as Arr from "effect/Array";
import * as Option from "effect/Option";
import * as Order from "effect/Order";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { canonicalJson } from "./receipt.ts";
import { isConfinedPath } from "./source-glob.ts";
import { parseStrictJson } from "./strict-json.ts";
import {
  digestOf,
  Sha256Digest as H,
  kit,
  WellFormedString as NE,
  strict,
} from "./text.ts";

export const DECISION_LOCK_SCHEMA_VERSION = "decision-lock/1" as const;

const { Struct: St, Array: A, Literal: L, Literals: Lit, optionalKey: Opt } = S;

const PATH_PART = /^(?!\.{1,2}$)[A-Za-z0-9_@.+-]+$/u;
const RepoFile = NE.check(
  S.makeFilter(
    (p: string) =>
      (isConfinedPath(p) &&
        Arr.every(Str.split("/")(p), (part) => PATH_PART.test(part))) ||
      "path must be a normalized repo-relative file"
  )
);
const Trimmed = NE.check(
  S.makeFilter(
    (s: string) =>
      (Str.trim(s) === s && !/[\n\r\t]/u.test(s)) ||
      "text must be one line without surrounding whitespace"
  )
);

export const DecisionId = NE.check(
  S.isPattern(/^[A-Za-z0-9][A-Za-z0-9_:./-]{0,127}$/u)
);
export type DecisionId = typeof DecisionId.Type;

const GH_SEG = String.raw`(?!\.{1,2}(?:$|\/|#))[A-Za-z0-9_.-]+`;
const POS_INT = String.raw`[1-9][0-9]*`;
const SHORT_ISSUE_RE = new RegExp(
  `^(?:(${GH_SEG})/(${GH_SEG}))?#(${POS_INT})$`,
  "u"
);
const COMMIT_SHA_RE = /^(?:[0-9a-f]{40}|[0-9a-f]{64})$/u;
const GITHUB_ISSUE_URL_RE = new RegExp(
  `^https://github\\.com/(${GH_SEG})/(${GH_SEG})/issues/(${POS_INT})(?:#(issuecomment-${POS_INT}))?$`,
  "u"
);
const GITHUB_PULL_URL_RE = new RegExp(
  `^https://github\\.com/(${GH_SEG})/(${GH_SEG})/pull/(${POS_INT})(?:#((?:issuecomment-|discussion_r|pullrequestreview-)${POS_INT}))?$`,
  "u"
);
const GITHUB_DISCUSSION_URL_RE = new RegExp(
  `^https://github\\.com/(${GH_SEG})/(${GH_SEG})/discussions/(${POS_INT})(?:#(discussioncomment-${POS_INT}))?$`,
  "u"
);
const GITHUB_COMMIT_URL_RE = new RegExp(
  `^https://github\\.com/(${GH_SEG})/(${GH_SEG})/commit/([0-9a-f]{40})$`,
  "u"
);

type ParsedApproval =
  | { readonly kind: "commit"; readonly sha: string }
  | {
      readonly kind: "thread";
      readonly repo: string | undefined;
      readonly number: string;
      readonly fragment: string | undefined;
    }
  | {
      readonly kind: "discussion";
      readonly repo: string;
      readonly number: string;
      readonly fragment: string | undefined;
    };

const parseApprovalRef = (r: string): ParsedApproval | undefined => {
  if (COMMIT_SHA_RE.test(r)) return { kind: "commit", sha: r };
  const commitUrl = GITHUB_COMMIT_URL_RE.exec(r);
  if (commitUrl?.[3] !== undefined)
    return { kind: "commit", sha: commitUrl[3] };
  const short = SHORT_ISSUE_RE.exec(r);
  if (short?.[3] !== undefined)
    return {
      kind: "thread",
      repo:
        short[1] !== undefined && short[2] !== undefined
          ? Str.toLowerCase(`${short[1]}/${short[2]}`)
          : undefined,
      number: short[3],
      fragment: undefined,
    };
  const thread = GITHUB_ISSUE_URL_RE.exec(r) ?? GITHUB_PULL_URL_RE.exec(r);
  if (
    thread?.[1] !== undefined &&
    thread[2] !== undefined &&
    thread[3] !== undefined
  )
    return {
      kind: "thread",
      repo: Str.toLowerCase(`${thread[1]}/${thread[2]}`),
      number: thread[3],
      fragment: thread[4],
    };
  const disc = GITHUB_DISCUSSION_URL_RE.exec(r);
  if (disc?.[1] !== undefined && disc[2] !== undefined && disc[3] !== undefined)
    return {
      kind: "discussion",
      repo: Str.toLowerCase(`${disc[1]}/${disc[2]}`),
      number: disc[3],
      fragment: disc[4],
    };
  return undefined;
};

const isRenewedApproval = (wasRef: string, nowRef: string): boolean => {
  const was = parseApprovalRef(wasRef);
  const now = parseApprovalRef(nowRef);
  if (was === undefined || now === undefined) return false;
  if (was.kind !== now.kind) return true;
  if (was.kind === "commit" && now.kind === "commit")
    return was.sha !== now.sha;
  if (was.kind === "thread" && now.kind === "thread") {
    const sameRepo =
      was.repo === undefined || now.repo === undefined || was.repo === now.repo;
    if (!sameRepo || was.number !== now.number) return true;
    return now.fragment !== undefined && now.fragment !== was.fragment;
  }
  if (was.kind === "discussion" && now.kind === "discussion") {
    if (was.repo !== now.repo || was.number !== now.number) return true;
    return now.fragment !== undefined && now.fragment !== was.fragment;
  }
  return false;
};

export const OwnerApprovalRef = NE.check(
  S.makeFilter(
    (r: string) =>
      parseApprovalRef(r) !== undefined ||
      "ownerApprovalRef must be an issue, pull request, discussion, or full commit reference"
  )
);
export type OwnerApprovalRef = typeof OwnerApprovalRef.Type;

export const DecisionAnchorKind = Lit([
  "route",
  "export",
  "spec",
  "theorem",
  "test",
]);
export type DecisionAnchorKind = typeof DecisionAnchorKind.Type;

export const DecisionPredicateAnchor = St({
  kind: DecisionAnchorKind,
  path: RepoFile,
  symbol: Trimmed,
});
export type DecisionPredicateAnchor = typeof DecisionPredicateAnchor.Type;

export const DecisionPolicyField = St({
  path: RepoFile.check(S.isPattern(/\.json$/u)),
  field: NE.check(
    S.isPattern(/^[A-Za-z_$][A-Za-z0-9_$-]*(?:\.[A-Za-z_$][A-Za-z0-9_$-]*)*$/u)
  ),
});
export type DecisionPolicyField = typeof DecisionPolicyField.Type;

export const DecisionStatus = Lit(["active", "retired"]);
export type DecisionStatus = typeof DecisionStatus.Type;

export const DecisionLockEntry = St({
  id: DecisionId,
  status: DecisionStatus,
  summary: Trimmed,
  ownerApprovalRef: OwnerApprovalRef,
  predicateAnchor: DecisionPredicateAnchor,
  policyField: Opt(DecisionPolicyField),
});
export type DecisionLockEntry = typeof DecisionLockEntry.Type;

const firstDuplicate = (ids: ReadonlyArray<string>): string | undefined => {
  const seen = new Set<string>();
  for (const id of ids) {
    if (seen.has(id)) return id;
    seen.add(id);
  }
  return undefined;
};

export const DecisionLockManifest = St({
  schemaVersion: L(DECISION_LOCK_SCHEMA_VERSION),
  entries: S.NonEmptyArray(DecisionLockEntry),
}).check(
  S.makeFilter((m) => {
    const dup = firstDuplicate(Arr.map(m.entries, (e) => e.id));
    return dup === undefined ? undefined : `duplicate decision id ${dup}`;
  })
);
export type DecisionLockManifest = typeof DecisionLockManifest.Type;

export const DecisionLockField = Lit([
  "entry",
  "status",
  "summary",
  "ownerApprovalRef",
  "predicateAnchor",
  "policyField",
  "replace",
  "<input>",
]);
export type DecisionLockField = typeof DecisionLockField.Type;

export const DecisionLockViolationCode = Lit([
  "invalid-input",
  "entry-deleted",
  "entry-retired",
  "entry-altered",
  "entry-weakened",
  "approval-not-renewed",
  "stale-replacement",
  "anchor-detached",
  "policy-field-unbound",
]);
export type DecisionLockViolationCode = typeof DecisionLockViolationCode.Type;

export const DecisionLockFinding = St({
  code: DecisionLockViolationCode,
  entry: NE,
  field: DecisionLockField,
  message: NE,
  base: Opt(S.String),
  head: Opt(S.String),
});
export type DecisionLockFinding = typeof DecisionLockFinding.Type;

const Count = S.Int.check(S.isGreaterThanOrEqualTo(0));
const Totals = St({
  active: Count,
  retired: Count,
  added: Count,
  replaced: Count,
});

export const DecisionLockVerdict = St({
  schemaVersion: L(DECISION_LOCK_SCHEMA_VERSION),
  accepted: S.Boolean,
  anchor: Lit(["none", "bootstrap", "base-manifest"]),
  manifestDigest: S.NullOr(H),
  baseManifestDigest: S.NullOr(H),
  totals: Totals,
  added: A(DecisionId),
  replaced: A(DecisionId),
  violations: A(DecisionLockFinding),
  verdictDigest: H,
}).check(
  S.makeFilter((v) =>
    v.accepted === (v.violations.length === 0)
      ? undefined
      : "accepted iff zero violations"
  )
);
export type DecisionLockVerdict = typeof DecisionLockVerdict.Type;

export interface DecisionLockSource {
  readonly path: string;
  readonly content: string | null;
}

const manifestJson = S.encodeSync(DecisionLockManifest);
const entryJson = S.encodeSync(DecisionLockEntry);
export const computeDecisionLockDigest = (manifest: DecisionLockManifest): H =>
  digestOf("decision-lock-manifest/1", [
    canonicalJson(
      manifestJson({
        ...manifest,
        entries: Arr.sort(
          manifest.entries,
          Order.mapInput(Order.String, (e: DecisionLockEntry) => e.id)
        ),
      })
    ),
  ]);

export const decisionLockSourcePaths = (
  manifest: DecisionLockManifest
): ReadonlyArray<string> =>
  Arr.sort(
    Arr.dedupe(
      Arr.flatMap(manifest.entries, (e) =>
        e.status === "active"
          ? [
              e.predicateAnchor.path,
              ...(e.policyField === undefined ? [] : [e.policyField.path]),
            ]
          : []
      )
    ),
    Order.String
  );

const EMPTY_TOTALS: typeof Totals.Type = {
  active: 0,
  retired: 0,
  added: 0,
  replaced: 0,
};

const buildVerdict = (
  body: Omit<
    DecisionLockVerdict,
    "schemaVersion" | "accepted" | "verdictDigest"
  >
): DecisionLockVerdict => {
  const violations = kit.sortBy(body.violations, (f) =>
    canonicalJson([f.code, f.entry, f.field, f.message])
  );
  const sealed = {
    schemaVersion: DECISION_LOCK_SCHEMA_VERSION,
    accepted: violations.length === 0,
    ...body,
    violations,
  };
  return {
    ...sealed,
    verdictDigest: digestOf("decision-lock-verdict/1", [
      canonicalJson({
        ...sealed,
        totals: { ...sealed.totals },
        added: [...sealed.added],
        replaced: [...sealed.replaced],
        violations: Arr.map(violations, (f) => ({ ...f })),
      }),
    ]),
  };
};

export const refuseDecisionLock = (message: string): DecisionLockVerdict =>
  buildVerdict({
    anchor: "none",
    manifestDigest: null,
    baseManifestDigest: null,
    totals: EMPTY_TOTALS,
    added: [],
    replaced: [],
    violations: [
      {
        code: "invalid-input",
        entry: "<input>",
        field: "<input>",
        message: message === "" ? "Input was refused" : message,
      },
    ],
  });

export const decodeDecisionLockManifestJson = (
  raw: string
): Result.Result<DecisionLockManifest, string> => {
  const parsed = parseStrictJson(raw);
  if (Result.isFailure(parsed)) return Result.fail(parsed.failure.message);
  return Result.mapError(
    S.decodeUnknownResult(DecisionLockManifest)(parsed.success, strict),
    (e) => `Invalid decision lock manifest: ${e.message}`
  );
};

type Push = (finding: DecisionLockFinding) => void;
type ComparedField = Exclude<
  DecisionLockField,
  "entry" | "replace" | "<input>"
>;
const COMPARED: ReadonlyArray<ComparedField> = [
  "status",
  "summary",
  "ownerApprovalRef",
  "predicateAnchor",
  "policyField",
];

const fieldText = (
  e: DecisionLockEntry
): Readonly<Record<ComparedField, string | undefined>> => ({
  status: e.status,
  summary: e.summary,
  ownerApprovalRef: e.ownerApprovalRef,
  predicateAnchor: canonicalJson({ ...e.predicateAnchor }),
  policyField:
    e.policyField === undefined
      ? undefined
      : canonicalJson({ ...e.policyField }),
});

const witness = (
  base: string | undefined,
  head: string | undefined
): Pick<DecisionLockFinding, "base" | "head"> => ({
  ...(base === undefined ? {} : { base }),
  ...(head === undefined ? {} : { head }),
});

const driftCode = (
  field: ComparedField,
  was: DecisionLockEntry,
  now: DecisionLockEntry
): DecisionLockViolationCode => {
  if (field === "status" && was.status === "active") return "entry-retired";
  if (field === "policyField" && now.policyField === undefined)
    return "entry-weakened";
  return "entry-altered";
};

const checkRatchet = (
  base: DecisionLockManifest,
  head: DecisionLockManifest,
  replace: ReadonlySet<string>,
  push: Push
): ReadonlyArray<string> => {
  const heads = new Map(Arr.map(head.entries, (e) => [e.id, e] as const));
  const used: Array<string> = [];
  for (const was of base.entries) {
    const now = heads.get(was.id);
    if (now === undefined) {
      push({
        code: "entry-deleted",
        entry: was.id,
        field: "entry",
        message:
          "Locked decision is missing; retire it with --replace instead of deleting it",
        ...witness(canonicalJson(entryJson(was)), undefined),
      });
      continue;
    }
    const [before, after] = [fieldText(was), fieldText(now)];
    const drift = Arr.filter(COMPARED, (f) => before[f] !== after[f]);
    if (drift.length === 0) continue;
    if (replace.has(was.id)) {
      used.push(was.id);
      if (!isRenewedApproval(was.ownerApprovalRef, now.ownerApprovalRef))
        push({
          code: "approval-not-renewed",
          entry: was.id,
          field: "ownerApprovalRef",
          message:
            "A replaced decision must cite a new owner approval reference",
          ...witness(was.ownerApprovalRef, now.ownerApprovalRef),
        });
      continue;
    }
    for (const field of drift)
      push({
        code: driftCode(field, was, now),
        entry: was.id,
        field,
        message: `Locked ${field} changed without --replace ${was.id}`,
        ...witness(before[field], after[field]),
      });
  }
  return used;
};

const IDENT_CHAR = String.raw`[\p{ID_Continue}$_]`;
const WORD_START = new RegExp(`^${IDENT_CHAR}`, "u");
const WORD_END = new RegExp(`${IDENT_CHAR}$`, "u");
const SYNTAX = /[\\^$.*+?()[\]{}|/]/gu;

const anchorPattern = (symbol: string): RegExp =>
  new RegExp(
    `${WORD_START.test(symbol) ? `(?<!${IDENT_CHAR})` : ""}${Str.replace(SYNTAX, "\\$&")(symbol)}${WORD_END.test(symbol) ? `(?!${IDENT_CHAR})` : ""}`,
    "u"
  );

const isJsonObject = (value: S.Json): value is S.JsonObject =>
  typeof value === "object" && value !== null && !Arr.isArray(value);

const resolvesField = (json: S.Json, field: string): boolean => {
  let current: S.Json = json;
  for (const key of Str.split(".")(field)) {
    if (!isJsonObject(current)) return false;
    const next = Arr.findFirst(Rec.toEntries(current), ([k]) => k === key);
    if (Option.isNone(next)) return false;
    current = next.value[1];
  }
  return true;
};

const policyProblem = (
  policy: DecisionPolicyField,
  content: string | null
): string | undefined => {
  if (content === null)
    return `Policy file ${policy.path} is missing or unreadable`;
  const parsed = parseStrictJson(content);
  if (Result.isFailure(parsed))
    return `Policy file ${policy.path} is not strict JSON`;
  return resolvesField(parsed.success, policy.field)
    ? undefined
    : `Policy field ${policy.field} is not present in ${policy.path}`;
};

const checkAnchors = (
  manifest: DecisionLockManifest,
  contents: ReadonlyMap<string, string | null>,
  push: Push
): void => {
  for (const e of manifest.entries) {
    if (e.status !== "active") continue;
    const { path, symbol, kind } = e.predicateAnchor;
    const content = contents.get(path) ?? null;
    if (content === null || !anchorPattern(symbol).test(content))
      push({
        code: "anchor-detached",
        entry: e.id,
        field: "predicateAnchor",
        message:
          content === null
            ? `Anchor file ${path} is missing or unreadable`
            : `Anchor ${kind} ${symbol} is not present in ${path}`,
        ...witness(canonicalJson({ ...e.predicateAnchor }), undefined),
      });
    if (e.policyField === undefined) continue;
    const problem = policyProblem(
      e.policyField,
      contents.get(e.policyField.path) ?? null
    );
    if (problem !== undefined)
      push({
        code: "policy-field-unbound",
        entry: e.id,
        field: "policyField",
        message: problem,
        ...witness(canonicalJson({ ...e.policyField }), undefined),
      });
  }
};

const ReplaceList = A(DecisionId);

export const evaluateDecisionLock = (input: {
  readonly manifest: DecisionLockManifest;
  readonly baseManifest?: DecisionLockManifest | undefined;
  readonly replace?: ReadonlyArray<string> | undefined;
  readonly sources: ReadonlyArray<DecisionLockSource>;
}): DecisionLockVerdict => {
  const head = S.decodeResult(DecisionLockManifest)(input.manifest, strict);
  if (Result.isFailure(head))
    return refuseDecisionLock(
      `Invalid decision lock manifest: ${head.failure.message}`
    );
  const base =
    input.baseManifest === undefined
      ? undefined
      : S.decodeResult(DecisionLockManifest)(input.baseManifest, strict);
  if (base !== undefined && Result.isFailure(base))
    return refuseDecisionLock(
      `Invalid base decision lock manifest: ${base.failure.message}`
    );
  const replace = S.decodeResult(ReplaceList)(input.replace ?? []);
  if (Result.isFailure(replace))
    return refuseDecisionLock(
      `Invalid --replace id: ${replace.failure.message}`
    );
  const repeated = firstDuplicate(replace.success);
  if (repeated !== undefined)
    return refuseDecisionLock(`--replace ${repeated} is given more than once`);
  if (!kit.uniqueBy(input.sources, (s) => s.path))
    return refuseDecisionLock("Source paths must be unique");

  const manifest = head.success;
  const violations: Array<DecisionLockFinding> = [];
  const push: Push = (finding) => {
    violations.push(finding);
  };
  const replaceIds = new Set(replace.success);
  const replaced =
    base === undefined
      ? []
      : checkRatchet(base.success, manifest, replaceIds, push);
  for (const id of replace.success)
    if (!replaced.includes(id))
      push({
        code: "stale-replacement",
        entry: id,
        field: "replace",
        message:
          base === undefined
            ? "--replace needs --base-manifest"
            : "--replace names no base decision that the manifest changes",
      });
  checkAnchors(
    manifest,
    new Map(Arr.map(input.sources, (s) => [s.path, s.content] as const)),
    push
  );
  const baseIds = new Set(
    base === undefined ? [] : Arr.map(base.success.entries, (e) => e.id)
  );
  const added = Arr.sort(
    Arr.filter(
      Arr.map(manifest.entries, (e) => e.id),
      (id) => !baseIds.has(id)
    ),
    Order.String
  );
  const sortedReplaced = Arr.sort(replaced, Order.String);
  const active = Arr.filter(manifest.entries, (e) => e.status === "active");
  return buildVerdict({
    anchor: base === undefined ? "bootstrap" : "base-manifest",
    manifestDigest: computeDecisionLockDigest(manifest),
    baseManifestDigest:
      base === undefined ? null : computeDecisionLockDigest(base.success),
    totals: {
      active: active.length,
      retired: manifest.entries.length - active.length,
      added: added.length,
      replaced: sortedReplaced.length,
    },
    added,
    replaced: sortedReplaced,
    violations,
  });
};
