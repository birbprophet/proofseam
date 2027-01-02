import * as Arr from "effect/Array";
import { dual } from "effect/Function";
import * as Order from "effect/Order";
import * as Schema from "effect/Schema";
import * as Str from "effect/String";

import * as C from "../../contract/index.ts";

export const VERDICT_AXIOMS_SCHEMA_VERSION = "verdict-axioms/1" as const;

export const VERDICT_ASSUMPTION_KINDS = [
  "axiom",
  "extern",
  "ffi",
  "opaque",
  "trust-boundary",
] as const;
export const VerdictAssumptionKind = Schema.Literals(VERDICT_ASSUMPTION_KINDS);
export type VerdictAssumptionKind = typeof VerdictAssumptionKind.Type;

const FORBIDDEN_AXIOM_NAMES = new Set([
  "sorryAx",
  "Lean.ofReduceBool",
  "Lean.ofReduceNat",
  "Lean.trustCompiler",
]);
const NATIVE_AXIOM_RE = /(?:^|\.)_native(?:\.|$)|(?:^|\.)sorryAx$/u;

export const isForbiddenKernelAxiom = (name: string): boolean =>
  FORBIDDEN_AXIOM_NAMES.has(name) || NATIVE_AXIOM_RE.test(name);

const VERDICT_TOKEN_RE = /^[^\s\p{C}#\\]+$/u;
export const VerdictToken = C.WellFormedString.check(
  Schema.isPattern(VERDICT_TOKEN_RE)
);
export type VerdictToken = typeof VerdictToken.Type;

export const VerdictAxiomEntry = Schema.Struct({
  target: VerdictToken,
  kind: VerdictAssumptionKind,
  name: VerdictToken,
});
export type VerdictAxiomEntry = typeof VerdictAxiomEntry.Type;

export const VerdictAxiomApproval = Schema.Struct({
  target: VerdictToken,
  kind: VerdictAssumptionKind,
  name: VerdictToken,
  approvedBy: C.WellFormedString,
  reason: C.WellFormedString,
}).check(
  Schema.makeFilter((approval) => {
    if (Str.includes("*")(approval.target) || Str.includes("*")(approval.name))
      return "wildcard approval is forbidden";
    if (approval.kind === "axiom" && isForbiddenKernelAxiom(approval.name))
      return "forbidden kernel axiom cannot be approved";
    return undefined;
  })
);
export type VerdictAxiomApproval = typeof VerdictAxiomApproval.Type;

export const VerdictAxiomsErrorCode = Schema.Literals([
  "empty-ledger",
  "malformed-ledger",
  "non-canonical-ledger",
  "undeclared-target",
  "digest-mismatch",
  "invalid-entry",
  "malformed-evidence",
  "unverified-claim",
  "invalid-report",
]);
export type VerdictAxiomsErrorCode = typeof VerdictAxiomsErrorCode.Type;

export class VerdictAxiomsError extends Schema.TaggedError<
  VerdictAxiomsError,
  { readonly brand: unique symbol }
>()("VerdictAxiomsError", {
  code: VerdictAxiomsErrorCode,
  message: Schema.String,
}) {}

export const entryOrder: Order.Order<VerdictAxiomEntry> = Order.mapInput(
  Order.Tuple([Order.String, Order.String, Order.String]),
  (entry: VerdictAxiomEntry) => [entry.target, entry.kind, entry.name] as const
);

const strictlySortedBy = <A>(
  xs: ReadonlyArray<A>,
  order: Order.Order<A>
): boolean =>
  Arr.every(xs, (x, i) => i === 0 || order(xs[i - 1] ?? x, x) === -1);

export const sortUnique: {
  <A>(order: Order.Order<A>): (xs: ReadonlyArray<A>) => Array<A>;
  <A>(xs: ReadonlyArray<A>, order: Order.Order<A>): Array<A>;
} = dual(2, <A>(xs: ReadonlyArray<A>, order: Order.Order<A>): Array<A> => {
  const sorted = Arr.sort(xs, order);
  const out: Array<A> = [];
  for (const item of sorted) {
    const prev = out[out.length - 1];
    if (prev === undefined || order(prev, item) !== 0) out.push(item);
  }
  return out;
});

export const entryKey = (entry: VerdictAxiomEntry): string =>
  C.canonicalJson([entry.target, entry.kind, entry.name]);

export const formatEntry = (entry: VerdictAxiomEntry): string =>
  `${entry.target} [${entry.kind}] ${entry.name}`;

export const computeVerdictAxiomsDigest = ({
  targets,
  entries,
}: {
  readonly targets: ReadonlyArray<string>;
  readonly entries: ReadonlyArray<VerdictAxiomEntry>;
}): C.Sha256Digest =>
  C.sha256Digest(
    C.canonicalJson([
      "proofseam:verdict-axioms/1",
      VERDICT_AXIOMS_SCHEMA_VERSION,
      targets,
      Arr.map(entries, (e) => [e.target, e.kind, e.name]),
    ])
  );

export const inspectLedger = (ledger: {
  readonly schemaVersion: string;
  readonly targets: ReadonlyArray<string>;
  readonly entries: ReadonlyArray<VerdictAxiomEntry>;
  readonly ledgerDigest: string;
}):
  | { readonly code: VerdictAxiomsErrorCode; readonly message: string }
  | undefined => {
  if (ledger.schemaVersion !== VERDICT_AXIOMS_SCHEMA_VERSION)
    return {
      code: "malformed-ledger",
      message: `Unsupported schemaVersion: ${ledger.schemaVersion}`,
    };
  if (ledger.targets.length === 0)
    return {
      code: "empty-ledger",
      message: "Ledger must declare at least one target",
    };
  if (!strictlySortedBy(ledger.targets, Order.String))
    return {
      code: "non-canonical-ledger",
      message: "Ledger targets must be strictly sorted and deduplicated",
    };
  const declared = new Set(ledger.targets);
  for (const entry of ledger.entries) {
    if (!declared.has(entry.target))
      return {
        code: "undeclared-target",
        message: `Entry references undeclared target: ${entry.target}`,
      };
  }
  if (!strictlySortedBy(ledger.entries, entryOrder))
    return {
      code: "non-canonical-ledger",
      message: "Ledger entries must be strictly sorted and deduplicated",
    };
  const expected = computeVerdictAxiomsDigest({
    targets: ledger.targets,
    entries: ledger.entries,
  });
  if (ledger.ledgerDigest !== expected)
    return {
      code: "digest-mismatch",
      message: `Ledger digest mismatch: expected ${expected}, got ${ledger.ledgerDigest}`,
    };
  return undefined;
};

export const VerdictAxiomsLedger = Schema.Struct({
  schemaVersion: Schema.Literal(VERDICT_AXIOMS_SCHEMA_VERSION),
  targets: Schema.NonEmptyArray(VerdictToken),
  entries: Schema.Array(VerdictAxiomEntry),
  ledgerDigest: C.Sha256Digest,
}).check(Schema.makeFilter((ledger) => inspectLedger(ledger)?.message));
export type VerdictAxiomsLedger = typeof VerdictAxiomsLedger.Type;

export interface VerdictAxiomsBuildInput {
  readonly targets?: ReadonlyArray<string>;
  readonly entries: ReadonlyArray<VerdictAxiomEntry>;
}

export const strictOpts = { onExcessProperty: "error" } as const;
export const decodeToken = Schema.decodeUnknownResult(VerdictToken);
export const decodeEntry = Schema.decodeUnknownResult(
  VerdictAxiomEntry,
  strictOpts
);
export const decodeLedger = Schema.decodeUnknownResult(
  VerdictAxiomsLedger,
  strictOpts
);

export const isRecord = (
  value: unknown
): value is Record<string, Schema.Json> =>
  typeof value === "object" && value !== null && !Arr.isArray(value);

export const VerdictAxiomFindingCode = Schema.Literals([
  "new-assumption",
  "forbidden-axiom",
  "malformed-base",
  "malformed-head",
  "invalid-approval",
]);
export type VerdictAxiomFindingCode = typeof VerdictAxiomFindingCode.Type;

export const VerdictAxiomFinding = Schema.Struct({
  code: VerdictAxiomFindingCode,
  severity: Schema.Literal("error"),
  message: C.WellFormedString,
  entry: Schema.optionalKey(VerdictAxiomEntry),
});
export type VerdictAxiomFinding = typeof VerdictAxiomFinding.Type;

export const VerdictAxiomsDiffResult = Schema.Struct({
  ok: Schema.Boolean,
  baseDigest: Schema.optionalKey(C.Sha256Digest),
  headDigest: Schema.optionalKey(C.Sha256Digest),
  added: Schema.Array(VerdictAxiomEntry),
  removed: Schema.Array(VerdictAxiomEntry),
  approved: Schema.Array(VerdictAxiomEntry),
  unapproved: Schema.Array(VerdictAxiomEntry),
  forbidden: Schema.Array(VerdictAxiomEntry),
  addedTargets: Schema.Array(VerdictToken),
  removedTargets: Schema.Array(VerdictToken),
  findings: Schema.Array(VerdictAxiomFinding),
});
export type VerdictAxiomsDiffResult = typeof VerdictAxiomsDiffResult.Type;
