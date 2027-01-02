import * as Arr from "effect/Array";
import * as Order from "effect/Order";
import * as S from "effect/Schema";

import {
  Sha256Digest as H,
  WellFormedString as NE,
  TrustStatus,
  digestOf,
  isSettledTrustStatus,
  kit,
  strictlySorted,
} from "../text.ts";

const { Struct: St, Array: A, makeFilter: F } = S;
const { Literals: Lit, optionalKey: Opt, Literal: L, Boolean: B } = S;
const { keysSorted, sortBy } = kit;
export const AssumptionKind = Lit([
  "z3-only",
  "axiom",
  "assumption",
  "precondition",
  "ignored-domain",
]);
export type AssumptionKind = typeof AssumptionKind.Type;
export const AssuranceStatus = Lit(["verified", "assumed", "inconclusive"]);
export type AssuranceStatus = typeof AssuranceStatus.Type;
export const AssumptionEntry = St({
  id: NE,
  kind: AssumptionKind,
  scope: NE,
  statement: NE,
  evidence: NE,
  trustStatus: Opt(TrustStatus),
});
export type AssumptionEntry = typeof AssumptionEntry.Type;
const axH = (l: Omit<AssumptionsLedger, "ledgerDigest">) =>
  digestOf("assumptions-ledger/1", [
    l.schemaVersion,
    l.status,
    l.sealed,
    Arr.map(l.entries, (e) =>
      e.trustStatus === undefined
        ? [e.id, e.kind, e.scope, e.statement, e.evidence]
        : [e.id, e.kind, e.scope, e.statement, e.evidence, e.trustStatus]
    ),
  ]);
export const AssumptionsLedger = St({
  schemaVersion: L("assumptions-ledger/1"),
  status: AssuranceStatus,
  sealed: B,
  entries: A(AssumptionEntry),
  ledgerDigest: H,
}).check(
  F((l) => {
    if (!keysSorted(l.entries, (e) => e.id)) return "non-canonical assumptions";
    if (l.entries.length === 0 && l.status !== "inconclusive")
      return "explicit entries required";
    if (l.status === "verified" && !l.sealed)
      return "verified ledger must be sealed";
    if (
      l.status === "verified" &&
      Arr.some(
        l.entries,
        (e) =>
          e.kind === "assumption" ||
          e.kind === "ignored-domain" ||
          e.kind === "z3-only"
      )
    )
      return "verified forbids assumption, ignored-domain or z3-only";
    if (
      l.status === "verified" &&
      Arr.some(
        l.entries,
        (e) =>
          e.trustStatus !== undefined && !isSettledTrustStatus(e.trustStatus)
      )
    )
      return "verified forbids unsettled assumption trust status";
    return l.ledgerDigest === axH(l) || "digest";
  })
);
export type AssumptionsLedger = typeof AssumptionsLedger.Type;
export const makeAssumptionsLedger = (
  i: Omit<AssumptionsLedger, "schemaVersion" | "ledgerDigest">
) => {
  const b = {
    ...i,
    schemaVersion: "assumptions-ledger/1" as const,
    entries: sortBy(i.entries, (e) => e.id),
  };
  return S.decodeResult(AssumptionsLedger)({ ...b, ledgerDigest: axH(b) });
};
const IntentLedgerEntry = St({
  symbolId: NE,
  seamId: NE,
  justification: NE,
  approvedBy: NE,
  evidenceDigest: H,
});
type IntentLedgerEntry = typeof IntentLedgerEntry.Type;
const inO = Order.mapInput(
  Order.Tuple([Order.String, Order.String]),
  (e: IntentLedgerEntry) => [e.seamId, e.symbolId] as const
);
const inH = (es: ReadonlyArray<IntentLedgerEntry>) =>
  digestOf("intent-ledger/1", [
    "intent-ledger/1",
    Arr.map(es, (e) => [
      e.seamId,
      e.symbolId,
      e.justification,
      e.approvedBy,
      e.evidenceDigest,
    ]),
  ]);
export const IntentLedger = St({
  schemaVersion: L("intent-ledger/1"),
  entries: A(IntentLedgerEntry),
  ledgerDigest: H,
}).check(
  F((l) =>
    !strictlySorted(l.entries, inO)
      ? "non-canonical intent"
      : l.ledgerDigest === inH(l.entries) || "intent digest mismatch"
  )
);
export type IntentLedger = typeof IntentLedger.Type;
export const makeIntentLedger = (es: ReadonlyArray<IntentLedgerEntry>) => {
  const entries = Arr.sort(es, inO);
  return S.decodeResult(IntentLedger)({
    schemaVersion: "intent-ledger/1",
    entries,
    ledgerDigest: inH(entries),
  });
};
