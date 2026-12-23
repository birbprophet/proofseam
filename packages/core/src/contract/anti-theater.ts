import * as Arr from "effect/Array";
import * as S from "effect/Schema";

import { SurfaceStatus } from "./receipt.ts";
import { Nat, firstFailure, kit, meetsPercent } from "./text.ts";

const { Struct: St, Array: A, Literals: Lit, NullOr: Null } = S;
const G = A(S.Tuple([Nat, Nat]));
export const AntiTheaterReceipt = St({
  premise: A(Nat),
  witness: Null(Nat),
  kind: Lit(["universal", "groundRfl"]),
  surface: St({
    productionEntries: A(Nat),
    calls: G,
    verifiedFunction: Nat,
    verifiedOutputField: Nat,
    flows: G,
    liveSinks: A(Nat),
  }),
  ratio: St({ mutantsKilled: Nat, mutantsTotal: Nat, minPct: Nat }),
  observed: SurfaceStatus,
  claimed: SurfaceStatus,
  ledger: St({
    entries: A(St({ id: Nat, active: S.Boolean })),
    differentialWitnesses: A(Nat),
    humanSignOffs: A(Nat),
  }),
  source: Lit(["kernel", "static"]),
  replayDigest: Null(S.String),
  baseHash: S.String,
  headHash: S.String,
});
export type AntiTheaterReceipt = typeof AntiTheaterReceipt.Type;
export const decodeAntiTheaterReceipt = (x: unknown) =>
  S.decodeUnknownResult(AntiTheaterReceipt)(x, { onExcessProperty: "error" });
const CHECKS = [
  "non-vacuity",
  "universal-statement",
  "callgraph-binding",
  "mutant-floor",
  "conclusive-status",
  "assumptions-closed",
  "kernel-replay",
  "digest-integrity",
] as const;
type CheckId = (typeof CHECKS)[number];
export const AntiTheaterVerdict = St({
  accepted: S.Boolean,
  refusals: A(St({ check: Lit(CHECKS), reason: S.String })),
}).check(
  S.makeFilter((v) =>
    v.accepted === (v.refusals.length === 0)
      ? undefined
      : "accepted iff no refusals"
  )
);
export type AntiTheaterVerdict = typeof AntiTheaterVerdict.Type;
const reaches = (
  es: ReadonlyArray<readonly [number, number]>,
  from: number,
  to: number
) => {
  const seen = new Set([from]);
  const q = [from];
  for (let i = 0; i < q.length; i += 1) {
    const x = q[i];
    if (x === to) return true;
    for (const [a, b] of es)
      if (a === x && !seen.has(b)) {
        seen.add(b);
        q.push(b);
      }
  }
  return false;
};
const failures: Record<CheckId, (r: AntiTheaterReceipt) => string | undefined> =
  {
    "non-vacuity": (r) =>
      firstFailure([
        [r.witness !== null, "missing premise witness"],
        [
          r.witness !== null && r.premise.includes(r.witness),
          "witness does not satisfy premise",
        ],
      ]),
    "universal-statement": (r) =>
      r.kind === "universal" ? undefined : "ground rfl theorem",
    "callgraph-binding": ({ surface: s }) => {
      const l = {
        entry: Arr.some(
          s.productionEntries,
          (x) =>
            x !== s.verifiedFunction && reaches(s.calls, x, s.verifiedFunction)
        ),
        sink: Arr.some(
          s.liveSinks,
          (y) =>
            y !== s.verifiedOutputField &&
            reaches(s.flows, s.verifiedOutputField, y)
        ),
      };
      return firstFailure([
        [l.entry, "no production entry reaches verified function"],
        [l.sink, "verified output reaches no live sink"],
      ]);
    },
    "mutant-floor": ({ ratio: k }) => {
      if (k.mutantsTotal <= 0) return "zero mutants generated";
      if (k.mutantsKilled > k.mutantsTotal)
        return "killed exceeds total mutants";
      if (k.mutantsKilled <= 0) return "zero mutants killed";
      return meetsPercent(k.mutantsKilled, k.mutantsTotal, k.minPct)
        ? undefined
        : "kill ratio below floor";
    },
    "conclusive-status": (r) =>
      firstFailure([
        [r.claimed === "proven", `claimed ${r.claimed}`],
        [r.observed === "proven", `observed ${r.observed}`],
      ]),
    "assumptions-closed": (r) => {
      const linked = (l: AntiTheaterReceipt["ledger"], id: number) =>
        l.differentialWitnesses.includes(id) || l.humanSignOffs.includes(id);
      const open = Arr.filter(
        r.ledger.entries,
        (a) => a.active && !linked(r.ledger, a.id)
      );
      return open.length === 0
        ? undefined
        : `unlinked active assumptions ${Arr.join(
            Arr.map(open, (a) => `${a.id}`),
            ","
          )}`;
    },
    "kernel-replay": (r) =>
      firstFailure([
        [r.source === "kernel", "verdict not from kernel replay"],
        [
          r.replayDigest !== null && r.replayDigest !== "",
          "missing replay digest",
        ],
      ]),
    "digest-integrity": (r) =>
      r.headHash === r.baseHash ? undefined : "head hash differs from base",
  };
export const acceptAntiTheaterReceipt = (
  r: AntiTheaterReceipt
): AntiTheaterVerdict => {
  const refusals = kit.refusals(CHECKS, (c) => failures[c](r));
  return { accepted: refusals.length === 0, refusals };
};
