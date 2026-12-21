import * as Arr from "effect/Array";
import * as S from "effect/Schema";

import { SurfaceStatus } from "./receipt.ts";
import { meetsPercent } from "./text.ts";

const Nat = S.Int.check(S.isGreaterThanOrEqualTo(0));
const Graph = S.Array(S.Tuple([Nat, Nat]));

export const AntiTheaterTheoremKind = S.Literals(["universal", "groundRfl"]);
export const AntiTheaterVerifierSource = S.Literals(["kernel", "static"]);
export const AntiTheaterSurfaceC = S.Struct({
  productionEntries: S.Array(Nat),
  calls: Graph,
  verifiedFunction: Nat,
  verifiedOutputField: Nat,
  flows: Graph,
  liveSinks: S.Array(Nat),
});
export const AntiTheaterKillRatio = S.Struct({
  mutantsKilled: Nat,
  mutantsTotal: Nat,
  minPct: Nat,
});
export const AntiTheaterAssumption = S.Struct({ id: Nat, active: S.Boolean });
export const AntiTheaterLedger = S.Struct({
  entries: S.Array(AntiTheaterAssumption),
  differentialWitnesses: S.Array(Nat),
  humanSignOffs: S.Array(Nat),
});

export const AntiTheaterReceipt = S.Struct({
  premise: S.Array(Nat),
  witness: S.NullOr(Nat),
  kind: AntiTheaterTheoremKind,
  surface: AntiTheaterSurfaceC,
  ratio: AntiTheaterKillRatio,
  observed: SurfaceStatus,
  claimed: SurfaceStatus,
  ledger: AntiTheaterLedger,
  source: AntiTheaterVerifierSource,
  replayDigest: S.NullOr(S.String),
  baseHash: S.String,
  headHash: S.String,
});
export type AntiTheaterReceipt = typeof AntiTheaterReceipt.Type;

export const decodeAntiTheaterReceipt = (input: unknown) =>
  S.decodeUnknownResult(AntiTheaterReceipt)(input, {
    onExcessProperty: "error",
  });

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
export const AntiTheaterVerdict = S.Struct({
  accepted: S.Boolean,
  refusals: S.Array(S.Struct({ check: S.Literals(CHECKS), reason: S.String })),
}).check(
  S.makeFilter((v) =>
    v.accepted === (v.refusals.length === 0)
      ? undefined
      : "accepted iff no refusals"
  )
);
export type AntiTheaterVerdict = typeof AntiTheaterVerdict.Type;

const reaches = (
  edges: ReadonlyArray<readonly [number, number]>,
  from: number,
  target: number
): boolean => {
  const seen = new Set([from]);
  const queue = [from];
  for (let i = 0; i < queue.length; i += 1) {
    const x = queue[i];
    if (x === target) return true;
    for (const [a, b] of edges) {
      if (a === x && !seen.has(b)) {
        seen.add(b);
        queue.push(b);
      }
    }
  }
  return false;
};

const live = (s: typeof AntiTheaterSurfaceC.Type) => ({
  entry: Arr.some(s.productionEntries, (x) =>
    reaches(s.calls, x, s.verifiedFunction)
  ),
  sink: Arr.some(s.liveSinks, (y) =>
    reaches(s.flows, s.verifiedOutputField, y)
  ),
});

const floorFailure = (
  k: typeof AntiTheaterKillRatio.Type
): string | undefined => {
  if (k.mutantsTotal <= 0) return "zero mutants generated";
  if (k.mutantsKilled > k.mutantsTotal) return "killed exceeds total mutants";
  if (k.mutantsKilled <= 0) return "zero mutants killed";
  return meetsPercent(k.mutantsKilled, k.mutantsTotal, k.minPct)
    ? undefined
    : "kill ratio below floor";
};

const linked = (l: typeof AntiTheaterLedger.Type, id: number) =>
  l.differentialWitnesses.includes(id) || l.humanSignOffs.includes(id);

const firstFailure = (
  pairs: ReadonlyArray<readonly [boolean, string]>
): string | undefined => {
  for (const [ok, reason] of pairs) if (!ok) return reason;
  return undefined;
};

const failures = {
  "non-vacuity": (r) =>
    firstFailure([
      [r.witness !== null, "missing premise witness"],
      [
        r.witness !== null && r.premise.includes(r.witness),
        "witness does not satisfy premise",
      ],
    ]),
  "universal-statement": (r) =>
    firstFailure([[r.kind === "universal", "ground rfl theorem"]]),
  "callgraph-binding": (r) => {
    const l = live(r.surface);
    return firstFailure([
      [l.entry, "no production entry reaches verified function"],
      [l.sink, "verified output reaches no live sink"],
    ]);
  },
  "mutant-floor": (r) => floorFailure(r.ratio),
  "conclusive-status": (r) =>
    firstFailure([
      [r.claimed === "proven", `claimed ${r.claimed}`],
      [r.observed === "proven", `observed ${r.observed}`],
    ]),
  "assumptions-closed": (r) => {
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
    firstFailure([[r.headHash === r.baseHash, "head hash differs from base"]]),
} satisfies Record<CheckId, (r: AntiTheaterReceipt) => string | undefined>;

export const acceptAntiTheaterReceipt = (
  receipt: AntiTheaterReceipt
): AntiTheaterVerdict => {
  const refusals = Arr.flatMap(CHECKS, (check) => {
    const reason = failures[check](receipt);
    return reason === undefined ? [] : [{ check, reason }];
  });
  return { accepted: refusals.length === 0, refusals };
};
