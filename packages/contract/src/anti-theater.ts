import * as Arr from "effect/Array";
import * as S from "effect/Schema";

import { meetsPercent } from "./internal.ts";
import { SurfaceStatus } from "./receipt.ts";

const Nat = S.Int.check(S.isGreaterThanOrEqualTo(0));
const Graph = S.Array(S.Tuple([Nat, Nat]));

export const AntiTheaterTheoremKind = S.Literals(["universal", "groundRfl"]);
export type AntiTheaterTheoremKind = typeof AntiTheaterTheoremKind.Type;

export const AntiTheaterVerifierSource = S.Literals(["kernel", "static"]);
export type AntiTheaterVerifierSource = typeof AntiTheaterVerifierSource.Type;

export const AntiTheaterSurfaceC = S.Struct({
  productionEntries: S.Array(Nat),
  calls: Graph,
  verifiedFunction: Nat,
  verifiedOutputField: Nat,
  flows: Graph,
  liveSinks: S.Array(Nat),
});
export type AntiTheaterSurfaceC = typeof AntiTheaterSurfaceC.Type;

export const AntiTheaterKillRatio = S.Struct({
  mutantsKilled: Nat,
  mutantsTotal: Nat,
  minPct: Nat,
});
export type AntiTheaterKillRatio = typeof AntiTheaterKillRatio.Type;

export const AntiTheaterAssumption = S.Struct({ id: Nat, active: S.Boolean });
export type AntiTheaterAssumption = typeof AntiTheaterAssumption.Type;

export const AntiTheaterLedger = S.Struct({
  entries: S.Array(AntiTheaterAssumption),
  differentialWitnesses: S.Array(Nat),
  humanSignOffs: S.Array(Nat),
});
export type AntiTheaterLedger = typeof AntiTheaterLedger.Type;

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
export const ANTI_THEATER_CHECKS = CHECKS;
export const AntiTheaterCheckId = S.Literals(CHECKS);
export type AntiTheaterCheckId = typeof AntiTheaterCheckId.Type;

export const AntiTheaterCheckResult = S.Struct({
  check: AntiTheaterCheckId,
  passed: S.Boolean,
  reason: S.String,
});
export type AntiTheaterCheckResult = typeof AntiTheaterCheckResult.Type;

export const AntiTheaterRefusal = S.Struct({
  check: AntiTheaterCheckId,
  reason: S.String,
});
export type AntiTheaterRefusal = typeof AntiTheaterRefusal.Type;

export const AntiTheaterVerdict = S.Struct({
  accepted: S.Boolean,
  refusals: S.Array(AntiTheaterRefusal),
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

const live = (s: AntiTheaterSurfaceC) => ({
  entry: Arr.some(s.productionEntries, (x) =>
    reaches(s.calls, x, s.verifiedFunction)
  ),
  sink: Arr.some(s.liveSinks, (y) =>
    reaches(s.flows, s.verifiedOutputField, y)
  ),
});

const floorFailure = (k: AntiTheaterKillRatio): string | undefined => {
  if (k.mutantsTotal <= 0) return "zero mutants generated";
  if (k.mutantsKilled > k.mutantsTotal) return "killed exceeds total mutants";
  if (k.mutantsKilled <= 0) return "zero mutants killed";
  return meetsPercent(k.mutantsKilled, k.mutantsTotal, k.minPct)
    ? undefined
    : "kill ratio below floor";
};

const linked = (l: AntiTheaterLedger, id: number) =>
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
} satisfies Record<
  AntiTheaterCheckId,
  (r: AntiTheaterReceipt) => string | undefined
>;

export const evaluateAntiTheaterChecks = (
  receipt: AntiTheaterReceipt
): ReadonlyArray<AntiTheaterCheckResult> =>
  Arr.map(CHECKS, (check) => {
    const reason = failures[check](receipt);
    return reason === undefined
      ? { check, passed: true, reason: "ok" }
      : { check, passed: false, reason };
  });

export const acceptAntiTheaterReceipt = (
  receipt: AntiTheaterReceipt
): AntiTheaterVerdict => {
  const refusals = Arr.map(
    Arr.filter(evaluateAntiTheaterChecks(receipt), (c) => !c.passed),
    (c) => ({ check: c.check, reason: c.reason })
  );
  return { accepted: refusals.length === 0, refusals };
};
