import { assert } from "@effect/vitest";
import * as Arr from "effect/Array";
import * as Order from "effect/Order";
import * as S from "effect/Schema";

import type { Tape } from "../../tape-replay.fake.ts";
import * as C from "../adversarial-seam-harness.ts";
import type { Fault } from "./ledger-model.fake.ts";

export type Code = C.AdversarialSeamViolationCode;
export type WitnessCase = readonly [
  fault: Fault,
  scenario: number,
  codes: ReadonlyArray<Code>,
];

export const isVerdict = S.is(C.AdversarialSeamVerdict);

export const codesOf = (v: C.AdversarialSeamVerdict) =>
  Arr.sort(
    Arr.map(v.violations, (x) => x.code),
    Order.String
  );

export const STANDARD = Arr.map(
  C.standardAdversarialScenarios("sponsor-ledger"),
  (scenario): C.AdversarialSeamScenario => ({ ...scenario, maxStates: 6_000 })
);

const nonEmpty = <T>(xs: ReadonlyArray<T>) =>
  Arr.isReadonlyArrayNonEmpty(xs) ? xs : assert.fail("empty group");

export const base = Arr.getUnsafe(STANDARD, 1);

const LONE: C.AdversarialSeamScenario = {
  ...base,
  faults: ["crash"],
  requests: [Arr.getUnsafe(base.requests, 0)],
  maxCrashes: 2,
};

const change = (epoch: number, mode: C.SeamMode) => ({
  atMs: 0,
  request: {
    _tag: "govern" as const,
    proposalId: `p${String(epoch)}`,
    epoch,
    mode,
  },
});

const RESUMED: C.AdversarialSeamScenario = {
  ...LONE,
  faults: ["stale-epoch"],
  requests: [...LONE.requests, change(1, "halted"), change(2, "active")],
  maxCrashes: 0,
};

const REORDERED: C.AdversarialSeamScenario = {
  ...Arr.getUnsafe(STANDARD, 2),
  faults: ["reorder"],
  requests: nonEmpty(
    Arr.getSomes([
      Arr.get(Arr.getUnsafe(STANDARD, 2).requests, 0),
      Arr.get(Arr.getUnsafe(STANDARD, 2).requests, 2),
    ])
  ),
  clockSkewsMs: [1],
};

const CONTENDED: C.AdversarialSeamScenario = {
  ...LONE,
  pools: [{ pool: "sponsor", cap: 5 }],
  requests: [
    ...LONE.requests,
    Arr.getUnsafe(Arr.getUnsafe(STANDARD, 1).requests, 3),
  ],
  maxCrashes: 1,
};

const RIVALS: C.AdversarialSeamScenario = {
  ...Arr.getUnsafe(STANDARD, 3),
  requests: nonEmpty(Arr.getUnsafe(STANDARD, 3).requests.slice(0, 3)),
  clockSkewsMs: [0],
};

const HALTED: C.AdversarialSeamScenario = {
  ...LONE,
  faults: ["stale-epoch"],
  requests: [...LONE.requests, change(2, "halted"), change(1, "active")],
  maxCrashes: 0,
};

const REPAUSED: C.AdversarialSeamScenario = {
  ...HALTED,
  requests: [...LONE.requests, change(1, "halted"), change(2, "paused")],
};

const TWIN_PROPOSALS: C.AdversarialSeamScenario = {
  ...HALTED,
  requests: [change(1, "paused"), change(1, "paused")],
};

const HELPED: C.AdversarialSeamScenario = {
  ...CONTENDED,
  pools: base.pools,
};

const INTERRUPTED: C.AdversarialSeamScenario = { ...RESUMED, maxCrashes: 1 };

const REHALTED: C.AdversarialSeamScenario = {
  ...INTERRUPTED,
  requests: [...RESUMED.requests, change(3, "halted")],
};

const STALE_RESUME: C.AdversarialSeamScenario = { ...HALTED, maxCrashes: 1 };

export const SCENARIOS = [
  ...STANDARD,
  LONE,
  RESUMED,
  REORDERED,
  CONTENDED,
  RIVALS,
  HALTED,
  REPAUSED,
  TWIN_PROPOSALS,
  HELPED,
  INTERRUPTED,
  REHALTED,
  STALE_RESUME,
];

export const OPEN: C.AdversarialSeamScenario = {
  ...Arr.getUnsafe(STANDARD, 0),
  pools: [{ pool: "sponsor", cap: 1_000_000 }],
};

export const genScenario = (t: Tape): C.AdversarialSeamScenario => {
  const spend = () => ({
    atMs: 0,
    request: {
      _tag: "spend" as const,
      client: t.pick(["alice", "bob"]) ?? "alice",
      externalId: t.pick(["x", "y"]) ?? "x",
      pool: "sponsor",
      amount: t.int(1, 6),
    },
  });
  return {
    ...Arr.getUnsafe(STANDARD, 0),
    pools: [{ pool: "sponsor", cap: t.int(3, 12) }],
    requests: [
      spend(),
      spend(),
      ...(t.int(0, 1) === 0
        ? []
        : [
            {
              atMs: 0,
              request: {
                _tag: "govern" as const,
                proposalId: "p",
                epoch: t.int(1, 3),
                mode:
                  t.pick(["active", "paused", "halted"] as const) ?? "active",
              },
            },
          ]),
    ],
    maxCrashes: t.int(0, 1),
  };
};

export const LEADING_CASES: ReadonlyArray<
  readonly [index: number, entry: WitnessCase]
> = [
  [55, ["mutatesRequest", 0, ["adapter-failure"]]],
  [2, ["trustsPendingResume", 14, ["spend-while-halted"]]],
  [46, ["silentTransaction", 1, ["undeclared-transaction"]]],
];

export const MIDDLE_CASES: ReadonlyArray<
  readonly [index: number, entry: WitnessCase]
> = [
  [5, ["earlyResume", 14, []]],
  [53, ["hiddenState", 0, ["nondeterministic-adapter"]]],
  [15, ["resumedBulk", 1, ["undeclared-transaction"]]],
  [0, ["lateRead", 6, []]],
  [14, ["staleCheck", 12, ["epoch-conflict"]]],
  [16, ["lazyRecovery", 13, ["phantom-write"]]],
  [19, ["secondCrash", 5, ["lost-write"]]],
  [17, ["inventsOnRecover", 5, ["phantom-write"]]],
  [49, ["replaysOnRecover", 0, ["recovery-not-idempotent"]]],
  [50, ["bulkRecover", 1, ["undeclared-transaction"]]],
  [27, ["globalExternalId", 1, ["unjustified-refusal"]]],
  [8, ["checksLast", 2, ["expired-delivery"]]],
  [22, ["noLock", 1, ["torn-state"]]],
  [20, ["mutatesLater", 0, ["adapter-failure"]]],
  [23, ["staleCheck", 8, ["over-allocation"]]],
  [35, ["narrowNonceWindow", 2, ["unjustified-refusal"]]],
  [10, ["checksLast", 4, ["expired-nonce"]]],
  [7, ["acceptsStale", 7, ["stale-version-accepted"]]],
  [13, ["acceptsTwice", 2, ["duplicate-acceptance"]]],
  [3, ["trustsStaleResume", 16, ["spend-while-halted"]]],
  [43, ["strandedLock", 1, ["deadlock", "torn-state"]]],
  [6, ["earlyResume", 15, []]],
  [12, ["acceptsTwice", 1, ["duplicate-acceptance"]]],
  [34, ["flickersNewer", 11, ["spend-while-halted"]]],
  [11, ["checksLast", 7, ["stale-version-accepted"]]],
  [4, ["withdrawsResume", 6, ["spend-while-halted"]]],
  [18, ["undoesOnRetry", 5, ["lost-write"]]],
  [
    36,
    [
      "overwriteSubject",
      7,
      ["stale-event-overwrite", "stale-version-accepted"],
    ],
  ],
  [26, ["ignoreIdentity", 1, ["double-spend"]]],
  [40, ["clockOrdered", 3, ["unjustified-refusal"]]],
  [31, ["ignoreNonce", 0, ["event-replayed"]]],
];

export const TRAILING_CASES: ReadonlyArray<
  readonly [index: number, entry: WitnessCase]
> = [
  [38, ["equalEpoch", 3, ["stale-epoch-accepted", "torn-state"]]],
  [
    9,
    ["checksLast", 3, ["epoch-regression", "spend-while-halted", "torn-state"]],
  ],
  [1, ["trustsPendingResume", 6, []]],
  [21, ["noJournal", 0, ["torn-state"]]],
  [24, ["staleCheck", 9, ["epoch-conflict", "epoch-regression", "torn-state"]]],
  [25, ["ignoreCap", 8, ["over-allocation"]]],
  [28, ["conflictingPayload", 0, ["phantom-duplicate"]]],
  [29, ["ignoreTtl", 2, ["expired-delivery"]]],
  [30, ["ttlInclusive", 2, ["expired-delivery"]]],
  [32, ["wideNonceWindow", 4, ["expired-nonce"]]],
  [33, ["flickersActive", 10, ["spend-while-halted"]]],
  [
    37,
    [
      "ignoreEpoch",
      3,
      ["epoch-regression", "stale-epoch-accepted", "torn-state"],
    ],
  ],
  [39, ["clockOrdered", 0, ["stale-epoch-accepted"]]],
  [41, ["ignoreHalt", 3, ["spend-while-halted"]]],
  [42, ["refuseAll", 1, ["unjustified-refusal"]]],
  [44, ["neverDone", 1, ["step-budget-exceeded"]]],
  [45, ["countsForever", 5, ["step-budget-exceeded"]]],
  [47, ["forgetsOnRecover", 1, ["lost-write"]]],
  [48, ["forgetsOnRecover", 3, ["epoch-regression"]]],
  [51, ["reportsLost", 1, ["lost-write"]]],
  [52, ["appliesRefused", 8, ["over-allocation", "phantom-write"]]],
  [54, ["mutatesInput", 0, ["adapter-failure"]]],
  [56, ["throws", 0, ["adapter-failure"]]],
  [57, ["notCloneable", 0, ["adapter-failure"]]],
  [58, ["malformedStep", 0, ["adapter-failure"]]],
  [59, ["wrongObservation", 0, ["invalid-observation"]]],
];
