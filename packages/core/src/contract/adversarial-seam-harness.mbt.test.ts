import { assert, describe, it } from "@effect/vitest";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Order from "effect/Order";
import * as Rec from "effect/Record";
import * as S from "effect/Schema";

import { exhaustive } from "../exhaustive.fake.ts";
import { checkTapeRuns, type Tape } from "../tape-replay.fake.ts";
import * as C from "./adversarial-seam-harness.ts";

const Ledger = S.Struct({
  journal: S.NullOr(S.Record(S.String, S.Json)),
  boots: S.Int,
  spent: S.Record(S.String, S.Int),
  grants: C.SeamObservation.fields.grants,
  events: C.SeamObservation.fields.events,
  subjects: S.Record(S.String, S.Int),
  gov: S.Struct({
    ...C.SeamObservation.fields.governance.fields,
    atMs: S.Int,
  }),
});
type Ledger = typeof Ledger.Type;
const readLedger = S.decodeUnknownSync(Ledger);
class LedgerDown extends S.TaggedError<
  LedgerDown,
  { readonly brand: unique symbol }
>()("LedgerDown", { reason: S.String }) {}
const Plan = S.Struct({
  writes: S.Array(S.Tuple([S.String, S.Json])),
  undo: S.optionalKey(S.Record(S.String, S.Json)),
});
const isPlan = S.is(Plan);

const FAULTS = [
  "none",
  "acceptsStale",
  "checksLast",
  "acceptsTwice",
  "resumedBulk",
  "trustsPendingResume",
  "trustsStaleResume",
  "withdrawsResume",
  "earlyResume",
  "lazyRecovery",
  "inventsOnRecover",
  "lateRead",
  "undoesOnRetry",
  "secondCrash",
  "mutatesLater",
  "noJournal",
  "noLock",
  "staleCheck",
  "ignoreCap",
  "ignoreIdentity",
  "globalExternalId",
  "conflictingPayload",
  "ignoreTtl",
  "ttlInclusive",
  "ignoreNonce",
  "narrowNonceWindow",
  "wideNonceWindow",
  "flickersActive",
  "flickersNewer",
  "overwriteSubject",
  "ignoreEpoch",
  "equalEpoch",
  "clockOrdered",
  "ignoreHalt",
  "refuseAll",
  "strandedLock",
  "neverDone",
  "countsForever",
  "silentTransaction",
  "forgetsOnRecover",
  "replaysOnRecover",
  "bulkRecover",
  "reportsLost",
  "appliesRefused",
  "hiddenState",
  "mutatesInput",
  "mutatesRequest",
  "throws",
  "notCloneable",
  "malformedStep",
  "wrongObservation",
] as const;
type Fault = (typeof FAULTS)[number];

const INITIAL = {
  journal: null,
  boots: 0,
  spent: { sponsor: 0 },
  grants: [],
  events: [],
  subjects: {},
  gov: { epoch: 0, mode: "active", proposalId: null, atMs: 0 },
} as const;

const OPEN_GOV = {
  epoch: 0,
  mode: "active",
  proposalId: null,
  atMs: 0,
} as const;
type Decision =
  | { readonly outcome: "duplicate" | "refused" }
  | { readonly writes: ReadonlyArray<readonly [string, S.Json]> };
const REFUSED: Decision = { outcome: "refused" };
const DUPLICATE: Decision = { outcome: "duplicate" };

const decide = (
  fault: Fault,
  scenario: C.AdversarialSeamScenario,
  db: Ledger,
  { request: r, nowMs }: C.SeamStepInput
): Decision => {
  if (fault === "refuseAll") return REFUSED;
  const unchecked = fault === "checksLast";
  if (r._tag === "govern") {
    const newer =
      fault === "clockOrdered"
        ? nowMs >= db.gov.atMs
        : r.epoch > db.gov.epoch ||
          (fault === "equalEpoch" && r.epoch === db.gov.epoch) ||
          unchecked ||
          fault === "ignoreEpoch";
    if (!newer) return REFUSED;
    const { epoch, mode, proposalId } = r;
    return { writes: [["gov", { epoch, mode, proposalId, atMs: nowMs }]] };
  }
  if (r._tag === "spend") {
    const twin = Arr.findFirst(
      db.grants,
      (g) =>
        g.externalId === r.externalId &&
        (g.client === r.client || fault === "globalExternalId")
    );
    if (twin._tag === "Some" && fault === "undoesOnRetry")
      return {
        writes: [
          ["spent", { ...db.spent, [r.pool]: 0 }],
          ["grants", []],
        ],
      };
    if (twin._tag === "Some" && fault !== "ignoreIdentity")
      return twin.value.amount === r.amount || fault === "conflictingPayload"
        ? DUPLICATE
        : REFUSED;
    if (db.gov.mode !== "active" && fault !== "ignoreHalt" && !unchecked)
      return REFUSED;
    const cap = Arr.findFirst(scenario.pools, (p) => p.pool === r.pool);
    const spent = (db.spent[r.pool] ?? 0) + r.amount;
    if (cap._tag === "None") return REFUSED;
    if (
      spent > cap.value.cap &&
      fault !== "ignoreCap" &&
      fault !== "appliesRefused"
    )
      return REFUSED;
    const { client, externalId, pool, amount } = r;
    return {
      writes: [
        ["spent", { ...db.spent, [pool]: spent }],
        ["grants", [...db.grants, { client, externalId, pool, amount }]],
      ],
    };
  }
  const age = nowMs - r.issuedAtMs;
  const fresh =
    age >= 0 &&
    (fault === "ttlInclusive" ? age <= scenario.ttlMs : age < scenario.ttlMs);
  if (!fresh && fault !== "ignoreTtl" && !unchecked) return REFUSED;
  const newest = Arr.reduce(db.events, -1, (n, e) => Math.max(n, e.nonce));
  let width = scenario.nonceWindow;
  if (fault === "narrowNonceWindow") width = 1;
  if (fault === "wideNonceWindow" || unchecked) width = 100;
  if (r.nonce <= newest - width && fault !== "ignoreNonce") return REFUSED;
  if (
    Arr.some(db.events, (e) => e.nonce === r.nonce) &&
    fault !== "ignoreNonce"
  )
    return DUPLICATE;
  const { eventId, stream, nonce, subject, version } = r;
  const current = db.subjects[subject] ?? -1;
  if (
    version <= current &&
    fault !== "acceptsStale" &&
    fault !== "overwriteSubject" &&
    fault !== "ignoreNonce" &&
    !unchecked
  )
    return REFUSED;
  return {
    writes: [
      ["events", [...db.events, { eventId, stream, nonce, subject, version }]],
      [
        "subjects",
        {
          ...db.subjects,
          [subject]:
            fault === "overwriteSubject" ? version : Math.max(current, version),
        },
      ],
    ],
  };
};

const ledgerSeam = (
  fault: Fault,
  scenario: C.AdversarialSeamScenario
): C.AdversarialSeam<LedgerDown> => {
  let calls = 0;
  const unlocked = fault === "noJournal" || fault === "noLock";
  const commitStale = (
    { durable, local, request, nowMs }: C.SeamStepInput,
    db: Ledger
  ): C.SeamStep => {
    if (local === null) {
      const decision = decide(fault, scenario, db, {
        durable,
        local,
        request,
        nowMs,
      });
      return "outcome" in decision
        ? { _tag: "done", durable, outcome: decision.outcome }
        : { _tag: "advance", durable, local: "checked" };
    }
    const blind = decide(
      "staleCheck",
      OPEN,
      { ...db, gov: OPEN_GOV },
      {
        durable,
        local,
        request,
        nowMs,
      }
    );
    return "outcome" in blind
      ? { _tag: "done", durable, outcome: blind.outcome }
      : {
          _tag: "done",
          durable: { ...durable, ...Rec.fromEntries(blind.writes) },
          outcome: "accepted",
          transaction: true,
        };
  };
  const announces =
    fault === "trustsPendingResume" ||
    fault === "trustsStaleResume" ||
    fault === "withdrawsResume" ||
    fault === "earlyResume";
  const announced = (input: C.SeamStepInput, db: Ledger): C.SeamStep => {
    const { durable, local, request } = input;
    if (local !== null) {
      if (fault === "earlyResume")
        return { _tag: "done", durable, outcome: "accepted" };
      if (fault === "withdrawsResume" && db.boots === 2)
        return {
          _tag: "done",
          durable: { ...durable, boots: 0 },
          outcome: "refused",
        };
    }
    if (
      fault === "trustsStaleResume" &&
      request._tag === "govern" &&
      request.epoch <= db.gov.epoch
    )
      return local === null
        ? {
            _tag: "advance",
            durable: { ...durable, boots: 1 },
            local: "announced",
          }
        : {
            _tag: "done",
            durable: { ...durable, boots: 0 },
            outcome: "refused",
          };
    const trusted = request._tag === "spend" && db.boots > 0;
    const decision = decide(
      "none",
      scenario,
      trusted ? { ...db, gov: OPEN_GOV } : db,
      input
    );
    if ("outcome" in decision)
      return { _tag: "done", durable, outcome: decision.outcome };
    const written = { ...durable, ...Rec.fromEntries(decision.writes) };
    if (
      local === null &&
      request._tag === "govern" &&
      request.mode === "active"
    )
      return {
        _tag: "advance",
        durable: fault === "earlyResume" ? written : { ...durable, boots: 1 },
        local: "announced",
      };
    return {
      _tag: "done",
      durable: { ...written, boots: trusted ? 2 : 0 },
      outcome: "accepted",
      transaction: true,
    };
  };
  const step = (input: C.SeamStepInput): C.SeamStep => {
    const { durable, local } = input;
    const db = readLedger(durable);
    if (announces) return announced(input, db);
    if (fault === "neverDone") return { _tag: "advance", durable, local };
    if (fault === "countsForever")
      return {
        _tag: "advance",
        durable,
        local: typeof local === "number" ? local + 1 : 0,
      };
    if (fault === "staleCheck") return commitStale(input, db);
    const flickers = fault === "flickersActive" || fault === "flickersNewer";
    if (flickers && input.request._tag === "govern") {
      const { epoch, mode, proposalId } = input.request;
      const newer = epoch > db.gov.epoch;
      if (
        local === null &&
        db.gov.mode !== "active" &&
        (newer || fault === "flickersActive")
      )
        return {
          _tag: "advance",
          durable: { ...durable, gov: { ...db.gov, mode: "active" } },
          local: db.gov,
        };
      return {
        _tag: "done",
        durable: {
          ...durable,
          gov: newer ? { epoch, mode, proposalId, atMs: 0 } : (local ?? db.gov),
        },
        outcome: newer ? "accepted" : "refused",
      };
    }
    if (
      (fault === "lateRead" || fault === "inventsOnRecover" || flickers) &&
      local === null
    )
      return { _tag: "advance", durable, local: "begun" };
    if (fault === "secondCrash" && db.boots > 1)
      return { _tag: "done", durable, outcome: "accepted" };
    if (!isPlan(local)) {
      if (db.journal !== null && fault === "lazyRecovery")
        return {
          _tag: "advance",
          durable: { ...durable, ...db.journal, journal: null },
          local: "resumed",
          transaction: true,
        };
      if (db.journal !== null && !unlocked) return { _tag: "wait" };
      const decision = decide(fault, scenario, db, input);
      if ("outcome" in decision)
        return {
          _tag: "done",
          durable,
          outcome:
            (fault === "acceptsTwice" || fault === "lazyRecovery") &&
            decision.outcome === "duplicate"
              ? "accepted"
              : decision.outcome,
        };
      const writes = Arr.map(
        decision.writes,
        ([k, v]): readonly [string, S.Json] => [k, v]
      );
      if (fault === "reportsLost")
        return { _tag: "done", durable, outcome: "accepted" };
      if (fault === "silentTransaction")
        return {
          _tag: "done",
          durable: { ...durable, ...Rec.fromEntries(writes) },
          outcome: "accepted",
        };
      return {
        _tag: "advance",
        durable: unlocked
          ? durable
          : { ...durable, journal: Rec.fromEntries(writes) },
        local: {
          writes,
          ...(fault === "checksLast" &&
          "outcome" in decide("none", scenario, db, input)
            ? {
                undo: Rec.fromEntries(
                  Arr.map(writes, ([k]) => [k, durable[k] ?? null] as const)
                ),
              }
            : {}),
        },
      };
    }
    if (fault === "lazyRecovery")
      return {
        _tag: "done",
        durable: { ...durable, ...db.journal, journal: null },
        outcome: "accepted",
        transaction: true,
      };
    const [next, ...rest] = local.writes;
    if (next === undefined && local.undo !== undefined)
      return {
        _tag: "done",
        durable: { ...durable, ...local.undo, journal: null },
        outcome: "refused",
        transaction: true,
      };
    if (next === undefined)
      return {
        _tag: "done",
        durable: { ...durable, journal: null },
        outcome:
          (fault === "appliesRefused" &&
            (db.spent["sponsor"] ?? 0) >
              Arr.getUnsafe(scenario.pools, 0).cap) ||
          (fault === "undoesOnRetry" && db.grants.length === 0)
            ? "refused"
            : "accepted",
      };
    return {
      _tag: "advance",
      durable: { ...durable, [next[0]]: next[1] },
      local: {
        writes: rest,
        ...(local.undo === undefined ? {} : { undo: local.undo }),
      },
    };
  };
  return {
    initial: INITIAL,
    step: (input) =>
      Effect.suspend(() => {
        calls += 1;
        if (fault === "throws")
          return Effect.fail(LedgerDown.make({ reason: "reset" }));
        if (fault === "hiddenState" && calls % 2 === 0)
          return Effect.succeed<C.SeamStep>({ _tag: "wait" });
        const made = step(input);
        if (fault === "notCloneable")
          return Effect.succeed(Object.assign(made, { callback: () => 0 }));
        if (fault === "malformedStep")
          return Effect.succeed(Object.assign(made, { extra: true }));
        if (fault === "mutatesLater" && input.local !== null)
          Object.assign(input.durable, { journal: {} });
        if (fault === "mutatesInput")
          Object.assign(input.durable, { journal: {} });
        if (fault === "mutatesRequest")
          Object.assign(input.request, { amount: 1 });
        return Effect.succeed(made);
      }),
    recover: (durable) =>
      Effect.sync(() => {
        const { journal, spent, boots, grants } = readLedger(durable);
        if (fault === "inventsOnRecover")
          return grants.length > 0
            ? []
            : [
                {
                  durable: {
                    ...durable,
                    spent: { sponsor: 5 },
                    grants: [
                      {
                        client: "alice",
                        externalId: "order-1",
                        pool: "sponsor",
                        amount: 5,
                      },
                    ],
                  },
                  transaction: true,
                },
              ];
        if (announces)
          return boots === 0 ? [] : [{ durable: { ...durable, boots: 0 } }];
        if (fault === "resumedBulk" && journal !== null && boots === 1)
          return [
            { durable: { ...durable, ...journal, journal: null, boots: 0 } },
          ];
        if (fault === "secondCrash")
          return [
            { durable: { ...INITIAL, boots: boots + 1 }, transaction: true },
          ];
        if (fault === "forgetsOnRecover")
          return [{ durable: { ...INITIAL }, transaction: true }];
        if (fault === "replaysOnRecover")
          return [
            {
              durable: {
                ...durable,
                spent: { sponsor: (spent["sponsor"] ?? 0) + 1 },
              },
            },
          ];
        if (
          journal === null ||
          unlocked ||
          fault === "strandedLock" ||
          fault === "lazyRecovery"
        )
          return [];
        if (fault === "bulkRecover")
          return [{ durable: { ...durable, ...journal, journal: null } }];
        let at = durable;
        return Arr.map(
          [
            ...(fault === "resumedBulk" ? [["boots", 1] as const] : []),
            ...Rec.toEntries(journal),
            ["journal", null] as const,
            ...(fault === "resumedBulk" ? [["boots", 0] as const] : []),
          ],
          ([key, value]) => {
            at = { ...at, [key]: value };
            return { durable: at };
          }
        );
      }),
    observe: (durable) =>
      Effect.sync(() => {
        const db = readLedger(durable);
        const { epoch, mode, proposalId } = db.gov;
        return {
          pools: Arr.map(Rec.toEntries(db.spent), ([pool, spent]) => ({
            pool: fault === "wrongObservation" ? `${pool}?` : pool,
            spent,
          })),
          grants: db.grants,
          events: db.events,
          subjects: Arr.map(
            Rec.toEntries(db.subjects),
            ([subject, version]) => ({ subject, version })
          ),
          governance: { epoch, mode, proposalId },
        };
      }),
  };
};

const codesOf = (v: C.AdversarialSeamVerdict) =>
  Arr.sort(
    Arr.map(v.violations, (x) => x.code),
    Order.String
  );
const STANDARD = Arr.map(
  C.standardAdversarialScenarios("sponsor-ledger"),
  (scenario): C.AdversarialSeamScenario => ({ ...scenario, maxStates: 6_000 })
);
const nonEmpty = <T>(xs: ReadonlyArray<T>) =>
  Arr.isReadonlyArrayNonEmpty(xs) ? xs : assert.fail("empty group");
const base = Arr.getUnsafe(STANDARD, 1);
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
const SCENARIOS = [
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
const OPEN: C.AdversarialSeamScenario = {
  ...Arr.getUnsafe(STANDARD, 0),
  pools: [{ pool: "sponsor", cap: 1_000_000 }],
};

const genScenario = (t: Tape): C.AdversarialSeamScenario => {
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

type Code = C.AdversarialSeamViolationCode;
const EXPECTED: ReadonlyArray<
  readonly [fault: Fault, scenario: number, codes: ReadonlyArray<Code>]
> = [
  ["lateRead", 6, []],
  ["trustsPendingResume", 6, []],
  ["trustsPendingResume", 14, ["spend-while-halted"]],
  ["trustsStaleResume", 16, ["spend-while-halted"]],
  ["withdrawsResume", 6, ["spend-while-halted"]],
  ["earlyResume", 14, []],
  ["earlyResume", 15, []],
  ["acceptsStale", 7, ["stale-version-accepted"]],
  ["checksLast", 2, ["expired-delivery"]],
  ["checksLast", 3, ["epoch-regression", "spend-while-halted", "torn-state"]],
  ["checksLast", 4, ["expired-nonce"]],
  ["checksLast", 7, ["stale-version-accepted"]],
  ["acceptsTwice", 1, ["duplicate-acceptance"]],
  ["acceptsTwice", 2, ["duplicate-acceptance"]],
  ["staleCheck", 12, ["epoch-conflict"]],
  ["resumedBulk", 1, ["undeclared-transaction"]],
  ["lazyRecovery", 13, ["phantom-write"]],
  ["inventsOnRecover", 5, ["phantom-write"]],
  ["undoesOnRetry", 5, ["lost-write"]],
  ["secondCrash", 5, ["lost-write"]],
  ["mutatesLater", 0, ["adapter-failure"]],
  ["noJournal", 0, ["torn-state"]],
  ["noLock", 1, ["torn-state"]],
  ["staleCheck", 8, ["over-allocation"]],
  ["staleCheck", 9, ["epoch-conflict", "epoch-regression", "torn-state"]],
  ["ignoreCap", 8, ["over-allocation"]],
  ["ignoreIdentity", 1, ["double-spend"]],
  ["globalExternalId", 1, ["unjustified-refusal"]],
  ["conflictingPayload", 0, ["phantom-duplicate"]],
  ["ignoreTtl", 2, ["expired-delivery"]],
  ["ttlInclusive", 2, ["expired-delivery"]],
  ["ignoreNonce", 0, ["event-replayed"]],
  ["wideNonceWindow", 4, ["expired-nonce"]],
  ["flickersActive", 10, ["spend-while-halted"]],
  ["flickersNewer", 11, ["spend-while-halted"]],
  ["narrowNonceWindow", 2, ["unjustified-refusal"]],
  ["overwriteSubject", 7, ["stale-event-overwrite", "stale-version-accepted"]],
  [
    "ignoreEpoch",
    3,
    ["epoch-regression", "stale-epoch-accepted", "torn-state"],
  ],
  ["equalEpoch", 3, ["stale-epoch-accepted", "torn-state"]],
  ["clockOrdered", 0, ["stale-epoch-accepted"]],
  ["clockOrdered", 3, ["unjustified-refusal"]],
  ["ignoreHalt", 3, ["spend-while-halted"]],
  ["refuseAll", 1, ["unjustified-refusal"]],
  ["strandedLock", 1, ["deadlock", "torn-state"]],
  ["neverDone", 1, ["step-budget-exceeded"]],
  ["countsForever", 5, ["step-budget-exceeded"]],
  ["silentTransaction", 1, ["undeclared-transaction"]],
  ["forgetsOnRecover", 1, ["lost-write"]],
  ["forgetsOnRecover", 3, ["epoch-regression"]],
  ["replaysOnRecover", 0, ["recovery-not-idempotent"]],
  ["bulkRecover", 1, ["undeclared-transaction"]],
  ["reportsLost", 1, ["lost-write"]],
  ["appliesRefused", 8, ["over-allocation", "phantom-write"]],
  ["hiddenState", 0, ["nondeterministic-adapter"]],
  ["mutatesInput", 0, ["adapter-failure"]],
  ["mutatesRequest", 0, ["adapter-failure"]],
  ["throws", 0, ["adapter-failure"]],
  ["notCloneable", 0, ["adapter-failure"]],
  ["malformedStep", 0, ["adapter-failure"]],
  ["wrongObservation", 0, ["invalid-observation"]],
];

const replay = (
  fault: Fault,
  scenario: C.AdversarialSeamScenario,
  witness: ReadonlyArray<C.SeamWitnessStep>
) =>
  Effect.map(
    C.replaySeamWitness({
      seam: ledgerSeam(fault, scenario),
      scenario,
      witness,
    }),
    (found) => Arr.map(found, (f) => f.code)
  );
const run = (fault: Fault, scenario: C.AdversarialSeamScenario) =>
  Effect.map(
    C.runAdversarialSeam({
      seam: ledgerSeam(fault, scenario),
      scenario,
    }),
    (v) => {
      assert.isTrue(S.is(C.AdversarialSeamVerdict)(v));
      assert.strictEqual(v.accepted, v.violations.length === 0);
      return v;
    }
  );

describe("adversarial seam harness", () => {
  it.effect(
    "refuses malformed, vacuous, and unfinished explorations",
    () =>
      Effect.gen(function* () {
        const base = Arr.getUnsafe(STANDARD, 1);
        const first = Arr.getUnsafe(base.requests, 0);
        const lone: C.AdversarialSeamScenario = {
          ...base,
          faults: ["crash"],
          requests: [first],
        };
        const cases: ReadonlyArray<
          readonly [C.AdversarialSeamScenario, ReadonlyArray<Code>]
        > = [
          [lone, []],
          [{ ...lone, maxCrashes: 0 }, ["vacuous-fault"]],
          [{ ...lone, faults: ["concurrency"] }, ["vacuous-fault"]],
          [
            { ...lone, pools: [{ pool: "sponsor", cap: 1 }] },
            ["vacuous-request"],
          ],
          [{ ...base, maxStates: 3 }, ["state-budget-exceeded"]],
          [{ ...lone, maxStepsPerAttempt: 1 }, ["step-budget-exceeded"]],
          [{ ...lone, maxCrashes: 3 }, ["invalid-input"]],
          [{ ...lone, pools: [] }, ["invalid-input"]],
          [{ ...lone, faults: ["crash", "crash"] }, ["invalid-input"]],
          [{ ...lone, clockSkewsMs: [0, 0] }, ["invalid-input"]],
        ];
        yield* checkTapeRuns({
          seed: 0x0287_1003,
          runs: cases.length,
          concurrency: 1,
          gen: (_t, i) => Arr.getUnsafe(cases, i),
          prop: ([scenario, codes]) =>
            Effect.map(run("none", scenario), (v) => {
              assert.deepStrictEqual(codesOf(v), codes);
            }),
        });
      }),
    90_000
  );

  for (const [index, entry] of EXPECTED.entries()) {
    it.effect(
      `names exactly the breaches of each broken seam with a replayable shortest witness for ${entry[0]} scenario ${String(entry[1])}`,
      () =>
        checkTapeRuns({
          seed: 0x0287_1001 + index,
          runs: 1,
          concurrency: 1,
          gen: () => entry,
          prop: ([fault, at, codes]) =>
            Effect.gen(function* () {
              const scenario = {
                ...Arr.getUnsafe(SCENARIOS, at),
                ...(fault === "countsForever" ? { maxStepsPerAttempt: 3 } : {}),
              };
              const v = yield* run(fault, scenario);
              const label = `${fault} ${String(at)}`;
              assert.deepStrictEqual(codesOf(v), [...codes], label);
              if (
                fault === "trustsPendingResume" ||
                fault === "trustsStaleResume"
              )
                for (const { witness } of v.violations) {
                  assert.deepInclude(
                    witness.at(-1),
                    { action: "crash-before-reply", attempt: 0 },
                    label
                  );
                  assert.isTrue(
                    Arr.some(witness, (x) => x.attempt === 2),
                    label
                  );
                }
              yield* Effect.forEach(
                v.violations,
                ({ code, witness }) =>
                  Effect.gen(function* () {
                    const again = yield* replay(fault, scenario, witness);
                    assert.include(again, code, `${label} replay`);
                    assert.notInclude(again, "unrealizable-witness", label);
                    const [head] = witness;
                    for (const tampered of [
                      ...(witness.length === 0 ? [] : [[]]),
                      [...witness, { action: "step", attempt: 99, nowMs: 0 }],
                      [
                        { action: "start", attempt: 99, nowMs: 0 },
                        ...witness.slice(1),
                      ],
                      ...(head === undefined ? [] : [[head, head, ...witness]]),
                    ] as const)
                      assert.include(
                        yield* replay(fault, scenario, tampered),
                        "unrealizable-witness",
                        label
                      );
                    yield* Effect.forEach(
                      witness,
                      (_step, cut) =>
                        Effect.map(
                          replay(
                            fault,
                            scenario,
                            Arr.filter(witness, (_s, i) => i !== cut)
                          ),
                          (less) => {
                            assert.notInclude(less, code, `${label} minimal`);
                          }
                        ),
                      { concurrency: 1, discard: true }
                    );
                  }),
                { concurrency: 1, discard: true }
              );
            }),
        }),
      90_000
    );
  }

  it.effect(
    "accepts a journaled ledger under every standard scenario with each fault exercised",
    () =>
      Effect.map(
        exhaustive({
          axes: { at: [0, 1, 2, 3, 4] },
          prop: ({ at }) =>
            Effect.gen(function* () {
              const scenario = Arr.getUnsafe(STANDARD, at);
              const v = yield* run("none", scenario);
              assert.deepStrictEqual(v.violations, []);
              for (const fault of scenario.faults)
                assert.isAbove(v.exercised[fault], 0, fault);
            }),
        }),
        (verdict) => {
          assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
        }
      ),
    90_000
  );

  it.effect(
    "agrees with independent predicates on random small scenarios",
    () => {
      const seen = { capped: 0, open: 0, twins: 0, halts: 0 };
      return Effect.andThen(
        checkTapeRuns({
          seed: 0x0287_1002,
          runs: 24,
          concurrency: 1,
          gen: genScenario,
          prop: (scenario) =>
            Effect.gen(function* () {
              const clean = yield* run("none", scenario);
              assert.deepStrictEqual(
                Arr.filter(
                  codesOf(clean),
                  (c) => c !== "vacuous-request" && c !== "vacuous-fault"
                ),
                []
              );
              const spends = Arr.flatMap(scenario.requests, ({ request: r }) =>
                r._tag === "spend" ? [r] : []
              );
              const id = (r: (typeof spends)[number]) =>
                `${r.client}/${r.externalId}`;
              const first = Arr.dedupeWith(spends, (a, b) => id(a) === id(b));
              const most = Arr.reduce(
                first,
                0,
                (n, r) =>
                  n +
                  Arr.reduce(spends, 0, (m, x) =>
                    id(x) === id(r) ? Math.max(m, x.amount) : m
                  )
              );
              const cap = Arr.getUnsafe(scenario.pools, 0).cap;
              const overs = yield* run("ignoreCap", scenario);
              const over = codesOf(overs).includes("over-allocation");
              assert.strictEqual(over, most > cap);
              seen[over ? "capped" : "open"] += 1;
              const twins =
                first.length < spends.length || scenario.maxCrashes > 0;
              const doubled = yield* run("ignoreIdentity", scenario);
              if (Arr.every(spends, (r) => r.amount * 2 <= cap)) {
                assert.strictEqual(
                  codesOf(doubled).includes("double-spend"),
                  twins
                );
                if (twins) seen.twins += 1;
              }
              const halts = Arr.some(
                scenario.requests,
                ({ request: r }) => r._tag === "govern" && r.mode !== "active"
              );
              const halted = yield* run("ignoreHalt", scenario);
              if (Arr.some(spends, (r) => r.amount <= cap)) {
                assert.strictEqual(
                  codesOf(halted).includes("spend-while-halted"),
                  halts
                );
                if (halts) seen.halts += 1;
              }
            }),
        }),
        Effect.sync(() => {
          for (const [kind, count] of Rec.toEntries(seen))
            assert.isAbove(count, 0, kind);
        })
      );
    },
    90_000
  );
});
