import { assert } from "@effect/vitest";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Rec from "effect/Record";

import * as C from "../adversarial-seam-harness.ts";
import {
  type Fault,
  INITIAL,
  type Ledger,
  LedgerDown,
  ledgerModelOps,
  OPEN_GOV,
} from "./ledger-model.fake.ts";
import { isVerdict, OPEN } from "./scenarios.fake.ts";

const { applyWrites, decide, isPlan, readLedger, writesRecord } =
  ledgerModelOps;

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
          durable: applyWrites(durable, blind.writes),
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
    const written = applyWrites(durable, decision.writes);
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
      const { writes } = decision;
      if (fault === "reportsLost")
        return { _tag: "done", durable, outcome: "accepted" };
      if (fault === "silentTransaction")
        return {
          _tag: "done",
          durable: applyWrites(durable, writes),
          outcome: "accepted",
        };
      return {
        _tag: "advance",
        durable: unlocked
          ? durable
          : { ...durable, journal: writesRecord(writes) },
        local: {
          writes,
          ...(fault === "checksLast" &&
          "outcome" in decide("none", scenario, db, input)
            ? {
                undo: writesRecord(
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
  const simpleStep =
    fault !== "throws" &&
    fault !== "hiddenState" &&
    fault !== "notCloneable" &&
    fault !== "malformedStep" &&
    fault !== "mutatesLater" &&
    fault !== "mutatesInput" &&
    fault !== "mutatesRequest";
  return {
    initial: INITIAL,
    step: simpleStep
      ? (input) => Effect.sync(() => step(input))
      : (input) =>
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
        const pools: Array<{ readonly pool: string; readonly spent: number }> =
          [];
        for (const pool in db.spent) {
          if (!Rec.has(db.spent, pool)) continue;
          const spent = db.spent[pool];
          if (spent !== undefined)
            pools.push({
              pool: fault === "wrongObservation" ? `${pool}?` : pool,
              spent,
            });
        }
        const subjects: Array<{
          readonly subject: string;
          readonly version: number;
        }> = [];
        for (const subject in db.subjects) {
          if (!Rec.has(db.subjects, subject)) continue;
          const version = db.subjects[subject];
          if (version !== undefined) subjects.push({ subject, version });
        }
        return {
          pools,
          grants: db.grants,
          events: db.events,
          subjects,
          governance: { epoch, mode, proposalId },
        };
      }),
  };
};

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
      assert.isTrue(isVerdict(v));
      assert.strictEqual(v.accepted, v.violations.length === 0);
      return v;
    }
  );

export const ledgerSeamOps = { ledgerSeam, replay, run };
