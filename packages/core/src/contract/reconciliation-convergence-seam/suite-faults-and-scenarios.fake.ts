import { assert, it } from "@effect/vitest";
import * as Cause from "effect/Cause";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import { exhaustive } from "../../exhaustive.fake.ts";
import { checkTapeRuns } from "../../tape-replay.fake.ts";
import * as C from "../reconciliation-convergence-seam.ts";
import {
  BAD,
  codesOf,
  COLD,
  DRIFT,
  type Failure,
  FLIP,
  forgedScenario,
  forgedWrite,
  isVerdict,
  LOST,
  passes,
  reconcileSharedOps,
  SHORT,
  shortGoal,
  SMALL,
  SMALL_JSON,
  WorkerDown,
} from "./shared.fake.ts";
import { reconcileWitnessOps } from "./witness.fake.ts";
import { reconcileWorkerOps } from "./worker.fake.ts";

const { isExternalGoal, run } = reconcileSharedOps;
const { witnessCase } = reconcileWitnessOps;
const { worker } = reconcileWorkerOps;

export const registerFaultAndScenarioTests = () => {
  it.effect(
    "refuses undelivered faults, diverged fault prefixes, and nondeterministic op order",
    () => {
      const scenario = SHORT;
      const modes = [
        "undelivered",
        "divergedBeforeFault",
        "divergedAtFault",
        "cleanOpOrder",
      ] as const;
      return Effect.map(
        exhaustive({
          axes: { mode: modes },
          prop: ({ mode }) => {
            const seen = new Map<string, number>();
            const seam: C.ReconciliationSeam<Failure> = {
              empty: { step: 0 },
              tick: Effect.fnUntraced(function* (input) {
                const sig = JSON.stringify([
                  input.truth,
                  input.external,
                  input.cache,
                  input.nowMs,
                ]);
                const call = (seen.get(sig) ?? 0) + 1;
                seen.set(sig, call);
                if (mode === "undelivered" && call > 2) return;
                const writes: Array<C.ReconciliationWrite> = [];
                for (let i = 0; i < input.truth.length; i += 1) {
                  const item = input.truth[i];
                  if (item === undefined) continue;
                  const goal = shortGoal(item.state);
                  if (!isExternalGoal(input.external, item.key, goal))
                    writes.push({ _tag: "set", key: item.key, state: goal });
                }
                const saveFirst =
                  (mode === "divergedBeforeFault" && call > 2) ||
                  (mode === "cleanOpOrder" && call === 2);
                const tag = mode === "divergedAtFault" && call > 2 ? 2 : 1;
                if (saveFirst) yield* input.save({ step: tag });
                for (const req of writes) yield* input.write(req);
                if (!saveFirst) yield* input.save({ step: tag });
              }),
            };
            return Effect.map(run(seam, scenario), (v) => {
              assert.isFalse(v.accepted, mode);
              assert.include(codesOf(v), "nondeterministic-adapter", mode);
              if (mode === "undelivered")
                assert.strictEqual(v.faultsInjected, 0, mode);
            });
          },
        }),
        passes
      );
    },
    90_000
  );

  witnessCase(4, ["excessWrite", SMALL, [BAD]]);

  witnessCase(2, ["overspends", SMALL, [BAD]]);

  witnessCase(0, ["fails", SMALL, [BAD]]);

  witnessCase(7, ["leaksPort", SMALL, [BAD, "nondeterministic-adapter"]]);

  witnessCase(11, ["hidden", SMALL, [DRIFT, "nondeterministic-adapter"]]);

  witnessCase(8, ["createsBlind", SMALL, [COLD, DRIFT, LOST, FLIP]]);

  it.effect(
    "refuses malformed, vacuous, and unfinished scenarios",
    () => {
      const [missing, filled] = SMALL.states;
      const refused: ReadonlyArray<unknown> = [
        { ...SMALL, extra: 1 },
        { ...SMALL, schemaVersion: "reconciliation-convergence/2" },
        { ...SMALL, states: [missing] },
        { ...SMALL, states: [missing, missing, filled] },
        { ...SMALL, states: [missing, { state: "late", external: "open" }] },
        { ...SMALL, horizonMs: 1, probeStepMs: 1, nowMs: 0 },
        { ...SMALL, horizonMs: 1, probeStepMs: 1 },
        { ...SMALL, nowMs: 1 },
        { ...SMALL, horizonMs: 10_001, nowMs: 20_000 },
        { ...SMALL, probeStepMs: 0 },
        { ...SMALL, maxFlips: 1 },
        { ...SMALL, maxFaults: 0 },
        { ...SMALL, maxTicks: 4 },
      ];
      const minHorizon: C.ReconciliationScenario = {
        ...SMALL,
        horizonMs: 2,
        probeStepMs: 1,
        nowMs: 1,
      };
      return Effect.gen(function* () {
        assert.isTrue(
          Result.isSuccess(
            C.decodeReconciliationScenario({ ...SMALL, nowMs: 2 })
          )
        );
        assert.isTrue(
          Result.isSuccess(C.decodeReconciliationScenario(minHorizon))
        );
        assert.deepStrictEqual(
          C.decodeReconciliationScenarioJson(SMALL_JSON),
          Result.succeed(SMALL)
        );
        assert.isTrue(
          Result.isFailure(
            C.decodeReconciliationScenarioJson(
              `{"seamId":"alerts",${Str.slice(1)(SMALL_JSON)}`
            )
          )
        );
        yield* checkTapeRuns({
          seed: 0x0337_0002,
          runs: refused.length,
          concurrency: 1,
          gen: (_t, i) => refused[i],
          prop: (scenario) =>
            Effect.gen(function* () {
              assert.isTrue(
                Result.isFailure(C.decodeReconciliationScenario(scenario))
              );
              const v = yield* run(
                worker("diffs", SMALL),
                forgedScenario(scenario)
              );
              assert.deepStrictEqual(codesOf(v), ["invalid-input"]);
            }),
        });
        const noCache = yield* run(
          { ...worker("diffs", SMALL), empty: Number.NaN },
          SMALL
        );
        assert.deepStrictEqual(codesOf(noCache), ["invalid-input"]);
        const minOk = yield* run(worker("diffs", minHorizon), minHorizon);
        assert.isTrue(minOk.accepted);
        assert.strictEqual(minOk.probes, 2);
        const minWindow = yield* run(worker("window", minHorizon), minHorizon);
        assert.include(codesOf(minWindow), DRIFT);
        const minWait = yield* run(
          worker("settledLatch", minHorizon),
          minHorizon
        );
        assert.include(codesOf(minWait), DRIFT);
        assert.include(codesOf(minWait), COLD);
        const full = yield* run(worker("diffs", SMALL), SMALL);
        const exact = yield* run(worker("diffs", SMALL), {
          ...SMALL,
          maxStates: full.states,
        });
        assert.isTrue(exact.accepted);
        const cut = yield* run(worker("diffs", SMALL), {
          ...SMALL,
          maxStates: full.states - 1,
        });
        assert.deepStrictEqual(codesOf(cut), ["state-budget-exceeded"]);
        assert.notStrictEqual(cut.verdictDigest, full.verdictDigest);
        assert.isFalse(isVerdict({ ...cut, accepted: true }));
      });
    },
    90_000
  );

  it.effect(
    "fails closed on unexpected worker failures, defects, and interruptions during faults",
    () => {
      const scenario = SHORT;
      const modes = [
        "diesOnAckLost",
        "failsOnAckLost",
        "interruptsOnAckLost",
        "forgesAckLost",
        "diesInAckFinalizer",
        "diesOnCrash",
        "swallowsCrash",
        "swallowsMalformed",
        "interruptsClean",
        "interruptsBeforeFault",
      ] as const;
      return Effect.map(
        exhaustive({
          axes: { mode: modes },
          prop: ({ mode }) => {
            const seen = new Map<string, number>();
            const seam: C.ReconciliationSeam<Failure> = {
              empty: { ok: true },
              tick: Effect.fnUntraced(function* (input) {
                if (mode === "interruptsClean") return yield* Effect.interrupt;
                if (mode === "swallowsMalformed") {
                  yield* Effect.catchCauseIf(
                    input.write(
                      forgedWrite({ _tag: "set", key: "probe", state: 7 })
                    ),
                    Cause.hasInterruptsOnly,
                    () => Effect.void
                  );
                  return;
                }
                const sig = JSON.stringify([
                  input.truth,
                  input.external,
                  input.nowMs,
                ]);
                const call = (seen.get(sig) ?? 0) + 1;
                seen.set(sig, call);
                if (
                  mode === "interruptsBeforeFault" &&
                  (call === 7 || call === 8)
                )
                  return yield* Effect.interrupt;
                const act = (
                  req: C.ReconciliationWrite
                ): Effect.Effect<void, Failure> => {
                  const base = input.write(req);
                  if (mode === "diesOnAckLost")
                    return Effect.catch(base, () =>
                      Effect.die("retry handler crashed")
                    );
                  if (mode === "failsOnAckLost")
                    return Effect.flatMap(Effect.result(base), (res) =>
                      Result.isFailure(res)
                        ? Effect.fail(WorkerDown.make({}))
                        : Effect.void
                    );
                  if (mode === "interruptsOnAckLost")
                    return Effect.catch(base, () => Effect.interrupt);
                  if (mode === "forgesAckLost")
                    return Effect.flatMap(Effect.result(base), (res) =>
                      Result.isFailure(res)
                        ? Effect.fail(C.ReconciliationAckLost.make({ op: 99 }))
                        : Effect.void
                    );
                  if (mode === "diesInAckFinalizer")
                    return Effect.onError(base, () =>
                      Effect.die("cleanup crashed")
                    );
                  if (mode === "diesOnCrash")
                    return Effect.onInterrupt(base, () =>
                      Effect.die("interrupt cleanup crashed")
                    );
                  return base;
                };
                const sw = <A, E>(eff: Effect.Effect<A, E>) =>
                  mode === "swallowsCrash"
                    ? Effect.catchCauseIf(
                        eff,
                        Cause.hasInterruptsOnly,
                        () => Effect.void
                      )
                    : eff;
                for (let i = 0; i < input.truth.length; i += 1) {
                  const item = input.truth[i];
                  if (item === undefined) continue;
                  const goal = shortGoal(item.state);
                  if (!isExternalGoal(input.external, item.key, goal))
                    yield* sw(act({ _tag: "set", key: item.key, state: goal }));
                }
                yield* sw(input.save({ ok: true }));
              }),
            };
            return Effect.map(run(seam, scenario), (v) => {
              assert.isFalse(v.accepted, mode);
              assert.include(codesOf(v), BAD, mode);
            });
          },
        }),
        passes
      );
    },
    90_000
  );

  witnessCase(14, ["settledLatch", SMALL, [COLD, DRIFT, LOST, FLIP]]);
};
