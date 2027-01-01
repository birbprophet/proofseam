import { assert, it } from "@effect/vitest";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Order from "effect/Order";
import type * as S from "effect/Schema";

import { checkTapeRuns } from "../../tape-replay.fake.ts";
import * as C from "../reconciliation-convergence-seam.ts";
import {
  codesOf,
  COLD,
  DRIFT,
  FLIP,
  type Kind,
  LOST,
  reconcileSharedOps,
  type WitnessCase,
} from "./shared.fake.ts";
import { reconcileWorkerOps } from "./worker.fake.ts";

const { run } = reconcileSharedOps;
const { worker } = reconcileWorkerOps;

const FAULT_NEEDED = new Map<Kind, C.ReconciliationFault["kind"]>([
  ["createsBlind", "lost-ack"],
  ["assumesDone", "lost-request"],
  ["trustsPending", "crash"],
]);

const show = (world: ReadonlyMap<string, ReadonlyArray<string>>) =>
  JSON.stringify(
    Arr.sort(
      Arr.filter([...world], ([, states]) => states.length > 0),
      Order.mapInput(Order.String, ([key]: readonly [string, unknown]) => key)
    )
  );

const replay = Effect.fnUntraced(function* (
  kind: Kind,
  scenario: C.ReconciliationScenario,
  finding: C.ReconciliationFinding,
  witness: ReadonlyArray<C.ReconciliationWitnessStep>
) {
  const seam = worker(kind, scenario);
  const age = finding.probeAgeMs ?? 0;
  const initial = finding.initialState ?? "";
  const truth = new Map([
    ["probe", { atMs: scenario.nowMs - age, trail: [initial] }],
    [
      "peer",
      {
        atMs: scenario.nowMs - Math.max(age, scenario.horizonMs - 1 - age),
        trail: [initial],
      },
    ],
  ]);
  let world = new Map<string, ReadonlyArray<string>>();
  let memory = seam.empty;
  let clock = scenario.nowMs - age;
  const tickOnce = Effect.fnUntraced(function* (
    before: ReadonlyMap<string, ReadonlyArray<string>>,
    from: S.Json,
    fault: C.ReconciliationFault | null
  ) {
    const next = new Map(before);
    let saved = from;
    let op = 0;
    let dead = false;
    const guarded = (act: () => void) =>
      Effect.suspend(() => {
        op += 1;
        const mode = fault?.op === op ? fault.kind : undefined;
        if (dead) return Effect.interrupt;
        if (mode !== "lost-request") act();
        dead = mode === "crash";
        if (dead) return Effect.interrupt;
        return mode === undefined
          ? Effect.void
          : Effect.fail(C.ReconciliationAckLost.make({ op }));
      });
    yield* Effect.exit(
      seam.tick({
        cache: from,
        nowMs: clock,
        truth: Arr.map([...truth], ([key, { atMs, trail }]) => ({
          key,
          atMs,
          state: trail.at(-1) ?? "",
        })),
        external: Arr.flatMap([...before], ([key, states]) =>
          Arr.map(states, (state) => ({ key, state }))
        ),
        write: (w) =>
          guarded(() => {
            const kept = w._tag === "create" ? (next.get(w.key) ?? []) : [];
            next.set(w.key, w.state === null ? kept : [...kept, w.state]);
          }),
        save: (cache) =>
          guarded(() => {
            saved = cache;
          }),
      })
    );
    return { next, saved };
  });
  let calm: {
    readonly next: ReadonlyMap<string, ReadonlyArray<string>>;
    readonly saved: S.Json;
  } | null = null;
  const differs = (
    a: ReadonlyMap<string, ReadonlyArray<string>>,
    b: ReadonlyMap<string, ReadonlyArray<string>>
  ) =>
    Arr.filter(
      [...truth.keys()],
      (key) =>
        JSON.stringify(a.get(key) ?? []) !== JSON.stringify(b.get(key) ?? [])
    );
  const visit = Effect.fnUntraced(function* (
    step: C.ReconciliationWitnessStep
  ) {
    if (step._tag === "wait") {
      const isLater = step.nowMs > clock;
      clock = step.nowMs;
      return isLater ? [] : ["unrealizable"];
    }
    if (step._tag === "flip") {
      const item = truth.get(step.key);
      const isReal = item !== undefined && item.trail.at(-1) !== step.state;
      item?.trail.push(step.state);
      return isReal ? [] : ["unrealizable"];
    }
    const from = step.cache === "empty" ? seam.empty : memory;
    const clean = yield* tickOnce(world, from, null);
    const cold = yield* tickOnce(world, seam.empty, null);
    const goal = new Map(
      Arr.map([...truth], ([key, { trail }]) => {
        const external = Arr.flatMap(scenario.states, (s) =>
          s.state === trail.at(-1) && s.external !== null ? [s.external] : []
        );
        return [key, external] as const;
      })
    );
    const codes: Array<string> = [];
    if (show(clean.next) !== show(cold.next)) codes.push(COLD);
    if (show(clean.next) !== show(goal)) {
      const twin =
        calm === null
          ? null
          : yield* tickOnce(
              calm.next,
              step.cache === "empty" ? seam.empty : calm.saved,
              null
            );
      const healed = twin === null ? null : differs(twin.next, goal);
      const off = differs(clean.next, goal);
      if (off.length === 0) codes.push(DRIFT);
      for (const key of off) {
        const trail = truth.get(key)?.trail ?? [];
        const unfaulted = new Set(trail).size < trail.length ? FLIP : DRIFT;
        codes.push(healed === null || healed.includes(key) ? unfaulted : LOST);
      }
    }
    calm = step.fault === null ? null : clean;
    const { next, saved } =
      step.fault === null ? clean : yield* tickOnce(world, from, step.fault);
    world = next;
    memory = saved;
    return codes;
  });
  const visits = yield* Effect.forEach(witness, visit, { concurrency: 1 });
  return Arr.flatten(visits.slice(0, -1)).length > 0
    ? []
    : (visits.at(-1) ?? []);
});

const witnessCase = (index: number, entry: WitnessCase) => {
  it.effect(
    `names exactly the laws each broken reconciler violates with a minimal replayable witness for ${entry[0]}`,
    () =>
      Effect.gen(function* () {
        const [entryKind, , entryCodes] = entry;
        const expectedLaws = Arr.filter(entryCodes, (code) =>
          [LOST, COLD, FLIP, DRIFT].includes(code)
        );
        const expectedFaultNeeded =
          entryKind !== "hidden" && FAULT_NEEDED.has(entryKind);
        let completedHidden = false;
        let completedVisible = false;
        let completedFaultCheck = false;
        const completedLaws = new Set<string>();
        let expectedCuts = 0;
        let completedCuts = 0;
        yield* checkTapeRuns({
          seed: 0x0337_0001 + index,
          runs: 1,
          concurrency: 1,
          gen: () => entry,
          prop: ([kind, scenario, codes]) =>
            Effect.gen(function* () {
              const v = yield* run(worker(kind, scenario), scenario);
              assert.deepStrictEqual(codesOf(v), [...codes], kind);
              assert.isFalse(v.accepted);
              if (kind === "hidden") {
                completedHidden = true;
              } else {
                const needed = FAULT_NEEDED.get(kind);
                if (needed !== undefined) {
                  const lost = Arr.filter(v.violations, (f) => f.code === LOST);
                  assert.deepStrictEqual(
                    Arr.flatMap(lost, ({ witness }) =>
                      Arr.flatMap(witness, (step) =>
                        step._tag === "tick" && step.fault !== null
                          ? [step.fault.kind]
                          : []
                      )
                    ),
                    [needed],
                    kind
                  );
                  completedFaultCheck = true;
                }
                const laws = Arr.filter(v.violations, ({ code }) =>
                  [LOST, COLD, FLIP, DRIFT].includes(code)
                );
                yield* Effect.forEach(
                  laws,
                  Effect.fnUntraced(function* (finding) {
                    const { code, witness } = finding;
                    expectedCuts += witness.length;
                    const label = `${kind} ${code} ${JSON.stringify(witness)}`;
                    const again = yield* replay(
                      kind,
                      scenario,
                      finding,
                      witness
                    );
                    assert.include(again, code, label);
                    yield* Effect.forEach(
                      witness,
                      (_step, cut) =>
                        Effect.map(
                          replay(
                            kind,
                            scenario,
                            finding,
                            Arr.remove(witness, cut)
                          ),
                          (less) => {
                            assert.notInclude(
                              less,
                              code,
                              `${label} cut ${cut}`
                            );
                            completedCuts += 1;
                          }
                        ),
                      { concurrency: 1, discard: true }
                    );
                    completedLaws.add(code);
                  }),
                  { concurrency: 1, discard: true }
                );
                completedVisible = true;
              }
            }),
        });
        if (entryKind === "hidden") {
          assert.isTrue(completedHidden, entryKind);
          assert.isFalse(completedVisible, entryKind);
          assert.isFalse(completedFaultCheck, entryKind);
          assert.deepStrictEqual([...completedLaws], [], entryKind);
          assert.strictEqual(completedCuts, 0, entryKind);
        } else {
          assert.isFalse(completedHidden, entryKind);
          assert.isTrue(completedVisible, entryKind);
          assert.strictEqual(
            completedFaultCheck,
            expectedFaultNeeded,
            entryKind
          );
          assert.sameMembers([...completedLaws], expectedLaws, entryKind);
          assert.strictEqual(completedCuts, expectedCuts, entryKind);
          if (expectedLaws.length > 0)
            assert.isAbove(completedCuts, 0, entryKind);
        }
      }),
    90_000
  );
};

export const reconcileWitnessOps = {
  witnessCase,
};
