import { execFileSync } from "node:child_process";
import { join } from "node:path";

import { assert } from "@effect/vitest";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";

import { spock } from "../specs-anchor-spock.ts";
import { repo, trace } from "./fixtures.fake.ts";

const grant = {
  client: "client",
  externalId: "order",
  pool: "budget",
  amount: 1,
};
const scenario: C.AdversarialSeamScenario = {
  schemaVersion: "adversarial-seam/1",
  seamId: "replay",
  faults: ["crash"],
  pools: [{ pool: "budget", cap: 1 }],
  ttlMs: 10,
  nonceWindow: 1,
  clockSkewsMs: [0],
  maxCrashes: 2,
  maxStepsPerAttempt: 2,
  maxStates: 100,
  requests: [
    {
      atMs: 1,
      request: { _tag: "govern", proposalId: "stop", mode: "halted", epoch: 1 },
    },
    {
      atMs: 2,
      request: { _tag: "govern", proposalId: "go", mode: "active", epoch: 2 },
    },
    { atMs: 3, request: { _tag: "spend", ...grant } },
    { atMs: 4, request: { _tag: "spend", ...grant } },
  ],
};
const adapter = (
  primary: string,
  secondary: string,
  recovered: Array<boolean>,
  observed: Array<boolean>
): C.AdversarialSeam => ({
  initial: {},
  step: ({ durable, request, local, nowMs }) => {
    const fault = nowMs === 4 ? secondary : primary;
    if (request._tag === "govern")
      return Effect.succeed({
        _tag: "done",
        durable: { ...durable, epoch: request.epoch },
        outcome: "accepted",
      });
    if (fault === "persist" && local === null)
      return Effect.succeed({
        _tag: "advance",
        durable: { ...durable, paid: true },
        local: true,
      });
    if (fault === "progress" || (fault === "late" && Number(local) < 2))
      return Effect.succeed({
        _tag: "advance",
        durable,
        local: Number(local) + 1,
      });
    if (local === null || fault === "timeout")
      return Effect.succeed({ _tag: "advance", durable, local: true });
    if (fault === "duplicate")
      return Effect.succeed({ _tag: "done", durable, outcome: "duplicate" });
    return Effect.succeed({
      _tag: "done",
      durable: fault === "never" ? durable : { ...durable, paid: true },
      outcome: "accepted",
    });
  },
  recover: (durable) => {
    recovered.push(durable["paid"] === true);
    if (primary === "phantom")
      return Effect.succeed([{ durable: { ...durable, paid: true } }]);
    return Effect.succeed(
      primary === "unfinished"
        ? [{ durable: { ...durable, paid: durable["paid"] !== true } }]
        : [{ durable }]
    );
  },
  observe: (durable) => {
    const epoch = Number(durable["epoch"] ?? 0);
    const paid = durable["paid"] === true;
    observed.push(paid);
    return Effect.succeed({
      pools: [{ pool: "budget", spent: paid ? 1 : 0 }],
      grants: paid ? [grant] : [],
      events: [],
      subjects: [],
      governance: {
        epoch,
        mode: epoch === 1 ? "halted" : "active",
        proposalId: [null, "stop", "go"][epoch] ?? null,
      },
    });
  },
});

const move = (
  action: C.SeamWitnessStep["action"],
  attempt: number
): C.SeamWitnessStep => ({
  action,
  attempt,
  nowMs: attempt + 1,
});
const crash: C.SeamWitnessStep = {
  action: "crash",
  attempt: null,
  nowMs: null,
};
const replay = (
  witness: ReadonlyArray<C.SeamWitnessStep>,
  fault = "normal",
  secondary = fault
) =>
  Effect.gen(function* () {
    const recovered: Array<boolean> = [];
    const observed: Array<boolean> = [];
    const findings = yield* C.replaySeamWitness({
      seam: adapter(fault, secondary, recovered, observed),
      scenario,
      witness,
    });
    return { findings, recovered, observed };
  });

export const runCrashRecoveryReplay = () =>
  Effect.gen(function* () {
    const path = trace("seam-resume-recovery");
    for (const written of [false, true]) {
      const steps = Arr.map(path, (row) => {
        if (row.state["interrupted"] !== true) return row;
        return {
          ...row,
          ...(row.action === "State::crash" ? { args: [written] } : {}),
          state: {
            ...row.state,
            wrote: written,
            record: written || Number(row.state["replies"]) > 0,
          },
        };
      });
      execFileSync(
        spock,
        [
          "trace",
          join(repo, "formal/seam-resume-recovery.spock"),
          "-",
          "--model",
          "recovery",
          "--max-hidden",
          "0",
          "--require-all-fields",
        ],
        {
          input:
            Arr.join(
              Arr.map(steps, (row) => JSON.stringify(row)),
              "\n"
            ) + "\n",
          timeout: 6000,
        }
      );
      const witness: Array<C.SeamWitnessStep> = [];
      let replies = 0;
      let completed = false;
      for (const { action, state, args } of steps) {
        if (action === "State::halt") witness.push(move("start", 0));
        if (action === "State::resume") witness.push(move("start", 1));
        if (action === "State::spend") witness.push(move("start", 2));
        if (action === "State::crash") {
          assert.isTrue(state["recovering"]);
          witness.push(
            args?.[0] === true ? move("crash-before-reply", 2) : crash
          );
        }
        if (action === "State::recover") {
          const result = yield* replay(witness);
          assert.deepStrictEqual(result.findings, []);
          assert.strictEqual(result.recovered[0], written);
          assert.strictEqual(result.observed.at(-1), state["record"]);
          assert.isFalse(state["recovering"]);
          assert.isTrue(state["eligible"]);
        }
        if (action === "State::reply") {
          witness.push(move("step", 2));
          replies += 1;
        }
        if (action === "State::finish") {
          const result = yield* replay(witness);
          assert.deepStrictEqual(result.findings, []);
          assert.strictEqual(result.observed.at(-1), state["record"]);
          assert.isFalse(state["running"]);
          assert.isFalse(state["recovering"]);
          assert.isFalse(state["timed_out"]);
          assert.isTrue(state["success"]);
          completed = true;
        }
        assert.strictEqual(state["replies"], replies);
      }
      assert.isTrue(completed);
      assert.strictEqual(replies, 1);
      const duplicate = yield* replay([
        ...witness,
        move("start", 3),
        move("step", 3),
      ]);
      assert.deepStrictEqual(
        Arr.map(duplicate.findings, (f) => [f.code, f.actual]),
        [["duplicate-acceptance", "2 accepted replies"]]
      );
    }
    for (const timing of ["persist", "normal", "never"]) {
      for (const ending of ["reply", "lost", "crash"] as const) {
        const last =
          ending === "lost" ? move("crash-before-reply", 2) : move("step", 2);
        const result = yield* replay(
          [move("start", 2), ending === "crash" ? crash : last],
          timing
        );
        const paid =
          timing === "persist" || (timing === "normal" && ending !== "crash");
        const missing = ending === "reply" && !paid;
        assert.deepStrictEqual(
          Arr.map(result.findings, (f) => f.code),
          missing ? ["lost-write"] : [],
          JSON.stringify({ timing, ending })
        );
        assert.strictEqual(result.observed.at(-1), paid);
      }
    }
    const halt = move("start", 0);
    const resume = move("start", 1);
    const endings = ["reply", "lost", "written", "unwritten"] as const;
    type Ending = (typeof endings)[number];
    const attempt = (id: number, end: Ending) => {
      const begin = move("start", id);
      if (end === "written" || end === "unwritten") return [begin, crash];
      return [begin, move(end === "lost" ? "crash-before-reply" : "step", id)];
    };
    for (const halted of [false, true]) {
      for (const resumed of [false, true]) {
        const prefix = [
          ...(halted ? [halt] : []),
          ...(resumed ? [resume] : []),
        ];
        const blocked = halted && !resumed;
        for (const last of ["step", "crash-before-reply"] as const) {
          const concurrent = yield* replay([
            ...prefix,
            move("start", 2),
            move("start", 3),
            move("step", 2),
            move(last, 3),
          ]);
          const codes = Arr.map(concurrent.findings, (f) => f.code);
          assert.strictEqual(
            Arr.contains(codes, "duplicate-acceptance"),
            last === "step"
          );
          assert.strictEqual(
            Arr.contains(codes, "spend-while-halted"),
            blocked
          );
          assert.strictEqual(
            codes.length,
            Number(blocked) + Number(last === "step")
          );
        }
        for (const end of endings) {
          const witness = [...prefix, ...attempt(2, end)];
          const writes = end !== "unwritten";
          const fault = end === "written" ? "persist" : "normal";
          const first = yield* replay(witness, fault);
          const forbidden = blocked && writes;
          assert.deepStrictEqual(
            Arr.map(first.findings, (f) => f.code),
            forbidden ? ["spend-while-halted"] : [],
            JSON.stringify({ halted, resumed, end })
          );
          assert.strictEqual(first.observed.at(-1), writes);
          if (forbidden) continue;
          for (const next of endings) {
            const pair = [...witness, ...attempt(3, next)];
            const second = yield* replay(
              pair,
              fault,
              next === "written" ? "persist" : "normal"
            );
            const duplicate = end === "reply" && next === "reply";
            if (duplicate) {
              const repeated = yield* replay(pair, fault, "duplicate");
              assert.deepStrictEqual(repeated.findings, []);
              assert.isTrue(repeated.observed.at(-1));
            }
            const illegal = blocked && next !== "unwritten";
            const expected: Array<string> = [];
            if (duplicate) expected.push("duplicate-acceptance");
            if (illegal) expected.push("spend-while-halted");
            assert.deepStrictEqual(
              Arr.map(second.findings, (f) => f.code),
              expected,
              JSON.stringify({ halted, resumed, end, next })
            );
            assert.strictEqual(
              second.observed.at(-1),
              writes || next !== "unwritten"
            );
          }
        }
        for (const fault of ["progress", "late"]) {
          for (const prior of [undefined, ...endings]) {
            if (blocked && prior !== undefined && prior !== "unwritten")
              continue;
            const id = prior === undefined ? 2 : 3;
            const setup = prior === undefined ? [] : attempt(2, prior);
            const steps = [
              ...prefix,
              ...setup,
              move("start", id),
              move("step", id),
              move("step", id),
            ];
            const earlier = prior === "written" ? "persist" : "normal";
            if (fault === "late") {
              const lost = yield* replay(
                steps.with(-1, move("crash-before-reply", id)),
                prior === undefined ? fault : earlier,
                fault
              );
              assert.include(
                Arr.map(lost.findings, (f) => f.code),
                "step-budget-exceeded"
              );
              assert.strictEqual(
                lost.observed.at(-1),
                prior !== undefined && prior !== "unwritten"
              );
            }
            const over = yield* replay(
              steps,
              prior === undefined ? fault : earlier,
              fault
            );
            assert.deepStrictEqual(
              Arr.map(over.findings, (f) => [f.code, f.actual]),
              [["step-budget-exceeded", "still running"]],
              JSON.stringify({ halted, resumed, fault, prior })
            );
          }
        }
      }
    }
    const start = move("start", 2);
    const step = move("step", 2);
    for (const [fault, steps, expected] of [
      ["normal", [move("start", 0), start, step], "spend-while-halted"],
      ["phantom", [start, crash], "phantom-write"],
      ["timeout", [start, step], "step-budget-exceeded"],
      ["progress", [start, step, step], "step-budget-exceeded"],
      ["unfinished", [start, crash], "recovery-not-idempotent"],
      [
        "unfinished",
        [start, move("crash-before-reply", 2)],
        "recovery-not-idempotent",
      ],
    ] as const) {
      const { findings } = yield* replay(steps, fault);
      assert.deepStrictEqual(
        Arr.map(findings, (f) => f.code),
        [expected],
        fault
      );
      if (fault === "progress")
        assert.strictEqual(findings[0]?.actual, "still running");
    }
  });
