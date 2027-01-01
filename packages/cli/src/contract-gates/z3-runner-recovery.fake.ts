import { assert } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as Cause from "effect/Cause";
import * as Effect from "effect/Effect";
import * as Exit from "effect/Exit";
import * as Fiber from "effect/Fiber";
import * as Result from "effect/Result";
import {
  init,
  Z3_error_code,
  Z3_lbool,
  type Z3_ast,
  type Z3LowLevel,
} from "z3-solver";

import { makeZ3Runner } from "../stateful-drift.ts";

const RECOVERY_CASES = [
  "cleanUnsatAndSat",
  "syncAbortOptimizeFromString",
  "decRefErrorOnUnsatOptimizeDecRef",
  "paramsDecRefThrowOnUnsat",
  "delConfigThrow",
  "delContextThrowOnUnsat",
  "forcedTimeoutUnknown",
  "activeInterruptAndQueuedCancel",
] as const;

type RecoveryCase = (typeof RECOVERY_CASES)[number];

const UNSAT_SMT =
  "(declare-const x0 Int)\n(assert (= x0 0))\n(assert (= x0 1))";
const SAT_SMT =
  "(declare-const x0 Int)\n(declare-const x1 Int)\n(assert (= x0 0))\n(assert (= x1 7))";
const recoveryErr = (e: unknown): string => {
  if (typeof e === "string") return e;
  if (e instanceof Error) return e.message;
  return String(e);
};

export const testZ3RunnerRecovery = () =>
  Effect.gen(function* () {
    let realApi: Z3LowLevel | undefined;
    let realNeedsFresh = false;
    let loadCount = 0;
    let fault: RecoveryCase | undefined;
    let injectedErrorCode = Z3_error_code.Z3_OK;
    let delContextCount = 0;
    let optDecRefCount = 0;
    let sortIncCount = 0;
    let sortDecCount = 0;
    const pinnedSortAsts = new Set<Z3_ast>();
    let enteredResolve: (() => void) | undefined;
    let releaseBlocked: (() => void) | undefined;
    let activeCheckInFlight = false;
    let delContextWhileInFlight = 0;
    let optDecRefWhileInFlight = 0;
    const runner = makeZ3Runner(async () => {
      loadCount += 1;
      if (realApi === undefined || realNeedsFresh) {
        realApi = await init();
        realNeedsFresh = false;
      }
      const base = realApi;
      const wrappedZ3: Z3LowLevel["Z3"] = {
        ...base.Z3,
        get_error_code: (ctx) =>
          injectedErrorCode !== Z3_error_code.Z3_OK
            ? injectedErrorCode
            : base.Z3.get_error_code(ctx),
        get_error_msg: (ctx, code) =>
          code === Z3_error_code.Z3_DEC_REF_ERROR
            ? "injected dec_ref error"
            : base.Z3.get_error_msg(ctx, code),
        sort_to_ast: (ctx, sort) => {
          const ast = base.Z3.sort_to_ast(ctx, sort);
          pinnedSortAsts.add(ast);
          return ast;
        },
        inc_ref: (ctx, ast) => {
          if (pinnedSortAsts.has(ast)) sortIncCount += 1;
          base.Z3.inc_ref(ctx, ast);
        },
        dec_ref: (ctx, ast) => {
          if (pinnedSortAsts.has(ast)) sortDecCount += 1;
          base.Z3.dec_ref(ctx, ast);
        },
        del_config: (cfg) => {
          if (fault === "delConfigThrow") {
            fault = undefined;
            throw new Error("injected del_config throw");
          }
          base.Z3.del_config(cfg);
        },
        params_dec_ref: (ctx, params) => {
          if (fault === "paramsDecRefThrowOnUnsat") {
            fault = undefined;
            throw new Error("injected params_dec_ref throw");
          }
          base.Z3.params_dec_ref(ctx, params);
        },
        optimize_from_string: (ctx, opt, smt) => {
          if (fault === "syncAbortOptimizeFromString") {
            fault = undefined;
            throw new Error("injected wasm abort");
          }
          base.Z3.optimize_from_string(ctx, opt, smt);
        },
        optimize_check: async (ctx, opt, assumptions) => {
          if (fault === "forcedTimeoutUnknown") {
            fault = undefined;
            return Z3_lbool.Z3_L_UNDEF;
          }
          if (fault === "activeInterruptAndQueuedCancel") {
            fault = undefined;
            activeCheckInFlight = true;
            enteredResolve?.();
            return new Promise<Z3_lbool>((resolve) => {
              releaseBlocked = () => resolve(Z3_lbool.Z3_L_UNDEF);
            });
          }
          return base.Z3.optimize_check(ctx, opt, assumptions);
        },
        optimize_dec_ref: (ctx, opt) => {
          optDecRefCount += 1;
          if (activeCheckInFlight) optDecRefWhileInFlight += 1;
          base.Z3.optimize_dec_ref(ctx, opt);
          if (fault === "decRefErrorOnUnsatOptimizeDecRef") {
            fault = undefined;
            injectedErrorCode = Z3_error_code.Z3_DEC_REF_ERROR;
          }
        },
        del_context: (ctx) => {
          delContextCount += 1;
          if (activeCheckInFlight) delContextWhileInFlight += 1;
          if (fault === "delContextThrowOnUnsat") {
            fault = undefined;
            throw new Error("injected del_context throw");
          }
          base.Z3.del_context(ctx);
        },
      };
      return { ...base, Z3: wrappedZ3 };
    });
    const verifyRecovery = Effect.gen(function* () {
      injectedErrorCode = Z3_error_code.Z3_OK;
      pinnedSortAsts.clear();
      const unsatRes = yield* runner(UNSAT_SMT, 1, 60_000, recoveryErr);
      assert.isNull(unsatRes);
      const beforeInc = sortIncCount;
      const beforeDec = sortDecCount;
      const satRes = yield* runner(SAT_SMT, 2, 60_000, recoveryErr);
      assert.deepStrictEqual(satRes, [0, 7]);
      assert.isAbove(sortIncCount, beforeInc);
      assert.strictEqual(sortIncCount - beforeInc, sortDecCount - beforeDec);
    });
    const runCase = (kind: RecoveryCase) =>
      Effect.gen(function* () {
        if (kind === "cleanUnsatAndSat") {
          yield* verifyRecovery;
        } else if (kind === "activeInterruptAndQueuedCancel") {
          const loadsBefore = loadCount;
          const delBefore = delContextCount;
          const optDecBefore = optDecRefCount;
          activeCheckInFlight = false;
          delContextWhileInFlight = 0;
          optDecRefWhileInFlight = 0;
          const entered = new Promise<void>((resolve) => {
            enteredResolve = resolve;
          });
          fault = "activeInterruptAndQueuedCancel";
          const activeFiber = yield* Effect.forkChild(
            runner(UNSAT_SMT, 1, 60_000, recoveryErr)
          );
          yield* Effect.tryPromise({
            try: () => entered,
            catch: recoveryErr,
          });
          const queuedFiber = yield* Effect.forkChild(
            runner(UNSAT_SMT, 1, 60_000, recoveryErr)
          );
          yield* Effect.tryPromise({
            try: () =>
              new Promise<void>((resolve) => {
                setTimeout(resolve, 20);
              }),
            catch: recoveryErr,
          });
          yield* Fiber.interrupt(queuedFiber);
          const queuedExit = yield* Fiber.await(queuedFiber);
          assert.isTrue(
            Exit.isFailure(queuedExit) &&
              Cause.hasInterruptsOnly(queuedExit.cause)
          );
          yield* Fiber.interrupt(activeFiber);
          activeCheckInFlight = false;
          releaseBlocked?.();
          releaseBlocked = undefined;
          realNeedsFresh = true;
          assert.strictEqual(delContextWhileInFlight, 0);
          assert.strictEqual(optDecRefWhileInFlight, 0);
          assert.strictEqual(delContextCount, delBefore);
          assert.strictEqual(optDecRefCount, optDecBefore);
          yield* verifyRecovery;
          assert.isAbove(loadCount, loadsBefore);
        } else {
          const loadsBefore = loadCount;
          const delBefore = delContextCount;
          fault = kind;
          const res = yield* Effect.result(
            runner(UNSAT_SMT, 1, 60_000, recoveryErr)
          );
          assert.isTrue(Result.isFailure(res));
          if (kind === "delConfigThrow") {
            assert.strictEqual(delContextCount, delBefore + 1);
          }
          if (kind !== "forcedTimeoutUnknown") realNeedsFresh = true;
          yield* verifyRecovery;
          if (kind === "forcedTimeoutUnknown") {
            assert.strictEqual(loadCount, loadsBefore);
          } else {
            assert.isAbove(loadCount, loadsBefore);
          }
        }
      });
    yield* verifyRecovery;
    yield* runCase("delContextThrowOnUnsat");
    const seen = new Set<RecoveryCase>();
    const verdict = yield* checkTape({
      seed: 0xc11_0416,
      runs: RECOVERY_CASES.length,
      gen: (t) => ({
        kind:
          RECOVERY_CASES[t.int(0, RECOVERY_CASES.length - 1)] ??
          "cleanUnsatAndSat",
      }),
      prop: ({ kind }) =>
        Effect.gen(function* () {
          seen.add(kind);
          yield* runCase(kind);
        }),
    });
    assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    for (const kind of RECOVERY_CASES) {
      if (!seen.has(kind)) yield* runCase(kind);
    }
  });
