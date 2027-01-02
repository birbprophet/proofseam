import * as Cfg from "effect/Config";
import * as E from "effect/Effect";
import * as S from "effect/Schema";
import type * as Semaphore from "effect/Semaphore";
import * as T from "effect/String";
import type * as Solver from "z3-solver";
import type { Z3_context, Z3_optimize, Z3LowLevel } from "z3-solver";

import { causeMsg } from "./cli-shared.ts";
import * as Runtime from "./runtime.ts";

export interface Z3Pool {
  api: Z3LowLevel | undefined;
  readonly sem: Semaphore.Semaphore;
}

export interface Z3Session<E> {
  readonly runtime: typeof Solver;
  readonly api: Z3LowLevel;
  readonly ctx: Z3_context;
  opt: Z3_optimize | undefined;
  ctxLive: boolean;
  checkInFlight: boolean;
  poisoned: boolean;
  cleanupError: E | undefined;
}

export interface CapturedSession<Err> {
  session: Z3Session<Err> | undefined;
}

export class DriftErr extends S.TaggedError<
  DriftErr,
  { readonly brand: unique symbol }
>()("StatefulDriftCliError", {
  code: S.Literals([
    "config",
    "unsupported",
    "replay-mismatch",
    "missing-witness",
    "obstruction",
  ]),
  message: S.String,
}) {}

const err = (code: DriftErr["code"], message: string) =>
  DriftErr.make({ code, message });

const TIMEOUT_ENV = "PROOFSEAM_STATEFUL_DRIFT_TIMEOUT_MS";

export const getTimeout = E.gen(function* () {
  const raw = yield* Cfg.String(TIMEOUT_ENV).pipe(Cfg.withDefault(""));
  const s = T.trim(raw);
  if (s === "") return 60_000;
  const n = Number(s);
  if (!/^\d+$/.test(s) || !Number.isSafeInteger(n) || n < 1)
    return yield* err("config", `Invalid ${TIMEOUT_ENV}: ${raw}`);
  return n;
});

const getZ3 = async (
  pool: Z3Pool,
  loadApi: () => Promise<Z3LowLevel>
): Promise<Z3LowLevel> => {
  if (pool.api !== undefined) return pool.api;
  const api = await loadApi();
  pool.api = api;
  return api;
};

export const loadDefaultZ3 = async (fromDir?: string): Promise<Z3LowLevel> => {
  const { init } = await Runtime.loadSolver(fromDir);
  try {
    const wasm = Runtime.embeddedSolver();
    const api = await init(
      wasm === undefined
        ? {}
        : { wasmBinary: new Uint8Array(await wasm.arrayBuffer()) }
    );
    if (
      !Runtime.functions(api.Z3)([
        "dec_ref",
        "del_config",
        "del_context",
        "get_ast_kind",
        "get_error_code",
        "get_error_msg",
        "get_numeral_string",
        "get_sort",
        "get_sort_kind",
        "inc_ref",
        "mk_config",
        "mk_const",
        "mk_context_rc",
        "mk_int_sort",
        "mk_optimize",
        "mk_params",
        "mk_string_symbol",
        "model_dec_ref",
        "model_eval",
        "model_inc_ref",
        "optimize_check",
        "optimize_dec_ref",
        "optimize_from_string",
        "optimize_get_model",
        "optimize_inc_ref",
        "optimize_set_params",
        "params_dec_ref",
        "params_inc_ref",
        "params_set_uint",
        "set_ast_print_mode",
        "sort_to_ast",
      ])
    )
      throw Runtime.failure("z3-solver")("invalid low-level API");
    return api;
  } catch (cause) {
    throw Runtime.failure("z3-solver")(cause);
  }
};

const resetZ3 = (pool: Z3Pool, api: Z3LowLevel, fromDir?: string) =>
  E.tryPromise({
    try: async () => {
      const { killThreads } = await Runtime.loadSolver(fromDir);
      if (pool.api === api) pool.api = undefined;
      return killThreads(api.em);
    },
    catch: (e) => err("obstruction", causeMsg(e)),
  }).pipe(E.orElseSucceed(() => undefined));

const dropCtxAndReset = (pool: Z3Pool, api: Z3LowLevel, ctx: Z3_context) =>
  E.try({
    try: () => api.Z3.del_context(ctx),
    catch: (e) => err("obstruction", causeMsg(e)),
  }).pipe(
    E.orElseSucceed(() => undefined),
    E.andThen(resetZ3(pool, api))
  );

const syncSession = <T, E>(
  session: Z3Session<E>,
  fail: (e: unknown) => E,
  f: () => T
) =>
  E.try({
    try: f,
    catch: (e) => {
      session.poisoned = true;
      return fail(e);
    },
  });

const isSessionPoisoned = <Err>(session: Z3Session<Err>): boolean =>
  session.poisoned;

const checkZ3Error = <Err>(
  Z3: Z3LowLevel["Z3"],
  session: Z3Session<Err>,
  fail: (e: unknown) => Err,
  poisonAlways = false
) =>
  E.gen(function* () {
    const code = yield* syncSession(session, fail, () =>
      Z3.get_error_code(session.ctx)
    );
    const { Z3_error_code } = session.runtime;
    if (code === Z3_error_code.Z3_OK) return;
    if (
      poisonAlways ||
      code === Z3_error_code.Z3_MEMOUT_FAIL ||
      code === Z3_error_code.Z3_INTERNAL_FATAL ||
      code === Z3_error_code.Z3_DEC_REF_ERROR
    )
      session.poisoned = true;
    const msg = yield* syncSession(session, fail, () =>
      Z3.get_error_msg(session.ctx, code)
    );
    return yield* E.fail(fail(msg));
  });

const evalIndex = <Err>(
  session: Z3Session<Err>,
  model: ReturnType<Z3LowLevel["Z3"]["optimize_get_model"]>,
  intSort: ReturnType<Z3LowLevel["Z3"]["mk_int_sort"]>,
  i: number,
  fail: (e: unknown) => Err,
  releaseRef: (
    session: Z3Session<Err>,
    fail: (e: unknown) => Err,
    f: () => void
  ) => E.Effect<void>
) => {
  const { Z3_ast_kind, Z3_sort_kind } = session.runtime;
  const { Z3 } = session.api;
  const { ctx } = session;
  return E.acquireUseRelease(
    E.gen(function* () {
      if (session.cleanupError !== undefined)
        return yield* E.fail(session.cleanupError);
      return yield* syncSession(session, fail, () => {
        const ast = Z3.mk_const(
          ctx,
          Z3.mk_string_symbol(ctx, `x${i}`),
          intSort
        );
        Z3.inc_ref(ctx, ast);
        return ast;
      });
    }),
    (ast) =>
      E.gen(function* () {
        const val = yield* syncSession(session, fail, () =>
          Z3.model_eval(ctx, model, ast, true)
        );
        yield* checkZ3Error(Z3, session, fail);
        if (val === null)
          return yield* E.fail(fail(`Z3 returned non-integer for x${i}`));
        return yield* E.acquireUseRelease(
          syncSession(session, fail, () => {
            Z3.inc_ref(ctx, val);
            return val;
          }),
          (v) =>
            E.gen(function* () {
              const isInt = yield* syncSession(
                session,
                fail,
                () =>
                  Z3.get_ast_kind(ctx, v) === Z3_ast_kind.Z3_NUMERAL_AST &&
                  Z3.get_sort_kind(ctx, Z3.get_sort(ctx, v)) ===
                    Z3_sort_kind.Z3_INT_SORT
              );
              if (!isInt)
                return yield* E.fail(fail(`Z3 returned non-integer for x${i}`));
              return yield* syncSession(session, fail, () =>
                Number(BigInt(Z3.get_numeral_string(ctx, v)))
              );
            }),
          (v) => releaseRef(session, fail, () => Z3.dec_ref(ctx, v))
        );
      }),
    (ast) => releaseRef(session, fail, () => Z3.dec_ref(ctx, ast))
  );
};

export const z3Ops = {
  checkZ3Error,
  dropCtxAndReset,
  err,
  evalIndex,
  getZ3,
  isSessionPoisoned,
  resetZ3,
  syncSession,
};
