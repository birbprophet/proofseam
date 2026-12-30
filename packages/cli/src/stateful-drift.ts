import { join } from "node:path";

import * as C from "@proofseam/core/contract";
import * as W from "@proofseam/core/witness/stateful-drift";
import * as A from "effect/Array";
import * as Cause from "effect/Cause";
import * as Cfg from "effect/Config";
import * as E from "effect/Effect";
import { FileSystem } from "effect/FileSystem";
import * as Num from "effect/Number";
import * as Ord from "effect/Order";
import * as D from "effect/Record";
import * as S from "effect/Schema";
import * as Semaphore from "effect/Semaphore";
import * as T from "effect/String";
import type * as Solver from "z3-solver";
import type { Z3_context, Z3_optimize, Z3LowLevel } from "z3-solver";

import { causeMsg, isRec, STRICT } from "./cli-shared.ts";
import * as Runtime from "./runtime.ts";

interface EmbeddedFile extends Blob {
  readonly name?: string;
}
declare const Bun:
  | {
      readonly embeddedFiles?: ReadonlyArray<EmbeddedFile>;
    }
  | undefined;
const loadZ3Wasm = async (): Promise<Uint8Array | undefined> => {
  const files = typeof Bun !== "undefined" ? Bun.embeddedFiles : undefined;
  if (files === undefined) return undefined;
  for (const f of files) {
    if (
      f.name === "z3-built.wasm" ||
      (f.name !== undefined && T.endsWith("/z3-built.wasm")(f.name))
    )
      return new Uint8Array(await f.arrayBuffer());
  }
  return undefined;
};
interface Z3Pool {
  api: Z3LowLevel | undefined;
  readonly sem: Semaphore.Semaphore;
}
const getZ3 = async (
  pool: Z3Pool,
  loadApi: () => Promise<Z3LowLevel>
): Promise<Z3LowLevel> => {
  if (pool.api !== undefined) return pool.api;
  const api = await loadApi();
  pool.api = api;
  return api;
};
const loadDefaultZ3 = async (): Promise<Z3LowLevel> => {
  const wasmBinary = await loadZ3Wasm();
  const { init } = await Runtime.loadSolver();
  try {
    const api = await init(wasmBinary === undefined ? {} : { wasmBinary });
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
interface Z3Session<E> {
  readonly runtime: typeof Solver;
  readonly api: Z3LowLevel;
  readonly ctx: Z3_context;
  opt: Z3_optimize | undefined;
  ctxLive: boolean;
  checkInFlight: boolean;
  poisoned: boolean;
  cleanupError: E | undefined;
}
const recordCleanupError = <E>(session: Z3Session<E>, error: E): void => {
  session.poisoned = true;
  session.cleanupError ??= error;
};
const resetZ3 = (pool: Z3Pool, api: Z3LowLevel) =>
  E.tryPromise({
    try: async () => {
      const { killThreads } = await import("z3-solver");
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
interface CapturedSession<Err> {
  session: Z3Session<Err> | undefined;
}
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
const releaseRef = <Err>(
  session: Z3Session<Err>,
  fail: (e: unknown) => Err,
  f: () => void
) => {
  if (isSessionPoisoned(session)) return E.void;
  return E.gen(function* () {
    yield* syncSession(session, fail, f);
    yield* checkZ3Error(session.api.Z3, session, fail, true);
  }).pipe(
    E.matchEffect({
      onFailure: (e) =>
        E.sync(() => {
          recordCleanupError(session, e);
        }),
      onSuccess: () => E.void,
    })
  );
};

const TIMEOUT_ENV = "PROOFSEAM_STATEFUL_DRIFT_TIMEOUT_MS";
class DriftErr extends S.TaggedError<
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
const getTimeout = E.gen(function* () {
  const raw = yield* Cfg.String(TIMEOUT_ENV).pipe(Cfg.withDefault(""));
  const s = T.trim(raw);
  if (s === "") return 60_000;
  const n = Number(s);
  if (!/^\d+$/.test(s) || !Number.isSafeInteger(n) || n < 1)
    return yield* err("config", `Invalid ${TIMEOUT_ENV}: ${raw}`);
  return n;
});
export const makeZ3Runner = (loadApi: () => Promise<Z3LowLevel>) => {
  let pool: Z3Pool | undefined;
  const getPool = (): Z3Pool => {
    pool ??= { api: undefined, sem: Semaphore.makeUnsafe(1) };
    return pool;
  };
  return <Err>(
    smt: string,
    count: number,
    timeoutMs: number,
    fail: (e: unknown) => Err
  ) => {
    const activePool = getPool();
    const sync = <T>(f: () => T) => E.try({ try: f, catch: fail });
    const captured: CapturedSession<Err> = {
      session: undefined,
    };
    const acquire = E.gen(function* () {
      const runtime = yield* E.tryPromise({
        try: Runtime.loadSolver,
        catch: fail,
      });
      const { Z3_ast_print_mode } = runtime;
      const api = yield* E.tryPromise({
        try: () => getZ3(activePool, loadApi),
        catch: fail,
      });
      const { Z3 } = api;
      const cfg = yield* sync(() => Z3.mk_config()).pipe(
        E.tapError(() => resetZ3(activePool, api))
      );
      let delConfigErr: Err | undefined;
      const ctx = yield* sync(() => Z3.mk_context_rc(cfg)).pipe(
        E.ensuring(
          sync(() => Z3.del_config(cfg)).pipe(
            E.tapError((e) =>
              E.sync(() => {
                delConfigErr ??= e;
              })
            ),
            E.orElseSucceed(() => undefined)
          )
        ),
        E.tapError(() => resetZ3(activePool, api))
      );
      if (delConfigErr !== undefined) {
        yield* dropCtxAndReset(activePool, api, ctx);
        return yield* E.fail(delConfigErr);
      }
      const session: Z3Session<Err> = {
        api,
        runtime,
        ctx,
        opt: undefined,
        ctxLive: true,
        checkInFlight: false,
        poisoned: false,
        cleanupError: undefined,
      };
      const failInit = (s: Z3Session<Err>) =>
        s.poisoned
          ? resetZ3(activePool, api)
          : dropCtxAndReset(activePool, api, ctx);
      yield* syncSession(session, fail, () =>
        Z3.set_ast_print_mode(ctx, Z3_ast_print_mode.Z3_PRINT_SMTLIB2_COMPLIANT)
      ).pipe(
        E.andThen(checkZ3Error(Z3, session, fail, true)),
        E.tapError(() => failInit(session))
      );
      yield* syncSession(session, fail, () => {
        const created = Z3.mk_optimize(ctx);
        Z3.optimize_inc_ref(ctx, created);
        return created;
      }).pipe(
        E.tap((created) =>
          E.sync(() => {
            session.opt = created;
          })
        ),
        E.andThen(checkZ3Error(Z3, session, fail, true)),
        E.tapError(() => failInit(session))
      );
      captured.session = session;
      return session;
    });
    const evalIndex = (
      session: Z3Session<Err>,
      model: ReturnType<Z3LowLevel["Z3"]["optimize_get_model"]>,
      intSort: ReturnType<Z3LowLevel["Z3"]["mk_int_sort"]>,
      i: number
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
                    return yield* E.fail(
                      fail(`Z3 returned non-integer for x${i}`)
                    );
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
    const use = (session: Z3Session<Err>) =>
      E.gen(function* () {
        const { Z3_lbool } = session.runtime;
        const { api, ctx, opt } = session;
        if (opt === undefined)
          return yield* E.fail(fail("Z3 optimize missing"));
        const { Z3 } = api;
        yield* E.acquireUseRelease(
          syncSession(session, fail, () => {
            const params = Z3.mk_params(ctx);
            Z3.params_inc_ref(ctx, params);
            return params;
          }),
          (params) =>
            syncSession(session, fail, () => {
              Z3.params_set_uint(
                ctx,
                params,
                Z3.mk_string_symbol(ctx, "timeout"),
                timeoutMs > 0 ? timeoutMs : 4000
              );
              Z3.optimize_set_params(ctx, opt, params);
            }),
          (params) =>
            releaseRef(session, fail, () => Z3.params_dec_ref(ctx, params))
        );
        if (session.cleanupError !== undefined)
          return yield* E.fail(session.cleanupError);
        yield* syncSession(session, fail, () =>
          Z3.optimize_from_string(ctx, opt, smt)
        );
        yield* checkZ3Error(Z3, session, fail);
        const status = yield* E.tryPromise({
          try: () => {
            session.checkInFlight = true;
            return Z3.optimize_check(ctx, opt, []);
          },
          catch: (e) => {
            session.poisoned = true;
            return fail(e);
          },
        }).pipe(
          E.tap(() =>
            E.sync(() => {
              session.checkInFlight = false;
            })
          )
        );
        yield* checkZ3Error(Z3, session, fail);
        if (S.is(S.Literal(-1))(status)) return null;
        if (status !== Z3_lbool.Z3_L_TRUE)
          return yield* E.fail(fail("Z3 unknown"));
        return yield* E.acquireUseRelease(
          E.gen(function* () {
            const model = yield* syncSession(session, fail, () =>
              Z3.optimize_get_model(ctx, opt)
            );
            yield* checkZ3Error(Z3, session, fail);
            yield* syncSession(session, fail, () =>
              Z3.model_inc_ref(ctx, model)
            );
            return model;
          }),
          (model) =>
            E.acquireUseRelease(
              syncSession(session, fail, () => {
                const sort = Z3.mk_int_sort(ctx);
                const ast = Z3.sort_to_ast(ctx, sort);
                Z3.inc_ref(ctx, ast);
                return { sort, ast };
              }),
              (intSort) =>
                E.gen(function* () {
                  yield* checkZ3Error(Z3, session, fail);
                  return yield* E.forEach(
                    A.makeBy(count, (i) => i),
                    (i) => evalIndex(session, model, intSort.sort, i),
                    { concurrency: 1 }
                  );
                }),
              (intSort) =>
                releaseRef(session, fail, () => Z3.dec_ref(ctx, intSort.ast))
            ),
          (model) =>
            releaseRef(session, fail, () => Z3.model_dec_ref(ctx, model))
        );
      });
    const release = (session: Z3Session<Err>) =>
      E.gen(function* () {
        if (session.checkInFlight || isSessionPoisoned(session)) {
          yield* resetZ3(activePool, session.api);
          return;
        }
        const { Z3 } = session.api;
        const { opt } = session;
        if (opt !== undefined) {
          session.opt = undefined;
          yield* releaseRef(session, fail, () =>
            Z3.optimize_dec_ref(session.ctx, opt)
          );
        }
        if (!isSessionPoisoned(session) && session.ctxLive) {
          yield* checkZ3Error(Z3, session, fail, true).pipe(
            E.matchEffect({
              onFailure: (e) =>
                E.sync(() => {
                  recordCleanupError(session, e);
                }),
              onSuccess: () => E.void,
            })
          );
        }
        if (isSessionPoisoned(session)) {
          yield* resetZ3(activePool, session.api);
          return;
        }
        if (session.ctxLive) {
          session.ctxLive = false;
          yield* syncSession(session, fail, () =>
            Z3.del_context(session.ctx)
          ).pipe(
            E.matchEffect({
              onFailure: (e) =>
                E.sync(() => {
                  recordCleanupError(session, e);
                }).pipe(E.andThen(resetZ3(activePool, session.api))),
              onSuccess: () => E.void,
            })
          );
        }
      });
    return activePool.sem.withPermit(
      E.acquireUseRelease(acquire, use, release).pipe(
        E.tap(() =>
          E.suspend(() =>
            captured.session?.cleanupError !== undefined
              ? E.fail(captured.session.cleanupError)
              : E.void
          )
        )
      )
    );
  };
};
const runZ3 = makeZ3Runner(loadDefaultZ3);
const solve = E.fnUntraced(function* (
  constraints: string,
  count: number,
  ex: S.Json,
  timeoutMs: number,
  spec: string = ""
) {
  const decls = A.join(
    A.makeBy(count, (i) => `(declare-const x${i} Int)`),
    "\n"
  );
  const fail = (e: unknown) =>
    err(
      "obstruction",
      `formal obstruction at ${C.canonicalJson(ex)}: ${causeMsg(e)}`
    );
  const raw = yield* runZ3(`${decls}\n${constraints}`, count, timeoutMs, fail);
  const vec = S.Array(S.Int).check(S.isBetweenLength(count, count));
  const values = yield* S.decodeEffect(S.NullOr(vec))(raw).pipe(
    E.mapError(fail)
  );
  if (spec !== "") {
    const { runSpockCheck } = yield* E.tryPromise({
      try: async () => {
        Runtime.resolveRuntime("@milkenjoyer/formal")(
          "@milkenjoyer/formal/spock"
        );
        const adapter = await import("@milkenjoyer/formal/spock");
        if (typeof adapter.runSpockCheck !== "function")
          throw Runtime.failure("@milkenjoyer/formal")("invalid spock exports");
        return adapter;
      },
      catch: (cause) => fail(Runtime.failure("@milkenjoyer/formal")(cause)),
    });
    const result = yield* runSpockCheck({
      spec,
      workers: 1,
      noCache: true,
      timeoutSeconds: 4,
    }).pipe(E.mapError(fail));
    if (result.status !== "ok" && result.status !== "invariant")
      return yield* fail(
        result._tag === "Error" ? result.message : result.status
      );
    if (
      (values?.[0] ?? -1) !==
      (result.status === "ok" ? -1 : result.trace.length - 1)
    )
      return yield* fail("Spock and Z3 disagree");
  }
  return values;
});

const Key = C.WellFormedString.check(S.makeFilter((k) => !(k in {})));
const Field = S.Union([W.Interval, S.NonEmptyArray(C.WellFormedText)]);
const Shape = S.Record(Key, Field).check(S.isBetweenProperties(1, 32));
const Mig = S.Struct({
  kind: S.Literal("migration"),
  seamId: C.WellFormedString,
  base: Shape,
  head: Shape,
  invariant: S.optionalKey(S.Record(Key, W.Interval)),
  offset: S.optionalKey(S.Record(Key, S.Int)),
});
const Input = S.Union([Mig, W.Aggregate, W.KeyedIsolation, W.LatchedProperty]);
const toSchema = (fs: typeof Shape.Type) =>
  S.Struct(
    D.map(fs, (f) =>
      "min" in f
        ? S.Int.check(S.isBetween({ minimum: f.min, maximum: f.max }))
        : S.Literals(f)
    )
  );
const and = (ts: ReadonlyArray<string>) => `(and true ${A.join(ts, " ")})`;

const runMig = E.fnUntraced(function* (m: typeof Mig.Type) {
  const { base, head, invariant = {}, offset = {} } = m;
  const keys = A.sort(D.keys(base), Ord.String);
  const labels = A.sort(
    A.dedupe(
      A.flatMap([...D.values(base), ...D.values(head)], (f) =>
        "min" in f ? [] : f
      )
    ),
    Ord.String
  );
  const tag = 1_000_000_001;
  const v = (k: string) => `x${keys.indexOf(k) + 1}`;
  const minVal = D.map(base, (f) =>
    "min" in f
      ? Num.clamp(0, { minimum: f.min, maximum: f.max })
      : A.sort(f, Ord.String)[0]
  );
  const unsup = A.findFirst(
    [...D.keys(offset), ...D.keys(invariant)],
    (k) => !base[k] || !("min" in base[k])
  );
  if (unsup._tag === "Some")
    return yield* err(
      "unsupported",
      `unsupported arithmetic field ${unsup.value} at ${C.canonicalJson(minVal)}`
    );
  const sh = (k: string) => `(+ ${v(k)} ${offset[k] ?? 0})`;
  const acc = (fs: typeof Shape.Type, term = v) =>
    and(
      A.map(D.toEntries(fs), ([k, f]) => {
        const x = term(k);
        return "min" in f
          ? `(<= ${f.min} ${x} ${f.max})`
          : `(or ${A.join(
              A.map(f, (val) => `(= ${x} ${tag + labels.indexOf(val)})`),
              " "
            )})`;
      })
    );
  const same =
    keys.length === D.keys(head).length && A.every(keys, (k) => D.has(head, k));
  const safe = same
    ? and([
        acc(head, sh),
        acc(invariant, sh),
        ...A.map(D.keys(offset), (k) => `(= ${sh(k)} ${v(k)})`),
      ])
    : "false";
  const widened = same ? `(and ${acc(head)} (not ${acc(base)}))` : "false";
  const min = A.join(
    A.map(keys, (k) => `(minimize (abs ${v(k)}))(minimize ${v(k)})`),
    " "
  );
  const spec = {
    seamId: m.seamId,
    v1: toSchema(base),
    v2: toSchema(head),
    migrate: (s: Readonly<Record<string, number | string>>) =>
      D.map(s, (val, k) =>
        typeof val === "number" ? val + (offset[k] ?? 0) : val
      ),
    invariant: S.is(toSchema(invariant)),
  };
  const timeoutMs = yield* getTimeout;
  const hit = yield* W.checkMigration(spec);
  const vals = yield* solve(
    `(assert (or (and (= x0 0) ${acc(base)} (not ${safe})) (and (= x0 1) ${widened}))) (minimize x0) ${min}`,
    keys.length + 1,
    hit ?? minVal,
    timeoutMs
  );
  if (vals === null) {
    if (hit)
      return yield* err("replay-mismatch", `Z3 missed ${C.canonicalJson(hit)}`);
    return undefined;
  }
  const input = D.fromEntries(
    A.map(keys, (k, i) => {
      const n = vals[i + 1] ?? 0;
      return [k, labels[n - tag] ?? n] as const;
    })
  );
  return (
    W.inspectMigration(spec)(input) ??
    (yield* err(
      "replay-mismatch",
      `Z3 replay failed at ${C.canonicalJson(input)}`
    ))
  );
});

const runAgg = E.fnUntraced(function* (m: typeof W.Aggregate.Type) {
  const { initial, depth, head, base } = m;
  const edges = head.transitions;
  const lo = Math.max(base.invariant.min, head.invariant.min);
  const hi = Math.min(base.invariant.max, head.invariant.max);
  const steps = A.map(A.range(1, depth), (i) => {
    const cs = A.map(
      edges,
      (e) => `(and (= x${i} ${e.from}) (= x${i + 1} ${e.to}))`
    );
    return `(assert (ite (<= ${i} x0) (or false ${A.join(cs, " ")}) (= x${i} x${i + 1})))`;
  });
  const q = `(assert (= x1 ${initial}))(assert (<= 0 x0 ${depth})) ${depth === 0 ? "" : A.join(steps, "\n")} (assert (not (<= ${lo} x${depth + 1} ${hi})))(minimize x0)`;
  const acts = A.join(
    A.map(edges, (e) => `self.move(${e.from},${e.to}),`),
    " "
  );
  const src = `struct State { n: Int, d: Int, }\nimpl State {\n  action init() -> State { State { n: ${initial}, d: 0, } }\n  action move(self, a: Int, b: Int) -> State {\n    require(self.n == a && self.d < ${depth});\n    State { n: b, d: self.d + 1, }\n  }\n  action next(self) -> State { any { ${acts} self.move(self.n,self.n), } }\n  fn valid(self) -> Bool { self.n >= ${lo} && self.n <= ${hi} }\n}\nmodel drift { init = State::init; next = State::next; invariants = [State::valid]; deadlock = false; }`;
  const fs = yield* FileSystem;
  const dir = yield* fs.makeTempDirectoryScoped();
  const file = join(dir, "drift.spock");
  yield* fs.writeFileString(file, src);
  const timeoutMs = yield* getTimeout;
  const hit = W.traceDrift(m);
  const vals = yield* solve(q, depth + 2, hit ?? initial, timeoutMs, file);
  let exp = -1;
  if (hit && hit.property !== "invariant-domain")
    exp = hit.kind === "trace" ? hit.events.length : 0;
  if ((vals?.[0] ?? -1) !== exp)
    return yield* err(
      "replay-mismatch",
      `trace replay disagrees at ${C.canonicalJson(hit ?? initial)}`
    );
  return hit;
});

const dig = (v: S.Json) => C.sha256Digest(W.canonicalJsonSignedZero(v));
const mkV = (v: C.GateVerdictInput) => E.fromResult(C.makeGateVerdict(v));
const Int = S.Int.check(
  S.isBetween({ minimum: -1_000_000_000, maximum: 1_000_000_000 })
);
const Tr = S.Struct({ from: Int, to: Int, event: S.optionalKey(S.Json) });
const fixTr = (t: typeof Tr.Type) => ({
  from: t.from,
  to: t.to,
  event: t.event ?? "negative-control",
});
const MigPatch = S.Struct({
  kind: S.optionalKey(S.Literal("migration")),
  seamId: S.optionalKey(C.WellFormedString),
  base: S.optionalKey(Shape),
  head: S.optionalKey(Shape),
  invariant: S.optionalKey(S.Record(Key, W.Interval)),
  offset: S.optionalKey(S.Record(Key, S.Int)),
});
const MacPatch = S.Struct({
  invariant: S.optionalKey(W.Interval),
  transitions: S.optionalKey(S.Array(Tr).check(S.isMaxLength(128))),
});
const AggCtrl = S.Struct({
  kind: S.optionalKey(S.Literal("aggregate")),
  seamId: S.optionalKey(C.WellFormedString),
  initial: S.optionalKey(Int),
  depth: S.optionalKey(S.Int.check(S.isBetween({ minimum: 0, maximum: 32 }))),
  base: S.optionalKey(MacPatch),
  head: S.optionalKey(MacPatch),
  transition: S.optionalKey(Tr),
});
const KeyedCtrl = S.Struct({
  kind: S.optionalKey(S.Literal("keyed-isolation")),
  seamId: S.optionalKey(C.WellFormedString),
  keyMapPath: S.optionalKey(W.SafeDotPath),
  targetKeyPath: S.optionalKey(W.SafeDotPath),
  initialState: S.optionalKey(S.Json),
  steps: S.optionalKey(
    S.NonEmptyArray(W.KeyedIsolationStep).check(S.isMaxLength(256))
  ),
  step: S.optionalKey(W.KeyedIsolationStep),
});
const LatchedCtrl = S.Struct({
  kind: S.optionalKey(S.Literal("latched-property")),
  seamId: S.optionalKey(C.WellFormedString),
  predicate: S.optionalKey(W.StatePredicate),
  projection: S.optionalKey(W.StateProjection),
  resetEvent: S.optionalKey(W.EventMatcher),
  initialState: S.optionalKey(S.Json),
  steps: S.optionalKey(
    S.NonEmptyArray(W.LatchedPropertyStep).check(S.isMaxLength(256))
  ),
  step: S.optionalKey(W.LatchedPropertyStep),
});
const hasTopProtoKey = (raw: unknown): boolean =>
  isRec(raw) &&
  A.some(
    Object.getOwnPropertyNames(raw),
    (k) => k === "__proto__" || k === "constructor" || k === "prototype"
  );
const negCtrl = E.fnUntraced(function* (
  primary: typeof Input.Type,
  raw: unknown
) {
  if (W.hasForbiddenProtoKey(raw))
    return yield* err("config", "prototype-polluting key in negativeControl");
  if (primary.kind === "migration") {
    const c = yield* S.decodeUnknownEffect(MigPatch)(raw, STRICT);
    const inv = c.invariant ?? primary.invariant;
    const off = c.offset ?? primary.offset;
    return yield* S.decodeEffect(Mig)(
      {
        kind: "migration",
        seamId: c.seamId ?? primary.seamId,
        base: c.base ?? primary.base,
        head: c.head ?? primary.head,
        ...(inv === undefined ? {} : { invariant: inv }),
        ...(off === undefined ? {} : { offset: off }),
      },
      STRICT
    );
  }
  if (primary.kind === "keyed-isolation") {
    const c = yield* S.decodeUnknownEffect(KeyedCtrl)(raw, STRICT);
    const keyMapPath = c.keyMapPath ?? primary.keyMapPath;
    const targetKeyPath = c.targetKeyPath ?? primary.targetKeyPath;
    const baseSteps = c.steps ?? primary.steps;
    const steps = c.step === undefined ? baseSteps : [...baseSteps, c.step];
    const [first, ...rest] = steps;
    return yield* S.decodeEffect(W.KeyedIsolation)(
      {
        kind: "keyed-isolation",
        seamId: c.seamId ?? primary.seamId,
        ...(keyMapPath === undefined ? {} : { keyMapPath }),
        ...(targetKeyPath === undefined ? {} : { targetKeyPath }),
        initialState:
          c.initialState === undefined ? primary.initialState : c.initialState,
        steps: [first, ...rest],
      },
      STRICT
    );
  }
  if (primary.kind === "latched-property") {
    const c = yield* S.decodeUnknownEffect(LatchedCtrl)(raw, STRICT);
    const resetEvent = c.resetEvent ?? primary.resetEvent;
    const baseSteps = c.steps ?? primary.steps;
    const steps = c.step === undefined ? baseSteps : [...baseSteps, c.step];
    const [first, ...rest] = steps;
    return yield* S.decodeEffect(W.LatchedProperty)(
      {
        kind: "latched-property",
        seamId: c.seamId ?? primary.seamId,
        predicate: c.predicate ?? primary.predicate,
        projection: c.projection ?? primary.projection,
        ...(resetEvent === undefined ? {} : { resetEvent }),
        initialState:
          c.initialState === undefined ? primary.initialState : c.initialState,
        steps: [first, ...rest],
      },
      STRICT
    );
  }
  const c = yield* S.decodeUnknownEffect(S.Union([AggCtrl, Tr]))(raw, STRICT);
  if ("from" in c)
    return yield* S.decodeEffect(W.Aggregate)(
      {
        ...primary,
        head: {
          ...primary.head,
          transitions: [...primary.head.transitions, fixTr(c)],
        },
      },
      STRICT
    );
  const merge = (
    b: typeof primary.base,
    p: typeof MacPatch.Type | undefined
  ) => ({
    invariant: p?.invariant ?? b.invariant,
    transitions: A.map(p?.transitions ?? b.transitions, fixTr),
  });
  const h = merge(primary.head, c.head);
  return yield* S.decodeEffect(W.Aggregate)(
    {
      kind: "aggregate",
      seamId: c.seamId ?? primary.seamId,
      initial: c.initial ?? primary.initial,
      depth: c.depth ?? primary.depth,
      base: merge(primary.base, c.base),
      head:
        c.transition === undefined
          ? h
          : { ...h, transitions: [...h.transitions, fixTr(c.transition)] },
    },
    STRICT
  );
});
const specDigestPayload = (
  m: typeof Input.Type,
  side: "base" | "head"
): S.Json => {
  if (m.kind === "aggregate") return m[side].invariant;
  if (m.kind === "migration")
    return [
      D.map(m[side], (f) => ("min" in f ? f : A.sort(A.dedupe(f), Ord.String))),
      m.invariant ?? {},
    ];
  if (m.kind === "keyed-isolation")
    return {
      keyMapPath: m.keyMapPath ?? null,
      targetKeyPath: m.targetKeyPath ?? null,
    };
  return {
    predicate: m.predicate,
    projection:
      m.projection.kind === "paths"
        ? {
            kind: "paths",
            paths: A.sort(A.dedupe(m.projection.paths), Ord.String),
          }
        : m.projection,
    resetEvent: m.resetEvent ?? null,
  };
};
const evalOne = E.fnUntraced(function* (m: typeof Input.Type) {
  let hit: C.WitnessEnvelope | undefined;
  let rung: (typeof C.ASSURANCE_RUNGS)[number] = "SMT-Bounded";
  if (m.kind === "aggregate") hit = yield* runAgg(m);
  else if (m.kind === "migration") hit = yield* runMig(m);
  else if (m.kind === "keyed-isolation") {
    hit = W.checkKeyedIsolation(m);
    rung = "Differential";
  } else {
    hit = W.checkLatchedProperty(m);
    rung = "Differential";
  }
  const solid = (side: "base" | "head") =>
    C.solidSpecHash({
      moduleName: m.seamId,
      specSources: [
        {
          path: m.kind,
          digest: dig(specDigestPayload(m, side)),
        },
      ],
      theorems: [],
    });
  const pair = {
    baseSolidSpecHash: solid("base"),
    headSolidSpecHash: solid("head"),
  };
  if (m.kind === "latched-property" && hit?.property === "vacuous-latch-check")
    return yield* mkV({
      verdict: "VACUOUS_CHECK",
      reason: `latched-property check was vacuous for ${m.seamId}`,
    });
  if (pair.baseSolidSpecHash !== pair.headSolidSpecHash)
    return hit
      ? yield* mkV({ verdict: "BOUNDARY_CHANGE", ...pair, witnesses: [hit] })
      : yield* err("missing-witness", "boundary change without witness");
  return hit
    ? yield* mkV({ verdict: "IMPL_VIOLATION", ...pair, counterexample: hit })
    : yield* mkV({
        verdict: "PASS_SEALED",
        ...pair,
        manifestDigest: dig(m),
        rung,
        requiredRung: rung,
      });
});
const evalAll = E.fnUntraced(function* (raw: unknown) {
  if (hasTopProtoKey(raw))
    return yield* err("config", "prototype-polluting key in input");
  const ctrl =
    isRec(raw) && D.has(raw, "negativeControl")
      ? raw["negativeControl"]
      : undefined;
  const m = yield* S.decodeUnknownEffect(Input)(
    isRec(raw) ? D.remove(raw, "negativeControl") : raw,
    STRICT
  );
  if (ctrl === undefined) return yield* evalOne(m);
  const target = yield* negCtrl(m, ctrl);
  const cv = yield* evalOne(target);
  if (cv.verdict === "PASS_SEALED")
    return yield* mkV({
      verdict: "VACUOUS_CHECK",
      reason: `negative control unexpectedly passed for ${m.seamId}`,
    });
  if (m.kind === "keyed-isolation") {
    if (
      cv.verdict !== "IMPL_VIOLATION" ||
      cv.counterexample.property !== "keyed-isolation-violation"
    )
      return yield* err(
        "config",
        `invalid negativeControl for ${m.seamId}: expected keyed-isolation-violation, got ${
          cv.verdict === "IMPL_VIOLATION"
            ? cv.counterexample.property
            : cv.verdict
        }`
      );
  } else if (m.kind === "latched-property") {
    const prop =
      cv.verdict === "IMPL_VIOLATION" ? cv.counterexample.property : undefined;
    if (
      prop !== "latched-projection-drift" &&
      prop !== "unlatched-without-reset"
    )
      return yield* err(
        "config",
        `invalid negativeControl for ${m.seamId}: expected latched-projection-drift or unlatched-without-reset, got ${prop ?? cv.verdict}`
      );
  }
  return yield* evalOne(m);
});
export const statefulDrift = (input: unknown) =>
  E.scoped(evalAll(input)).pipe(
    E.catchCause((c) =>
      E.succeed(
        C.decideGate({
          infraError: Cause.pretty(c),
          baseSolidSpecHash: dig(null),
          requiredRung: "SMT-Bounded",
        })
      )
    )
  );
