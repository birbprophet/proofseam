import * as C from "@proofseam/core/contract";
import * as W from "@proofseam/core/witness/stateful-drift";
import * as A from "effect/Array";
import * as Cause from "effect/Cause";
import * as E from "effect/Effect";
import * as Ord from "effect/Order";
import * as D from "effect/Record";
import * as S from "effect/Schema";
import * as Semaphore from "effect/Semaphore";
import type { Z3LowLevel } from "z3-solver";

import { isRec, STRICT } from "./cli-shared.ts";
import * as Runtime from "./runtime.ts";
import {
  AggCtrl,
  dig,
  driftModelOps,
  fixTr,
  hasTopProtoKey,
  Input,
  KeyedCtrl,
  LatchedCtrl,
  type MacPatch,
  Mig,
  MigPatch,
  mkV,
  Tr,
} from "./stateful-drift-models.ts";
import {
  type CapturedSession,
  loadDefaultZ3,
  z3Ops,
  type Z3Pool,
  type Z3Session,
} from "./stateful-drift-z3.ts";

const {
  checkZ3Error,
  dropCtxAndReset,
  err,
  evalIndex,
  getZ3,
  isSessionPoisoned,
  resetZ3,
  syncSession,
} = z3Ops;

const recordCleanupError = <E>(session: Z3Session<E>, error: E): void => {
  session.poisoned = true;
  session.cleanupError ??= error;
};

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
        try: () => Runtime.loadSolver(),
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
                    (i) =>
                      evalIndex(
                        session,
                        model,
                        intSort.sort,
                        i,
                        fail,
                        releaseRef
                      ),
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

const evalOne = E.fnUntraced(function* (m: typeof Input.Type, cwd?: string) {
  let hit: C.WitnessEnvelope | undefined;
  let rung: (typeof C.ASSURANCE_RUNGS)[number] = "SMT-Bounded";
  if (m.kind === "aggregate") hit = yield* driftModelOps.runAgg(runZ3, m, cwd);
  else if (m.kind === "migration") hit = yield* driftModelOps.runMig(runZ3, m);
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

const evalAll = E.fnUntraced(function* (raw: unknown, cwd?: string) {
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
  if (ctrl === undefined) return yield* evalOne(m, cwd);
  const target = yield* negCtrl(m, ctrl);
  const cv = yield* evalOne(target, cwd);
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
  return yield* evalOne(m, cwd);
});

export const statefulDriftIn = (opts: {
  readonly input: unknown;
  readonly cwd?: string | undefined;
}) =>
  E.scoped(evalAll(opts.input, opts.cwd)).pipe(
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

export const statefulDrift = (input: unknown) => statefulDriftIn({ input });
