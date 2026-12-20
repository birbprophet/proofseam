import {
  NodeChildProcessSpawner,
  NodeFileSystem,
  NodePath,
} from "@effect/platform-node";
import * as C from "@proofseam/contract";
import * as Arr from "effect/Array";
import * as Clock from "effect/Clock";
import * as E from "effect/Effect";
import * as Exit from "effect/Exit";
import * as Layer from "effect/Layer";
import * as O from "effect/Option";
import { ChildProcess, ChildProcessSpawner } from "effect/process";
import * as Queue from "effect/Queue";
import * as Ref from "effect/Ref";
import * as R from "effect/Result";
import * as S from "effect/Schema";
import * as Scope from "effect/Scope";
import * as Sem from "effect/Semaphore";
import * as Stream from "effect/Stream";

export type WorkerHandle = {
  readonly send: (
    req: C.WorkerRequest,
    timeoutMs?: number
  ) => E.Effect<C.WorkerReply>;
  readonly restart: E.Effect<void>;
  readonly withTarget?: (
    from: string,
    to: string
  ) => E.Effect<WorkerHandle | undefined, never, Scope.Scope>;
};

const SPAWNER_LAYER = NodeChildProcessSpawner.layer.pipe(
  Layer.provide(Layer.mergeAll(NodeFileSystem.layer, NodePath.layer))
);
const SPAWNER_CONTEXT = E.runSync(
  Layer.buildWithScope(SPAWNER_LAYER, Scope.makeUnsafe())
);
const LIVE_CLOCK = Clock.Clock.defaultValue();
const encoder = new TextEncoder();
const enc = S.encodeSync(S.fromJsonString(C.WorkerRequest));
const dec = S.decodeUnknownResult(S.fromJsonString(C.WorkerReply));

interface ActiveWorker {
  readonly scope: Scope.Closeable;
  readonly handle: ChildProcessSpawner.ChildProcessHandle;
  readonly lines: Queue.Queue<string | null>;
  readonly closed: Ref.Ref<boolean>;
}

const spawnWorker = (
  spawner: ChildProcessSpawner.ChildProcessSpawner["Service"],
  cmd: string,
  args: ReadonlyArray<string>,
  cwd: string | undefined
): E.Effect<ActiveWorker | undefined> =>
  E.gen(function* () {
    const procScope = yield* Scope.make();
    const command = ChildProcess.make(cmd, [...args], {
      ...(cwd === undefined ? {} : { cwd }),
      detached: process.platform !== "win32",
      windowsHide: true,
      killSignal: "SIGKILL",
      forceKillAfter: "100 millis",
      stdin: { stream: "pipe", endOnDone: false },
      stdout: "pipe",
      stderr: "pipe",
    });
    const spawned = yield* E.exit(
      spawner.spawn(command).pipe(Scope.provide(procScope))
    );
    if (Exit.isFailure(spawned)) {
      yield* Scope.close(procScope, Exit.void);
      return undefined;
    }
    const handle = spawned.value;
    const lines = yield* Queue.unbounded<string | null>();
    const closed = yield* Ref.make(false);
    yield* Stream.runDrain(handle.stderr).pipe(
      E.catch(() => E.void),
      E.forkIn(procScope)
    );
    yield* handle.stdout.pipe(
      Stream.decodeText(),
      Stream.splitLines,
      Stream.runForEach((line) => Queue.offer(lines, line)),
      E.catch(() => E.void),
      E.ensuring(Queue.offer(lines, null)),
      E.forkIn(procScope)
    );
    yield* handle.exitStatus.pipe(
      E.asVoid,
      E.catch(() => E.void),
      E.ensuring(
        Ref.set(closed, true).pipe(E.andThen(Queue.offer(lines, null)))
      ),
      E.forkIn(procScope)
    );
    return { scope: procScope, handle, lines, closed };
  });

const stopWorker = (p: ActiveWorker | undefined): E.Effect<void> =>
  p === undefined ? E.void : Scope.close(p.scope, Exit.void);

const askWorker = (
  p: ActiveWorker,
  req: C.WorkerRequest,
  ms: number
): E.Effect<O.Option<string | null>> =>
  E.gen(function* () {
    if (yield* Ref.get(p.closed)) return O.some(null);
    const bytes = encoder.encode(`${enc(req)}\n`);
    const wrote = yield* Stream.make(bytes).pipe(
      Stream.run(p.handle.stdin),
      E.as(true),
      E.orElseSucceed(() => false)
    );
    if (!wrote) return O.some(null);
    return yield* Queue.take(p.lines).pipe(
      E.timeoutOption(ms),
      E.provideService(Clock.Clock, LIVE_CLOCK)
    );
  });

export const acquireWorkerProcess = (cfg: {
  readonly command: string;
  readonly args: ReadonlyArray<string>;
  readonly cwd?: string;
  readonly timeoutMs?: number;
}): E.Effect<WorkerHandle, never, Scope.Scope> =>
  E.gen(function* () {
    const spawner = yield* ChildProcessSpawner.ChildProcessSpawner;
    const sem = yield* Sem.make(1);
    const ms = cfg.timeoutMs ?? 5_000;
    let cur: ActiveWorker | undefined;
    const stopCur = (): E.Effect<void> =>
      E.suspend(() => {
        const p = cur;
        cur = undefined;
        return stopWorker(p);
      });
    const boot = (): E.Effect<ActiveWorker | undefined> =>
      E.gen(function* () {
        const p = yield* spawnWorker(spawner, cfg.command, cfg.args, cfg.cwd);
        cur = p;
        return p;
      });
    yield* E.acquireRelease(boot(), () => stopCur());
    const send = (req: C.WorkerRequest, timeoutMs = ms) =>
      sem.withPermits(1)(
        E.gen(function* () {
          let p = cur;
          if (p === undefined || (yield* Ref.get(p.closed))) {
            yield* stopCur();
            p = yield* boot();
          }
          if (p === undefined) {
            return {
              _tag: "err",
              code: "protocol_error",
              message: "protocol",
            } as const;
          }
          const raw = yield* askWorker(p, req, timeoutMs).pipe(
            E.onInterrupt(() => stopCur())
          );
          const a =
            O.isSome(raw) && raw.value !== null
              ? dec(raw.value, { onExcessProperty: "error" })
              : undefined;
          if (a !== undefined && R.isSuccess(a)) return a.success;
          yield* stopCur();
          const message = O.isNone(raw)
            ? `timeout ${String(timeoutMs)}ms`
            : "protocol";
          return { _tag: "err", code: "protocol_error", message } as const;
        })
      );
    const restart = sem.withPermits(1)(
      E.gen(function* () {
        yield* stopCur();
        yield* boot();
      })
    );
    const withTarget = (from: string, to: string) =>
      Arr.contains(cfg.args, from)
        ? acquireWorkerProcess({
            ...cfg,
            args: Arr.map(cfg.args, (arg) => (arg === from ? to : arg)),
          })
        : E.undefined;
    return { send, restart, withTarget };
  }).pipe(E.provideContext(SPAWNER_CONTEXT));
