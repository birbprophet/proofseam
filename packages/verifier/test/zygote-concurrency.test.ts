import { assert, describe, it } from "@effect/vitest";
import {
  exploreAsyncInterleavings,
  formatInterleavingTrace,
  type InterleavingScheduler,
} from "@milkenjoyer/formal";
import * as Cause from "effect/Cause";
import * as Deferred from "effect/Deferred";
import * as Effect from "effect/Effect";
import * as Exit from "effect/Exit";
import * as CPS from "effect/process/ChildProcessSpawner";
import * as Queue from "effect/Queue";
import * as Ref from "effect/Ref";
import * as Schema from "effect/Schema";
import * as Scope from "effect/Scope";
import * as Sink from "effect/Sink";
import * as Stream from "effect/Stream";
import * as Str from "effect/String";

const entries = import.meta.glob<typeof import("../src/zygote-pool.ts")>(
  "../src/zygote-pool.ts",
  { eager: true }
);
const entry = entries["../src/zygote-pool.ts"];
if (!entry) throw new Error("Missing standalone Zygote worker module");
const { makeZygotePool } = entry;

const VALID_CODE = "theorem ok : 1 + 1 = 2 := rfl";
const FAKE_PID_BASE = 999_000_000;
const FAKE_PARENT_BASE = 999_500_000;
const ENCODER = new TextEncoder();
const DECODER = new TextDecoder();
const decodeRequest = Schema.decodeUnknownSync(
  Schema.fromJsonString(Schema.Struct({ nonce: Schema.String }))
);

type WorkerFaultMode =
  | "ok"
  | "escape"
  | "malformed"
  | "crash"
  | "okThenCrash"
  | "hang";

interface WorkerRecord {
  readonly id: number;
  readonly pid: number;
  readonly requests: Array<string>;
  readonly active: Set<string>;
  maxConcurrent: number;
  retired: boolean;
  dispatchedAfterRetire: boolean;
  faulted: boolean;
  exited: boolean;
  wroteOkBeforeFault: boolean;
}

interface HarnessOptions {
  readonly sched: InterleavingScheduler;
  readonly workerModes?: ReadonlyArray<WorkerFaultMode>;
  readonly deferReply?: boolean;
  readonly deferCrash?: boolean;
  readonly deferBoot?: boolean;
  readonly deferBootIds?: ReadonlyArray<number>;
}

const deferInterruptible = (sched: InterleavingScheduler, label: string) =>
  Effect.tryPromise({
    try: () => sched.defer(label, { outcomes: ["resolve"] }),
    catch: () => undefined,
  }).pipe(Effect.result, Effect.asVoid);

const makeStubHandle = (
  worker: WorkerRecord,
  mode: WorkerFaultMode,
  opts: HarnessOptions
) =>
  Effect.gen(function* () {
    const workerScope = yield* Effect.scope;
    const stdout = yield* Queue.unbounded<Uint8Array, Cause.Done>();
    const exitDeferred = yield* Deferred.make<CPS.ExitStatus>();
    const runningRef = yield* Ref.make(true);
    let pendingLine = "";
    let ended = false;
    const endWorker = (status: CPS.ExitStatus) =>
      Effect.gen(function* () {
        if (ended) return;
        ended = true;
        worker.exited = true;
        yield* Ref.set(runningRef, false);
        yield* Deferred.succeed(exitDeferred, status);
        yield* Queue.end(stdout);
      });
    const emitLine = (line: string) =>
      Queue.offer(stdout, ENCODER.encode(`${line}\n`));
    const kill = () =>
      Effect.gen(function* () {
        worker.retired = true;
        yield* endWorker({ _tag: "Signaled", signal: "SIGKILL" });
      });
    yield* Effect.addFinalizer(() => kill());
    yield* emitLine('["ready","ok","4.36.0"]');
    const handleRequest = (nonce: string) =>
      Effect.gen(function* () {
        if (worker.retired) worker.dispatchedAfterRetire = true;
        worker.requests.push(nonce);
        worker.active.add(nonce);
        if (worker.active.size > worker.maxConcurrent) {
          worker.maxConcurrent = worker.active.size;
        }
        if (opts.deferReply === true) {
          yield* deferInterruptible(opts.sched, `w${String(worker.id)}:reply`);
        }
        if (worker.retired) {
          worker.active.delete(nonce);
          return;
        }
        if (mode === "hang") {
          return yield* Effect.ensuring(
            Effect.never,
            Effect.sync(() => {
              worker.active.delete(nonce);
            })
          );
        }
        if (mode === "ok") {
          yield* emitLine(JSON.stringify([nonce, "ok", "ok"]));
          worker.active.delete(nonce);
          return;
        }
        if (mode === "escape") {
          worker.faulted = true;
          yield* emitLine(JSON.stringify([nonce, "escapeDetected", "bad"]));
          worker.active.delete(nonce);
          return;
        }
        if (mode === "malformed") {
          worker.faulted = true;
          yield* emitLine("not-json");
          worker.active.delete(nonce);
          return;
        }
        if (mode === "crash") {
          worker.faulted = true;
          yield* endWorker({ _tag: "Signaled", signal: "SIGKILL" });
          worker.active.delete(nonce);
          return;
        }
        worker.wroteOkBeforeFault = true;
        yield* emitLine(JSON.stringify([nonce, "ok", "ok"]));
        if (opts.deferCrash === true) {
          yield* deferInterruptible(opts.sched, `w${String(worker.id)}:crash`);
        }
        worker.faulted = true;
        yield* endWorker({ _tag: "Signaled", signal: "SIGKILL" });
        worker.active.delete(nonce);
      });
    const stdin = Sink.forEach((chunk: Uint8Array) =>
      Effect.gen(function* () {
        pendingLine += DECODER.decode(chunk, { stream: true });
        for (;;) {
          const nl = Str.indexOf("\n")(pendingLine);
          if (nl._tag === "None") break;
          const line = Str.slice(0, nl.value)(pendingLine);
          pendingLine = Str.slice(nl.value + 1)(pendingLine);
          const parsed = decodeRequest(line);
          yield* Effect.forkIn(handleRequest(parsed.nonce), workerScope);
        }
      })
    );
    const fd4 = Stream.make(
      ENCODER.encode(JSON.stringify({ "child-pid": worker.pid }))
    );
    return CPS.makeHandle({
      pid: CPS.ProcessId(FAKE_PARENT_BASE + worker.id),
      exitCode: Effect.map(Deferred.await(exitDeferred), (s) =>
        CPS.ExitCode(s._tag === "Exited" ? s.code : 137)
      ),
      exitStatus: Deferred.await(exitDeferred),
      isRunning: Ref.get(runningRef),
      kill: () => kill(),
      stdin,
      stdout: Stream.fromQueue(stdout),
      stderr: Stream.empty,
      all: Stream.fromQueue(stdout),
      getInputFd: () => Sink.drain,
      getOutputFd: (fd) => (fd === 4 ? fd4 : Stream.empty),
      unref: Effect.succeed(Effect.void),
    });
  });

const makeProbeFailHandle = () =>
  CPS.makeHandle({
    pid: CPS.ProcessId(FAKE_PARENT_BASE),
    exitCode: Effect.succeed(CPS.ExitCode(1)),
    exitStatus: Effect.succeed({
      _tag: "Exited",
      code: CPS.ExitCode(1),
    }),
    isRunning: Effect.succeed(false),
    kill: () => Effect.void,
    stdin: Sink.drain,
    stdout: Stream.empty,
    stderr: Stream.empty,
    all: Stream.empty,
    getInputFd: () => Sink.drain,
    getOutputFd: () => Stream.empty,
    unref: Effect.succeed(Effect.void),
  });

const makeHarness = (opts: HarnessOptions) => {
  const workers: Array<WorkerRecord> = [];
  let nextId = 0;
  const spawner = CPS.make((command) =>
    Effect.gen(function* () {
      const isWorker =
        command._tag === "StandardCommand" &&
        command.options.additionalFds !== undefined;
      if (!isWorker) return makeProbeFailHandle();
      nextId += 1;
      const id = nextId;
      if (opts.deferBoot === true || opts.deferBootIds?.includes(id) === true) {
        yield* deferInterruptible(opts.sched, `w${String(id)}:boot`);
      }
      const mode = opts.workerModes?.[id - 1] ?? "ok";
      const worker: WorkerRecord = {
        id,
        pid: FAKE_PID_BASE + id,
        requests: [],
        active: new Set(),
        maxConcurrent: 0,
        retired: false,
        dispatchedAfterRetire: false,
        faulted: false,
        exited: false,
        wroteOkBeforeFault: false,
      };
      workers.push(worker);
      return yield* makeStubHandle(worker, mode, opts);
    })
  );
  return { spawner, workers };
};

const makeManagedScope = (sched: InterleavingScheduler) => {
  const scope = Scope.makeUnsafe();
  let closed = false;
  const close = () => {
    if (closed) return Effect.void;
    closed = true;
    return Scope.close(scope, Exit.void);
  };
  sched.onDispose(() => Effect.runPromise(close()));
  return { scope, close };
};

const assertPoolInvariants = (workers: ReadonlyArray<WorkerRecord>) => {
  for (const w of workers) {
    assert.isFalse(
      w.dispatchedAfterRetire,
      `worker ${String(w.id)} received dispatch after retirement`
    );
    assert.isAtMost(
      w.maxConcurrent,
      1,
      `worker ${String(w.id)} handled ${String(w.maxConcurrent)} concurrent requests`
    );
    assert.isTrue(
      w.retired && w.exited,
      `worker ${String(w.id)} leaked without clean retirement/exit`
    );
  }
};

describe("Zygote pool concurrency bug-hunt (exploreAsyncInterleavings)", () => {
  it("never double-dispatches, leaks jobs, or returns false-green under concurrent faults", async () => {
    const result = await exploreAsyncInterleavings({
      maxDepth: 8,
      maxRuns: 80,
      microtaskTicks: 12,
      idleTurns: 10,
      run: async (sched) => {
        const { spawner, workers } = makeHarness({
          sched,
          workerModes: ["escape", "malformed", "crash", "ok", "ok"],
          deferReply: true,
        });
        const { scope, close } = makeManagedScope(sched);
        const pool = await Effect.runPromise(
          makeZygotePool({ maxWorkers: 2, timeoutMs: 1000 }).pipe(
            Scope.provide(scope),
            Effect.provideService(CPS.ChildProcessSpawner, spawner)
          )
        );
        const results = await Effect.runPromise(
          Effect.all(
            [
              pool.run({ code: VALID_CODE }),
              pool.run({ code: VALID_CODE }),
              pool.run({ code: VALID_CODE }),
            ],
            { concurrency: 3 }
          )
        );
        const telemetry = await Effect.runPromise(pool.telemetry);
        await Effect.runPromise(close());
        assert.lengthOf(results, 3);
        assertPoolInvariants(workers);
        for (const r of results) {
          const w = workers[r.generation - 1];
          if (w?.faulted === true) {
            assert.notStrictEqual(
              r.status,
              "ok",
              `false-green verdict on faulted worker ${String(w.id)}`
            );
          }
        }
        assert.strictEqual(telemetry.poisonedWorkers, 3);
      },
    });
    assert.isTrue(
      result.ok,
      result.ok
        ? ""
        : `${result.error}\ntrace: ${formatInterleavingTrace(result.trace)}`
    );
    assert.isAbove(result.completed, 0);
  });

  it("never admits a false-green verdict when a worker crashes right after writing ok", async () => {
    const result = await exploreAsyncInterleavings({
      maxDepth: 4,
      maxRuns: 16,
      microtaskTicks: 20,
      idleTurns: 10,
      run: async (sched) => {
        const { spawner, workers } = makeHarness({
          sched,
          workerModes: ["okThenCrash", "ok"],
          deferCrash: true,
        });
        const { scope, close } = makeManagedScope(sched);
        const pool = await Effect.runPromise(
          makeZygotePool({ maxWorkers: 1, timeoutMs: 1000 }).pipe(
            Scope.provide(scope),
            Effect.provideService(CPS.ChildProcessSpawner, spawner)
          )
        );
        const r1 = await Effect.runPromise(pool.run({ code: VALID_CODE }));
        const r2 = await Effect.runPromise(pool.run({ code: VALID_CODE }));
        await Effect.runPromise(close());
        assertPoolInvariants(workers);
        const w1 = workers[0];
        assert.isDefined(w1);
        if (w1.faulted) {
          assert.notStrictEqual(
            r1.status,
            "ok",
            "false-green verdict returned from worker that crashed right after emitting ok"
          );
          assert.isAbove(r2.generation, r1.generation);
        }
      },
    });
    assert.isTrue(
      result.ok,
      result.ok
        ? ""
        : `${result.error}\ntrace: ${formatInterleavingTrace(result.trace)}`
    );
    assert.isAbove(result.completed, 0);
  });

  it("drains cleanly when pool shutdown races with in-flight respawn and clears telemetry PIDs", async () => {
    const result = await exploreAsyncInterleavings({
      maxDepth: 6,
      maxRuns: 24,
      microtaskTicks: 20,
      idleTurns: 10,
      run: async (sched) => {
        const { spawner, workers } = makeHarness({
          sched,
          workerModes: ["ok", "ok", "ok"],
          deferBootIds: [2],
          deferReply: true,
        });
        const { scope, close } = makeManagedScope(sched);
        const pool = await Effect.runPromise(
          makeZygotePool({ maxWorkers: 1, timeoutMs: 1000 }).pipe(
            Scope.provide(scope),
            Effect.provideService(CPS.ChildProcessSpawner, spawner)
          )
        );
        const [r1] = await Effect.runPromise(
          Effect.all(
            [
              pool.run({ code: VALID_CODE, imports: ["Std.Data.HashMap"] }),
              Effect.gen(function* () {
                yield* deferInterruptible(sched, "pool:shutdown");
                yield* close();
              }),
            ],
            { concurrency: 2 }
          )
        );
        const afterClose = await Effect.runPromise(
          pool.run({ code: VALID_CODE })
        );
        const tel = await Effect.runPromise(pool.telemetry);
        assert.strictEqual(afterClose.status, "crashed");
        assert.strictEqual(afterClose.generation, 0);
        assert.oneOf(r1.status, ["ok", "crashed", "timeout"]);
        assertPoolInvariants(workers);
        assert.lengthOf(
          tel.pids,
          0,
          "telemetry must not report live PIDs after pool shutdown"
        );
      },
    });
    assert.isTrue(
      result.ok,
      result.ok
        ? ""
        : `${result.error}\ntrace: ${formatInterleavingTrace(result.trace)}`
    );
    assert.isAbove(result.completed, 0);
  });

  it("regression: rejects a buffered ok frame when EOF/SIGKILL arrives before Queue.take drains it", async () => {
    const scope = Scope.makeUnsafe();
    const workers: Array<WorkerRecord> = [];
    let nextId = 0;
    const spawner = CPS.make((command) =>
      Effect.gen(function* () {
        const isWorker =
          command._tag === "StandardCommand" &&
          command.options.additionalFds !== undefined;
        if (!isWorker) return makeProbeFailHandle();
        nextId += 1;
        const id = nextId;
        const worker: WorkerRecord = {
          id,
          pid: FAKE_PID_BASE + id,
          requests: [],
          active: new Set(),
          maxConcurrent: 0,
          retired: false,
          dispatchedAfterRetire: false,
          faulted: false,
          exited: false,
          wroteOkBeforeFault: false,
        };
        workers.push(worker);
        const stdout = yield* Queue.unbounded<Uint8Array, Cause.Done>();
        const exitDeferred = yield* Deferred.make<CPS.ExitStatus>();
        const runningRef = yield* Ref.make(true);
        let ended = false;
        let pendingLine = "";
        const endWorker = (status: CPS.ExitStatus) =>
          Effect.gen(function* () {
            if (ended) return;
            ended = true;
            worker.exited = true;
            yield* Ref.set(runningRef, false);
            yield* Deferred.succeed(exitDeferred, status);
            yield* Queue.end(stdout);
          });
        const kill = () =>
          Effect.gen(function* () {
            worker.retired = true;
            yield* endWorker({ _tag: "Signaled", signal: "SIGKILL" });
          });
        yield* Effect.addFinalizer(() => kill());
        yield* Queue.offer(stdout, ENCODER.encode('["ready","ok","4.36.0"]\n'));
        const stdin = Sink.forEach((chunk: Uint8Array) =>
          Effect.gen(function* () {
            pendingLine += DECODER.decode(chunk, { stream: true });
            const nl = Str.indexOf("\n")(pendingLine);
            if (nl._tag === "None") return;
            const line = Str.slice(0, nl.value)(pendingLine);
            pendingLine = Str.slice(nl.value + 1)(pendingLine);
            const { nonce } = decodeRequest(line);
            if (worker.retired) worker.dispatchedAfterRetire = true;
            worker.requests.push(nonce);
            if (id === 1) {
              worker.wroteOkBeforeFault = true;
              worker.faulted = true;
              yield* Queue.offer(
                stdout,
                ENCODER.encode(`${JSON.stringify([nonce, "ok", "ok"])}\n`)
              );
              yield* endWorker({ _tag: "Signaled", signal: "SIGKILL" });
            } else {
              yield* Queue.offer(
                stdout,
                ENCODER.encode(`${JSON.stringify([nonce, "ok", "ok"])}\n`)
              );
            }
          })
        );
        return CPS.makeHandle({
          pid: CPS.ProcessId(FAKE_PARENT_BASE + id),
          exitCode: Effect.map(Deferred.await(exitDeferred), (s) =>
            CPS.ExitCode(s._tag === "Exited" ? s.code : 137)
          ),
          exitStatus: Deferred.await(exitDeferred),
          isRunning: Ref.get(runningRef),
          kill: () => kill(),
          stdin,
          stdout: Stream.fromQueue(stdout),
          stderr: Stream.empty,
          all: Stream.fromQueue(stdout),
          getInputFd: () => Sink.drain,
          getOutputFd: (fd) =>
            fd === 4
              ? Stream.make(
                  ENCODER.encode(JSON.stringify({ "child-pid": worker.pid }))
                )
              : Stream.empty,
          unref: Effect.succeed(Effect.void),
        });
      })
    );
    try {
      const pool = await Effect.runPromise(
        makeZygotePool({ maxWorkers: 1, timeoutMs: 1000 }).pipe(
          Scope.provide(scope),
          Effect.provideService(CPS.ChildProcessSpawner, spawner)
        )
      );
      const r1 = await Effect.runPromise(pool.run({ code: VALID_CODE }));
      const r2 = await Effect.runPromise(pool.run({ code: VALID_CODE }));
      const tel = await Effect.runPromise(pool.telemetry);
      assert.strictEqual(r1.status, "crashed");
      assert.strictEqual(r2.status, "ok");
      assert.isAbove(r2.generation, r1.generation);
      assert.strictEqual(tel.poisonedWorkers, 1);
      assert.strictEqual(tel.respawns, 1);
      assert.isTrue(workers[0]?.retired === true);
    } finally {
      await Effect.runPromise(Scope.close(scope, Exit.void));
    }
    assertPoolInvariants(workers);
  });

  it("retires a timed-out slot before dispatching the next job", async () => {
    const result = await exploreAsyncInterleavings({
      maxDepth: 4,
      maxRuns: 16,
      microtaskTicks: 12,
      idleTurns: 120,
      run: async (sched) => {
        const { spawner, workers } = makeHarness({
          sched,
          workerModes: ["hang", "ok"],
          deferBootIds: [2],
          deferReply: true,
        });
        const { scope, close } = makeManagedScope(sched);
        const pool = await Effect.runPromise(
          makeZygotePool({ maxWorkers: 1, timeoutMs: 1000 }).pipe(
            Scope.provide(scope),
            Effect.provideService(CPS.ChildProcessSpawner, spawner)
          )
        );
        const r1 = await Effect.runPromise(
          pool.run({ code: VALID_CODE, timeoutMs: 15 })
        );
        const r2 = await Effect.runPromise(
          pool.run({ code: VALID_CODE, timeoutMs: 1000 })
        );
        const tel = await Effect.runPromise(pool.telemetry);
        await Effect.runPromise(close());
        assertPoolInvariants(workers);
        assert.strictEqual(r1.status, "timeout");
        assert.isTrue(workers[0]?.retired === true);
        assert.strictEqual(r2.status, "ok");
        assert.isAbove(r2.generation, r1.generation);
        assert.strictEqual(tel.poisonedWorkers, 1);
        assert.strictEqual(tel.respawns, 1);
      },
    });
    assert.isTrue(
      result.ok,
      result.ok
        ? ""
        : `${result.error}\ntrace: ${formatInterleavingTrace(result.trace)}`
    );
    assert.isAbove(result.completed, 0);
  });

  it("fails closed without respawning while a retired worker has not exited", async () => {
    const scope = Scope.makeUnsafe();
    const workers: Array<WorkerRecord> = [];
    let allowExit = false;
    let releaseFirstExit: Effect.Effect<void> = Effect.void;
    let nextId = 0;
    const spawner = CPS.make((command) =>
      Effect.gen(function* () {
        const isWorker =
          command._tag === "StandardCommand" &&
          command.options.additionalFds !== undefined;
        if (!isWorker) return makeProbeFailHandle();
        nextId += 1;
        const id = nextId;
        const worker: WorkerRecord = {
          id,
          pid: FAKE_PID_BASE + id,
          requests: [],
          active: new Set(),
          maxConcurrent: 0,
          retired: false,
          dispatchedAfterRetire: false,
          faulted: false,
          exited: false,
          wroteOkBeforeFault: false,
        };
        workers.push(worker);
        const stdout = yield* Queue.unbounded<Uint8Array, Cause.Done>();
        const exitDeferred = yield* Deferred.make<CPS.ExitStatus>();
        const runningRef = yield* Ref.make(true);
        let ended = false;
        let unrefed = false;
        let pendingLine = "";
        const endWorker = (status: CPS.ExitStatus) =>
          Effect.gen(function* () {
            if (ended) return;
            ended = true;
            worker.exited = true;
            yield* Ref.set(runningRef, false);
            yield* Deferred.succeed(exitDeferred, status);
            yield* Queue.end(stdout);
          });
        const kill = () =>
          Effect.gen(function* () {
            worker.retired = true;
            if (id === 1 && !allowExit) {
              yield* Deferred.await(exitDeferred);
              return;
            }
            yield* endWorker({ _tag: "Signaled", signal: "SIGKILL" });
          });
        if (id === 1) {
          releaseFirstExit = Effect.suspend(() => {
            allowExit = true;
            return endWorker({ _tag: "Signaled", signal: "SIGKILL" });
          });
        }
        yield* Effect.addFinalizer(() => (unrefed ? Effect.void : kill()));
        yield* Queue.offer(stdout, ENCODER.encode('["ready","ok","4.36.0"]\n'));
        const stdin = Sink.forEach((chunk: Uint8Array) =>
          Effect.gen(function* () {
            pendingLine += DECODER.decode(chunk, { stream: true });
            const nl = Str.indexOf("\n")(pendingLine);
            if (nl._tag === "None") return;
            const line = Str.slice(0, nl.value)(pendingLine);
            pendingLine = Str.slice(nl.value + 1)(pendingLine);
            const { nonce } = decodeRequest(line);
            if (worker.retired) worker.dispatchedAfterRetire = true;
            worker.requests.push(nonce);
            if (id === 1) {
              worker.faulted = true;
              yield* Queue.offer(
                stdout,
                ENCODER.encode(
                  `${JSON.stringify([nonce, "escapeDetected", "bad"])}\n`
                )
              );
            } else {
              yield* Queue.offer(
                stdout,
                ENCODER.encode(`${JSON.stringify([nonce, "ok", "ok"])}\n`)
              );
            }
          })
        );
        return CPS.makeHandle({
          pid: CPS.ProcessId(FAKE_PARENT_BASE + id),
          exitCode: Effect.map(Deferred.await(exitDeferred), (s) =>
            CPS.ExitCode(s._tag === "Exited" ? s.code : 137)
          ),
          exitStatus: Deferred.await(exitDeferred),
          isRunning: Ref.get(runningRef),
          kill: () => kill(),
          stdin,
          stdout: Stream.fromQueue(stdout),
          stderr: Stream.empty,
          all: Stream.fromQueue(stdout),
          getInputFd: () => Sink.drain,
          getOutputFd: (fd) =>
            fd === 4
              ? Stream.make(
                  ENCODER.encode(JSON.stringify({ "child-pid": worker.pid }))
                )
              : Stream.empty,
          unref: Effect.sync(() => {
            unrefed = true;
            return Effect.sync(() => {
              unrefed = false;
            });
          }),
        });
      })
    );
    try {
      const pool = await Effect.runPromise(
        makeZygotePool({ maxWorkers: 1, timeoutMs: 2500 }).pipe(
          Scope.provide(scope),
          Effect.provideService(CPS.ChildProcessSpawner, spawner)
        )
      );
      const r1 = await Effect.runPromise(pool.run({ code: VALID_CODE }));
      assert.strictEqual(r1.status, "escapeDetected");
      assert.deepStrictEqual((await Effect.runPromise(pool.telemetry)).pids, [
        FAKE_PID_BASE + 1,
      ]);
      const r2 = await Effect.runPromise(pool.run({ code: VALID_CODE }));
      assert.strictEqual(r2.status, "crashed");
      assert.lengthOf(workers, 1);
      await Effect.runPromise(releaseFirstExit);
      const r3 = await Effect.runPromise(pool.run({ code: VALID_CODE }));
      assert.strictEqual(r3.status, "ok");
      assert.lengthOf(workers, 2);
      assert.isAbove(r3.generation, r1.generation);
    } finally {
      await Effect.runPromise(releaseFirstExit);
      await Effect.runPromise(Scope.close(scope, Exit.void));
    }
    assertPoolInvariants(workers);
  });
});
