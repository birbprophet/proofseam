import { spawnSync } from "node:child_process";
import { readFileSync } from "node:fs";
import { homedir } from "node:os";
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";

import { NodeServices } from "@effect/platform-node";
import { assert, describe, it } from "@effect/vitest";
import {
  exploreAsyncInterleavings,
  formatInterleavingTrace,
  type InterleavingScheduler,
} from "@milkenjoyer/formal";
import * as V from "@proofseam/core/verifier";
import * as Arr from "effect/Array";
import * as Cause from "effect/Cause";
import * as Deferred from "effect/Deferred";
import * as Duration from "effect/Duration";
import * as Effect from "effect/Effect";
import * as Exit from "effect/Exit";
import * as Fiber from "effect/Fiber";
import * as Layer from "effect/Layer";
import * as Order from "effect/Order";
import * as CPS from "effect/process/ChildProcessSpawner";
import * as Queue from "effect/Queue";
import * as Ref from "effect/Ref";
import * as Schema from "effect/Schema";
import * as Scope from "effect/Scope";
import * as Sink from "effect/Sink";
import * as Stream from "effect/Stream";
import * as Str from "effect/String";

import { LIN } from "./verifier-harness.ts";

const entries = import.meta.glob<
  typeof import("../../src/verifier/zygote-pool.ts")
>("../../src/verifier/zygote-pool.ts", { eager: true });
const entry = entries["../../src/verifier/zygote-pool.ts"];
if (!entry) throw new Error("Missing standalone Zygote worker module");
const { makeZygotePool, ZygotePool, zygotePoolLayer } = entry;

const live = it.live.runIf(LIN);
const VALID = "theorem valid : 1 + 1 = 2 := rfl";
const sysroot = join(
  process.env["ELAN_HOME"] ?? join(homedir(), ".elan"),
  dirname(V.KERNEL_PIN.elanBinDir)
);
const lean = join(sysroot, "bin", "lean");
const leanEnv = { ...process.env, LEAN_SYSROOT: sysroot };
const coldFlags = [
  "-j",
  "1",
  "-DautoImplicit=false",
  "-DrelaxedAutoImplicit=false",
  "-DwarningAsError=true",
  "--stdin",
];
const providePool = Effect.provide(
  zygotePoolLayer().pipe(Layer.provide(NodeServices.layer))
);
const ENCODER = new TextEncoder();
const DECODER = new TextDecoder();
const FAKE_PID_BASE = 999_000_000;
const FAKE_PARENT_BASE = 999_500_000;
const decodeReq = Schema.decodeUnknownSync(
  Schema.fromJsonString(Schema.Struct({ nonce: Schema.String }))
);

const alive = (pid: number) => {
  try {
    return !/^State:\s+[ZXx]\b/mu.test(
      readFileSync(`/proc/${String(pid)}/status`, "utf8")
    );
  } catch {
    return false;
  }
};
const pidOf = (pids: readonly number[]) => {
  assert.lengthOf(pids, 1);
  const pid = pids[0] ?? 0;
  assert.strictEqual(
    readFileSync(`/proc/${String(pid)}/comm`, "utf8"),
    "lean\n"
  );
  return pid;
};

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
interface StubOpts {
  readonly sched?: InterleavingScheduler;
  readonly workerModes?: ReadonlyArray<WorkerFaultMode>;
  readonly deferReply?: boolean;
  readonly deferCrash?: boolean;
  readonly deferBootIds?: ReadonlyArray<number>;
  readonly syncInline?: boolean;
  readonly holdKillId?: number;
}
const deferInt = (sched: InterleavingScheduler | undefined, label: string) =>
  sched === undefined
    ? Effect.void
    : Effect.tryPromise({
        try: () => sched.defer(label, { outcomes: ["resolve"] }),
        catch: () => undefined,
      }).pipe(Effect.result, Effect.asVoid);

const makeProbeFailHandle = () =>
  CPS.makeHandle({
    pid: CPS.ProcessId(FAKE_PARENT_BASE),
    exitCode: Effect.succeed(CPS.ExitCode(1)),
    exitStatus: Effect.succeed({ _tag: "Exited", code: CPS.ExitCode(1) }),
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

const makeHarness = (opts: StubOpts = {}) => {
  const workers: Array<WorkerRecord> = [];
  let nextId = 0;
  let heldExitAllowed = false;
  let releaseHeld: Effect.Effect<void> = Effect.void;
  const spawner = CPS.make((command) =>
    Effect.gen(function* () {
      const isWorker =
        command._tag === "StandardCommand" &&
        command.options.additionalFds !== undefined;
      if (!isWorker) return makeProbeFailHandle();
      nextId += 1;
      const id = nextId;
      if (opts.deferBootIds?.includes(id) === true)
        yield* deferInt(opts.sched, `w${String(id)}:boot`);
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
      const workerScope = yield* Effect.scope;
      const stdout = yield* Queue.unbounded<Uint8Array, Cause.Done>();
      const exitDeferred = yield* Deferred.make<CPS.ExitStatus>();
      const runningRef = yield* Ref.make(true);
      let pendingLine = "";
      let ended = false;
      let unrefed = false;
      const endWorker = (status: CPS.ExitStatus) =>
        Effect.gen(function* () {
          if (ended) return;
          ended = true;
          worker.exited = true;
          yield* Ref.set(runningRef, false);
          yield* Deferred.succeed(exitDeferred, status);
          yield* Queue.end(stdout);
        });
      const emit = (line: string) =>
        Queue.offer(stdout, ENCODER.encode(`${line}\n`));
      const kill = () =>
        Effect.gen(function* () {
          worker.retired = true;
          if (opts.holdKillId === id && !heldExitAllowed) {
            yield* Deferred.await(exitDeferred);
            return;
          }
          yield* endWorker({ _tag: "Signaled", signal: "SIGKILL" });
        });
      if (opts.holdKillId === id) {
        releaseHeld = Effect.suspend(() => {
          heldExitAllowed = true;
          return endWorker({ _tag: "Signaled", signal: "SIGKILL" });
        });
      }
      yield* Effect.addFinalizer(() => (unrefed ? Effect.void : kill()));
      yield* emit(JSON.stringify(["ready", "ok", V.KERNEL_PIN.version]));
      const handleReq = (nonce: string) =>
        Effect.gen(function* () {
          if (worker.retired) worker.dispatchedAfterRetire = true;
          worker.requests.push(nonce);
          worker.active.add(nonce);
          if (worker.active.size > worker.maxConcurrent)
            worker.maxConcurrent = worker.active.size;
          if (opts.deferReply === true)
            yield* deferInt(opts.sched, `w${String(id)}:reply`);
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
          if (mode === "ok") yield* emit(JSON.stringify([nonce, "ok", "ok"]));
          else if (mode === "escape") {
            worker.faulted = true;
            yield* emit(JSON.stringify([nonce, "escapeDetected", "bad"]));
          } else if (mode === "malformed") {
            worker.faulted = true;
            yield* emit("not-json");
          } else if (mode === "crash") {
            worker.faulted = true;
            yield* endWorker({ _tag: "Signaled", signal: "SIGKILL" });
          } else {
            worker.wroteOkBeforeFault = true;
            yield* emit(JSON.stringify([nonce, "ok", "ok"]));
            if (opts.deferCrash === true)
              yield* deferInt(opts.sched, `w${String(id)}:crash`);
            worker.faulted = true;
            yield* endWorker({ _tag: "Signaled", signal: "SIGKILL" });
          }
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
            const eff = handleReq(decodeReq(line).nonce);
            yield* opts.syncInline === true
              ? eff
              : Effect.forkIn(eff, workerScope);
          }
        })
      );
      const fd4 = Stream.make(
        ENCODER.encode(JSON.stringify({ "child-pid": worker.pid }))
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
        getOutputFd: (fd) => (fd === 4 ? fd4 : Stream.empty),
        unref: Effect.sync(() => {
          unrefed = true;
          return Effect.sync(() => {
            unrefed = false;
          });
        }),
      });
    })
  );
  return { spawner, workers, releaseHeld: () => releaseHeld };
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

const checkExplored = (
  result: Awaited<ReturnType<typeof exploreAsyncInterleavings>>
) => {
  assert.isTrue(
    result.ok,
    result.ok
      ? ""
      : `${result.error}\ntrace: ${formatInterleavingTrace(result.trace)}`
  );
  assert.isAbove(result.completed, 0);
};

const makePool = (
  scope: Scope.Closeable,
  spawner: CPS.ChildProcessSpawner["Service"],
  cfg: Parameters<typeof makeZygotePool>[0] = { maxWorkers: 1, timeoutMs: 1000 }
) =>
  Effect.runPromise(
    makeZygotePool(cfg).pipe(
      Scope.provide(scope),
      Effect.provideService(CPS.ChildProcessSpawner, spawner)
    )
  );
const runPool = (
  pool: Effect.Success<ReturnType<typeof makeZygotePool>>,
  job: Parameters<typeof pool.run>[0]
) => Effect.runPromise(pool.run(job));

describe("Zygote pool concurrency bug-hunt (exploreAsyncInterleavings)", () => {
  it("never double-dispatches, leaks jobs, or returns false-green under concurrent faults", async () => {
    checkExplored(
      await exploreAsyncInterleavings({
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
          const pool = await makePool(scope, spawner, {
            maxWorkers: 2,
            timeoutMs: 1000,
          });
          const results = await Effect.runPromise(
            Effect.all(
              [
                pool.run({ code: VALID }),
                pool.run({ code: VALID }),
                pool.run({ code: VALID }),
              ],
              { concurrency: 3 }
            )
          );
          const telemetry = await Effect.runPromise(pool.telemetry);
          await Effect.runPromise(close());
          assert.lengthOf(results, 3);
          assertPoolInvariants(workers);
          for (const r of results)
            if (workers[r.generation - 1]?.faulted === true)
              assert.notStrictEqual(r.status, "ok");
          assert.strictEqual(telemetry.poisonedWorkers, 3);
        },
      })
    );
  });

  it("never admits a false-green verdict when a worker crashes right after writing ok", async () => {
    checkExplored(
      await exploreAsyncInterleavings({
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
          const pool = await makePool(scope, spawner);
          const r1 = await runPool(pool, { code: VALID });
          const r2 = await runPool(pool, { code: VALID });
          await Effect.runPromise(close());
          assertPoolInvariants(workers);
          const w1 = workers[0];
          assert.isDefined(w1);
          if (w1.faulted) {
            assert.notStrictEqual(r1.status, "ok");
            assert.isAbove(r2.generation, r1.generation);
          }
        },
      })
    );
  });

  it("drains cleanly when pool shutdown races with in-flight respawn and clears telemetry PIDs", async () => {
    checkExplored(
      await exploreAsyncInterleavings({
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
          const pool = await makePool(scope, spawner);
          const [r1] = await Effect.runPromise(
            Effect.all(
              [
                pool.run({ code: VALID, imports: ["Std.Data.HashMap"] }),
                Effect.andThen(deferInt(sched, "pool:shutdown"), close()),
              ],
              { concurrency: 2 }
            )
          );
          const afterClose = await runPool(pool, { code: VALID });
          const tel = await Effect.runPromise(pool.telemetry);
          assert.strictEqual(afterClose.status, "crashed");
          assert.strictEqual(afterClose.generation, 0);
          assert.oneOf(r1.status, ["ok", "crashed", "timeout"]);
          assertPoolInvariants(workers);
          assert.lengthOf(tel.pids, 0);
        },
      })
    );
  });

  it("regression: rejects a buffered ok frame when EOF/SIGKILL arrives before Queue.take drains it", async () => {
    const scope = Scope.makeUnsafe();
    const { spawner, workers } = makeHarness({
      workerModes: ["okThenCrash", "ok"],
      syncInline: true,
    });
    try {
      const pool = await makePool(scope, spawner);
      const r1 = await runPool(pool, { code: VALID });
      const r2 = await runPool(pool, { code: VALID });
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
    checkExplored(
      await exploreAsyncInterleavings({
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
          const pool = await makePool(scope, spawner);
          const r1 = await runPool(pool, { code: VALID, timeoutMs: 15 });
          const r2 = await runPool(pool, { code: VALID, timeoutMs: 1000 });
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
      })
    );
  });

  it("fails closed without respawning while a retired worker has not exited", async () => {
    const scope = Scope.makeUnsafe();
    const { spawner, workers, releaseHeld } = makeHarness({
      workerModes: ["escape", "ok"],
      syncInline: true,
      holdKillId: 1,
    });
    try {
      const pool = await makePool(scope, spawner, {
        maxWorkers: 1,
        timeoutMs: 2500,
      });
      const r1 = await runPool(pool, { code: VALID });
      assert.strictEqual(r1.status, "escapeDetected");
      assert.deepStrictEqual((await Effect.runPromise(pool.telemetry)).pids, [
        FAKE_PID_BASE + 1,
      ]);
      assert.strictEqual(
        (await runPool(pool, { code: VALID })).status,
        "crashed"
      );
      assert.lengthOf(workers, 1);
      await Effect.runPromise(releaseHeld());
      const r3 = await runPool(pool, { code: VALID });
      assert.strictEqual(r3.status, "ok");
      assert.lengthOf(workers, 2);
      assert.isAbove(r3.generation, r1.generation);
    } finally {
      await Effect.runPromise(releaseHeld());
      await Effect.runPromise(Scope.close(scope, Exit.void));
    }
    assertPoolInvariants(workers);
  });
});

it.effect("fails closed on invalid pool configs before spawning a worker", () =>
  Effect.gen(function* () {
    let spawns = 0;
    const spawner = CPS.make(() =>
      Effect.suspend(() => {
        spawns += 1;
        return Effect.die("spawned");
      })
    );
    const make = (config: Parameters<typeof makeZygotePool>[0]) =>
      makeZygotePool(config).pipe(
        Effect.scoped,
        Effect.provideService(CPS.ChildProcessSpawner, spawner),
        Effect.exit
      );
    const cases: ReadonlyArray<
      readonly [
        Parameters<typeof makeZygotePool>[0],
        Parameters<typeof makeZygotePool>[0],
      ]
    > = [
      [{ maxWorkers: 0 }, { maxWorkers: 64 }],
      [{ maxWorkers: 65 }, { maxWorkers: 1 }],
      [{ threads: 9 }, { threads: 8 }],
      [{ threads: 1.5 }, { threads: 2 }],
      [{ maxMiB: 0 }, { maxMiB: 1 }],
      [{ timeoutMs: -1 }, { timeoutMs: 1 }],
      [
        { toolchainPin: "leanprover/lean4:v0.0.0" },
        { toolchainPin: V.KERNEL_PIN.toolchain },
      ],
      [{ imports: ["Lean"] }, { imports: ["Std.Data.HashMap"] }],
      [{ imports: ["Std.Data..HashMap"] }, { imports: ["Init.Data"] }],
      [{ envEpoch: -1 }, { envEpoch: 0 }],
      [{ envEpoch: 0.5 }, { envEpoch: 1 }],
    ];
    for (const [bad, good] of cases) {
      const before = spawns;
      assert.deepStrictEqual(yield* make(bad), Exit.fail("crashed"));
      assert.strictEqual(spawns, before);
      const admitted = yield* make(good);
      assert.isTrue(
        Exit.isFailure(admitted) && Cause.squash(admitted.cause) === "spawned"
      );
      assert.isAbove(spawns, before);
    }
  })
);

live("rolls back declarations and failed commands before reuse", () =>
  Effect.gen(function* () {
    const { run, telemetry } = yield* ZygotePool;
    const first = yield* run({ code: "def leakedSecret := 42" });
    assert.strictEqual(first.status, "ok");
    const leak = yield* run({ code: "def copy := leakedSecret" });
    assert.strictEqual(leak.status, "reject");
    assert.match(leak.output, /Unknown identifier .leakedSecret/iu);
    for (const code of [
      "def x :=",
      "def x : Nat := true",
      "theorem bad : False := by trivial",
    ])
      assert.strictEqual((yield* run({ code })).status, "reject");
    assert.deepStrictEqual(yield* run({ code: VALID }), first);
    assert.strictEqual((yield* telemetry).respawns, 0);
  }).pipe(providePool)
);

live("isolates successive probe sweeps, including shadowed definitions", () =>
  Effect.gen(function* () {
    const { run, telemetry } = yield* ZygotePool;
    for (const n of [42, 7, 13]) {
      const reply = yield* run({
        probe: true,
        code: `def x := ${String(n)}\n#eval x\n#eval x+1`,
      });
      assert.strictEqual(reply.status, "ok", reply.output);
      assert.strictEqual(reply.output, `${String(n)}\n${String(n + 1)}`);
    }
    const unknown = yield* run({ probe: true, code: "#eval x" });
    assert.strictEqual(unknown.status, "reject");
    assert.match(unknown.output, /Unknown identifier/iu);
    assert.strictEqual((yield* telemetry).respawns, 0);
  }).pipe(providePool)
);

live(
  "screens escapes before dispatch and poisons a worker on each driver-detected escape",
  () =>
    Effect.gen(function* () {
      const { run, telemetry } = yield* ZygotePool;
      const warm = pidOf((yield* telemetry).pids);
      for (const [code, probe] of [
        ["axiom forged : False", false],
        ["example : True := by native_decide", false],
        ["example : False := by sorry", false],
        ["def w : Nat := dbgTraceVal 5", false],
        ["#eval 7", false],
        ["#eval IO.println 42", true],
        ['#eval (unsafeEIO (println! "x")).isOk', true],
      ] as const)
        assert.deepStrictEqual(yield* run({ code, probe }), {
          status: "escapeDetected",
          output: "",
          generation: 0,
        });
      assert.isTrue(alive(warm));
      const screened = yield* telemetry;
      assert.strictEqual(screened.poisonedWorkers, 0);
      assert.strictEqual(screened.respawns, 0);
      const attacks = [
        'syntax "foo" : term',
        "instance : Inhabited Nat := ⟨0⟩",
        "example : True := by simp (config := {})",
      ];
      let generation = 0;
      for (const code of attacks) {
        const pid = pidOf((yield* telemetry).pids);
        const result = yield* run({ code });
        assert.strictEqual(result.status, "escapeDetected", code);
        assert.isFalse(alive(pid));
        const clean = yield* run({ code: VALID });
        assert.strictEqual(clean.status, "ok");
        assert.isAbove(clean.generation, result.generation);
        assert.isAbove(clean.generation, generation);
        generation = clean.generation;
      }
      const stats = yield* telemetry;
      assert.strictEqual(stats.poisonedWorkers, attacks.length);
      assert.strictEqual(stats.respawns, attacks.length);
    }).pipe(providePool)
);

live("kills a timed-out probe and replaces the worker", () =>
  Effect.gen(function* () {
    const { run, telemetry } = yield* ZygotePool;
    const pid = pidOf((yield* telemetry).pids);
    const timeout = yield* run({
      code: "#eval (List.range 5000000).length",
      probe: true,
      timeoutMs: 5,
    });
    assert.strictEqual(timeout.status, "timeout");
    assert.isFalse(alive(pid));
    assert.strictEqual((yield* run({ code: VALID })).status, "ok");
    assert.strictEqual((yield* telemetry).poisonedWorkers, 1);
    assert.strictEqual((yield* telemetry).respawns, 1);
  }).pipe(providePool)
);

live(
  "detects real EOF after SIGKILL and serves the next job on a clean worker",
  () =>
    Effect.gen(function* () {
      const { run, telemetry } = yield* ZygotePool;
      const pid = pidOf((yield* telemetry).pids);
      process.kill(pid, "SIGKILL");
      assert.strictEqual((yield* run({ code: VALID })).status, "crashed");
      assert.isFalse(alive(pid));
      assert.strictEqual((yield* run({ code: VALID })).status, "ok");
      assert.strictEqual((yield* telemetry).poisonedWorkers, 1);
      assert.strictEqual((yield* telemetry).respawns, 1);
    }).pipe(providePool)
);

live("enforces the process memory cap even during prewarm", () =>
  Effect.gen(function* () {
    assert.strictEqual(
      yield* Effect.flip(makeZygotePool({ maxMiB: 16 })),
      "memCap"
    );
  }).pipe(Effect.scoped, Effect.provide(NodeServices.layer))
);

live("never dispatches stale imports, epochs or a mismatched toolchain", () =>
  Effect.gen(function* () {
    const { run, telemetry } = yield* ZygotePool;
    const code = "def x : Std.HashMap Nat Nat := .emptyWithCapacity";
    assert.strictEqual((yield* run({ code })).status, "reject");
    const initial = yield* telemetry;
    const pidOfInitial = pidOf(initial.pids);
    const imports = ["Std.Data.HashMap"];
    const second = yield* run({ code, imports });
    assert.strictEqual(second.status, "ok", second.output);
    assert.isFalse(alive(pidOfInitial));
    const imported = yield* telemetry;
    assert.notStrictEqual(
      imported.snapshotKeyDigest,
      initial.snapshotKeyDigest
    );
    const third = yield* run({ code, imports, envEpoch: 1 });
    assert.strictEqual(third.status, "ok", third.output);
    assert.isAbove(third.generation, second.generation);
    const updated = yield* telemetry;
    assert.notStrictEqual(
      updated.snapshotKeyDigest,
      imported.snapshotKeyDigest
    );
    const old = pidOf(updated.pids);
    assert.deepStrictEqual(
      yield* run({ code: VALID, toolchainPin: "leanprover/lean4:v0.0.0" }),
      { status: "crashed", output: "", generation: 0 }
    );
    assert.isTrue(alive(old));
    assert.strictEqual((yield* run({ code })).status, "reject");
    assert.isFalse(alive(old));
    const reset = yield* telemetry;
    assert.strictEqual(reset.snapshotKeyDigest, initial.snapshotKeyDigest);
    assert.strictEqual(reset.respawns, 3);
  }).pipe(providePool)
);

live("bounds parallel jobs and reaps every Lean PID on scope close", () =>
  Effect.gen(function* () {
    const pids = yield* Effect.scoped(
      Effect.gen(function* () {
        const pool = yield* makeZygotePool({ maxWorkers: 2 });
        const before = yield* pool.telemetry;
        assert.lengthOf(before.pids, 2);
        for (const pid of before.pids) pidOf([pid]);
        const replies = yield* Effect.forEach(
          Arr.range(1, 12),
          (n) => pool.run({ code: `#eval ${String(n)}`, probe: true }),
          { concurrency: 6 }
        );
        for (const [i, r] of replies.entries()) {
          assert.strictEqual(r.status, "ok");
          assert.strictEqual(r.output, String(i + 1));
        }
        assert.strictEqual(
          new Set(Arr.map(replies, (r) => r.generation)).size,
          2
        );
        assert.deepStrictEqual((yield* pool.telemetry).pids, before.pids);
        return before.pids;
      })
    );
    for (const pid of pids) assert.isFalse(alive(pid));
  }).pipe(Effect.provide(NodeServices.layer))
);

const cwd = fileURLToPath(new URL("../../../../lean", import.meta.url));
const quantile = (values: readonly number[], q: number) =>
  Arr.sort(values, Order.Number)[Math.ceil(q * values.length) - 1] ?? 0;

live("beats cold Lean for sequential declarations and probe sweeps", () =>
  Effect.gen(function* () {
    const { run, telemetry } = yield* ZygotePool;
    assert.strictEqual(
      Str.trim(
        spawnSync(lean, ["--short-version"], {
          cwd,
          env: leanEnv,
          encoding: "utf8",
        }).stdout
      ),
      "4.36.0"
    );
    for (const probe of [false, true]) {
      const cold: Array<number> = [];
      const warm: Array<number> = [];
      for (const i of Arr.range(1, 11)) {
        const n = String(i);
        const code = probe
          ? `#eval ${n} + 7\n#eval ${n} * 3`
          : `theorem candidate : ${n} + 0 = ${n} := rfl`;
        const [elapsed, baseline] = yield* Effect.timed(
          Effect.sync(() =>
            spawnSync(lean, coldFlags, {
              cwd,
              env: leanEnv,
              input: code,
              encoding: "utf8",
              timeout: 15000,
            })
          )
        );
        cold.push(Duration.toMillis(elapsed));
        assert.strictEqual(baseline.status, 0, baseline.stderr);
        const [hot, result] = yield* Effect.timed(run({ code, probe }));
        warm.push(Duration.toMillis(hot));
        assert.strictEqual(result.status, "ok", result.output);
        assert.strictEqual(result.output, Str.trim(baseline.stdout));
      }
      const stats = yield* telemetry;
      assert.isAbove(quantile(cold, 0.5) / quantile(warm, 0.5), 2);
      assert.strictEqual(stats.respawns, 0);
      assert.isAbove(stats.warmP50Ms, 0);
    }
    assert.strictEqual((yield* telemetry).warmJobs, 22);
  }).pipe(providePool)
);

live("poisons on a malformed frame or stale nonce from a live worker", () =>
  Effect.gen(function* () {
    const real = yield* CPS.ChildProcessSpawner;
    const corrupt = ["not-json", '["stale","ok",""]'];
    let fault = 0;
    const spawner = CPS.make((command) =>
      Effect.map(real.spawn(command), (handle) => {
        if (
          command._tag !== "StandardCommand" ||
          !command.options.additionalFds
        )
          return handle;
        const stdout = handle.stdout.pipe(
          Stream.decodeText,
          Stream.splitLines,
          Stream.map((line) =>
            Buffer.from(
              `${Str.startsWith(line, '["ready"') ? line : (corrupt[fault++] ?? line)}\n`
            )
          )
        );
        return CPS.makeHandle({ ...handle, stdout });
      })
    );
    const pool = yield* makeZygotePool().pipe(
      Effect.provideService(CPS.ChildProcessSpawner, spawner)
    );
    for (const _frame of corrupt)
      assert.strictEqual((yield* pool.run({ code: VALID })).status, "crashed");
    assert.strictEqual((yield* pool.run({ code: VALID })).status, "ok");
    const stats = yield* pool.telemetry;
    assert.strictEqual(stats.poisonedWorkers, 2);
    assert.strictEqual(stats.respawns, 2);
  }).pipe(Effect.scoped, Effect.provide(NodeServices.layer))
);

live("retires an over-budget probe before serving the next candidate", () =>
  Effect.gen(function* () {
    const pool = yield* makeZygotePool({ maxMiB: 1400 });
    const pid = pidOf((yield* pool.telemetry).pids);
    const reply = yield* pool.run({
      code: "#eval (List.range 30000000).reverse.length",
      probe: true,
    });
    assert.strictEqual(reply.status, "memCap", reply.output);
    assert.isFalse(alive(pid));
    assert.strictEqual((yield* pool.run({ code: VALID })).status, "ok");
    const stats = yield* pool.telemetry;
    assert.strictEqual(stats.poisonedWorkers, 1);
    assert.strictEqual(stats.respawns, 1);
  }).pipe(Effect.scoped, Effect.provide(NodeServices.layer))
);

live(
  "times out queued work without poisoning a different job, then reaps on cancellation",
  () =>
    Effect.gen(function* () {
      const { run, telemetry } = yield* ZygotePool;
      const pid = pidOf((yield* telemetry).pids);
      process.kill(pid, "SIGSTOP");
      const blocked = yield* Effect.forkChild(run({ code: VALID }), {
        startImmediately: true,
      });
      const queued = yield* run({ code: VALID, timeoutMs: 20 });
      assert.strictEqual(queued.status, "timeout");
      assert.strictEqual(queued.generation, 0);
      assert.strictEqual((yield* telemetry).poisonedWorkers, 0);
      assert.isTrue(alive(pid));
      yield* Fiber.interrupt(blocked);
      assert.isFalse(alive(pid));
      assert.strictEqual((yield* telemetry).poisonedWorkers, 1);
      assert.strictEqual((yield* run({ code: VALID })).status, "ok");
      assert.strictEqual((yield* telemetry).respawns, 1);
    }).pipe(providePool)
);
