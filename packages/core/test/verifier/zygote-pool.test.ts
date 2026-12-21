import { spawnSync } from "node:child_process";

import { assert, describe, it } from "@effect/vitest";
import {
  exploreAsyncInterleavings,
  formatInterleavingTrace,
  type InterleavingScheduler,
} from "@milkenjoyer/formal";
import * as V from "@proofseam/core/verifier";
import * as Arr from "effect/Array";
import * as Cause from "effect/Cause";
import * as Duration from "effect/Duration";
import * as Effect from "effect/Effect";
import * as Exit from "effect/Exit";
import * as Fiber from "effect/Fiber";
import * as Layer from "effect/Layer";
import * as Order from "effect/Order";
import * as CPS from "effect/process/ChildProcessSpawner";
import * as Scope from "effect/Scope";
import * as Stream from "effect/Stream";
import * as Str from "effect/String";

import {
  alive,
  coldFlags,
  FAKE_PID_BASE,
  lean,
  LEAN_DIR,
  leanEnv,
  LIN,
  makeFakeZygoteSpawner,
  NS,
  pidOf,
  VALID,
  vh,
  type WorkerRecord,
} from "./verifier-harness.ts";

const eq = assert.strictEqual;

const entries = import.meta.glob<
  typeof import("../../src/verifier/zygote-pool.ts")
>("../../src/verifier/zygote-pool.ts", { eager: true });
const entry = entries["../../src/verifier/zygote-pool.ts"];
if (!entry) throw new Error("Missing standalone Zygote worker module");
const { makeZygotePool, ZygotePool, zygotePoolLayer } = entry;

const live = it.live.runIf(LIN);
const providePool = Effect.provide(zygotePoolLayer().pipe(Layer.provide(NS)));
const quantile = (values: readonly number[], q: number) =>
  Arr.sort(values, Order.Number)[Math.ceil(q * values.length) - 1] ?? 0;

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
const explore = async (
  cfg: Omit<Parameters<typeof exploreAsyncInterleavings>[0], "run">,
  run: (sched: InterleavingScheduler) => Promise<void>
) => {
  const res = await exploreAsyncInterleavings({ ...cfg, run });
  assert.isTrue(
    res.ok,
    res.ok ? "" : `${res.error}\ntrace: ${formatInterleavingTrace(res.trace)}`
  );
  assert.isAbove(res.completed, 0);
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
  it("never double-dispatches, leaks jobs, or returns false-green under concurrent faults", () =>
    explore(
      { maxDepth: 8, maxRuns: 80, microtaskTicks: 12, idleTurns: 10 },
      async (sched) => {
        const { spawner, workers } = makeFakeZygoteSpawner({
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
        const tel = await Effect.runPromise(pool.telemetry);
        await Effect.runPromise(close());
        assert.lengthOf(results, 3);
        assertPoolInvariants(workers);
        for (const r of results)
          if (workers[r.generation - 1]?.faulted === true)
            assert.notStrictEqual(r.status, "ok");
        eq(tel.poisonedWorkers, 3);
      }
    ));

  it("never admits a false-green verdict when a worker crashes right after writing ok", () =>
    explore(
      { maxDepth: 4, maxRuns: 16, microtaskTicks: 20, idleTurns: 10 },
      async (sched) => {
        const { spawner, workers } = makeFakeZygoteSpawner({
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
      }
    ));

  it("drains cleanly when pool shutdown races with in-flight respawn and clears telemetry PIDs", () =>
    explore(
      { maxDepth: 6, maxRuns: 24, microtaskTicks: 20, idleTurns: 10 },
      async (sched) => {
        const { spawner, workers } = makeFakeZygoteSpawner({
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
              Effect.andThen(vh.deferInt(sched, "pool:shutdown"), close()),
            ],
            { concurrency: 2 }
          )
        );
        const afterClose = await runPool(pool, { code: VALID });
        const tel = await Effect.runPromise(pool.telemetry);
        eq(afterClose.status, "crashed");
        eq(afterClose.generation, 0);
        assert.oneOf(r1.status, ["ok", "crashed", "timeout"]);
        assertPoolInvariants(workers);
        assert.lengthOf(tel.pids, 0);
      }
    ));

  it("regression: rejects a buffered ok frame when EOF/SIGKILL arrives before Queue.take drains it", async () => {
    const scope = Scope.makeUnsafe();
    const { spawner, workers } = makeFakeZygoteSpawner({
      workerModes: ["okThenCrash", "ok"],
      syncInline: true,
    });
    try {
      const pool = await makePool(scope, spawner);
      const r1 = await runPool(pool, { code: VALID });
      const r2 = await runPool(pool, { code: VALID });
      const tel = await Effect.runPromise(pool.telemetry);
      eq(r1.status, "crashed");
      eq(r2.status, "ok");
      assert.isAbove(r2.generation, r1.generation);
      eq(tel.poisonedWorkers, 1);
      eq(tel.respawns, 1);
      assert.isTrue(workers[0]?.retired === true);
    } finally {
      await Effect.runPromise(Scope.close(scope, Exit.void));
    }
    assertPoolInvariants(workers);
  });

  it("retires a timed-out slot before dispatching the next job", () =>
    explore(
      { maxDepth: 4, maxRuns: 16, microtaskTicks: 12, idleTurns: 120 },
      async (sched) => {
        const { spawner, workers } = makeFakeZygoteSpawner({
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
        eq(r1.status, "timeout");
        assert.isTrue(workers[0]?.retired === true);
        eq(r2.status, "ok");
        assert.isAbove(r2.generation, r1.generation);
        eq(tel.poisonedWorkers, 1);
        eq(tel.respawns, 1);
      }
    ));

  it("fails closed without respawning while a retired worker has not exited", async () => {
    const scope = Scope.makeUnsafe();
    const { spawner, workers, releaseHeld } = makeFakeZygoteSpawner({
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
      eq(r1.status, "escapeDetected");
      assert.deepStrictEqual((await Effect.runPromise(pool.telemetry)).pids, [
        FAKE_PID_BASE + 1,
      ]);
      eq((await runPool(pool, { code: VALID })).status, "crashed");
      assert.lengthOf(workers, 1);
      await Effect.runPromise(releaseHeld());
      const r3 = await runPool(pool, { code: VALID });
      eq(r3.status, "ok");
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
      eq(spawns, before);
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
    eq(first.status, "ok");
    const leak = yield* run({ code: "def copy := leakedSecret" });
    eq(leak.status, "reject");
    assert.match(leak.output, /Unknown identifier .leakedSecret/iu);
    for (const code of [
      "def x :=",
      "def x : Nat := true",
      "theorem bad : False := by trivial",
    ])
      eq((yield* run({ code })).status, "reject");
    assert.deepStrictEqual(yield* run({ code: VALID }), first);
    eq((yield* telemetry).respawns, 0);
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
      eq(reply.status, "ok", reply.output);
      eq(reply.output, `${String(n)}\n${String(n + 1)}`);
    }
    const unknown = yield* run({ probe: true, code: "#eval x" });
    eq(unknown.status, "reject");
    assert.match(unknown.output, /Unknown identifier/iu);
    eq((yield* telemetry).respawns, 0);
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
      eq(screened.poisonedWorkers, 0);
      eq(screened.respawns, 0);
      const attacks = [
        'syntax "foo" : term',
        "instance : Inhabited Nat := ⟨0⟩",
        "example : True := by simp (config := {})",
      ];
      let generation = 0;
      for (const code of attacks) {
        const pid = pidOf((yield* telemetry).pids);
        const result = yield* run({ code });
        eq(result.status, "escapeDetected", code);
        assert.isFalse(alive(pid));
        const clean = yield* run({ code: VALID });
        eq(clean.status, "ok");
        assert.isAbove(clean.generation, result.generation);
        assert.isAbove(clean.generation, generation);
        generation = clean.generation;
      }
      const stats = yield* telemetry;
      eq(stats.poisonedWorkers, attacks.length);
      eq(stats.respawns, attacks.length);
    }).pipe(providePool)
);

live("kills a timed-out probe and replaces the worker", () =>
  Effect.gen(function* () {
    const { run, telemetry } = yield* ZygotePool;
    const pid = pidOf((yield* telemetry).pids);
    eq(
      (yield* run({
        code: "#eval (List.range 5000000).length",
        probe: true,
        timeoutMs: 5,
      })).status,
      "timeout"
    );
    assert.isFalse(alive(pid));
    eq((yield* run({ code: VALID })).status, "ok");
    eq((yield* telemetry).poisonedWorkers, 1);
    eq((yield* telemetry).respawns, 1);
  }).pipe(providePool)
);

live(
  "detects real EOF after SIGKILL and serves the next job on a clean worker",
  () =>
    Effect.gen(function* () {
      const { run, telemetry } = yield* ZygotePool;
      const pid = pidOf((yield* telemetry).pids);
      process.kill(pid, "SIGKILL");
      eq((yield* run({ code: VALID })).status, "crashed");
      assert.isFalse(alive(pid));
      eq((yield* run({ code: VALID })).status, "ok");
      eq((yield* telemetry).poisonedWorkers, 1);
      eq((yield* telemetry).respawns, 1);
    }).pipe(providePool)
);

live("enforces the process memory cap even during prewarm", () =>
  Effect.gen(function* () {
    eq(yield* Effect.flip(makeZygotePool({ maxMiB: 16 })), "memCap");
  }).pipe(Effect.scoped, Effect.provide(NS))
);

live("never dispatches stale imports, epochs or a mismatched toolchain", () =>
  Effect.gen(function* () {
    const { run, telemetry } = yield* ZygotePool;
    const code = "def x : Std.HashMap Nat Nat := .emptyWithCapacity";
    eq((yield* run({ code })).status, "reject");
    const initial = yield* telemetry;
    const pidOfInitial = pidOf(initial.pids);
    const imports = ["Std.Data.HashMap"];
    const second = yield* run({ code, imports });
    eq(second.status, "ok", second.output);
    assert.isFalse(alive(pidOfInitial));
    const imported = yield* telemetry;
    assert.notStrictEqual(
      imported.snapshotKeyDigest,
      initial.snapshotKeyDigest
    );
    const third = yield* run({ code, imports, envEpoch: 1 });
    eq(third.status, "ok", third.output);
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
    eq((yield* run({ code })).status, "reject");
    assert.isFalse(alive(old));
    const reset = yield* telemetry;
    eq(reset.snapshotKeyDigest, initial.snapshotKeyDigest);
    eq(reset.respawns, 3);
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
          eq(r.status, "ok");
          eq(r.output, String(i + 1));
        }
        eq(new Set(Arr.map(replies, (r) => r.generation)).size, 2);
        assert.deepStrictEqual((yield* pool.telemetry).pids, before.pids);
        return before.pids;
      })
    );
    for (const pid of pids) assert.isFalse(alive(pid));
  }).pipe(Effect.provide(NS))
);

live("beats cold Lean for sequential declarations and probe sweeps", () =>
  Effect.gen(function* () {
    const { run, telemetry } = yield* ZygotePool;
    eq(
      Str.trim(
        spawnSync(lean, ["--short-version"], {
          cwd: LEAN_DIR,
          env: leanEnv,
          encoding: "utf8",
        }).stdout
      ),
      V.KERNEL_PIN.version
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
              cwd: LEAN_DIR,
              env: leanEnv,
              input: code,
              encoding: "utf8",
              timeout: 15000,
            })
          )
        );
        cold.push(Duration.toMillis(elapsed));
        eq(baseline.status, 0, baseline.stderr);
        const [hot, result] = yield* Effect.timed(run({ code, probe }));
        warm.push(Duration.toMillis(hot));
        eq(result.status, "ok", result.output);
        eq(result.output, Str.trim(baseline.stdout));
      }
      const stats = yield* telemetry;
      assert.isAbove(quantile(cold, 0.5) / quantile(warm, 0.5), 2);
      eq(stats.respawns, 0);
      assert.isAbove(stats.warmP50Ms, 0);
    }
    eq((yield* telemetry).warmJobs, 22);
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
    for (const _ of corrupt)
      eq((yield* pool.run({ code: VALID })).status, "crashed");
    eq((yield* pool.run({ code: VALID })).status, "ok");
    const stats = yield* pool.telemetry;
    eq(stats.poisonedWorkers, 2);
    eq(stats.respawns, 2);
  }).pipe(Effect.scoped, Effect.provide(NS))
);

live("retires an over-budget probe before serving the next candidate", () =>
  Effect.gen(function* () {
    const pool = yield* makeZygotePool({ maxMiB: 1400 });
    const pid = pidOf((yield* pool.telemetry).pids);
    const reply = yield* pool.run({
      code: "#eval (List.range 30000000).reverse.length",
      probe: true,
    });
    eq(reply.status, "memCap", reply.output);
    assert.isFalse(alive(pid));
    eq((yield* pool.run({ code: VALID })).status, "ok");
    const stats = yield* pool.telemetry;
    eq(stats.poisonedWorkers, 1);
    eq(stats.respawns, 1);
  }).pipe(Effect.scoped, Effect.provide(NS))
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
      eq(queued.status, "timeout");
      eq(queued.generation, 0);
      eq((yield* telemetry).poisonedWorkers, 0);
      assert.isTrue(alive(pid));
      yield* Fiber.interrupt(blocked);
      assert.isFalse(alive(pid));
      eq((yield* telemetry).poisonedWorkers, 1);
      eq((yield* run({ code: VALID })).status, "ok");
      eq((yield* telemetry).respawns, 1);
    }).pipe(providePool)
);
