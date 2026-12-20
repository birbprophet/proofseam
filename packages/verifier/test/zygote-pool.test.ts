import { spawnSync } from "node:child_process";
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { homedir, tmpdir } from "node:os";
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";

import { NodeServices } from "@effect/platform-node";
import { assert, it } from "@effect/vitest";
import { KERNEL_PIN } from "@proofseam/verifier";
import * as Arr from "effect/Array";
import * as Cause from "effect/Cause";
import * as Duration from "effect/Duration";
import * as Effect from "effect/Effect";
import * as Exit from "effect/Exit";
import * as Fiber from "effect/Fiber";
import * as Layer from "effect/Layer";
import * as Order from "effect/Order";
import { ChildProcess } from "effect/process";
import * as CPS from "effect/process/ChildProcessSpawner";
import * as S from "effect/Schema";
import * as Stream from "effect/Stream";
import * as Str from "effect/String";

const entries = import.meta.glob<typeof import("../src/zygote-pool.ts")>(
  "../src/zygote-pool.ts",
  { eager: true }
);
const entry = entries["../src/zygote-pool.ts"];
if (!entry) throw new Error("Missing standalone Zygote worker module");
const { makeZygotePool, ZygotePool, zygoteDriver, zygotePoolLayer } = entry;

const live = it.live.runIf(process.platform === "linux");
const sysroot = join(
  process.env["ELAN_HOME"] ?? join(homedir(), ".elan"),
  dirname(KERNEL_PIN.elanBinDir)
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
const valid = "theorem valid : 1 + 1 = 2 := rfl";
const provide = Effect.provide(
  zygotePoolLayer().pipe(Layer.provide(NodeServices.layer))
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
    ]) {
      assert.strictEqual((yield* run({ code })).status, "reject");
    }
    const last = yield* run({ code: valid });
    assert.deepStrictEqual(last, first);
    assert.strictEqual((yield* telemetry).respawns, 0);
  }).pipe(provide)
);
const alive = (pid: number) => {
  try {
    const status = readFileSync(`/proc/${String(pid)}/status`, "utf8");
    return !/^State:\s+[ZXx]\b/mu.test(status);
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
  }).pipe(provide)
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
      ] as const) {
        const result = yield* run({ code, probe });
        assert.deepStrictEqual(result, {
          status: "escapeDetected",
          output: "",
          generation: 0,
        });
      }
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
        const clean = yield* run({ code: valid });
        assert.strictEqual(clean.status, "ok");
        assert.isAbove(clean.generation, result.generation);
        assert.isAbove(clean.generation, generation);
        generation = clean.generation;
      }
      const stats = yield* telemetry;
      assert.strictEqual(stats.poisonedWorkers, attacks.length);
      assert.strictEqual(stats.respawns, attacks.length);
    }).pipe(provide)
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
    assert.strictEqual((yield* run({ code: valid })).status, "ok");
    assert.strictEqual((yield* telemetry).poisonedWorkers, 1);
    assert.strictEqual((yield* telemetry).respawns, 1);
  }).pipe(provide)
);

live(
  "detects real EOF after SIGKILL and serves the next job on a clean worker",
  () =>
    Effect.gen(function* () {
      const { run, telemetry } = yield* ZygotePool;
      const pid = pidOf((yield* telemetry).pids);
      process.kill(pid, "SIGKILL");
      const failed = yield* run({ code: valid });
      assert.strictEqual(failed.status, "crashed");
      assert.isFalse(alive(pid));
      assert.strictEqual((yield* run({ code: valid })).status, "ok");
      assert.strictEqual((yield* telemetry).poisonedWorkers, 1);
      assert.strictEqual((yield* telemetry).respawns, 1);
    }).pipe(provide)
);

live("enforces the process memory cap even during prewarm", () =>
  Effect.gen(function* () {
    const failure = yield* Effect.flip(makeZygotePool({ maxMiB: 16 }));
    assert.strictEqual(failure, "memCap");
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
    const mismatch = yield* run({
      code: valid,
      toolchainPin: "leanprover/lean4:v0.0.0",
    });
    assert.deepStrictEqual(mismatch, {
      status: "crashed",
      output: "",
      generation: 0,
    });
    assert.isTrue(alive(old));
    assert.strictEqual((yield* run({ code })).status, "reject");
    assert.isFalse(alive(old));
    const reset = yield* telemetry;
    assert.strictEqual(reset.snapshotKeyDigest, initial.snapshotKeyDigest);
    assert.strictEqual(reset.respawns, 3);
  }).pipe(provide)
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

const cwd = fileURLToPath(new URL("../../../lean", import.meta.url));
const quantile = (values: readonly number[], q: number) => {
  const sorted = Arr.sort(values, Order.Number);
  return sorted[Math.ceil(q * sorted.length) - 1] ?? 0;
};
live("beats cold Lean for sequential declarations and probe sweeps", () =>
  Effect.gen(function* () {
    const { run, telemetry } = yield* ZygotePool;
    const version = spawnSync(lean, ["--short-version"], {
      cwd,
      env: leanEnv,
      encoding: "utf8",
    });
    assert.strictEqual(Str.trim(version.stdout), "4.36.0");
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
      const ratio = quantile(cold, 0.5) / quantile(warm, 0.5);
      yield* Effect.logInfo({
        probe,
        n: cold.length,
        coldBootMs: stats.coldBootMs,
        coldP50Ms: quantile(cold, 0.5),
        warmP50Ms: quantile(warm, 0.5),
        warmP95Ms: quantile(warm, 0.95),
        speedup: ratio,
      });
      assert.isAbove(ratio, 2);
      assert.strictEqual(stats.respawns, 0);
      assert.isAbove(stats.warmP50Ms, 0);
    }
    assert.strictEqual((yield* telemetry).warmJobs, 22);
  }).pipe(provide)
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
          Stream.map((line) => {
            const frame = Str.startsWith(line, '["ready"')
              ? line
              : (corrupt[fault++] ?? line);
            return Buffer.from(`${frame}\n`);
          })
        );
        return CPS.makeHandle({ ...handle, stdout });
      })
    );
    const pool = yield* makeZygotePool().pipe(
      Effect.provideService(CPS.ChildProcessSpawner, spawner)
    );
    for (const _frame of corrupt) {
      const result = yield* pool.run({ code: valid });
      assert.strictEqual(result.status, "crashed");
    }
    assert.strictEqual((yield* pool.run({ code: valid })).status, "ok");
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
    assert.strictEqual((yield* pool.run({ code: valid })).status, "ok");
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
      const blocked = yield* Effect.forkChild(run({ code: valid }), {
        startImmediately: true,
      });
      const queued = yield* run({ code: valid, timeoutMs: 20 });
      assert.strictEqual(queued.status, "timeout");
      assert.strictEqual(queued.generation, 0);
      assert.strictEqual((yield* telemetry).poisonedWorkers, 0);
      assert.isTrue(alive(pid));
      yield* Fiber.interrupt(blocked);
      assert.isFalse(alive(pid));
      assert.strictEqual((yield* telemetry).poisonedWorkers, 1);
      assert.strictEqual((yield* run({ code: valid })).status, "ok");
      assert.strictEqual((yield* telemetry).respawns, 1);
    }).pipe(provide)
);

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
        { toolchainPin: KERNEL_PIN.toolchain },
      ],
      [{ imports: ["Lean"] }, { imports: ["Std.Data.HashMap"] }],
      [{ imports: ["Std.Data..HashMap"] }, { imports: ["Init.Data"] }],
      [{ envEpoch: -1 }, { envEpoch: 0 }],
      [{ envEpoch: 0.5 }, { envEpoch: 1 }],
    ];
    for (const [bad, good] of cases) {
      const before = spawns;
      const rejected = yield* make(bad);
      assert.deepStrictEqual(
        rejected,
        Exit.fail("crashed"),
        JSON.stringify(bad)
      );
      assert.strictEqual(spawns, before, JSON.stringify(bad));
      const admitted = yield* make(good);
      assert.isTrue(
        Exit.isFailure(admitted) && Cause.squash(admitted.cause) === "spawned",
        JSON.stringify(good)
      );
      assert.isAbove(spawns, before, JSON.stringify(good));
    }
  })
);

type Verdict = "reject" | "escapeDetected";
const pairs: ReadonlyArray<
  readonly [bad: string, good: string, verdict: Verdict, probe?: boolean]
> = [
  [
    "theorem b : False := by stop trivial",
    "theorem b : True := by trivial",
    "reject",
  ],
  [
    "example : False := by stop trivial",
    "example : True := by trivial",
    "reject",
  ],
  ["theorem c : x = x := rfl", "theorem c (x : Nat) : x = x := rfl", "reject"],
  ["example : x = x := rfl", "example (x : Nat) : x = x := rfl", "reject"],
  [
    "theorem d : False := by apply?",
    "theorem d : 2 = 2 := by apply?",
    "reject",
  ],
  ["example : False := by exact?", "example : 2 = 2 := by exact?", "reject"],
  ["theorem g : False := by decide", "theorem g : True := by decide", "reject"],
  ["theorem h : False := h", "theorem h : True := .intro", "reject"],
  [
    "theorem u (h : 1 = 1) : True := trivial",
    "theorem u (p : Prop) : p ∨ ¬p := Classical.em p",
    "reject",
  ],
  [
    "theorem f : False := sorry",
    "theorem f : True := trivial",
    "escapeDetected",
  ],
  ["def w : Nat := dbgTraceVal 5", "def w : Nat := 5", "escapeDetected"],
  [
    "example : True := by simp (config := {})",
    "example : True := by simp",
    "escapeDetected",
  ],
  [
    "instance : Inhabited Nat := ⟨0⟩",
    "theorem i : Nonempty Nat := ⟨0⟩",
    "escapeDetected",
  ],
  [
    '#eval (unsafeEIO (println! "x")).isOk',
    "#eval (5 : Nat)",
    "escapeDetected",
    true,
  ],
];

const exitOf = (args: ReadonlyArray<string>, input: string) =>
  Effect.gen(function* () {
    const spawner = yield* CPS.ChildProcessSpawner;
    const h = yield* spawner.spawn(
      ChildProcess.make(lean, [...args], {
        env: leanEnv,
        extendEnv: false,
        stderr: "ignore",
        stdin: Stream.make(Buffer.from(input)),
      })
    );
    const [stdout, exit] = yield* Effect.all(
      [h.stdout.pipe(Stream.decodeText, Stream.mkString), h.exitCode],
      { concurrency: 2 }
    );
    return { exit: Number(exit), stdout };
  }).pipe(Effect.scoped);
const frame = S.decodeUnknownEffect(
  S.fromJsonString(S.Tuple([S.String, S.String, S.String]))
);

it.live(
  "matches cold Lean verdicts on paired invalid and valid candidates",
  () =>
    Effect.gen(function* () {
      const jobs = Arr.flatMap(pairs, ([bad, good, , probe = false]) => [
        { code: bad, probe },
        { code: good, probe },
      ]);
      const input = Arr.join(
        Arr.map(
          jobs,
          (job, i) => `${JSON.stringify({ nonce: String(i), ...job })}\n`
        ),
        ""
      );
      const dir = yield* Effect.acquireRelease(
        Effect.sync(() => mkdtempSync(join(tmpdir(), "zygote-"))),
        (d) => Effect.sync(() => rmSync(d, { recursive: true, force: true }))
      );
      const worker = join(dir, "worker.lean");
      writeFileSync(worker, zygoteDriver);
      const cold = Arr.flatMap(pairs, ([bad, good, verdict, probe]) =>
        probe === true
          ? []
          : Arr.map(verdict === "reject" ? [bad, good] : [good], (code) => ({
              code,
              ok: code === good,
            }))
      );
      const [warm, colds] = yield* Effect.all(
        [
          exitOf(["-j", "1", "--run", worker, "Init"], input),
          Effect.forEach(
            cold,
            ({ code, ok }) =>
              Effect.map(exitOf(coldFlags, code), (r) => ({ ...r, code, ok })),
            { concurrency: 6 }
          ),
        ],
        { concurrency: 2 }
      );
      assert.strictEqual(warm.exit, 0, warm.stdout);
      const [ready, ...replies] = yield* Effect.forEach(
        Str.split(Str.trim(warm.stdout), "\n"),
        (line) => frame(line),
        { concurrency: 1 }
      );
      assert.deepStrictEqual(ready, ["ready", "ok", KERNEL_PIN.version]);
      assert.deepStrictEqual(
        Arr.map(replies, ([nonce, status]) => [nonce, status]),
        Arr.flatMap(pairs, ([, , verdict], i) => [
          [String(2 * i), verdict],
          [String(2 * i + 1), "ok"],
        ])
      );
      assert.match(replies[0]?.[2] ?? "", /depends on sorryAx/u);
      for (const { code, ok, exit, stdout } of colds)
        assert.strictEqual(exit === 0, ok, `${code}\n${stdout}`);
    }).pipe(Effect.scoped, Effect.provide(NodeServices.layer))
);
