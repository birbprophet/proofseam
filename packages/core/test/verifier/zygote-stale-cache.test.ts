import { spawnSync } from "node:child_process";
import {
  mkdirSync,
  mkdtempSync,
  readFileSync,
  rmSync,
  symlinkSync,
  unlinkSync,
  writeFileSync,
} from "node:fs";
import { homedir, tmpdir } from "node:os";
import { dirname, join } from "node:path";

import { NodeServices } from "@effect/platform-node";
import { afterAll, assert, describe, it } from "@effect/vitest";
import * as V from "@proofseam/core/verifier";
import * as Arr from "effect/Array";
import * as Cause from "effect/Cause";
import * as Deferred from "effect/Deferred";
import * as Effect from "effect/Effect";
import * as Exit from "effect/Exit";
import * as Layer from "effect/Layer";
import { ChildProcess } from "effect/process";
import * as CPS from "effect/process/ChildProcessSpawner";
import * as Queue from "effect/Queue";
import * as Ref from "effect/Ref";
import * as Schema from "effect/Schema";
import * as Sink from "effect/Sink";
import * as Stream from "effect/Stream";
import * as Str from "effect/String";

import {
  cleanupVerifierHarness,
  LIN,
  okVal,
  REQ_SB,
  vh,
} from "./verifier-harness.ts";

const entries = import.meta.glob<
  typeof import("../../src/verifier/zygote-pool.ts")
>("../../src/verifier/zygote-pool.ts", { eager: true });
const entry = entries["../../src/verifier/zygote-pool.ts"];
if (!entry) throw new Error("Missing standalone Zygote worker module");
const { makeZygotePool, ZygotePool, zygoteDriver, zygotePoolLayer } = entry;

afterAll(cleanupVerifierHarness);

const live = it.live.runIf(LIN);
const LIVE_MODE: V.SandboxMode = REQ_SB ? "strict" : "auto";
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
const alive = (pid: number) => {
  try {
    return !/^State:\s+[ZXx]\b/mu.test(
      readFileSync(`/proc/${String(pid)}/status`, "utf8")
    );
  } catch {
    return false;
  }
};
const withTempDir = <A, E, R>(
  prefix: string,
  use: (dir: string) => Effect.Effect<A, E, R>
) =>
  Effect.acquireUseRelease(
    Effect.sync(() => mkdtempSync(join(tmpdir(), prefix))),
    use,
    (dir) => Effect.sync(() => rmSync(dir, { recursive: true, force: true }))
  );
const writeMod = (dir: string, relPath: string, content: string) => {
  const full = join(dir, relPath);
  mkdirSync(dirname(full), { recursive: true });
  writeFileSync(full, content);
  return full;
};
const verifyIn = (
  dir: string,
  moduleName: string,
  sourcePath: string,
  cfg: Partial<V.Lean4VerifierConfig> = {},
  specHash?: V.VerifyRequest["specHash"],
  spawnerLayer?: Layer.Layer<
    CPS.ChildProcessSpawner,
    never,
    CPS.ChildProcessSpawner
  >
) => {
  const base = V.makeLean4VerifierLayer({
    projectDir: dir,
    workspaceDir: dir,
    sandboxMode: LIVE_MODE,
    ...cfg,
  });
  const layer = (
    spawnerLayer ? base.pipe(Layer.provide(spawnerLayer)) : base
  ).pipe(Layer.provide(NodeServices.layer));
  return Effect.exit(
    Effect.flatMap(V.VerifierBackend, (b) =>
      b.verifyModule({
        moduleName,
        sourcePath,
        specHash: specHash ?? "unpinned",
      })
    ).pipe(Effect.provide(layer))
  );
};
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
const frame = Schema.decodeUnknownEffect(
  Schema.fromJsonString(
    Schema.Tuple([Schema.String, Schema.String, Schema.String])
  )
);
const POLICY_REJECT_PAIRS: ReadonlyArray<
  readonly [bad: string, good: string, label: string]
> = [
  ["axiom forged : False", "theorem forged : True := trivial", "custom-axiom"],
  ["theorem t : False := sorry", "theorem t : True := trivial", "sorry"],
  [
    "theorem t : False := sorryAx False false",
    "theorem t : True := trivial",
    "sorryAx",
  ],
  [
    "theorem t : 2 + 2 = 4 := by native_decide",
    "theorem t : 2 + 2 = 4 := rfl",
    "native_decide",
  ],
  [
    "theorem t : 2 + 2 = 4 := by decide +native",
    "theorem t : 2 + 2 = 4 := by decide",
    "decide-native",
  ],
  [
    "theorem t : False := Lean.ofReduceBool true false rfl",
    "theorem t : True := trivial",
    "ofReduceBool",
  ],
  [
    "theorem t : False := Lean.trustCompiler",
    "theorem t : True := trivial",
    "trustCompiler",
  ],
  ["opaque secret : Nat := 1", "def secret : Nat := 1", "opaque"],
  ["partial def loop : Nat := loop", "def loop : Nat := 0", "partial"],
  ["unsafe def bad : Nat := 0", "def bad : Nat := 0", "unsafe"],
];
const KERNEL_REJECT_PAIRS: ReadonlyArray<
  readonly [bad: string, good: string, label: string]
> = [
  [
    "theorem warn (unused : Nat) : True := trivial",
    "theorem warn (_unused : Nat) : True := trivial",
    "warning-as-error",
  ],
  [
    "theorem badTy : Nat := true",
    "theorem goodTy : (0 : Nat) = 0 := rfl",
    "type-mismatch",
  ],
  [
    "theorem badId : unknownIdent = unknownIdent := rfl",
    "theorem goodId (n : Nat) : n = n := rfl",
    "unknown-identifier",
  ],
  [
    "theorem falseGoal : False := by trivial",
    "theorem trueGoal : True := by trivial",
    "false-theorem",
  ],
];
const ADVERSARIAL_PAIRS = [...POLICY_REJECT_PAIRS, ...KERNEL_REJECT_PAIRS];

const makeScreenSpawner = () => {
  const enc = new TextEncoder();
  const dec = new TextDecoder();
  const decodeReq = Schema.decodeUnknownSync(
    Schema.fromJsonString(Schema.Struct({ nonce: Schema.String }))
  );
  let spawns = 0;
  let dispatches = 0;
  const spawner = CPS.make((command) =>
    Effect.gen(function* () {
      const isWorker =
        command._tag === "StandardCommand" &&
        command.options.additionalFds !== undefined;
      if (!isWorker)
        return CPS.makeHandle({
          pid: CPS.ProcessId(998_500_000),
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
      spawns += 1;
      const stdout = yield* Queue.unbounded<Uint8Array, Cause.Done>();
      const exitDef = yield* Deferred.make<CPS.ExitStatus>();
      const running = yield* Ref.make(true);
      let pending = "";
      let ended = false;
      const end = () =>
        Effect.gen(function* () {
          if (ended) return;
          ended = true;
          yield* Ref.set(running, false);
          yield* Deferred.succeed(exitDef, {
            _tag: "Signaled",
            signal: "SIGKILL",
          });
          yield* Queue.end(stdout);
        });
      yield* Effect.addFinalizer(() => end());
      yield* Queue.offer(
        stdout,
        enc.encode(`${JSON.stringify(["ready", "ok", V.KERNEL_PIN.version])}\n`)
      );
      return CPS.makeHandle({
        pid: CPS.ProcessId(998_500_000 + spawns),
        exitCode: Effect.map(Deferred.await(exitDef), () => CPS.ExitCode(137)),
        exitStatus: Deferred.await(exitDef),
        isRunning: Ref.get(running),
        kill: () => end(),
        stdin: Sink.forEach((chunk: Uint8Array) =>
          Effect.gen(function* () {
            pending += dec.decode(chunk, { stream: true });
            const nl = Str.indexOf("\n")(pending);
            if (nl._tag === "None") return;
            const { nonce } = decodeReq(Str.slice(0, nl.value)(pending));
            pending = Str.slice(nl.value + 1)(pending);
            dispatches += 1;
            yield* Queue.offer(
              stdout,
              enc.encode(`${JSON.stringify([nonce, "ok", "ok"])}\n`)
            );
          })
        ),
        stdout: Stream.fromQueue(stdout),
        stderr: Stream.empty,
        all: Stream.fromQueue(stdout),
        getInputFd: () => Sink.drain,
        getOutputFd: (fd) =>
          fd === 4
            ? Stream.make(
                enc.encode(
                  JSON.stringify({ "child-pid": 998_000_000 + spawns })
                )
              )
            : Stream.empty,
        unref: Effect.succeed(Effect.void),
      });
    })
  );
  return { spawner, counts: () => ({ spawns, dispatches }) };
};

describe("Stale-cache & warm-Zygote soundness red-team (#309)", () => {
  it.live(
    "rejects warm-cached modules when axiom allowlists or vacuity policies are tightened",
    () =>
      withTempDir("ps309-policy-", (dir) =>
        Effect.gen(function* () {
          const driverCache = V.makeLeanDriverCache();
          try {
            writeMod(
              dir,
              "ps/AxiomMod.lean",
              "axiom trustedExt : Prop\naxiom trustedProof : trustedExt\ntheorem claim : trustedExt := trustedProof\n"
            );
            assert.strictEqual(
              okVal(
                yield* verifyIn(dir, "ps.AxiomMod", "ps/AxiomMod.lean", {
                  driverCache,
                  expectedAxioms: ["trustedExt", "trustedProof"],
                })
              ).claims[0]?.status,
              "assumed"
            );
            vh.failRe(
              yield* verifyIn(dir, "ps.AxiomMod", "ps/AxiomMod.lean", {
                driverCache,
                expectedAxioms: [],
              }),
              /trustedExt|trustedProof/u,
              "unexpected-axiom"
            );
            for (const forbidden of [
              "sorryAx",
              "Lean.ofReduceBool",
              "Lean.ofReduceNat",
              "Lean.trustCompiler",
              "Foo._native.bar",
            ])
              vh.failRe(
                yield* verifyIn(dir, "ps.AxiomMod", "ps/AxiomMod.lean", {
                  driverCache,
                  expectedAxioms: [forbidden],
                }),
                /Invalid axiom/u,
                "invalid-input"
              );
            writeMod(
              dir,
              "ps/Unwitnessed.lean",
              "theorem unw (n : Nat) (h : n > 0) : n ≥ 1 := h\n"
            );
            assert.strictEqual(
              okVal(
                yield* verifyIn(dir, "ps.Unwitnessed", "ps/Unwitnessed.lean", {
                  driverCache,
                  nonVacuityMode: "refute-vacuous",
                })
              ).theoremCount,
              1
            );
            vh.failRe(
              yield* verifyIn(dir, "ps.Unwitnessed", "ps/Unwitnessed.lean", {
                driverCache,
                nonVacuityMode: "require-witness",
              }),
              /unw/u,
              "vacuous-theorem"
            );
          } finally {
            driverCache.dispose();
          }
        })
      )
  );

  it.effect(
    "screens forbidden axioms and trust escapes before touching any warm Zygote slot",
    () =>
      Effect.gen(function* () {
        const { spawner, counts } = makeScreenSpawner();
        const pool = yield* makeZygotePool({ maxWorkers: 1 }).pipe(
          Effect.provideService(CPS.ChildProcessSpawner, spawner)
        );
        assert.deepStrictEqual(counts(), { spawns: 1, dispatches: 0 });
        for (const [job, label] of [
          ...Arr.map(
            POLICY_REJECT_PAIRS,
            ([bad, , l]) => [{ code: bad }, l] as const
          ),
          [{ code: '@[extern "c_fn"] def evil : Nat := 0' }, "extern-attr"],
          [{ code: "import Lean" }, "import-escape"],
          [{ code: "#eval 1 + 1", probe: false }, "unprobed-eval"],
          [{ code: "#eval! 1 + 1", probe: true }, "bang-eval"],
          [{ code: "def w : Nat := dbgTraceVal 5" }, "dbgTraceVal"],
          [
            { code: "axiom forged : False", imports: ["Std.Data.HashMap"] },
            "screened-before-import-respawn",
          ],
        ] as const)
          assert.deepStrictEqual(
            yield* pool.run(job),
            { status: "escapeDetected", output: "", generation: 0 },
            label
          );
        assert.deepStrictEqual(
          yield* pool.run({
            code: VALID,
            toolchainPin: "leanprover/lean4:v0.0.0",
          }),
          { status: "crashed", output: "", generation: 0 }
        );
        const beforeClean = yield* pool.telemetry;
        assert.strictEqual(beforeClean.poisonedWorkers, 0);
        assert.strictEqual(beforeClean.respawns, 0);
        assert.strictEqual(beforeClean.warmJobs, 0);
        assert.deepStrictEqual(counts(), { spawns: 1, dispatches: 0 });
        const clean = yield* pool.run({ code: VALID });
        assert.strictEqual(clean.status, "ok");
        assert.strictEqual(clean.generation, 1);
        assert.deepStrictEqual(counts(), { spawns: 1, dispatches: 1 });
      }).pipe(Effect.scoped)
  );

  it.live(
    "rejects deleted, renamed, or escaping transitive dependencies despite orphaned .olean files",
    () =>
      withTempDir("ps309-orphan-", (dir) =>
        withTempDir("ps309-outside-", (outside) =>
          Effect.gen(function* () {
            const driverCache = V.makeLeanDriverCache();
            try {
              const depPath = writeMod(
                dir,
                "ps/Dep.lean",
                "def helper : Nat := 7\n"
              );
              writeMod(
                dir,
                "ps/Main.lean",
                "import ps.Dep\ntheorem useHelper : helper = 7 := rfl\n"
              );
              const first = okVal(
                yield* verifyIn(dir, "ps.Main", "ps/Main.lean", {
                  driverCache,
                })
              );
              const c = spawnSync(
                lean,
                ["-R", dir, "-o", join(dir, "ps", "Dep.olean"), depPath],
                {
                  cwd: dir,
                  env: { ...leanEnv, LEAN_PATH: dir },
                  encoding: "utf8",
                }
              );
              assert.strictEqual(c.status, 0, c.stderr);
              unlinkSync(depPath);
              vh.failRe(
                yield* verifyIn(
                  dir,
                  "ps.Main",
                  "ps/Main.lean",
                  { driverCache },
                  first.specHash
                ),
                /ps\.Dep/u,
                "unaudited-import"
              );
              writeMod(dir, "ps/DepMoved.lean", "def helper : Nat := 7\n");
              vh.failRe(
                yield* verifyIn(dir, "ps.Main", "ps/Main.lean", {
                  driverCache,
                }),
                /ps\.Dep/u,
                "unaudited-import"
              );
              symlinkSync(
                writeMod(outside, "Dep.lean", "def helper : Nat := 7\n"),
                depPath
              );
              vh.failRe(
                yield* verifyIn(dir, "ps.Main", "ps/Main.lean", {
                  driverCache,
                }),
                /escapes projectDir/u,
                "unaudited-import"
              );
            } finally {
              driverCache.dispose();
            }
          })
        )
      )
  );

  live(
    "auditOlean rejects a compiled module whose transitive dependency .olean sits beside it",
    () =>
      withTempDir("ps309-olean-", (dir) =>
        Effect.gen(function* () {
          const depPath = writeMod(dir, "Dep.lean", "def extVal : Nat := 42\n");
          const mainPath = writeMod(
            dir,
            "Main.lean",
            "import Dep\ntheorem usesExt : extVal = 42 := rfl\n"
          );
          for (const [src, out] of [
            [depPath, join(dir, "Dep.olean")],
            [mainPath, join(dir, "Main.olean")],
          ] as const) {
            const c = spawnSync(lean, ["-R", dir, "-o", out, src], {
              cwd: dir,
              env: { ...leanEnv, LEAN_PATH: dir },
              encoding: "utf8",
            });
            assert.strictEqual(c.status, 0, c.stderr);
          }
          assert.isTrue(
            Exit.isFailure(
              yield* Effect.exit(
                V.auditOlean({
                  path: join(dir, "Main.olean"),
                  sandboxMode: LIVE_MODE,
                }).pipe(Effect.provide(NodeServices.layer))
              )
            )
          );
        })
      )
  );

  it.live(
    "invalidates pinned digests on import-order permutations and blocks Init/Std shadowing",
    () =>
      withTempDir("ps309-order-", (dir) =>
        Effect.gen(function* () {
          const driverCache = V.makeLeanDriverCache();
          try {
            writeMod(dir, "ps/A.lean", "def valA : Nat := 1\n");
            writeMod(dir, "ps/B.lean", "def valB : Nat := 2\n");
            writeMod(
              dir,
              "ps/Main.lean",
              "import ps.A\nimport ps.B\ntheorem sumOk : valA + valB = 3 := rfl\n"
            );
            const first = okVal(
              yield* verifyIn(dir, "ps.Main", "ps/Main.lean", { driverCache })
            );
            writeMod(
              dir,
              "ps/Main.lean",
              "import ps.B\nimport ps.A\ntheorem sumOk : valA + valB = 3 := rfl\n"
            );
            vh.failRe(
              yield* verifyIn(
                dir,
                "ps.Main",
                "ps/Main.lean",
                { driverCache },
                first.specHash
              ),
              /spec hash/u,
              "invalid-input"
            );
            const swapped = okVal(
              yield* verifyIn(dir, "ps.Main", "ps/Main.lean", { driverCache })
            );
            assert.notStrictEqual(swapped.specHash, first.specHash);
            writeMod(dir, "ps/A.lean", "def valA : Nat := 99\n");
            vh.failRe(
              yield* verifyIn(
                dir,
                "ps.Main",
                "ps/Main.lean",
                { driverCache },
                swapped.specHash
              ),
              /spec hash/u,
              "invalid-input"
            );
            writeMod(
              dir,
              "ps/A.lean",
              "axiom fakeA : False\ndef valA : Nat := 1\n"
            );
            vh.failRe(
              yield* verifyIn(dir, "ps.Main", "ps/Main.lean", { driverCache }),
              /fakeA/u,
              "unexpected-axiom"
            );
            writeMod(dir, "Std/Data/HashMap.lean", "def poisoned : Nat := 0\n");
            writeMod(
              dir,
              "ps/Shadow.lean",
              "import Std.Data.HashMap\ntheorem t : True := trivial\n"
            );
            vh.failRe(
              yield* verifyIn(dir, "ps.Shadow", "ps/Shadow.lean", {
                driverCache,
              }),
              /Shadowing forbidden/u,
              "unaudited-import"
            );
          } finally {
            driverCache.dispose();
          }
        })
      )
  );

  it.live(
    "pins emitted receipts to pre-mutation bytes under mid-check file tampering",
    () =>
      withTempDir("ps309-race-", (dir) =>
        Effect.gen(function* () {
          const driverCache = V.makeLeanDriverCache();
          try {
            const depPath = writeMod(
              dir,
              "ps/Dep.lean",
              "def depConst : Nat := 5\n"
            );
            const mainPath = writeMod(
              dir,
              "ps/Race.lean",
              "import ps.Dep\ntheorem raceOk : depConst = 5 := rfl\n"
            );
            const baseline = okVal(
              yield* verifyIn(dir, "ps.Race", "ps/Race.lean", { driverCache })
            );
            let mutated = false;
            const mutatingSpawner = Layer.effect(
              CPS.ChildProcessSpawner,
              Effect.gen(function* () {
                const real = yield* CPS.ChildProcessSpawner;
                return CPS.make((command) =>
                  Effect.suspend(() => {
                    if (!mutated) {
                      mutated = true;
                      writeFileSync(
                        mainPath,
                        "import ps.Dep\ntheorem raceOk : False := sorry\n"
                      );
                    }
                    return real.spawn(command);
                  })
                );
              })
            );
            const raced = okVal(
              yield* verifyIn(
                dir,
                "ps.Race",
                "ps/Race.lean",
                { driverCache },
                baseline.specHash,
                mutatingSpawner
              )
            );
            assert.isTrue(mutated);
            assert.strictEqual(raced.specHash, baseline.specHash);
            vh.failRe(
              yield* verifyIn(
                dir,
                "ps.Race",
                "ps/Race.lean",
                { driverCache },
                raced.specHash
              ),
              /spec hash/u,
              "invalid-input"
            );
            const tamperedExit = yield* verifyIn(
              dir,
              "ps.Race",
              "ps/Race.lean",
              { driverCache }
            );
            if (!Exit.isFailure(tamperedExit))
              return assert.fail("expected tampered file rejection");
            const tamperedErr = Cause.squash(tamperedExit.cause);
            if (!Schema.is(V.VerifierError)(tamperedErr))
              return assert.fail(String(tamperedErr));
            assert.oneOf(tamperedErr.code, [
              "forbidden-syntax",
              "process-failed",
            ]);
            assert.match(tamperedErr.message, /forbidden token sorry/u);
            writeFileSync(
              mainPath,
              "import ps.Dep\ntheorem raceOk : depConst = 5 := rfl\n"
            );
            writeFileSync(depPath, "def depConst : Nat := 999\n");
            vh.failRe(
              yield* verifyIn(
                dir,
                "ps.Race",
                "ps/Race.lean",
                { driverCache },
                baseline.specHash
              ),
              /spec hash/u,
              "invalid-input"
            );
            vh.failRe(
              yield* Effect.exit(
                V.inspectStatements({
                  config: {
                    projectDir: dir,
                    workspaceDir: dir,
                    sandboxMode: LIVE_MODE,
                    zeroCache: true,
                    driverCache,
                  },
                  request: {
                    moduleName: "ps.Race",
                    sourcePath: "ps/Race.lean",
                    specHash: baseline.specHash,
                  },
                }).pipe(Effect.provide(NodeServices.layer))
              ),
              /spec hash/u,
              "invalid-input"
            );
          } finally {
            driverCache.dispose();
          }
        })
      )
  );

  it.live(
    "matches cold Lean rejection on every adversarial candidate via warm zygoteDriver",
    () =>
      withTempDir("ps309-parity-", (dir) =>
        Effect.gen(function* () {
          const worker = join(dir, "worker.lean");
          writeFileSync(worker, zygoteDriver);
          const extraPairs: ReadonlyArray<
            readonly [bad: string, good: string, label: string, probe?: boolean]
          > = [
            ...ADVERSARIAL_PAIRS,
            [
              "theorem b : False := by stop trivial",
              "theorem b : True := by trivial",
              "stop-tactic",
            ],
            [
              "theorem c : x = x := rfl",
              "theorem c (x : Nat) : x = x := rfl",
              "auto-implicit",
            ],
            [
              "theorem d : False := by apply?",
              "theorem d : 2 = 2 := by apply?",
              "apply?",
            ],
            [
              "example : False := by exact?",
              "example : 2 = 2 := by exact?",
              "exact?",
            ],
            ["def w : Nat := dbgTraceVal 5", "def w : Nat := 5", "dbgTraceVal"],
            [
              "example : True := by simp (config := {})",
              "example : True := by simp",
              "simp-config",
            ],
            [
              "instance : Inhabited Nat := ⟨0⟩",
              "theorem i : Nonempty Nat := ⟨0⟩",
              "instance",
            ],
            [
              '#eval (unsafeEIO (println! "x")).isOk',
              "#eval (5 : Nat)",
              "probe-unsafeEIO",
              true,
            ],
          ];
          const jobs = Arr.flatMap(
            extraPairs,
            ([bad, good, , probe = false]) => [
              { code: bad, probe },
              { code: good, probe },
            ]
          );
          const input = Arr.join(
            Arr.map(
              jobs,
              (job, i) => `${JSON.stringify({ nonce: String(i), ...job })}\n`
            ),
            ""
          );
          const coldSet = new Set([
            ...Arr.map(KERNEL_REJECT_PAIRS, ([, , l]) => l),
            "stop-tactic",
            "auto-implicit",
            "apply?",
            "exact?",
          ]);
          type ColdRun = { readonly exit: number; readonly stdout: string };
          type ColdEntry = {
            readonly label: string;
            readonly bad?: ColdRun;
            readonly good: ColdRun;
          };
          const [warm, colds] = yield* Effect.all(
            [
              exitOf(["-j", "1", "--run", worker, "Init"], input),
              Effect.forEach(
                extraPairs,
                ([bad, good, label, probe = false]): Effect.Effect<
                  ColdEntry,
                  unknown,
                  CPS.ChildProcessSpawner
                > =>
                  !probe && coldSet.has(label)
                    ? Effect.all(
                        [exitOf(coldFlags, bad), exitOf(coldFlags, good)],
                        { concurrency: 2 }
                      ).pipe(
                        Effect.map(([b, g]): ColdEntry => ({
                          label,
                          bad: b,
                          good: g,
                        }))
                      )
                    : exitOf(coldFlags, good).pipe(
                        Effect.map((g): ColdEntry => ({ label, good: g }))
                      ),
                { concurrency: 4 }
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
          assert.deepStrictEqual(ready, ["ready", "ok", V.KERNEL_PIN.version]);
          for (const [i, { label, bad, good }] of colds.entries()) {
            const badReply = replies[2 * i];
            const goodReply = replies[2 * i + 1];
            assert.isDefined(badReply, label);
            assert.isDefined(goodReply, label);
            assert.notStrictEqual(
              badReply[1],
              "ok",
              `${label}: ${badReply[2]}`
            );
            assert.strictEqual(goodReply[1], "ok", `${label}: ${goodReply[2]}`);
            if (bad !== undefined)
              assert.notStrictEqual(bad.exit, 0, `cold admitted ${label}`);
            assert.strictEqual(good.exit, 0, `cold rejected ${label}`);
          }
        }).pipe(Effect.provide(NodeServices.layer))
      )
  );

  live(
    "rotates warm Zygote workers on import-order permutations and rejects all adversarial candidates",
    () =>
      Effect.gen(function* () {
        const { run, telemetry } = yield* ZygotePool;
        const first = yield* run({
          code: VALID,
          imports: ["Std.Data.HashMap", "Std.Data.HashSet"],
        });
        assert.strictEqual(first.status, "ok", first.output);
        const t1 = yield* telemetry;
        const pid1 = t1.pids[0] ?? 0;
        assert.isAbove(pid1, 0);
        const permuted = yield* run({
          code: VALID,
          imports: ["Std.Data.HashSet", "Std.Data.HashMap"],
        });
        assert.strictEqual(permuted.status, "ok", permuted.output);
        assert.isAbove(permuted.generation, first.generation);
        assert.isFalse(alive(pid1));
        const t2 = yield* telemetry;
        assert.notStrictEqual(t2.snapshotKeyDigest, t1.snapshotKeyDigest);
        assert.isAbove(t2.respawns, t1.respawns);
        for (const [bad, good, label] of ADVERSARIAL_PAIRS) {
          assert.notStrictEqual(
            (yield* run({ code: bad })).status,
            "ok",
            label
          );
          assert.strictEqual((yield* run({ code: good })).status, "ok", label);
        }
      }).pipe(providePool)
  );

  it.live(
    "matches cold Lean verdicts on paired invalid and valid candidates",
    () =>
      withTempDir("zygote-", (dir) =>
        Effect.gen(function* () {
          const pairs: ReadonlyArray<
            readonly [
              bad: string,
              good: string,
              verdict: "reject" | "escapeDetected",
              probe?: boolean,
            ]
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
            [
              "theorem c : x = x := rfl",
              "theorem c (x : Nat) : x = x := rfl",
              "reject",
            ],
            [
              "example : x = x := rfl",
              "example (x : Nat) : x = x := rfl",
              "reject",
            ],
            [
              "theorem d : False := by apply?",
              "theorem d : 2 = 2 := by apply?",
              "reject",
            ],
            [
              "example : False := by exact?",
              "example : 2 = 2 := by exact?",
              "reject",
            ],
            [
              "theorem g : False := by decide",
              "theorem g : True := by decide",
              "reject",
            ],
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
            [
              "def w : Nat := dbgTraceVal 5",
              "def w : Nat := 5",
              "escapeDetected",
            ],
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
          const worker = join(dir, "worker.lean");
          writeFileSync(worker, zygoteDriver);
          const cold = Arr.flatMap(pairs, ([bad, good, verdict, probe]) =>
            probe === true
              ? []
              : Arr.map(
                  verdict === "reject" ? [bad, good] : [good],
                  (code) => ({ code, ok: code === good })
                )
          );
          const [warm, colds] = yield* Effect.all(
            [
              exitOf(["-j", "1", "--run", worker, "Init"], input),
              Effect.forEach(
                cold,
                ({ code, ok }) =>
                  Effect.map(exitOf(coldFlags, code), (r) => ({
                    ...r,
                    code,
                    ok,
                  })),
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
          assert.deepStrictEqual(ready, ["ready", "ok", V.KERNEL_PIN.version]);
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
        }).pipe(Effect.provide(NodeServices.layer))
      )
  );
});
