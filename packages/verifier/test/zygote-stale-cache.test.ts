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
import { assert, describe, it } from "@effect/vitest";
import * as C from "@proofseam/contract";
import * as V from "@proofseam/verifier";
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

const entries = import.meta.glob<typeof import("../src/zygote-pool.ts")>(
  "../src/zygote-pool.ts",
  { eager: true }
);
const entry = entries["../src/zygote-pool.ts"];
if (!entry) throw new Error("Missing standalone Zygote worker module");
const { makeZygotePool, ZygotePool, zygoteDriver, zygotePoolLayer } = entry;

const DW = process.platform === "darwin";
const LIN = process.platform === "linux";
const live = it.live.runIf(LIN);
const REQ_SB =
  DW ||
  (LIN &&
    (process.env.CI === "true" ||
      process.env.PROOFSEAM_REQUIRE_SANDBOX === "1"));
const LIVE_MODE: V.SandboxMode = REQ_SB ? "strict" : "auto";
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
const valid = "theorem valid : 1 + 1 = 2 := rfl";
const providePool = Effect.provide(
  zygotePoolLayer().pipe(Layer.provide(NodeServices.layer))
);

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
  specHash?: C.Sha256Digest,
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
  const eff = Effect.flatMap(V.VerifierBackend, (b) =>
    b.verifyModule({
      moduleName,
      sourcePath,
      specHash: specHash ?? "unpinned",
    })
  );
  return Effect.exit(eff.pipe(Effect.provide(layer)));
};

const okVal = <A>(exit: Exit.Exit<A, unknown>): A =>
  Exit.isSuccess(exit)
    ? exit.value
    : assert.fail(String(Cause.squash(exit.cause)));

const failCode = (
  exit: Exit.Exit<unknown, unknown>,
  code: V.VerifierDiagnosticCode,
  pattern?: RegExp
) => {
  if (!Exit.isFailure(exit)) return assert.fail(`expected failure ${code}`);
  const err = Cause.squash(exit.cause);
  if (!Schema.is(V.VerifierError)(err)) return assert.fail(String(err));
  assert.strictEqual(err.code, code, err.message);
  if (pattern) assert.match(err.message, pattern);
};

const alive = (pid: number) => {
  try {
    const status = readFileSync(`/proc/${String(pid)}/status`, "utf8");
    return !/^State:\s+[ZXx]\b/mu.test(status);
  } catch {
    return false;
  }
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
            const permissive = okVal(
              yield* verifyIn(dir, "ps.AxiomMod", "ps/AxiomMod.lean", {
                driverCache,
                expectedAxioms: ["trustedExt", "trustedProof"],
              })
            );
            assert.strictEqual(permissive.claims[0]?.status, "assumed");
            failCode(
              yield* verifyIn(dir, "ps.AxiomMod", "ps/AxiomMod.lean", {
                driverCache,
                expectedAxioms: [],
              }),
              "unexpected-axiom",
              /trustedExt|trustedProof/u
            );
            for (const forbidden of [
              "sorryAx",
              "Lean.ofReduceBool",
              "Lean.ofReduceNat",
              "Lean.trustCompiler",
              "Foo._native.bar",
            ]) {
              failCode(
                yield* verifyIn(dir, "ps.AxiomMod", "ps/AxiomMod.lean", {
                  driverCache,
                  expectedAxioms: [forbidden],
                }),
                "invalid-input",
                /Invalid axiom/u
              );
            }
            writeMod(
              dir,
              "ps/Unwitnessed.lean",
              "theorem unw (n : Nat) (h : n > 0) : n ≥ 1 := h\n"
            );
            const looseVac = okVal(
              yield* verifyIn(dir, "ps.Unwitnessed", "ps/Unwitnessed.lean", {
                driverCache,
                nonVacuityMode: "refute-vacuous",
              })
            );
            assert.strictEqual(looseVac.theoremCount, 1);
            failCode(
              yield* verifyIn(dir, "ps.Unwitnessed", "ps/Unwitnessed.lean", {
                driverCache,
                nonVacuityMode: "require-witness",
              }),
              "vacuous-theorem",
              /unw/u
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
        const encoder = new TextEncoder();
        const decoder = new TextDecoder();
        const decodeReq = Schema.decodeUnknownEffect(
          Schema.fromJsonString(Schema.Struct({ nonce: Schema.String }))
        );
        let workerSpawns = 0;
        let dispatches = 0;
        const makeProbeHandle = () =>
          CPS.makeHandle({
            pid: CPS.ProcessId(998_500_000),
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
        const spawner = CPS.make((command) =>
          Effect.gen(function* () {
            const isWorker =
              command._tag === "StandardCommand" &&
              command.options.additionalFds !== undefined;
            if (!isWorker) return makeProbeHandle();
            workerSpawns += 1;
            const id = workerSpawns;
            const stdout = yield* Queue.unbounded<Uint8Array, Cause.Done>();
            const exitDeferred = yield* Deferred.make<CPS.ExitStatus>();
            const runningRef = yield* Ref.make(true);
            let ended = false;
            let pendingLine = "";
            const endWorker = (status: CPS.ExitStatus) =>
              Effect.gen(function* () {
                if (ended) return;
                ended = true;
                yield* Ref.set(runningRef, false);
                yield* Deferred.succeed(exitDeferred, status);
                yield* Queue.end(stdout);
              });
            const kill = () =>
              endWorker({ _tag: "Signaled", signal: "SIGKILL" });
            yield* Effect.addFinalizer(() => kill());
            yield* Queue.offer(
              stdout,
              encoder.encode(
                `${JSON.stringify(["ready", "ok", V.KERNEL_PIN.version])}\n`
              )
            );
            const stdin = Sink.forEach((chunk: Uint8Array) =>
              Effect.gen(function* () {
                pendingLine += decoder.decode(chunk, { stream: true });
                for (;;) {
                  const nl = Str.indexOf("\n")(pendingLine);
                  if (nl._tag === "None") break;
                  const line = Str.slice(0, nl.value)(pendingLine);
                  pendingLine = Str.slice(nl.value + 1)(pendingLine);
                  const { nonce } = yield* decodeReq(line).pipe(Effect.orDie);
                  dispatches += 1;
                  yield* Queue.offer(
                    stdout,
                    encoder.encode(`${JSON.stringify([nonce, "ok", "ok"])}\n`)
                  );
                }
              })
            );
            const fd4 = Stream.make(
              encoder.encode(JSON.stringify({ "child-pid": 998_000_000 + id }))
            );
            return CPS.makeHandle({
              pid: CPS.ProcessId(998_500_000 + id),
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
          })
        );
        const pool = yield* makeZygotePool({ maxWorkers: 1 }).pipe(
          Effect.provideService(CPS.ChildProcessSpawner, spawner)
        );
        assert.strictEqual(workerSpawns, 1);
        assert.strictEqual(dispatches, 0);

        const screenedJobs: ReadonlyArray<
          readonly [
            {
              readonly code: string;
              readonly probe?: boolean;
              readonly imports?: ReadonlyArray<string>;
            },
            string,
          ]
        > = [
          ...Arr.map(
            POLICY_REJECT_PAIRS,
            ([bad, , label]) => [{ code: bad }, label] as const
          ),
          [{ code: '@[extern "c_fn"] def evil : Nat := 0' }, "extern-attr"],
          [{ code: "import Lean" }, "import-escape"],
          [{ code: "#eval 1 + 1", probe: false }, "unprobed-eval"],
          [{ code: "#eval! 1 + 1", probe: true }, "bang-eval"],
          [{ code: "def w : Nat := dbgTraceVal 5" }, "dbgTraceVal"],
          [
            {
              code: "axiom forged : False",
              imports: ["Std.Data.HashMap"],
            },
            "screened-before-import-respawn",
          ],
        ];
        for (const [job, label] of screenedJobs) {
          const result = yield* pool.run(job);
          assert.deepStrictEqual(
            result,
            { status: "escapeDetected", output: "", generation: 0 },
            label
          );
        }
        const mismatchedPin = yield* pool.run({
          code: valid,
          toolchainPin: "leanprover/lean4:v0.0.0",
        });
        assert.deepStrictEqual(mismatchedPin, {
          status: "crashed",
          output: "",
          generation: 0,
        });
        assert.strictEqual(workerSpawns, 1);
        assert.strictEqual(dispatches, 0);
        const beforeClean = yield* pool.telemetry;
        assert.strictEqual(beforeClean.poisonedWorkers, 0);
        assert.strictEqual(beforeClean.respawns, 0);
        assert.strictEqual(beforeClean.warmJobs, 0);

        const clean = yield* pool.run({ code: valid });
        assert.strictEqual(clean.status, "ok");
        assert.strictEqual(clean.generation, 1);
        assert.strictEqual(workerSpawns, 1);
        assert.strictEqual(dispatches, 1);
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
              const orphanOlean = join(dir, "ps", "Dep.olean");
              const compiled = spawnSync(
                lean,
                ["-R", dir, "-o", orphanOlean, depPath],
                {
                  cwd: dir,
                  env: { ...leanEnv, LEAN_PATH: dir },
                  encoding: "utf8",
                }
              );
              assert.strictEqual(compiled.status, 0, compiled.stderr);

              unlinkSync(depPath);
              failCode(
                yield* verifyIn(
                  dir,
                  "ps.Main",
                  "ps/Main.lean",
                  { driverCache },
                  first.specHash
                ),
                "unaudited-import",
                /ps\.Dep/u
              );

              writeMod(dir, "ps/DepMoved.lean", "def helper : Nat := 7\n");
              failCode(
                yield* verifyIn(dir, "ps.Main", "ps/Main.lean", {
                  driverCache,
                }),
                "unaudited-import",
                /ps\.Dep/u
              );

              const extFile = writeMod(
                outside,
                "Dep.lean",
                "def helper : Nat := 7\n"
              );
              symlinkSync(extFile, depPath);
              failCode(
                yield* verifyIn(dir, "ps.Main", "ps/Main.lean", {
                  driverCache,
                }),
                "unaudited-import",
                /escapes projectDir/u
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
          const depOlean = join(dir, "Dep.olean");
          const mainOlean = join(dir, "Main.olean");
          const c1 = spawnSync(lean, ["-R", dir, "-o", depOlean, depPath], {
            cwd: dir,
            env: { ...leanEnv, LEAN_PATH: dir },
            encoding: "utf8",
          });
          assert.strictEqual(c1.status, 0, c1.stderr);
          const c2 = spawnSync(lean, ["-R", dir, "-o", mainOlean, mainPath], {
            cwd: dir,
            env: { ...leanEnv, LEAN_PATH: dir },
            encoding: "utf8",
          });
          assert.strictEqual(c2.status, 0, c2.stderr);
          const audited = yield* Effect.exit(
            V.auditOlean({ path: mainOlean, sandboxMode: LIVE_MODE }).pipe(
              Effect.provide(NodeServices.layer)
            )
          );
          assert.isTrue(Exit.isFailure(audited));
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
            failCode(
              yield* verifyIn(
                dir,
                "ps.Main",
                "ps/Main.lean",
                { driverCache },
                first.specHash
              ),
              "invalid-input",
              /spec hash/u
            );
            const swapped = okVal(
              yield* verifyIn(dir, "ps.Main", "ps/Main.lean", { driverCache })
            );
            assert.notStrictEqual(swapped.specHash, first.specHash);

            writeMod(dir, "ps/A.lean", "def valA : Nat := 99\n");
            failCode(
              yield* verifyIn(
                dir,
                "ps.Main",
                "ps/Main.lean",
                { driverCache },
                swapped.specHash
              ),
              "invalid-input",
              /spec hash/u
            );

            writeMod(
              dir,
              "ps/A.lean",
              "axiom fakeA : False\ndef valA : Nat := 1\n"
            );
            failCode(
              yield* verifyIn(dir, "ps.Main", "ps/Main.lean", { driverCache }),
              "unexpected-axiom",
              /fakeA/u
            );

            writeMod(dir, "Std/Data/HashMap.lean", "def poisoned : Nat := 0\n");
            writeMod(
              dir,
              "ps/Shadow.lean",
              "import Std.Data.HashMap\ntheorem t : True := trivial\n"
            );
            failCode(
              yield* verifyIn(dir, "ps.Shadow", "ps/Shadow.lean", {
                driverCache,
              }),
              "unaudited-import",
              /Shadowing forbidden/u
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
            failCode(
              yield* verifyIn(
                dir,
                "ps.Race",
                "ps/Race.lean",
                { driverCache },
                raced.specHash
              ),
              "invalid-input",
              /spec hash/u
            );
            const tamperedExit = yield* verifyIn(
              dir,
              "ps.Race",
              "ps/Race.lean",
              {
                driverCache,
              }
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
            failCode(
              yield* verifyIn(
                dir,
                "ps.Race",
                "ps/Race.lean",
                { driverCache },
                baseline.specHash
              ),
              "invalid-input",
              /spec hash/u
            );

            const inspectExit = yield* Effect.exit(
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
            );
            failCode(inspectExit, "invalid-input", /spec hash/u);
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
          const jobs = Arr.flatMap(ADVERSARIAL_PAIRS, ([bad, good]) => [
            { code: bad, probe: false },
            { code: good, probe: false },
          ]);
          const input = Arr.join(
            Arr.map(
              jobs,
              (job, i) => `${JSON.stringify({ nonce: String(i), ...job })}\n`
            ),
            ""
          );
          type ColdRun = { readonly exit: number; readonly stdout: string };
          type ColdEntry = {
            readonly label: string;
            readonly bad?: ColdRun;
            readonly good: ColdRun;
            readonly checkColdBad: boolean;
          };
          const coldSet = new Set(Arr.map(KERNEL_REJECT_PAIRS, ([, , l]) => l));
          const [warm, colds] = yield* Effect.all(
            [
              exitOf(["-j", "1", "--run", worker, "Init"], input),
              Effect.forEach(
                ADVERSARIAL_PAIRS,
                ([bad, good, label]): Effect.Effect<
                  ColdEntry,
                  unknown,
                  CPS.ChildProcessSpawner
                > =>
                  coldSet.has(label)
                    ? Effect.all(
                        [exitOf(coldFlags, bad), exitOf(coldFlags, good)],
                        { concurrency: 2 }
                      ).pipe(
                        Effect.map(([b, g]): ColdEntry => ({
                          label,
                          bad: b,
                          good: g,
                          checkColdBad: true,
                        }))
                      )
                    : exitOf(coldFlags, good).pipe(
                        Effect.map((g): ColdEntry => ({
                          label,
                          good: g,
                          checkColdBad: false,
                        }))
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
          for (const [
            i,
            { label, bad, good, checkColdBad },
          ] of colds.entries()) {
            const badReply = replies[2 * i];
            const goodReply = replies[2 * i + 1];
            assert.isDefined(badReply, label);
            assert.isDefined(goodReply, label);
            assert.notStrictEqual(
              badReply[1],
              "ok",
              `warm driver admitted ${label}: ${badReply[2]}`
            );
            assert.strictEqual(
              goodReply[1],
              "ok",
              `warm driver rejected valid twin for ${label}: ${goodReply[2]}`
            );
            if (checkColdBad && bad !== undefined) {
              assert.notStrictEqual(
                bad.exit,
                0,
                `cold Lean unexpectedly admitted ${label}`
              );
            }
            assert.strictEqual(
              good.exit,
              0,
              `cold Lean rejected valid twin for ${label}: ${good.stdout}`
            );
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
          code: valid,
          imports: ["Std.Data.HashMap", "Std.Data.HashSet"],
        });
        assert.strictEqual(first.status, "ok", first.output);
        const t1 = yield* telemetry;
        const pid1 = t1.pids[0] ?? 0;
        assert.isAbove(pid1, 0);

        const permuted = yield* run({
          code: valid,
          imports: ["Std.Data.HashSet", "Std.Data.HashMap"],
        });
        assert.strictEqual(permuted.status, "ok", permuted.output);
        assert.isAbove(permuted.generation, first.generation);
        assert.isFalse(alive(pid1));
        const t2 = yield* telemetry;
        assert.notStrictEqual(t2.snapshotKeyDigest, t1.snapshotKeyDigest);
        assert.isAbove(t2.respawns, t1.respawns);

        for (const [bad, good, label] of ADVERSARIAL_PAIRS) {
          const rBad = yield* run({ code: bad });
          assert.notStrictEqual(
            rBad.status,
            "ok",
            `warm ZygotePool admitted ${label}: ${rBad.output}`
          );
          const rGood = yield* run({ code: good });
          assert.strictEqual(
            rGood.status,
            "ok",
            `warm ZygotePool rejected valid twin for ${label}: ${rGood.output}`
          );
        }
      }).pipe(providePool)
  );
});
