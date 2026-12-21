import { spawnSync } from "node:child_process";
import { symlinkSync, unlinkSync, writeFileSync } from "node:fs";
import { join } from "node:path";

import { afterAll, assert, describe, it } from "@effect/vitest";
import * as V from "@proofseam/core/verifier";
import * as Arr from "effect/Array";
import * as Cause from "effect/Cause";
import * as Effect from "effect/Effect";
import * as Exit from "effect/Exit";
import * as Layer from "effect/Layer";
import { ChildProcess } from "effect/process";
import * as CPS from "effect/process/ChildProcessSpawner";
import * as Schema from "effect/Schema";
import * as Stream from "effect/Stream";
import * as Str from "effect/String";

import {
  ADVERSARIAL_PAIRS,
  alive,
  cleanupVerifierHarness,
  coldFlags,
  KERNEL_PAIRS,
  lean,
  leanEnv,
  LIN,
  LIVE_MODE,
  makeFakeZygoteSpawner,
  NS,
  okVal,
  POLICY_PAIRS,
  VALID,
  vh,
} from "./verifier-harness.ts";

const eq = assert.strictEqual;

const entries = import.meta.glob<
  typeof import("../../src/verifier/zygote-pool.ts")
>("../../src/verifier/zygote-pool.ts", { eager: true });
const entry = entries["../../src/verifier/zygote-pool.ts"];
if (!entry) throw new Error("Missing standalone Zygote worker module");
const { makeZygotePool, ZygotePool, zygoteDriver, zygotePoolLayer } = entry;

afterAll(cleanupVerifierHarness);

const live = it.live.runIf(LIN);
const providePool = Effect.provide(zygotePoolLayer().pipe(Layer.provide(NS)));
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
const compileOlean = (dir: string, out: string, src: string) => {
  const c = spawnSync(lean, ["-R", dir, "-o", out, src], {
    cwd: dir,
    env: { ...leanEnv, LEAN_PATH: dir },
    encoding: "utf8",
  });
  eq(c.status, 0, c.stderr);
};
const withCache = <A, E, R>(
  use: (cache: V.LeanDriverCache) => Effect.Effect<A, E, R>
) =>
  Effect.acquireUseRelease(
    Effect.sync(() => V.makeLeanDriverCache()),
    use,
    (cache) => Effect.sync(() => cache.dispose())
  );

describe("Stale-cache & warm-Zygote soundness red-team (#309)", () => {
  it.live(
    "rejects warm-cached modules when axiom allowlists or vacuity policies are tightened",
    () =>
      vh.withTempDir("ps309-policy-", (dir) =>
        withCache((driverCache) =>
          Effect.gen(function* () {
            const v = (
              m: string,
              s: string,
              cfg: Partial<V.Lean4VerifierConfig>
            ) => vh.verifyIn(dir, m, s, { driverCache, ...cfg });
            vh.writeMod(
              dir,
              "ps/AxiomMod.lean",
              "axiom trustedExt : Prop\naxiom trustedProof : trustedExt\ntheorem claim : trustedExt := trustedProof\n"
            );
            eq(
              okVal(
                yield* v("ps.AxiomMod", "ps/AxiomMod.lean", {
                  expectedAxioms: ["trustedExt", "trustedProof"],
                })
              ).claims[0]?.status,
              "assumed"
            );
            vh.failRe(
              yield* v("ps.AxiomMod", "ps/AxiomMod.lean", {
                expectedAxioms: [],
              }),
              /trustedExt|trustedProof/u,
              "unexpected-axiom"
            );
            for (const f of [
              "sorryAx",
              "Lean.ofReduceBool",
              "Lean.ofReduceNat",
              "Lean.trustCompiler",
              "Foo._native.bar",
            ])
              vh.failRe(
                yield* v("ps.AxiomMod", "ps/AxiomMod.lean", {
                  expectedAxioms: [f],
                }),
                /Invalid axiom/u,
                "invalid-input"
              );
            vh.writeMod(
              dir,
              "ps/Unwitnessed.lean",
              "theorem unw (n : Nat) (h : n > 0) : n ≥ 1 := h\n"
            );
            eq(
              okVal(
                yield* v("ps.Unwitnessed", "ps/Unwitnessed.lean", {
                  nonVacuityMode: "refute-vacuous",
                })
              ).theoremCount,
              1
            );
            vh.failRe(
              yield* v("ps.Unwitnessed", "ps/Unwitnessed.lean", {
                nonVacuityMode: "require-witness",
              }),
              /unw/u,
              "vacuous-theorem"
            );
          })
        )
      )
  );

  it.effect(
    "screens forbidden axioms and trust escapes before touching any warm Zygote slot",
    () =>
      Effect.gen(function* () {
        const { spawner, counts } = makeFakeZygoteSpawner();
        const pool = yield* makeZygotePool({ maxWorkers: 1 }).pipe(
          Effect.provideService(CPS.ChildProcessSpawner, spawner)
        );
        assert.deepStrictEqual(counts(), { spawns: 1, dispatches: 0 });
        const jobs = [
          ...Arr.map(POLICY_PAIRS, ([bad, , l]) => [{ code: bad }, l] as const),
          [{ code: '@[extern "c_fn"] def evil : Nat := 0' }, "extern-attr"],
          [{ code: "import Lean" }, "import-escape"],
          [{ code: "#eval 1 + 1", probe: false }, "unprobed-eval"],
          [{ code: "#eval! 1 + 1", probe: true }, "bang-eval"],
          [{ code: "def w : Nat := dbgTraceVal 5" }, "dbgTraceVal"],
          [
            { code: "axiom forged : False", imports: ["Std.Data.HashMap"] },
            "screened-before-import-respawn",
          ],
        ] as const;
        for (const [job, label] of jobs)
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
        const before = yield* pool.telemetry;
        eq(before.poisonedWorkers, 0);
        eq(before.respawns, 0);
        eq(before.warmJobs, 0);
        assert.deepStrictEqual(counts(), { spawns: 1, dispatches: 0 });
        const clean = yield* pool.run({ code: VALID });
        eq(clean.status, "ok");
        eq(clean.generation, 1);
        assert.deepStrictEqual(counts(), { spawns: 1, dispatches: 1 });
      }).pipe(Effect.scoped)
  );

  it.live(
    "rejects deleted, renamed, or escaping transitive dependencies despite orphaned .olean files",
    () =>
      vh.withTempDir("ps309-orphan-", (dir) =>
        vh.withTempDir("ps309-outside-", (outside) =>
          withCache((driverCache) =>
            Effect.gen(function* () {
              const dep = vh.writeMod(
                dir,
                "ps/Dep.lean",
                "def helper : Nat := 7\n"
              );
              vh.writeMod(
                dir,
                "ps/Main.lean",
                "import ps.Dep\ntheorem useHelper : helper = 7 := rfl\n"
              );
              const first = okVal(
                yield* vh.verifyIn(dir, "ps.Main", "ps/Main.lean", {
                  driverCache,
                })
              );
              compileOlean(dir, join(dir, "ps", "Dep.olean"), dep);
              unlinkSync(dep);
              const v = (hash?: V.VerifyRequest["specHash"]) =>
                vh.verifyIn(
                  dir,
                  "ps.Main",
                  "ps/Main.lean",
                  { driverCache },
                  hash
                );
              vh.failRe(
                yield* v(first.specHash),
                /ps\.Dep/u,
                "unaudited-import"
              );
              vh.writeMod(dir, "ps/DepMoved.lean", "def helper : Nat := 7\n");
              vh.failRe(yield* v(), /ps\.Dep/u, "unaudited-import");
              symlinkSync(
                vh.writeMod(outside, "Dep.lean", "def helper : Nat := 7\n"),
                dep
              );
              vh.failRe(yield* v(), /escapes projectDir/u, "unaudited-import");
            })
          )
        )
      )
  );

  live(
    "auditOlean rejects a compiled module whose transitive dependency .olean sits beside it",
    () =>
      vh.withTempDir("ps309-olean-", (dir) =>
        Effect.gen(function* () {
          const dep = vh.writeMod(dir, "Dep.lean", "def extVal : Nat := 42\n");
          const main = vh.writeMod(
            dir,
            "Main.lean",
            "import Dep\ntheorem usesExt : extVal = 42 := rfl\n"
          );
          compileOlean(dir, join(dir, "Dep.olean"), dep);
          compileOlean(dir, join(dir, "Main.olean"), main);
          assert.isTrue(
            Exit.isFailure(
              yield* Effect.exit(
                V.auditOlean({
                  path: join(dir, "Main.olean"),
                  sandboxMode: LIVE_MODE,
                }).pipe(Effect.provide(NS))
              )
            )
          );
        })
      )
  );

  it.live(
    "invalidates pinned digests on import-order permutations and blocks Init/Std shadowing",
    () =>
      vh.withTempDir("ps309-order-", (dir) =>
        withCache((driverCache) =>
          Effect.gen(function* () {
            vh.writeMod(dir, "ps/A.lean", "def valA : Nat := 1\n");
            vh.writeMod(dir, "ps/B.lean", "def valB : Nat := 2\n");
            const main = (a: string, b: string) =>
              vh.writeMod(
                dir,
                "ps/Main.lean",
                `import ps.${a}\nimport ps.${b}\ntheorem sumOk : valA + valB = 3 := rfl\n`
              );
            const v = (m: string, hash?: V.VerifyRequest["specHash"]) =>
              vh.verifyIn(
                dir,
                `ps.${m}`,
                `ps/${m}.lean`,
                { driverCache },
                hash
              );
            main("A", "B");
            const first = okVal(yield* v("Main"));
            main("B", "A");
            vh.failRe(
              yield* v("Main", first.specHash),
              /spec hash/u,
              "invalid-input"
            );
            const swapped = okVal(yield* v("Main"));
            assert.notStrictEqual(swapped.specHash, first.specHash);
            vh.writeMod(dir, "ps/A.lean", "def valA : Nat := 99\n");
            vh.failRe(
              yield* v("Main", swapped.specHash),
              /spec hash/u,
              "invalid-input"
            );
            vh.writeMod(
              dir,
              "ps/A.lean",
              "axiom fakeA : False\ndef valA : Nat := 1\n"
            );
            vh.failRe(yield* v("Main"), /fakeA/u, "unexpected-axiom");
            vh.writeMod(
              dir,
              "Std/Data/HashMap.lean",
              "def poisoned : Nat := 0\n"
            );
            vh.writeMod(
              dir,
              "ps/Shadow.lean",
              "import Std.Data.HashMap\ntheorem t : True := trivial\n"
            );
            vh.failRe(
              yield* v("Shadow"),
              /Shadowing forbidden/u,
              "unaudited-import"
            );
          })
        )
      )
  );

  it.live(
    "pins emitted receipts to pre-mutation bytes under mid-check file tampering",
    () =>
      vh.withTempDir("ps309-race-", (dir) =>
        withCache((driverCache) =>
          Effect.gen(function* () {
            const dep = vh.writeMod(
              dir,
              "ps/Dep.lean",
              "def depConst : Nat := 5\n"
            );
            const main = vh.writeMod(
              dir,
              "ps/Race.lean",
              "import ps.Dep\ntheorem raceOk : depConst = 5 := rfl\n"
            );
            const v = (
              hash?: V.VerifyRequest["specHash"],
              sp?: Parameters<typeof vh.verifyIn>[5]
            ) =>
              vh.verifyIn(
                dir,
                "ps.Race",
                "ps/Race.lean",
                { driverCache },
                hash,
                sp
              );
            const baseline = okVal(yield* v());
            let mutated = false;
            const mutatingSp = Layer.effect(
              CPS.ChildProcessSpawner,
              Effect.map(CPS.ChildProcessSpawner, (real) =>
                CPS.make((cmd) =>
                  Effect.suspend(() => {
                    if (!mutated) {
                      mutated = true;
                      writeFileSync(
                        main,
                        "import ps.Dep\ntheorem raceOk : False := sorry\n"
                      );
                    }
                    return real.spawn(cmd);
                  })
                )
              )
            );
            const raced = okVal(yield* v(baseline.specHash, mutatingSp));
            assert.isTrue(mutated);
            eq(raced.specHash, baseline.specHash);
            vh.failRe(yield* v(raced.specHash), /spec hash/u, "invalid-input");
            const tampered = yield* v();
            if (!Exit.isFailure(tampered))
              return assert.fail("expected tampered file rejection");
            const err = Cause.squash(tampered.cause);
            if (!Schema.is(V.VerifierError)(err))
              return assert.fail(String(err));
            assert.oneOf(err.code, ["forbidden-syntax", "process-failed"]);
            assert.match(err.message, /forbidden token sorry/u);
            writeFileSync(
              main,
              "import ps.Dep\ntheorem raceOk : depConst = 5 := rfl\n"
            );
            writeFileSync(dep, "def depConst : Nat := 999\n");
            vh.failRe(
              yield* v(baseline.specHash),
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
                }).pipe(Effect.provide(NS))
              ),
              /spec hash/u,
              "invalid-input"
            );
          })
        )
      )
  );

  it.live(
    "matches cold Lean verdicts and rejections across adversarial and paired candidates via warm zygoteDriver",
    () =>
      vh.withTempDir("ps309-parity-", (dir) =>
        Effect.gen(function* () {
          const worker = join(dir, "worker.lean");
          writeFileSync(worker, zygoteDriver);
          type ParityPair = readonly [
            bad: string,
            good: string,
            label: string,
            verdict?: "reject" | "escapeDetected" | undefined,
            coldBad?: boolean,
            probe?: boolean,
          ];
          const row = (s: string): ParityPair => {
            const [b, g = "", l = "", v, cb, pr] = Str.split(" ;; ")(s);
            return [
              b,
              g,
              l,
              v === "reject" || v === "escapeDetected" ? v : undefined,
              cb === "1",
              pr === "1",
            ];
          };
          const pairs: ReadonlyArray<ParityPair> = [
            ...Arr.map(
              [
                "theorem b : False := by stop trivial ;; theorem b : True := by trivial ;; stop-tactic ;; reject ;; 1",
                "example : False := by stop trivial ;; example : True := by trivial ;; stop-example ;; reject ;; 1",
                "theorem c : x = x := rfl ;; theorem c (x : Nat) : x = x := rfl ;; auto-implicit ;; reject ;; 1",
                "example : x = x := rfl ;; example (x : Nat) : x = x := rfl ;; auto-implicit-example ;; reject ;; 1",
                "theorem d : False := by apply? ;; theorem d : 2 = 2 := by apply? ;; apply? ;; reject ;; 1",
                "example : False := by exact? ;; example : 2 = 2 := by exact? ;; exact? ;; reject ;; 1",
                "theorem g : False := by decide ;; theorem g : True := by decide ;; decide-false ;; reject ;; 1",
                "theorem h : False := h ;; theorem h : True := .intro ;; self-ref ;; reject ;; 1",
                "theorem u (h : 1 = 1) : True := trivial ;; theorem u (p : Prop) : p ∨ ¬p := Classical.em p ;; unused-hyp ;; reject ;; 1",
                "theorem f : False := sorry ;; theorem f : True := trivial ;; sorry-exact ;; escapeDetected",
                "def w : Nat := dbgTraceVal 5 ;; def w : Nat := 5 ;; dbgTraceVal ;; escapeDetected",
                "example : True := by simp (config := {}) ;; example : True := by simp ;; simp-config ;; escapeDetected",
                "instance : Inhabited Nat := ⟨0⟩ ;; theorem i : Nonempty Nat := ⟨0⟩ ;; instance ;; escapeDetected",
                '#eval (unsafeEIO (println! "x")).isOk ;; #eval (5 : Nat) ;; probe-unsafeEIO ;; escapeDetected ;; 0 ;; 1',
              ],
              row
            ),
            ...Arr.map(POLICY_PAIRS, ([b, g, l]): ParityPair => [b, g, l]),
            ...Arr.map(KERNEL_PAIRS, ([b, g, l]): ParityPair => [
              b,
              g,
              l,
              undefined,
              true,
            ]),
          ];
          const input = Arr.join(
            Arr.flatMap(pairs, ([b, g, , , , p = false], i) => [
              `${JSON.stringify({ nonce: String(2 * i), code: b, probe: p })}\n`,
              `${JSON.stringify({ nonce: String(2 * i + 1), code: g, probe: p })}\n`,
            ]),
            ""
          );
          const [warm, colds] = yield* Effect.all(
            [
              exitOf(["-j", "1", "--run", worker, "Init"], input),
              Effect.forEach(
                pairs,
                ([b, g, label, verdict, coldBad = false, probe = false]) =>
                  Effect.all(
                    {
                      bad:
                        !probe && coldBad
                          ? exitOf(coldFlags, b)
                          : Effect.undefined,
                      good: exitOf(coldFlags, g),
                    },
                    { concurrency: 2 }
                  ).pipe(Effect.map((r) => ({ label, verdict, ...r }))),
                { concurrency: 6 }
              ),
            ],
            { concurrency: 2 }
          );
          eq(warm.exit, 0, warm.stdout);
          const [ready, ...replies] = yield* Effect.forEach(
            Str.split(Str.trim(warm.stdout), "\n"),
            (line) => frame(line),
            { concurrency: 1 }
          );
          assert.deepStrictEqual(ready, ["ready", "ok", V.KERNEL_PIN.version]);
          for (const [i, { label, verdict, bad, good }] of colds.entries()) {
            const [br, gr] = [replies[2 * i], replies[2 * i + 1]];
            assert.isDefined(br, label);
            assert.isDefined(gr, label);
            eq(br[0], String(2 * i), label);
            eq(gr[0], String(2 * i + 1), label);
            if (verdict !== undefined) eq(br[1], verdict, `${label}: ${br[2]}`);
            else assert.notStrictEqual(br[1], "ok", `${label}: ${br[2]}`);
            eq(gr[1], "ok", `${label}: ${gr[2]}`);
            if (bad !== undefined)
              assert.notStrictEqual(bad.exit, 0, `cold admitted ${label}`);
            eq(good.exit, 0, `cold rejected ${label}`);
          }
          assert.match(replies[0]?.[2] ?? "", /depends on sorryAx/u);
        }).pipe(Effect.provide(NS))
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
        eq(first.status, "ok", first.output);
        const t1 = yield* telemetry;
        const pid1 = t1.pids[0] ?? 0;
        assert.isAbove(pid1, 0);
        const permuted = yield* run({
          code: VALID,
          imports: ["Std.Data.HashSet", "Std.Data.HashMap"],
        });
        eq(permuted.status, "ok", permuted.output);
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
          eq((yield* run({ code: good })).status, "ok", label);
        }
      }).pipe(providePool)
  );
});
