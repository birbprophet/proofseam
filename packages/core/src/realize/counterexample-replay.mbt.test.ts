import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";

import { assert, describe, it } from "@effect/vitest";
import * as C from "@proofseam/core/contract";
import * as R from "@proofseam/core/realize";
import * as W from "@proofseam/core/witness";
import * as A from "effect/Arbitrary";
import type * as Cause from "effect/Cause";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";
import * as S from "effect/Schema";

import { checkTapeRuns } from "../tape-replay.fake.ts";

const smallInt = A.schema(
  S.Int.check(S.isBetween({ minimum: -500, maximum: 500 }))
);
const token = A.schema(S.String.check(S.isPattern(/^[a-z0-9]{1,8}$/)));
const payload = A.all({
  a: smallInt,
  b: smallInt,
  tag: token,
  delta: A.schema(S.Int.check(S.isBetween({ minimum: 1, maximum: 99 }))),
});

const MODES = [
  "match",
  "nonzero",
  "unsafe-output",
  "mismatch",
  "multi-json",
  "shell-meta",
  "timeout",
] as const;

const ENTRY_SCRIPT =
  'import { readFileSync } from "node:fs";\nprocess.stdout.write(readFileSync(0, "utf8"));\n';

const makeWitness = (input: {
  readonly seamId: string;
  readonly property: string;
  readonly value: S.Json;
  readonly expected?: S.Json;
  readonly observed?: S.Json;
}) => {
  const envelope = C.makeWitnessEnvelope({
    kind: "counterexample",
    seamId: input.seamId,
    property: input.property,
    input: input.value,
    ...(input.expected === undefined ? {} : { expected: input.expected }),
    ...(input.observed === undefined ? {} : { observed: input.observed }),
  });
  assert.isTrue(Result.isSuccess(envelope));
  if (Result.isFailure(envelope)) throw new Error("invalid witness envelope");
  return envelope.success;
};

const assertReplayError = (verdict: R.CounterexampleReplayVerdict) => {
  assert.strictEqual(verdict._tag, "replay_error");
  assert.strictEqual(verdict.code, "INTERNAL_ERROR");
  assert.strictEqual(verdict.exitCode, C.GATE_EXIT_CODES.INFRA_ERROR);
  assert.strictEqual(verdict.exitCode, 1);
};

const scriptFor = (dir: string, name: string, source: string) => {
  const file = path.join(dir, name);
  fs.writeFileSync(file, source, "utf8");
  return name;
};

describe("@proofseam/core/realize counterexample-replay MBT oracle", () => {
  it.live(
    "enforces GATE_EXIT_CODES, fail-closed errors, shell safety, and distinct repro format",
    () =>
      Effect.acquireUseRelease(
        Effect.sync(() => {
          const dir = fs.mkdtempSync(
            path.join(os.tmpdir(), "proofseam-replay-")
          );
          const echo = scriptFor(dir, "echo.mjs", ENTRY_SCRIPT);
          const nonzero = scriptFor(
            dir,
            "nonzero.mjs",
            `${ENTRY_SCRIPT}process.exit(3);\n`
          );
          const multi = scriptFor(
            dir,
            "multi.mjs",
            'process.stdout.write("1 2\\n");\n'
          );
          const unsafe = scriptFor(
            dir,
            "unsafe.mjs",
            'process.stdout.write("9007199254740992\\n");\n'
          );
          const slow = scriptFor(
            dir,
            "slow.mjs",
            "setTimeout(() => {}, 2000);\n"
          );
          return { dir, echo, nonzero, multi, unsafe, slow };
        }),
        ({ dir, echo, nonzero, multi, unsafe, slow }) =>
          Effect.gen(function* () {
            let completed = 0;
            let refuted: Cause.Cause<unknown> | undefined;
            const untilRefuted = <A, E, R>(replay: Effect.Effect<A, E, R>) =>
              Effect.suspend(() =>
                refuted === undefined
                  ? Effect.onError(replay, (cause) =>
                      Effect.sync(() => {
                        refuted ??= cause;
                      })
                    )
                  : Effect.failCause(refuted)
              );
            yield* checkTapeRuns({
              seed: 0x51a7_94c2,
              runs: MODES.length * 2,
              concurrency: 7,
              gen: (t, run) => ({
                seed: t.next(),
                mode: MODES[run % MODES.length] ?? "match",
              }),
              prop: ({ seed, mode }) =>
                untilRefuted(
                  Effect.gen(function* () {
                    const samples = yield* A.sampleEffect(payload, {
                      seed,
                      count: 1,
                    });
                    const sample = samples[0];
                    assert.isDefined(sample);
                    const value = { a: sample.a, b: sample.b, tag: sample.tag };
                    const witness = makeWitness({
                      seamId: `seam_${sample.tag}`,
                      property: "roundtrip",
                      value,
                      expected: value,
                      observed: {
                        a: sample.a + sample.delta,
                        b: sample.b,
                        tag: sample.tag,
                      },
                    });
                    const realization = {
                      kind: "typescript" as const,
                      entry: echo,
                      cwd: dir,
                      timeoutMs: 2_000,
                    };
                    const snippet = W.renderSurfaceBCounterexampleRepro({
                      witness,
                      realization,
                    });
                    assert.strictEqual(snippet.format, W.SurfaceBReplayFormat);
                    assert.strictEqual(snippet.format, "surface-b-replay/1");
                    assert.notStrictEqual(snippet.format, W.WitnessReproFormat);
                    assert.strictEqual(
                      W.renderSurfaceBCounterexampleRepro(witness).format,
                      W.WitnessReproFormat
                    );

                    const missingExpected = makeWitness({
                      seamId: `seam_${sample.tag}`,
                      property: "missing",
                      value,
                    });
                    assertReplayError(
                      yield* R.replayCounterexample({
                        witness: missingExpected,
                        realization,
                      })
                    );
                    assertReplayError(
                      yield* R.replayCounterexample({
                        witness,
                        realization,
                        extra: true,
                      })
                    );
                    assertReplayError(
                      yield* R.replayCounterexample({
                        witness: { ...witness, extra: true },
                        realization,
                      })
                    );
                    assertReplayError(
                      yield* R.replayCounterexample({
                        witness,
                        realization: { ...realization, extra: true },
                      })
                    );
                    const unsafeInput = makeWitness({
                      seamId: `seam_${sample.tag}`,
                      property: "unsafe-input",
                      value: 9_007_199_254_740_992,
                      expected: 0,
                    });
                    assertReplayError(
                      yield* R.replayCounterexample({
                        witness: unsafeInput,
                        realization,
                      })
                    );

                    if (mode === "match") {
                      const out = yield* R.replayCounterexample({
                        witness,
                        realization,
                      });
                      assert.strictEqual(out._tag, "translation_mismatch");
                      assert.strictEqual(out.code, "TRANSLATION_MISMATCH");
                      assert.strictEqual(
                        out.exitCode,
                        C.GATE_EXIT_CODES.TRANSLATION_MISMATCH
                      );
                      assert.strictEqual(out.exitCode, 4);
                      assert.notStrictEqual(out.exitCode, 0);
                      assert.notStrictEqual(out.exitCode, 2);
                    } else if (mode === "mismatch") {
                      const differing = makeWitness({
                        seamId: `seam_${sample.tag}`,
                        property: "roundtrip",
                        value,
                        expected: {
                          a: sample.a + sample.delta,
                          b: sample.b,
                          tag: sample.tag,
                        },
                      });
                      const out = yield* R.replayCounterexample({
                        witness: differing,
                        realization,
                      });
                      assert.strictEqual(out._tag, "confirmed_refutation");
                      assert.strictEqual(out.code, "IMPL_VIOLATION");
                      assert.strictEqual(
                        out.exitCode,
                        C.GATE_EXIT_CODES.IMPL_VIOLATION
                      );
                      assert.strictEqual(out.exitCode, 2);
                      assert.notStrictEqual(out.exitCode, 0);
                    } else if (mode === "nonzero") {
                      assertReplayError(
                        yield* R.replayCounterexample({
                          witness,
                          realization: { ...realization, entry: nonzero },
                        })
                      );
                    } else if (mode === "multi-json") {
                      assertReplayError(
                        yield* R.replayCounterexample({
                          witness,
                          realization: { ...realization, entry: multi },
                        })
                      );
                    } else if (mode === "unsafe-output") {
                      assertReplayError(
                        yield* R.replayCounterexample({
                          witness,
                          realization: { ...realization, entry: unsafe },
                        })
                      );
                    } else if (mode === "shell-meta") {
                      const pwned = path.join(dir, "pwned");
                      const meta = "$(touch pwned)";
                      const metaWitness = makeWitness({
                        seamId: `seam_${sample.tag}`,
                        property: "shell-safety",
                        value: meta,
                        expected: meta,
                      });
                      const out = yield* R.replayCounterexample({
                        witness: metaWitness,
                        realization,
                      });
                      assert.isFalse(fs.existsSync(pwned));
                      assert.strictEqual(out._tag, "translation_mismatch");
                      assert.strictEqual(out.exitCode, 4);
                      if (out._tag !== "replay_error")
                        assert.strictEqual(out.diagnostic.observed, meta);
                    } else {
                      assertReplayError(
                        yield* R.replayCounterexample({
                          witness,
                          realization: {
                            ...realization,
                            entry: slow,
                            timeoutMs: 60,
                          },
                        })
                      );
                    }
                    completed += 1;
                  })
                ),
            });
            assert.strictEqual(completed, 14);
          }),
        ({ dir }) =>
          Effect.sync(() => fs.rmSync(dir, { recursive: true, force: true }))
      ),
    60_000
  );
});
