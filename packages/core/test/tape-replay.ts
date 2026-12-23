import { assert } from "@effect/vitest";
import { checkTape, encodeTape, makeTape } from "@milkenjoyer/formal/mbt";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";

export type Tape = ReturnType<typeof makeTape>;

const tapeSeed = (seed: number, run: number) => (seed + run) >>> 0;

export const checkTapeRuns = Effect.fnUntraced(function* <A, E, R>(o: {
  readonly seed: number;
  readonly runs: number;
  readonly concurrency: number;
  readonly gen: (t: Tape, run: number) => A;
  readonly prop: (value: A, run: number) => Effect.Effect<void, E, R>;
}) {
  assert.isAtLeast(o.runs, 1);
  yield* Effect.forEach(
    Arr.range(0, o.runs - 1),
    Effect.fnUntraced(function* (run) {
      const verdict = yield* checkTape({
        seed: tapeSeed(o.seed, run),
        runs: 1,
        gen: (t) => o.gen(t, run),
        prop: (value) => o.prop(value, run),
      });
      assert.strictEqual(
        verdict._tag,
        "Passed",
        JSON.stringify({ run, verdict })
      );
    }),
    { concurrency: o.concurrency, discard: true }
  );
});

export const drawTapeRuns = <A>(o: {
  readonly seed: number;
  readonly runs: number;
  readonly gen: (t: Tape, run: number) => A;
}) => {
  assert.isAtLeast(o.runs, 1);
  return Arr.makeBy(o.runs, (run) => {
    const tape = makeTape({ seed: tapeSeed(o.seed, run) });
    const value = o.gen(tape, run);
    return { value, token: encodeTape(tape.words()) };
  });
};

export const replayTapeRuns = Effect.fnUntraced(function* <A, E, R>(o: {
  readonly drawn: ReadonlyArray<{ readonly value: A; readonly token: string }>;
  readonly gen: (t: Tape, run: number) => A;
  readonly prop: (value: A, run: number) => Effect.Effect<void, E, R>;
}) {
  assert.isAtLeast(o.drawn.length, 1);
  for (const [run, { value, token }] of o.drawn.entries()) {
    const verdict = yield* checkTape({
      token,
      gen: (t) => o.gen(t, run),
      prop: (replayed) =>
        Effect.andThen(
          Effect.sync(() => assert.deepStrictEqual(replayed, value)),
          o.prop(replayed, run)
        ),
    });
    assert.strictEqual(
      verdict._tag,
      "Passed",
      JSON.stringify({ run, verdict })
    );
  }
});
