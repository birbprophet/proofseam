import { assert, it } from "@effect/vitest";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import { exhaustive } from "../exhaustive.fake.ts";
import { optionDriverSource } from "./driver-batch.fake.ts";
import { runDriverProbe } from "./driver-probe.fake.ts";
import { ALL, FORMS, GAPS, place } from "./lean-option-corpus.fake.ts";

const runOptions = (sources: ReadonlyArray<string>) => {
  const source = optionDriverSource();
  return Effect.map(runDriverProbe({ source, args: sources }), (stdout) => {
    const rows: ReadonlyArray<string> = Str.split("\n")(Str.trim(stdout));
    assert.strictEqual(rows.length, sources.length);
    return Arr.map(rows, (row) =>
      row === "ok" ? Result.succeed(row) : Result.fail(row)
    );
  });
};

const TIMEOUT = 120_000;
const written = (index: number, form: (typeof FORMS)[number]) => {
  const { name, value } = ALL[index] ?? { name: "", value: "" };
  return place({
    form,
    option: `set_option${GAPS[index % GAPS.length] ?? " "}${name} ${value}`,
  });
};
const UNSAFE = Arr.filter(
  Arr.map(ALL, (option, index) => ({ ...option, index })),
  ({ safe }) => !safe
);
const CLEAN = Arr.join(
  Arr.flatMap(ALL, ({ safe }, index) =>
    safe
      ? Arr.map(
          FORMS,
          (form) =>
            `namespace ${form}${String(index)}\n${written(index, form)}end ${form}${String(index)}\n`
        )
      : []
  ),
  "\n"
);

it.live(
  "the Lean driver enforces the option allowlist at every syntax position",
  () =>
    Effect.gen(function* () {
      const [clean, ...outcomes] = yield* runOptions([
        CLEAN,
        ...Arr.map(UNSAFE, ({ index }) =>
          written(index, FORMS[index % FORMS.length] ?? "command")
        ),
      ]);
      assert.isTrue(
        clean !== undefined && Result.isSuccess(clean),
        JSON.stringify(clean)
      );
      assert.strictEqual(outcomes.length, UNSAFE.length);
      const verdict = yield* exhaustive({
        axes: { index: Arr.range(0, UNSAFE.length - 1) },
        prop: ({ index }) =>
          Effect.sync(() => {
            const outcome = outcomes[index];
            const name = UNSAFE[index]?.name;
            assert.isTrue(
              outcome !== undefined && Result.isFailure(outcome),
              name
            );
            if (outcome === undefined || Result.isSuccess(outcome)) return;
            assert.match(
              outcome.failure,
              name === "sorry"
                ? /unexpected token 'sorry'/u
                : /^uncaught exception: forbidden option /u,
              name
            );
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  TIMEOUT
);

it.live(
  "isolates option driver declarations and failures across adjacent builds",
  () =>
    Effect.gen(function* () {
      const valid = "theorem Probe.ok : True := True.intro\n";
      const missing = "theorem Probe.use : True := Probe.ok\n";
      const forbidden = "set_option autoImplicit true\n";
      const states = [
        { text: valid, error: undefined },
        { text: missing, error: /unknown identifier.*Probe\.ok/iu },
        { text: forbidden, error: /forbidden option autoImplicit/u },
      ] as const;
      const transitions = Arr.flatMap(states, (from) =>
        Arr.map(states, (to) => [from, to] as const)
      );
      const sequence = Arr.flatten(transitions);
      const results = yield* runOptions(Arr.map(sequence, ({ text }) => text));
      assert.strictEqual(results.length, sequence.length);
      const verdict = yield* exhaustive({
        axes: { index: Arr.range(0, sequence.length - 1) },
        prop: ({ index }) =>
          Effect.sync(() => {
            const result = results[index];
            const error = sequence[index]?.error;
            assert.isDefined(result);
            if (error === undefined)
              assert.isTrue(Result.isSuccess(result), JSON.stringify(result));
            else {
              assert.isTrue(Result.isFailure(result));
              if (Result.isFailure(result)) assert.match(result.failure, error);
            }
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  TIMEOUT
);
