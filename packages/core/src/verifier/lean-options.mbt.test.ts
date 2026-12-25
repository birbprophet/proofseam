import { assert, it } from "@effect/vitest";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";

import { exhaustive } from "../exhaustive.fake.ts";
import { runDriverBatch } from "./driver-batch.fake.ts";
import { ALL, FORMS, GAPS, place } from "./lean-option-corpus.fake.ts";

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
      const [clean, ...outcomes] = yield* runDriverBatch([
        { text: CLEAN, audit: false },
        ...Arr.map(UNSAFE, ({ index }) => ({
          text: written(index, FORMS[index % FORMS.length] ?? "command"),
          audit: false,
        })),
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
