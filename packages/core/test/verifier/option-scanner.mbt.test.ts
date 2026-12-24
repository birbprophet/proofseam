import { assert, it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";

import { scanStatementSource } from "../../src/verifier/statement-inspect.ts";
import { ALL, FORMS, GAPS, place } from "./lean-option-corpus.ts";

const TIMEOUT = 60_000;
const FALLBACK = { name: "autoImplicit", value: "false", safe: true };

it.effect(
  "source scanner admits exactly the allowlisted options through comments and line breaks",
  () =>
    Effect.gen(function* () {
      const seen = new Set<string>();
      const verdict = yield* checkTape({
        seed: 0x217_002,
        runs: 1_200,
        gen: (t) => ({
          option: t.int(0, ALL.length - 1),
          before: t.pick(GAPS) ?? " ",
          between: t.pick(GAPS) ?? " ",
          form: t.pick(FORMS) ?? "command",
          suffix: t.pick(["", "", "", "x", ".x"]) ?? "",
        }),
        prop: ({ option, before, between, form, suffix }) =>
          Effect.sync(() => {
            const { name, value, safe } = ALL[option] ?? FALLBACK;
            const raw = place({
              form,
              option: `set_option${before}${name}${between}${value}${suffix}`,
            });
            seen.add(`${name} ${value}`);
            const result = scanStatementSource({ raw, path: "Main.lean" });
            assert.strictEqual(
              Result.isSuccess(result),
              safe && suffix === "",
              raw
            );
            if (Result.isFailure(result))
              assert.strictEqual(result.failure.code, "forbidden-syntax", raw);
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      assert.strictEqual(seen.size, ALL.length);
      for (const raw of [
        "set_option",
        "set_option autoImplicit",
        "set_option /- autoImplicit false",
        "set_optionautoImplicit false set_option",
        "set_option autoImplicit false set_option maxHeartbeats 0",
        "«set_option» autoImplicit false",
        "set_option maxHeartbeats -1",
        "set_option maxHeartbeats200000",
        "set_option maxHeartbeats 200000.5",
        "set_option maxRecDepth 1000000000000000000000000000000",
      ])
        assert.isTrue(
          Result.isFailure(scanStatementSource({ raw, path: "Main.lean" })),
          raw
        );
    }),
  TIMEOUT
);
