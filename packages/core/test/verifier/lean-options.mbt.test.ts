import { assert, it } from "@effect/vitest";
import { checkTape, exhaustive } from "@milkenjoyer/formal/mbt";
import * as V from "@proofseam/core/verifier";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";

import { accepted, audit, project, withFixture } from "./olean-harness.ts";

const TIMEOUT = 120_000;
const SAFE = [
  ["autoImplicit", "false"],
  ["relaxedAutoImplicit", "false"],
  ["linter.unusedVariables", "false"],
  ["linter.unusedVariables.funArgs", "true"],
  ["pp.all", "true"],
  ["format.unicode", "false"],
] as const;
const UNSAFE = [
  ["autoImplicit", "true"],
  ["relaxedAutoImplicit", "true"],
  ["debug.skipKernelTC", "true"],
  ["compiler.extract_closed", "false"],
  ["trustCompiler", "true"],
  ["sorry", "true"],
  ["warn.sorry", "false"],
  ["warningAsError", "false"],
  ["maxHeartbeats", "0"],
  ["maxRecDepth", "100000"],
  ["synthInstance.maxHeartbeats", "0"],
  ["pp.maxSteps", "1000000"],
  ["format.width", "9"],
  ["trace.Meta.synthInstance", "true"],
  ["linter", "false"],
  ["autoImplicit.linter.x", "false"],
  ["unknownOption", "false"],
  ["linter.unusedVariables", '"false"'],
  ["«autoImplicit»", "false"],
] as const;
const ALL = [
  ...Arr.map(SAFE, ([name, value]) => ({ name, value, safe: true })),
  ...Arr.map(UNSAFE, ([name, value]) => ({ name, value, safe: false })),
];
const FALLBACK = { name: "autoImplicit", value: "false", safe: true };
const GAPS = [
  " ",
  "\n  ",
  "/- autoImplicit false -/",
  " /- /- nested -/ linter.all false -/ ",
  " -- autoImplicit false\n",
] as const;
const FORMS = ["command", "scoped", "term", "tactic"] as const;
const place = (form: (typeof FORMS)[number], option: string) =>
  ({
    command: `${option}\ntheorem Main.ok : 1 = 1 := rfl\n`,
    scoped: `${option} in\ntheorem Main.ok : 1 = 1 := rfl\n`,
    term: `theorem Main.ok : 1 = 1 := ${option} in rfl\n`,
    tactic: `theorem Main.ok : 1 = 1 := by\n  ${option} in rfl\n`,
  })[form];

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
            const raw = place(
              form,
              `set_option${before}${name}${between}${value}${suffix}`
            );
            seen.add(`${name} ${value}`);
            const result = V.scanStatementSource({ raw, path: "Main.lean" });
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
      ])
        assert.isTrue(
          Result.isFailure(V.scanStatementSource({ raw, path: "Main.lean" })),
          raw
        );
    }),
  TIMEOUT
);

it.live(
  "the Lean driver enforces the same option allowlist at every syntax position",
  () =>
    withFixture({
      deps: [],
      run: (root, cache) =>
        Effect.gen(function* () {
          const check = (label: string, text: string) =>
            audit({
              dir: project({ root, name: label, files: { Main: text } }),
              cache,
            });
          const clean = `${Arr.join(
            Arr.map(FORMS, (form, i) => {
              const [name, value] = SAFE[i] ?? SAFE[0];
              return `namespace N${String(i)}\n${place(form, `set_option${GAPS[i] ?? " "}${name} ${value}`)}end N${String(i)}`;
            }),
            "\n"
          )}
set_option pp.all true
set_option format.unicode false
`;
          const receipt = yield* accepted({
            result: yield* check("clean", clean),
            label: "clean",
          });
          assert.strictEqual(receipt.theoremCount, FORMS.length);
          const verdict = yield* exhaustive({
            axes: { option: Arr.range(0, UNSAFE.length - 1) },
            prop: ({ option }) =>
              Effect.gen(function* () {
                const [name, value] = UNSAFE[option] ?? UNSAFE[0];
                const form = FORMS[option % FORMS.length] ?? "command";
                const text = place(
                  form,
                  `set_option${GAPS[option % GAPS.length] ?? " "}${name} ${value}`
                );
                const result = yield* check(`unsafe${String(option)}`, text);
                assert.isTrue(Result.isFailure(result), text);
                if (Result.isSuccess(result)) return;
                assert.strictEqual(
                  result.failure.code,
                  name === "sorry" ? "process-failed" : "forbidden-syntax",
                  `${text} ${result.failure.message}`
                );
                assert.match(
                  result.failure.message,
                  name === "sorry"
                    ? /unexpected token 'sorry'/
                    : /forbidden option/,
                  text
                );
              }),
          });
          assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
        }),
    }),
  TIMEOUT
);
