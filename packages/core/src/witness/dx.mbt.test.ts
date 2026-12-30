import { assert, it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as A from "effect/Array";
import * as Effect from "effect/Effect";

import { collectDiagnostics } from "./dx.ts";

const names = [
  "sorry",
  "sorryAx",
  "«sorryAx»",
  "native_decide",
  "bv_decide",
  "Lean.ofReduceBool",
  "Lean.«ofReduceNat»",
  "trustCompiler",
  "Lean.trustCompiler",
  "debug.skipKernelTC",
];
const prefixes = ["s!", "m!", "f!", "throwError "];
it.effect(
  "Lean diagnostics match generated expression positions across nested interpolated strings",
  () =>
    Effect.gen(function* () {
      const verdict = yield* checkTape({
        seed: 0x161_002,
        runs: 400,
        gen: (t) => ({
          name: t.pick(names) ?? "sorry",
          layers: A.makeBy(t.int(1, 6), () => t.pick(prefixes) ?? "s!"),
        }),
        prop: ({ name, layers }) =>
          Effect.sync(() => {
            const check = (term: string, lines: ReadonlyArray<number>) => {
              const expression = A.reduce(
                layers,
                term,
                (body, prefix) =>
                  `${prefix}"${name} \\{${name}} {let x := { a := "}" }; /- } -/\n${body}} ${name}"`
              );
              const source = `/-- ${name} -/ def demo := ${expression} -- ${name}`;
              const findings = collectDiagnostics({
                filename: "Case.lean",
                source,
              });
              assert.deepStrictEqual(
                A.map(findings, (f) => f.line ?? 0),
                lines,
                source
              );
            };
            check(name, [layers.length + 1]);
            check(`(foo! "{${name}}", f s!"text" "{${name}}")`, []);
            check("(`sorryAx, bv_decide?, «Lean.ofReduceNat»)", []);
            check(
              `(«sorry», «native_decide», «bv_decide», "${name}", r#"${name}"#, /-- ${name} -/ 0)`,
              []
            );
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    })
);
