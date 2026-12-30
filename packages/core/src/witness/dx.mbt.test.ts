import { assert, it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as A from "effect/Array";
import * as Effect from "effect/Effect";
import * as Str from "effect/String";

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

it.effect(
  "Lean locals stay within their binder regions and preserve free occurrences",
  () =>
    Effect.gen(function* () {
      const verdict = yield* checkTape({
        seed: 0x170_004,
        runs: 200,
        gen: (t) => ({
          id:
            t.pick([
              "sorryAx",
              "trustCompiler",
              "native_decide",
              "bv_decide",
            ]) ?? "sorryAx",
          quoted: t.int(0, 1),
          prefix: t.pick(prefixes) ?? "s!",
        }),
        prop: ({ id, quoted, prefix }) =>
          Effect.sync(() => {
            const x = quoted === 0 ? id : `«${id}»`;
            const check = (term: string, lines: ReadonlyArray<number> = []) => {
              const source = `${term}\n#check ${id}`;
              const hits = collectDiagnostics({
                filename: "Local.lean",
                source,
              });
              assert.deepStrictEqual(
                A.map(hits, (h) => h.line ?? 0),
                [...lines, Str.split("\n")(source).length],
                source
              );
            };
            check(`def display := ${prefix}"{(fun ${x} => ${id}) true}"`);
            check(`example (${x} : Bool) : ${id} = ${id} := rfl`);
            check(
              `theorem sample {a : Nat} (${x} : Nat) : ${id} = ${id} := rfl`
            );
            check(`def use [${x} : Inhabited Nat] := ${id}`);
            check(`def sample := let ${x} := 1; ${id}`);
            check(
              `example : True := by\n  have ${x} : True := trivial\n  exact ${id}`
            );
            check(
              `def sample := ${prefix}"{match n with | some ${x} => ${id} | none => 0}"`
            );
            check(`def sample := do\n  let ${x} ← pure 1\n  return ${id}`);
            check(
              `section\nvariable (${x} : Bool)\nexample : ${id} = ${id} := rfl\nend`
            );
            check(`section\nuniverse ${x}\ndef use (t : Type ${id}) := t\nend`);
            check(`def bar.{${x}} (t : Type ${id}) := t`);
            check(`def use := let ${x} := ${id}; ${id}`, [1]);
            check(`def use := (fun ${x} => ${id}) ${id}`, [1]);
            check(
              `def use := match n with | some ${x} => ${id} | none => ${id}`,
              [1]
            );
            check(`section\nuniverse ${x}\n#check ${id}\nend`, [3]);
            check(
              `def use := ${prefix}"{(fun ${x} => ${id}) true} {${id}}"`,
              [1]
            );
            check(`def use (${x} : Nat) := _root_.sorryAx Nat true`, [1]);
            check(`def use := foo`);
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    })
);

it.effect(
  "product patterns bind every component only in the selected body",
  () =>
    Effect.gen(function* () {
      const verdict = yield* checkTape({
        seed: 0x170_006,
        runs: 300,
        gen: (t) => ({
          depth: t.int(1, 9),
          left: t.int(0, 1),
          prefix: t.pick(prefixes) ?? "s!",
          quoted: t.int(0, 1),
        }),
        prop: ({ depth, left, prefix, quoted }) =>
          Effect.sync(() => {
            const first = quoted === 1 ? "«sorryAx»" : "sorryAx";
            let pattern =
              left === 1
                ? `(${first}, trustCompiler)`
                : `(trustCompiler, ${first})`;
            for (let i = 1; i < depth; i += 1)
              pattern =
                (i + left) % 2 === 0 ? `(_, ${pattern})` : `(${pattern}, _)`;
            const body = "sorryAx + trustCompiler";
            const local = `let ${pattern} := x; ${body}`;
            const arm = `match x with | ${pattern} => ${body}`;
            const lines = [
              `def a := ${local}`,
              `def b := ${arm}`,
              `def c := ${prefix}"{${local}} {${arm}}"`,
              `def d := s!"{${prefix}"{${arm}}"}"`,
              `def e := (${local}) + sorryAx`,
              `def f := (${arm}) + trustCompiler`,
              `def g := let ${pattern} := sorryAx; ${body}`,
              `def h := ${arm} | _ => trustCompiler`,
              `def i := ${prefix}"{${local}} {sorryAx}"`,
              `def j := (${arm}, trustCompiler)`,
              "#check sorryAx",
              "#check trustCompiler",
            ];
            lines.push(
              `def k := match x with | some ${pattern} => ${body} | none => 0`
            );
            lines.push(
              `def l := s!"{match x with | some ${pattern} => ${body} | none => 0}"`
            );
            const source = A.join("\n")(lines);
            const hits = collectDiagnostics({
              filename: "Product.lean",
              source,
            });
            assert.deepStrictEqual(
              A.map(hits, (h) => h.line),
              [5, 6, 7, 8, 9, 10, 11, 12],
              source
            );
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    })
);
