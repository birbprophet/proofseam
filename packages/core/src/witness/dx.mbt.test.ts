import { assert, it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as A from "effect/Array";
import * as Effect from "effect/Effect";
import * as Num from "effect/Number";
import * as Str from "effect/String";

import { leanAdmitTacticLines } from "./admit-scan.ts";
import {
  collectDiagnostics,
  moduleDeclaresSpecRoot,
  scanLeanTokens,
} from "./dx.ts";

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
const lexicalPrefixes = ["s!", "m!", "f!"];
const prefixes = [...lexicalPrefixes, "throwError "];
const extra = [
  "println!",
  "dbg_trace ",
  "throwErrorAt (getRef x) ",
  "trace[Meta.debug] ",
  "Macro.trace[test] ",
  "trace_goal[test] ",
  "v!",
  "reportIssue!",
  "reportDbgIssue!",
  "reportEMatchIssue!",
  "throwNamedError foo ",
  "throwNamedErrorAt ref foo ",
  "logNamedError foo ",
  "logNamedErrorAt ref foo ",
  "logNamedWarning foo ",
  "logNamedWarningAt ref foo ",
];
it.effect(
  "Lean diagnostics match generated expression positions across nested interpolated strings",
  () =>
    Effect.gen(function* () {
      const verdict = yield* checkTape({
        seed: 0x161_002,
        runs: 400,
        gen: (t) => ({
          name: t.pick(names) ?? "sorry",
          layers: A.makeBy(t.int(1, 6), () => t.pick(lexicalPrefixes) ?? "s!"),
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
            check(
              `(«sorry», warn.sorry.get, debug.skipKernelTC.get, "${name}", r#"{${name}}"#, /-- ${name} -/ 0)`,
              []
            );
            check(`${extra[layers.length % extra.length]}"{${name}}"`, [
              layers.length + 1,
            ]);
            check(`throwError "${name} \\{${name}} {${name}} ${name}"`, [
              layers.length + 1,
            ]);
            check(
              `throwError "${name} \\{${name}} {(«sorry», warn.sorry.get, debug.skipKernelTC.get, /-- ${name} -/ 0)} ${name}"`,
              []
            );
            check(
              `(foo! "{${name}}", foo!"{${name}}", f s!"text" "{${name}}", throwError "text" "{${name}}", throwErrorAt ref "text" "{${name}}")`,
              []
            );
            check("(`sorryAx, bv_decide?, «Lean.ofReduceNat»)", []);
            check(
              `(«sorry», «native_decide», «bv_decide», "${name}", r#"${name}"#, /-- ${name} -/ 0)`,
              [layers.length + 1]
            );
            const afterMsg = `def f := do\n  throwErrorAt ref msg\n  pure "{"\ntheorem t : False := ${name}`;
            assert.deepStrictEqual(
              A.map(
                collectDiagnostics({ filename: "Msg.lean", source: afterMsg }),
                (f) => f.line ?? 0
              ),
              [4],
              afterMsg
            );
            const lineStartMsg = `def f := throwErrorAt ref\n"{${name}}"`;
            assert.deepStrictEqual(
              A.map(
                collectDiagnostics({
                  filename: "MsgStart.lean",
                  source: lineStartMsg,
                }),
                (f) => f.line ?? 0
              ),
              [],
              lineStartMsg
            );
            const sameLineMsg = `def f := throwErrorAt ref msg "{${name}}"`;
            assert.deepStrictEqual(
              A.map(
                collectDiagnostics({
                  filename: "MsgLine.lean",
                  source: sameLineMsg,
                }),
                (f) => f.line ?? 0
              ),
              [],
              sameLineMsg
            );
            const unknownMacro = `def f := s!"{foo!"{'"'}"} {${name}} -- "`;
            assert.deepStrictEqual(
              A.map(
                collectDiagnostics({
                  filename: "Macro.lean",
                  source: unknownMacro,
                }),
                (f) => f.line ?? 0
              ),
              [1],
              unknownMacro
            );
            const unknownMacroLit = `def f := s!"{foo!"{'"'}"} ${name} -- "`;
            assert.deepStrictEqual(
              A.map(
                collectDiagnostics({
                  filename: "MacroLit.lean",
                  source: unknownMacroLit,
                }),
                (f) => f.line ?? 0
              ),
              [],
              unknownMacroLit
            );
            const panicInterp = `def f := s!"{panic! "{"} {${name}}"`;
            assert.deepStrictEqual(
              A.map(
                collectDiagnostics({
                  filename: "PanicInterp.lean",
                  source: panicInterp,
                }),
                (f) => f.line ?? 0
              ),
              [1],
              panicInterp
            );
            const admitInterp = `theorem t : True := by\n  let x := s!"{\n0}"\n  admit`;
            assert.deepStrictEqual(
              A.map(
                collectDiagnostics({
                  filename: "Admit.lean",
                  source: admitInterp,
                }),
                (f) => f.line ?? 0
              ),
              [4],
              admitInterp
            );
            const panicSrc =
              'def f := panic! "{"\ndef SpecRoot := 0\ndef g := "b}"';
            assert.isTrue(scanLeanTokens(panicSrc).closed, panicSrc);
            assert.isTrue(
              moduleDeclaresSpecRoot(panicSrc, ["SpecRoot"]),
              panicSrc
            );
            assert.isFalse(
              moduleDeclaresSpecRoot(panicSrc, ["OtherRoot"]),
              panicSrc
            );
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    })
);

it.effect("reserved Lean components are reported independently of scope", () =>
  Effect.gen(function* () {
    const verdict = yield* checkTape({
      seed: 0x170_004,
      runs: 200,
      gen: (t) => ({
        id:
          t.pick([
            "sorryAx",
            "trustCompiler",
            "ofReduceBool",
            "ofReduceNat",
            "native_decide",
            "bv_decide",
          ]) ?? "sorryAx",
        quoted: t.int(0, 1),
        prefix: t.pick(prefixes) ?? "s!",
      }),
      prop: ({ id, quoted, prefix }) =>
        Effect.sync(() => {
          const x = quoted === 0 ? id : `«${id}»`;
          const check = (term: string, lines: ReadonlyArray<number> = [1]) => {
            const source = `${term}\n#check ${id}`;
            const hits = collectDiagnostics({
              filename: "Local.lean",
              source,
            });
            for (const hit of hits) {
              assert.include(hit.message, "reserved in checked Lean files");
              assert.include(hit.message, "Rename");
            }
            assert.deepStrictEqual(
              A.map(hits, (h) => h.line ?? 0),
              [...lines, Str.split("\n")(source).length],
              source
            );
          };
          check(`def display := ${prefix}"{(fun ${x} => ${id}) true}"`);
          check(`example (${x} : Bool) : ${id} = ${id} := rfl`);
          check(`theorem sample {a : Nat} (${x} : Nat) : ${id} = ${id} := rfl`);
          check(`def use [${x} : Inhabited Nat] := ${id}`);
          check(`def sample := let ${x} := 1; ${id}`);
          check(
            `example : True := by\n  have ${x} : True := trivial\n  exact ${id}`,
            [2, 3]
          );
          check(
            `def sample := ${prefix}"{match n with | some ${x} => ${id} | none => 0}"`
          );
          check(
            `def sample := do\n  let ${x} ← pure 1\n  return ${id}`,
            [2, 3]
          );
          check(
            `section\nvariable (${x} : Bool)\nexample : ${id} = ${id} := rfl\nend`,
            [2, 3]
          );
          check(
            `section\nuniverse ${x}\ndef use (t : Type ${id}) := t\nend`,
            [2, 3]
          );
          check(`def bar.{${x}} (t : Type ${id}) := t`);
          check(`def use := let ${x} := ${id}; ${id}`, [1]);
          check(`def use := (fun ${x} => ${id}) ${id}`, [1]);
          check(
            `def use := match n with | some ${x} => ${id} | none => ${id}`,
            [1]
          );
          check(`section\nuniverse ${x}\n#check ${id}\nend`, [2, 3]);
          check(
            `def use := ${prefix}"{(fun ${x} => ${id}) true} {${id}}"`,
            [1]
          );
          check(`def use (${x} : Nat) := _root_.sorryAx Nat true`, [1]);
          check(`def use := foo`, []);
          check(`#check «_root_».Prefix.${x}.field`);
          check(`#check ${x}.field`);
          check(`#check «a.b».${x}`);
          check(`structure Config where\n  ${x} : Bool`, [2]);
          check(`inductive Flag | ${x} | other`);
          check(
            `section\nnamespace N\nvariable (${x} : Nat)\nend N\nend\n#check ${x}`,
            [3, 6]
          );
          check(`example (${x} : Nat) : True := by\n  skip\n  ${id}`, [1, 3]);
          check(`#check \`${id}`, []);
          const crSrc = `-- \`\`\r\`\`\n#check ${id}`;
          assert.deepStrictEqual(
            A.map(
              collectDiagnostics({ filename: "Cr.lean", source: crSrc }),
              (h) => h.line ?? 0
            ),
            [2],
            crSrc
          );
          const sepSrc = `-- \`\`\u2028\`\`\n#check ${id}\n#check \`${id}`;
          assert.deepStrictEqual(
            A.map(
              collectDiagnostics({ filename: "Sep.lean", source: sepSrc }),
              (h) => h.line ?? 0
            ),
            [2],
            sepSrc
          );
          check(
            A.join("\n")(A.map(extra, (form) => `#check ${form}"{${x}}"`)),
            A.makeBy(extra.length, Num.increment)
          );
        }),
    });
    assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
  })
);

it.effect(
  "reserved names in product patterns and expressions have the same policy",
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
              A.makeBy(lines.length, Num.increment),
              source
            );
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    })
);

it.effect(
  "unexpanded Lean token findings are always a subset of diagnostics",
  () =>
    Effect.gen(function* () {
      const openers = [
        'def a := m.get!"{"',
        'def a := throwError "{"',
        'def a := throwErrorAt 1 "{"',
        'def a := logNamedError 1 "{"',
        'def a := panic! "{"',
        'def a := "{"',
      ];
      const bodies = [
        "theorem bad : False := sorry",
        "theorem bad : False := debug.skipKernelTC",
        "theorem bad : True := by\n  admit",
        "def bad := sorryAx",
      ];
      const closers = ['def z := "}"', "def z := 0"];
      const verdict = yield* checkTape({
        seed: 0x170_008,
        runs: 200,
        gen: (t) => ({
          open: t.pick(openers) ?? openers[0],
          body: t.pick(bodies) ?? bodies[0],
          close: t.pick(closers) ?? closers[0],
        }),
        prop: ({ open, body, close }) =>
          Effect.sync(() => {
            const source = `${open}\n${body}\n${close}`;
            const base = scanLeanTokens(source);
            const admits = leanAdmitTacticLines(base.tokens);
            const expected = new Set<number>();
            for (const tok of base.tokens) {
              if (tok.kind !== "id") continue;
              if (
                tok.text === "sorry" ||
                tok.text === "debug.skipKernelTC" ||
                (tok.text === "admit" && admits.has(tok.line))
              )
                expected.add(tok.line);
            }
            if (!base.closed) expected.add(base.unclosedLine ?? 1);
            const actual = new Set(
              A.map(
                collectDiagnostics({ filename: "Subset.lean", source }),
                (f) => f.line ?? 0
              )
            );
            for (const line of expected)
              assert.isTrue(actual.has(line), source);
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    })
);
