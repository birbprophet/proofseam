import { assert, it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Rec from "effect/Record";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { configParityOps } from "./fixtures.fake.ts";

const { permute } = configParityOps;

interface WireSource {
  readonly path: string;
  readonly content: string;
}

const wireInput = (sources: ReadonlyArray<WireSource>) => ({
  schemaVersion: C.CONFIG_PARITY_SCHEMA_VERSION,
  seamId: "wire",
  parityTable: [
    {
      symbolId: "E",
      wireEnum: true,
      bindings: Arr.map(sources, ({ path }) =>
        Str.endsWith(".json")(path)
          ? {
              id: path,
              extractor: "json:jsonpath",
              sourcePath: path,
              selector: "$.e",
            }
          : {
              id: path,
              extractor: "ts:export",
              sourcePath: path,
              selector: "E",
            }
      ),
    },
  ],
  sources,
});

const encodedLiteral = S.encodeSync(S.Literal("x"));

const schemaExport = (call: string) =>
  `import * as S from "effect/Schema"; export const E = S.${call};`;

export const registerWireEnumTests = (): void => {
  it.effect(
    "models every wire enum pair under permutations and single source changes",
    () =>
      Effect.gen(function* () {
        const result = yield* checkTape({
          seed: 0x665_0001,
          runs: 36,
          gen: (t) => ({
            width: t.int(2, 6),
            prefix: t.int(0, 1000),
            fault: t.int(-1, 4),
            order: permute([0, 1, 2, 3, 4], (a, b) => t.int(a, b)),
          }),
          prop: ({ width, prefix, fault, order }) =>
            Effect.sync(() => {
              const model = Arr.map(order, (i) => {
                const values = Arr.makeBy(
                  width,
                  (j) =>
                    `v${String(prefix)}_${String(j)}${i === fault && j === 0 ? "x" : ""}`
                );
                const names = Arr.makeBy(width, (j) => `K${String(j)}`);
                const pairs = Arr.map(
                  names,
                  (name, j) => [name, values[j]] as const
                );
                const serialized = JSON.stringify(values);
                const labels = Arr.map(values, (v) => JSON.stringify(v));
                const named = i === 0 || i === 1;
                const path = String(i) + (i === 0 || i === 2 ? ".json" : ".ts");
                let content: string;
                if (i === 0)
                  content = JSON.stringify({ e: Rec.fromEntries(pairs) });
                else if (i === 1)
                  content = `export enum E {${Arr.join(
                    Arr.map(pairs, ([k, v]) => k + "=" + JSON.stringify(v)),
                    ","
                  )}}`;
                else if (i === 2) content = JSON.stringify({ e: values });
                else if (i === 3)
                  content = "export type E=" + Arr.join(labels, "|");
                else {
                  content = schemaExport(`Literals(${serialized})`);
                  const encode = S.encodeSync(S.Literals(values));
                  for (const value of values)
                    assert.strictEqual(encode(value), value);
                }
                return { path, content, values, named, pairs };
              });
              const evaluate = (rows: typeof model) =>
                C.evaluateConfigParitySeam(
                  wireInput(
                    Arr.map(rows, ({ path, content }) => ({ path, content }))
                  )
                );
              const all = evaluate(model);
              assert.deepStrictEqual(all, evaluate(Arr.reverse(model)));
              assert.isTrue(S.is(C.ConfigParityVerdict)(all));
              let count = 0;
              for (const left of model)
                for (const right of model) {
                  if (left.path >= right.path) continue;
                  const agrees =
                    left.named && right.named
                      ? JSON.stringify(left.pairs) ===
                        JSON.stringify(right.pairs)
                      : Arr.every(left.values, (value) =>
                          Arr.contains(right.values, value)
                        );
                  const pair = evaluate([left, right]);
                  assert.strictEqual(
                    pair.accepted,
                    agrees,
                    JSON.stringify(pair.violations)
                  );
                  if (!agrees) {
                    count += 1;
                    assert.strictEqual(pair.violations.length, 1);
                    assert.strictEqual(
                      pair.violations[0]?.code,
                      "value-mismatch"
                    );
                    for (const finding of pair.violations)
                      assert.deepInclude(all.violations, finding);
                  }
                }
              assert.strictEqual(all.violations.length, count);
              assert.strictEqual(all.accepted, count === 0);
            }),
        });
        assert.strictEqual(result._tag, "Passed", JSON.stringify(result));
      })
  );

  it.effect(
    "preserves member associations through value only wire enum sources",
    () =>
      Effect.sync(() => {
        const list = { path: "a.json", content: '{"e":["y","x"]}' };
        const first = { path: "b.ts", content: 'export enum E {A="x",B="y"}' };
        const swapped = {
          path: "c.ts",
          content: 'export enum E {A="y",B="x"}',
        };
        const pair = C.evaluateConfigParitySeam(wireInput([list, first]));
        assert.isTrue(pair.accepted);
        assert.deepStrictEqual(
          Arr.map(pair.bindings, (b) => b.memberNames),
          ["unavailable", "not-compared"]
        );
        for (const other of [
          swapped,
          { path: "c.json", content: '{"e":{"A":"y","B":"x"}}' },
        ]) {
          const drift = C.evaluateConfigParitySeam(
            wireInput([list, first, other])
          );
          assert.isFalse(drift.accepted);
          assert.strictEqual(drift.violations.length, 1);
          assert.strictEqual(drift.violations[0]?.code, "value-mismatch");
          assert.strictEqual(
            Arr.filter(
              drift.bindings,
              (b) => !b.ok && b.memberNames === "compared"
            ).length,
            2
          );
        }
        const input = wireInput([list, first]);
        const duplicate = C.evaluateConfigParitySeam({
          ...input,
          parityTable: [
            {
              symbolId: "E",
              wireEnum: true,
              bindings: [
                input.parityTable[0]?.bindings[0],
                {
                  extractor: "json:jsonpath",
                  sourcePath: list.path,
                  selector: '$["e"]',
                },
              ],
            },
          ],
        });
        assert.include(
          Arr.map(duplicate.violations, (v) => v.code),
          "duplicate-binding"
        );
        assert.strictEqual(duplicate.bindings.length, 1);
      })
  );

  it.effect(
    "checks Effect literal arity and refuses unresolved wire enum declarations",
    () =>
      Effect.sync(() => {
        const literal = schemaExport('Literal("x")');
        const list = {
          path: "a.json",
          content: JSON.stringify({ e: [encodedLiteral("x")] }),
        };
        const check = (content: string) =>
          C.evaluateConfigParitySeam(
            wireInput([list, { path: "b.ts", content }])
          );
        assert.isTrue(check(literal).accepted);
        const object = 'export const E = {A:"x", "B":"y"} as const;';
        const namedInput = (content: string) =>
          wireInput([
            { ...list, content: '{"e":{"A":"x","B":"y"}}' },
            { path: "b.ts", content },
          ]);
        const patched = C.evaluateConfigParitySeam(
          namedInput(
            'export const E={A:"x",B:"y"} as const, patch=Object.assign(E,{A:"z"});'
          )
        );
        assert.isFalse(patched.accepted);
        assert.strictEqual(patched.violations[0]?.sourcePath, "b.ts");
        assert.strictEqual(
          patched.violations[0]?.code,
          "unparseable-expression"
        );
        const wire = namedInput(object);
        const legacy = C.evaluateConfigParitySeam({
          ...wire,
          parityTable: Arr.map(wire.parityTable, ({ symbolId, bindings }) => ({
            symbolId,
            bindings,
          })),
        });
        assert.isTrue(legacy.accepted);
        assert.notStrictEqual(
          C.evaluateConfigParitySeam(wire).inputDigest,
          legacy.inputDigest
        );
        const literals = schemaExport('Literals(["x","y"])');
        const companion = "export type E = typeof E.Type;";
        for (const content of [
          object,
          literals + companion,
          schemaExport('Literals(["x","y"] as const)'),
          '"use strict"; export enum E {A="x", B="y"}',
        ]) {
          const verdict = C.evaluateConfigParitySeam(namedInput(content));
          assert.isTrue(verdict.accepted, content);
          assert.strictEqual(
            verdict.bindings[0]?.memberNames,
            content === object || Str.startsWith('"use strict"')(content)
              ? "compared"
              : "not-compared"
          );
        }
        for (const source of [
          Str.replace("import *", "import typeof *")(literal),
          Str.replace("* as S", "S")(literal),
          Str.replace("const E", "let E")(literal),
          Str.replace("const E", "declare const E")(literal),
          Str.replace("const E", "const E: unknown")(literal),
          Str.replace("S.Literal", "S[Literal]")(literal),
          schemaExport('Literal<"x">("x")'),
          schemaExport('Literals(["x"] as any)'),
          literal + companion + "E.reset();",
          literal + "export type E = typeof Other.Type;",
          object + "E.A = 'z';",
          object + "Object.assign(E, {});",
          Str.replace("as const", "as any")(object),
          Str.replace("A:", '["A"]:')(object),
          'export {E} from "./other";',
          'export declare type E="x";',
          'export declare enum E {A="x"}',
          'export const enum E {A="x"}',
          'export enum E {A="x","A"="y"}',
          'export enum E {A="x",B="x"}',
          schemaExport('Literal("x","y")'),
          schemaExport('Literals(["x","x"])'),
          schemaExport("Literals([...xs])"),
          schemaExport('Literal("x").pipe(S.decodeTo(S.String))'),
          Str.replace("effect/Schema", "local")(literal),
          Str.replace("S.Literal", "T.Literal")(literal),
          Str.replace("import *", "import type *")(literal),
          'const S={Literal:()=>0};export const E=S.Literal("x");',
          literal + "Object.assign(E,{});",
          'export enum E { A="x" } E.A="y";',
          'export type E<T>="x"',
          "export enum E {A=1}",
          'export type E="x"|',
          "export type E=" +
            Str.repeat(25_000)("(") +
            '"x"' +
            Str.repeat(25_000)(")"),
        ]) {
          const verdict = check(source);
          assert.isFalse(verdict.accepted);
          assert.strictEqual(verdict.violations[0]?.sourcePath, "b.ts");
          assert.strictEqual(
            verdict.violations[0]?.code,
            "unparseable-expression"
          );
        }
        for (const content of [
          '{"e":[]}',
          '{"e":["x","x"]}',
          '{"e":[1]}',
          '{"e":{"A":"x","A":"y"}}',
          '{"e":["x"]',
          '{"e":' + Str.repeat(5000)("[") + Str.repeat(5000)("]") + "}",
        ]) {
          const verdict = C.evaluateConfigParitySeam(
            wireInput([
              { ...list, content },
              { path: "b.ts", content: literal },
            ])
          );
          assert.isFalse(verdict.accepted);
          assert.strictEqual(verdict.violations[0]?.sourcePath, list.path);
        }
        const depth = C.MAX_CONFIG_PARITY_VALUE_DEPTH;
        const deep = C.evaluateConfigParitySeam(
          wireInput([
            {
              ...list,
              content:
                '{"e":' +
                Str.repeat(depth)("[") +
                '"x"' +
                Str.repeat(depth)("]") +
                "}",
            },
            { path: "b.ts", content: literal },
          ])
        );
        assert.strictEqual(
          deep.violations[0]?.message,
          "JSON nesting depth exceeded"
        );
      })
  );

  it.effect(
    "checks wire symbol options and distinguishes Unicode spellings",
    () =>
      Effect.sync(() => {
        const input = wireInput([
          { path: "a.json", content: '{"e":["e\u0301"]}' },
          { path: "b.ts", content: 'export enum E { A="\u00e9" }' },
        ]);
        for (const [text, code] of [
          ["e\u0301", "U+0301"],
          ["[U+00E9]", "U+005B"],
          ["😀", "U+1F600"],
        ] as const) {
          const verdict = C.evaluateConfigParitySeam(
            wireInput([
              { path: "a.json", content: JSON.stringify({ e: [text] }) },
              { path: "b.ts", content: 'export enum E { A="\u00e9" }' },
            ])
          );
          for (const cp of ["U+00E9", code])
            assert.include(verdict.violations[0]?.message ?? "", cp);
        }
        const bindings = input.parityTable[0]?.bindings ?? [];
        for (const options of [
          { ordered: false },
          { ordered: true },
          { expected: { kind: "bool", value: true } },
        ]) {
          for (const selected of [bindings, [], Arr.take(bindings, 1)]) {
            const result = C.evaluateConfigParitySeam({
              ...input,
              sources: selected.length === 1 ? [] : input.sources,
              parityTable: [
                {
                  symbolId: "E",
                  wireEnum: true,
                  bindings: selected,
                  ...options,
                },
              ],
            });
            assert.deepStrictEqual(result.violations, [
              {
                code: "invalid-input",
                symbolId: "E",
                message: "Wire enums do not support expected or ordered",
              },
            ]);
          }
        }
        for (const extractor of ["rust:enum", "rust:const", "lean:Const"]) {
          const result = C.evaluateConfigParitySeam({
            ...input,
            parityTable: [
              {
                symbolId: "E",
                wireEnum: true,
                bindings: Arr.map(bindings, (b) => ({ ...b, extractor })),
              },
            ],
          });
          assert.strictEqual(
            result.violations[0]?.message,
            "Unsupported wire enum extractor"
          );
        }
      })
  );
};
