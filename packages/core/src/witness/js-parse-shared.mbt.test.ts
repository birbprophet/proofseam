import { assert, it } from "@effect/vitest";
import { exhaustive } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";

import { collectDiagnostics, collectFormulaDiagnostics } from "./dx.ts";
import {
  parseJsSync,
  parseSourceSync,
  resolveJsxFallback,
} from "./js-parse.ts";
import { analyzeZeroMagicConstantSource } from "./zero-magic-constant.ts";

const EXTS = [
  ".ts",
  ".tsx",
  ".mts",
  ".cts",
  ".js",
  ".jsx",
  ".mjs",
  ".cjs",
] as const;

const FIXTURES = {
  clean: "export const add = (a: number, b: number) => a + b;\n",
  cleanJs: "export const add = (a, b) => a + b;\n",
  nondet: "export const stamp = () => Date.now();\n",
  unsafe: 'export const two = eval("1 + 1");\n',
  obligation:
    "import { fc } from 'fast-check';\nexport const p = () => fc.assert(fc.property(fc.integer(), () => true));\n",
  magic: "export const fee = (amount) => amount * 30;\n",
  magicBig: "export const fee = (amount) => (amount * 30n) / 10_000n;\n",
  shebang:
    '#!/usr/bin/env node\n"use strict";\nexport const stamp = () => Date.now();\n',
  jsx: "export const view = () => <div />;\n",
  broken: "export const broken = (;\n",
} as const;

const MODULE_CASES = [
  {
    name: "empty",
    source: "export const x = 1;\n",
    staticImports: 0,
    staticExports: 0,
    dynamicImports: 0,
    hasGetter: true,
  },
  {
    name: "static-value-and-type",
    source:
      'import { a } from "./a.ts";\nimport type { T } from "./t.ts";\nexport { b } from "./b.ts";\nexport type { U } from "./u.ts";\nexport * from "./c.ts";\n',
    staticImports: 2,
    staticExports: 3,
    dynamicImports: 0,
    hasGetter: true,
  },
  {
    name: "dynamic-import",
    source:
      'export const load = () => import("./lazy.ts");\nexport const plain = 1;\n',
    staticImports: 0,
    staticExports: 0,
    dynamicImports: 1,
    hasGetter: true,
  },
  {
    name: "no-import-export",
    source: "const x = 1;\nconst y = x + 2;\n",
    staticImports: 0,
    staticExports: 0,
    dynamicImports: 0,
    hasGetter: true,
  },
  {
    name: "syntax-error",
    source: "export const x = (;\n",
    staticImports: 0,
    staticExports: 0,
    dynamicImports: 0,
    hasGetter: false,
  },
] as const;

const isJsSyntax = (ext: string) =>
  ext === ".js" || ext === ".jsx" || ext === ".mjs" || ext === ".cjs";

it.effect(
  "parseJsSync exposes a lazy cached module getter matching static and dynamic module entries",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: { item: MODULE_CASES },
        prop: ({ item }) =>
          Effect.sync(() => {
            const parsed = parseJsSync({
              filename: "src/mod.ts",
              source: item.source,
            });
            const desc = Object.getOwnPropertyDescriptor(parsed, "module");
            assert.strictEqual(typeof desc?.get === "function", item.hasGetter);
            const first = parsed.module;
            const second = parsed.module;
            assert.strictEqual(first, second);
            assert.strictEqual(first.staticImports.length, item.staticImports);
            assert.strictEqual(first.staticExports.length, item.staticExports);
            assert.strictEqual(
              first.dynamicImports.length,
              item.dynamicImports
            );
            if (item.name === "static-value-and-type") {
              assert.deepStrictEqual(
                Arr.map(first.staticImports, (i) => [
                  i.moduleRequest.value,
                  Arr.map(i.entries, (e) => e.isType),
                ]),
                [
                  ["./a.ts", [false]],
                  ["./t.ts", [true]],
                ]
              );
              assert.deepStrictEqual(
                Arr.map(first.staticExports, (x) =>
                  Arr.map(x.entries, (e) => [
                    e.moduleRequest?.value ?? null,
                    e.isType,
                  ])
                ),
                [[["./b.ts", false]], [["./u.ts", true]], [["./c.ts", false]]]
              );
            }
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  60_000
);

it.effect(
  "collectDiagnostics, collectFormulaDiagnostics, and zero-magic-constant match fresh parses and reuse shared AST",
  () =>
    Effect.gen(function* () {
      const mathPaths = ["src/math/**"] as const;
      const policy = C.resolveZeroMagicConstantPolicy({ mathPaths });
      const fixtureKeys = [
        "clean",
        "cleanJs",
        "nondet",
        "unsafe",
        "obligation",
        "magic",
        "magicBig",
        "shebang",
        "jsx",
        "broken",
      ] as const;
      const verdict = yield* exhaustive({
        axes: {
          ext: EXTS,
          fixture: fixtureKeys,
          math: [false, true] as const,
        },
        prop: ({ ext, fixture, math }) =>
          Effect.sync(() => {
            if (fixture === "clean" && isJsSyntax(ext)) return;
            const filename = `src/math/sample${ext}`;
            const source = FIXTURES[fixture];
            const scoped = math ? { mathPaths } : {};

            const freshDiags = collectDiagnostics({
              filename,
              source,
              ...scoped,
            });
            const freshFormula = math
              ? collectFormulaDiagnostics({ filename, source, mathPaths })
              : [];
            const freshMagic = math
              ? analyzeZeroMagicConstantSource({
                  file: filename,
                  source,
                  policy,
                })
              : [];

            const parsed = parseJsSync({ filename, source });
            const sharedDiags = collectDiagnostics({
              filename,
              source,
              parsed,
              ...scoped,
            });
            assert.deepStrictEqual(sharedDiags, freshDiags);

            if (math) {
              const resolved = resolveJsxFallback({
                filename,
                source,
                parsed,
              });
              const sharedFormula = collectFormulaDiagnostics({
                filename,
                source,
                parsed: resolved,
                mathPaths,
              });
              const sharedMagic = analyzeZeroMagicConstantSource({
                file: filename,
                source,
                policy,
                parsed: resolved,
              });
              assert.deepStrictEqual(sharedFormula, freshFormula);
              assert.deepStrictEqual(sharedMagic, freshMagic);
              if (ext === ".js" && fixture === "jsx") {
                const again = resolveJsxFallback({
                  filename,
                  source,
                  parsed,
                });
                assert.strictEqual(again, resolved);
                assert.strictEqual(again.errors.length, 0);
              }
            }

            if (fixture === "broken" && ext === ".js") {
              const freshBroken = parseSourceSync({ filename, source });
              const second = resolveJsxFallback({
                filename,
                source,
                parsed: freshBroken,
              });
              assert.strictEqual(second, freshBroken);
            }
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  60_000
);

it.effect(
  "shared AST is reused without reparsing across diagnostics, formula, and zero-magic-constant checks",
  () =>
    Effect.sync(() => {
      const mathPaths = ["src/math/**"] as const;
      const policy = C.resolveZeroMagicConstantPolicy({ mathPaths });
      const filename = "src/math/reuse.ts";
      const cleanParsed = parseJsSync({
        filename,
        source: "export const ok = (x: number) => x;\n",
      });
      const poisonedSource = "export const broken = (;\n";
      assert.deepStrictEqual(
        collectDiagnostics({
          filename,
          source: poisonedSource,
          parsed: cleanParsed,
          mathPaths,
        }),
        []
      );
      assert.deepStrictEqual(
        collectFormulaDiagnostics({
          filename,
          source: poisonedSource,
          parsed: cleanParsed,
          mathPaths,
        }),
        []
      );
      assert.deepStrictEqual(
        analyzeZeroMagicConstantSource({
          file: filename,
          source: poisonedSource,
          policy,
          parsed: cleanParsed,
        }),
        []
      );
    }),
  60_000
);
