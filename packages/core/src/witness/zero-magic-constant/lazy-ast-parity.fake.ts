import { assert } from "@effect/vitest";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";

import * as C from "../../contract/zero-magic-constant.ts";
import { exhaustive } from "../../exhaustive.fake.ts";
import {
  parseJsSync,
  parseSourceSync,
  resolveJsxFallback,
} from "../js-parse.ts";
import * as W from "../zero-magic-constant.ts";
import { it, TIMEOUT } from "./shared.fake.ts";

export const registerLazyAstParityTests = () => {
  it.effect(
    "shares parsed ASTs lazily with exact parity and fails closed on origin mismatch",
    () =>
      Effect.gen(function* () {
        const { collectDiagnostics, collectFormulaDiagnostics } =
          yield* Effect.promise(() => import("../dx.ts"));
        const moduleCases = [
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
            name: "syntax-error",
            source: "export const x = (;\n",
            staticImports: 0,
            staticExports: 0,
            dynamicImports: 0,
            hasGetter: false,
          },
        ] as const;
        const modVerdict = yield* exhaustive({
          axes: { item: moduleCases },
          prop: ({ item }) =>
            Effect.sync(() => {
              const parsed = parseJsSync({
                filename: "src/mod.ts",
                source: item.source,
              });
              const desc = Object.getOwnPropertyDescriptor(parsed, "module");
              assert.strictEqual(
                typeof desc?.get === "function",
                item.hasGetter
              );
              const first = parsed.module;
              assert.strictEqual(first, parsed.module);
              assert.strictEqual(
                first.staticImports.length,
                item.staticImports
              );
              assert.strictEqual(
                first.staticExports.length,
                item.staticExports
              );
              assert.strictEqual(
                first.dynamicImports.length,
                item.dynamicImports
              );
            }),
        });
        assert.strictEqual(
          modVerdict._tag,
          "Passed",
          JSON.stringify(modVerdict)
        );

        const mathPaths = ["src/math/**"] as const;
        const policy = C.resolveZeroMagicConstantPolicy({ mathPaths });
        const fixtures = {
          cleanJs: "export const add = (a, b) => a + b;\n",
          nondet: "export const stamp = () => Date.now();\n",
          unsafe: 'export const two = eval("1 + 1");\n',
          magicBig:
            "export const fee = (amount) => (amount * 30n) / 10_000n;\n",
          shebang:
            '#!/usr/bin/env node\n"use strict";\nexport const stamp = () => Date.now();\n',
          jsx: "export const view = () => <div />;\n",
          broken: "export const broken = (;\n",
        } as const;
        const parityVerdict = yield* exhaustive({
          axes: {
            ext: [
              ".ts",
              ".tsx",
              ".mts",
              ".cts",
              ".js",
              ".jsx",
              ".mjs",
              ".cjs",
            ] as const,
            fixture: [
              "cleanJs",
              "nondet",
              "unsafe",
              "magicBig",
              "shebang",
              "jsx",
              "broken",
            ] as const,
            math: [false, true] as const,
          },
          prop: ({ ext, fixture, math }) =>
            Effect.sync(() => {
              const filename = `src/math/sample${ext}`;
              const source = fixtures[fixture];
              const scoped = math ? { mathPaths } : {};
              const parsed = parseJsSync({ filename, source });
              assert.strictEqual(
                parseJsSync({ filename, source, parsed }),
                parsed
              );
              assert.deepStrictEqual(
                collectDiagnostics({ filename, source, parsed, ...scoped }),
                collectDiagnostics({ filename, source, ...scoped })
              );
              if (math) {
                const resolved = resolveJsxFallback({
                  filename,
                  source,
                  parsed,
                });
                assert.deepStrictEqual(
                  collectFormulaDiagnostics({
                    filename,
                    source,
                    parsed: resolved,
                    mathPaths,
                  }),
                  collectFormulaDiagnostics({ filename, source, mathPaths })
                );
                assert.deepStrictEqual(
                  W.analyzeZeroMagicConstantSource({
                    file: filename,
                    source,
                    policy,
                    parsed: resolved,
                  }),
                  W.analyzeZeroMagicConstantSource({
                    file: filename,
                    source,
                    policy,
                  })
                );
              }
            }),
        });
        assert.strictEqual(
          parityVerdict._tag,
          "Passed",
          JSON.stringify(parityVerdict)
        );

        const cleanSource = "export const ok = (x: number) => x;\n";
        const brokenSource = "export const broken = (;\n";
        const filename = "src/math/reuse.ts";
        const cleanParsed = parseJsSync({ filename, source: cleanSource });
        const cloned = { ...cleanParsed };
        const jsxSource =
          'export const view = () => <div data={eval("1 + 1")} />;\n';
        const jsxFallback = parseSourceSync({
          filename: "src/math/view.js",
          source: jsxSource,
        });
        const mismatchVerdict = yield* exhaustive({
          axes: {
            kind: [
              "source",
              "clone",
              "path",
              "mode",
              "jsx-fallback",
              "getter-race",
              "program-swap",
            ] as const,
          },
          prop: ({ kind }) =>
            Effect.sync(() => {
              if (kind === "source" || kind === "clone") {
                const supplied = kind === "source" ? cleanParsed : cloned;
                const diags = collectDiagnostics({
                  filename,
                  source: brokenSource,
                  parsed: supplied,
                  mathPaths,
                });
                assert.deepStrictEqual(
                  diags,
                  collectDiagnostics({
                    filename,
                    source: brokenSource,
                    mathPaths,
                  })
                );
                assert.isTrue(
                  Arr.some(
                    diags,
                    (d) => d.code === "PROOFSEAM_ANALYZER_REFUSAL"
                  )
                );
                assert.deepStrictEqual(
                  W.analyzeZeroMagicConstantSource({
                    file: filename,
                    source: brokenSource,
                    policy,
                    parsed: supplied,
                  }),
                  W.analyzeZeroMagicConstantSource({
                    file: filename,
                    source: brokenSource,
                    policy,
                  })
                );
                return;
              }
              if (kind === "path") {
                assert.notStrictEqual(
                  parseJsSync({
                    filename: "src/math/other.ts",
                    source: cleanSource,
                    parsed: cleanParsed,
                  }),
                  cleanParsed
                );
                return;
              }
              if (kind === "mode") {
                assert.notStrictEqual(
                  parseJsSync({
                    filename: "src/math/reuse.js",
                    source: cleanSource,
                    parsed: cleanParsed,
                  }),
                  cleanParsed
                );
                return;
              }
              if (kind === "getter-race") {
                let reads = 0;
                const racing = {
                  filename,
                  get source() {
                    reads += 1;
                    return reads === 1 ? cleanSource : brokenSource;
                  },
                };
                const parsedRace = parseJsSync(racing);
                assert.strictEqual(reads, 1);
                assert.strictEqual(parsedRace.errors.length, 0);
                const diags = collectDiagnostics({
                  filename,
                  source: brokenSource,
                  parsed: parsedRace,
                  mathPaths,
                });
                assert.deepStrictEqual(
                  diags,
                  collectDiagnostics({
                    filename,
                    source: brokenSource,
                    mathPaths,
                  })
                );
                assert.isTrue(
                  Arr.some(
                    diags,
                    (d) => d.code === "PROOFSEAM_ANALYZER_REFUSAL"
                  )
                );
                return;
              }
              if (kind === "program-swap") {
                const brokenParsed = parseJsSync({
                  filename,
                  source: brokenSource,
                });
                const originalProgram = cleanParsed.program;
                assert.isTrue(Object.isFrozen(cleanParsed));
                assert.isTrue(Object.isFrozen(cleanParsed.errors));
                assert.throws(() => {
                  Object.assign(cleanParsed, {
                    program: brokenParsed.program,
                  });
                });
                assert.strictEqual(cleanParsed.program, originalProgram);
                return;
              }
              assert.strictEqual(jsxFallback.errors.length, 0);
              const strictJs = parseJsSync({
                filename: "src/math/view.js",
                source: jsxSource,
                parsed: jsxFallback,
              });
              assert.notStrictEqual(strictJs, jsxFallback);
              assert.isAbove(strictJs.errors.length, 0);
            }),
        });
        assert.strictEqual(
          mismatchVerdict._tag,
          "Passed",
          JSON.stringify(mismatchVerdict)
        );
      }),
    TIMEOUT
  );
};
