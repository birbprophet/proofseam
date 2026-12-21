import { assert, describe, it } from "@effect/vitest";
import {
  applyTextEdits,
  evaluateBoundaryGate,
  planSourceFixes,
} from "@proofseam/cli";
import * as W from "@proofseam/core/witness";
import * as A from "effect/Array";
import * as Order from "effect/Order";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import { tree } from "./cli-test-helpers.ts";

const unwrap = <T, E>(r: Result.Result<T, E>): T =>
  Result.match(r, {
    onFailure: (e) => assert.fail(String(e)),
    onSuccess: (v) => v,
  });

describe("zero-N-API parser parity", () => {
  it("records type-aware module edges and fails closed on syntax errors", () => {
    const source = A.join(
      [
        'import type { T } from "types-only";',
        'import { type A, b } from "mixed";',
        'import "side-effect";',
        'export type { T } from "types-only";',
        'export { type A, b } from "mixed";',
        'export * from "all";',
        'export * as ns from "ns";',
        "export type Local = T;",
        'export const lazy = import("lazy");',
        'import eq = require("mod");',
      ],
      "\n"
    );
    const parsed = W.parseJsSync({ filename: "module.ts", source });
    assert.strictEqual(parsed.errors.length, 0);
    assert.deepStrictEqual(parsed.module.staticImports, [
      { moduleRequest: { value: "types-only" }, entries: [{ isType: true }] },
      {
        moduleRequest: { value: "mixed" },
        entries: [{ isType: true }, { isType: false }],
      },
      { moduleRequest: { value: "side-effect" }, entries: [] },
    ]);
    assert.deepStrictEqual(parsed.module.staticExports, [
      { entries: [{ isType: true, moduleRequest: { value: "types-only" } }] },
      {
        entries: [
          { isType: true, moduleRequest: { value: "mixed" } },
          { isType: false, moduleRequest: { value: "mixed" } },
        ],
      },
      { entries: [{ isType: false, moduleRequest: { value: "all" } }] },
      { entries: [{ isType: false, moduleRequest: { value: "ns" } }] },
    ]);
    assert.deepStrictEqual(
      A.map(parsed.module.dynamicImports, (d) =>
        Str.slice(d.start, d.start + 6)(source)
      ),
      ["import"]
    );
    const bad = W.parseJsSync({
      filename: "bad.ts",
      source: "export const = ;",
    });
    assert.isTrue(bad.errors.length > 0);
    assert.deepStrictEqual(bad.program.body, []);
    assert.deepStrictEqual(bad.module, {
      dynamicImports: [],
      staticImports: [],
      staticExports: [],
    });
    const tsx = W.parseJsSync({
      filename: "view.tsx",
      source: "export const view = () => <div>{Date.now()}</div>;\n",
    });
    assert.strictEqual(tsx.errors.length, 0);
    assert.deepStrictEqual(
      A.map(
        W.collectDiagnostics({
          filename: "view.tsx",
          source: "export const view = () => <div>{Date.now()}</div>;\n",
        }),
        (f) => `${String(f.line)}:${f.code}`
      ),
      ["1:PROOFSEAM_NONDETERMINISM"]
    );
    const decorated = W.parseJsSync({
      filename: "decor.ts",
      source: "class A { @dec value = 1; }\n",
    });
    assert.strictEqual(decorated.errors.length, 0);
    const ambient = W.parseJsSync({
      filename: "ambient.d.ts",
      source: 'declare module "x" { export const y: number; }\n',
    });
    assert.strictEqual(ambient.errors.length, 0);
  });

  it("keeps diagnostics and gate findings aligned across JS and TS syntax", () => {
    const source = A.join(
      [
        'import { x } from "./x.ts";',
        'const decoy = "Date.now() Math.random() eval(1) new Function()";',
        "const typed = (n: number): number => n / 2;",
        "export const a = () => Date.now();",
        "export const b = () => Math.random();",
        "export const c = (s: string) => eval(s);",
        'export const d = new Function("return 1");',
        'export const e = globalThis.eval("1");',
      ],
      "\n"
    );
    assert.deepStrictEqual(
      A.map(
        W.collectDiagnostics({ filename: "src/a.ts", source }),
        (f) => `${String(f.line)}:${f.code}`
      ),
      [
        "4:PROOFSEAM_NONDETERMINISM",
        "5:PROOFSEAM_NONDETERMINISM",
        "6:PROOFSEAM_UNSAFE_CODE",
        "7:PROOFSEAM_UNSAFE_CODE",
        "8:PROOFSEAM_UNSAFE_CODE",
      ]
    );
    const root = tree({
      "package.json": JSON.stringify({
        name: "ws",
        workspaces: ["packages/*"],
      }),
      "packages/lib/package.json": JSON.stringify({
        name: "@clean/lib",
        exports: { ".": { bun: "./src/index.ts" } },
      }),
      "packages/lib/src/index.ts":
        'export type { T } from "type-only";\nexport { ok } from "./ok.ts";\n',
      "packages/lib/src/ok.ts":
        "export const ok = (a: bigint, b: bigint): bigint => (a * b) / 10_000n;\n",
      "src/seam.ts":
        'import { ok } from "@clean/lib";\nimport type { T } from "type-only";\nexport const run = (x: bigint): bigint => ok(x, 25n);\nexport type R = T;\n',
    });
    const clean = unwrap(
      evaluateBoundaryGate({
        cwd: root,
        roots: ["src/seam.ts"],
        seamDependencies: { require: true },
      })
    );
    assert.isTrue(clean.accepted);
    assert.deepStrictEqual(clean.diagnostics, []);
    const unsafeRoot = tree({
      "src/seam.ts": A.join(
        [
          'import { helper } from "./helper.ts";',
          'const decoy = "Date.now() eval(1) 0.5 import(\\"x\\")";',
          "const floatLit = 0.5;",
          "const div = (a: number, b: number) => a / b;",
          'export const lazy = () => import("./helper.ts");',
          "export const now = () => Date.now();",
          "export const bad = (s: string) => eval(s);",
          "export const scale = (a: bigint, b: bigint): bigint => (a * b) / 10_000n;",
          "export type Ref = typeof helper;",
        ],
        "\n"
      ),
      "src/helper.ts": "export const helper = 1;\n",
    });
    const verdict = unwrap(
      evaluateBoundaryGate({
        cwd: unsafeRoot,
        roots: ["src/seam.ts"],
        seamDependencies: { require: true },
      })
    );
    assert.isFalse(verdict.accepted);
    assert.deepStrictEqual(
      A.sort(
        A.map(verdict.diagnostics, (d) => `${String(d.line)}:${d.code}`),
        Order.String
      ),
      [
        "3:PROOFSEAM_FLOAT_ARITHMETIC",
        "4:PROOFSEAM_FLOAT_ARITHMETIC",
        "5:PROOFSEAM_UNSAFE_CODE",
        "6:PROOFSEAM_NONDETERMINISM",
        "7:PROOFSEAM_UNSAFE_CODE",
      ]
    );
  });

  it("keeps analyze fix planning and rewrite validation at parity", () => {
    const safe = A.join(
      [
        'export const id = new Function("x", "return x");',
        'export const obj = Function("k", "return { key: k }");',
        'export const sum = eval("1 + 2");',
        'export const tpl = new Function("x", "return `v=${x}`");',
      ],
      "\n"
    );
    const edits = planSourceFixes({ filename: "src/safe.ts", source: safe });
    assert.deepStrictEqual(
      A.map(edits, (e) => e.fix.rule),
      [
        "pure-function-ctor",
        "pure-function-ctor",
        "pure-eval-literal",
        "pure-function-ctor",
      ]
    );
    const applied = unwrap(
      applyTextEdits({ filename: "src/safe.ts", source: safe, edits })
    );
    assert.strictEqual(
      applied,
      "export const id = ((x) => x);\nexport const obj = ((k) => ({ key: k }));\nexport const sum = (1 + 2);\nexport const tpl = ((x) => `v=${x}`);"
    );
    const unsafe = A.join(
      [
        "export const dyn = (code: string) => eval(code);",
        'export const nl = new Function("return\\n42");',
        'export const oct = new Function("return 010");',
        'export const del = new Function("a", "return delete a");',
        'export const glob = globalThis.eval("({010: 1})");',
      ],
      "\n"
    );
    assert.deepStrictEqual(
      planSourceFixes({ filename: "src/unsafe.ts", source: unsafe }),
      []
    );
    assert.deepStrictEqual(
      planSourceFixes({
        filename: "src/broken.ts",
        source: "export const broken = ;",
      }),
      []
    );
    const invalid = applyTextEdits({
      filename: "src/a.ts",
      source: "export const x = 1;\n",
      edits: [
        {
          start: 0,
          end: 6,
          replacement: "import",
          fix: {
            file: "src/a.ts",
            line: 1,
            code: "PROOFSEAM_UNSAFE_CODE",
            rule: "pure-eval-literal",
            before: "export",
            after: "import",
          },
        },
      ],
    });
    assert.isTrue(Result.isFailure(invalid));
  });
});
