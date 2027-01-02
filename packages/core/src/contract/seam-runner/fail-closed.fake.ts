import { assert } from "@effect/vitest";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";

import { exhaustive } from "../../exhaustive.fake.ts";
import {
  decodeSeamRunnerManifestJson,
  scopeChangedSeams,
  SEAM_RUNNER_SCHEMA_VERSION,
  type SeamRunnerManifest,
  validateSeamDag,
} from "../seam-runner.ts";

export const testFailClosedGraphAndDag = () =>
  Effect.gen(function* () {
    const singleSeam = (file: string, symbol: string): SeamRunnerManifest => ({
      schemaVersion: SEAM_RUNNER_SCHEMA_VERSION,
      seams: [{ id: "s1", kind: "contract", anchors: [{ file, symbol }] }],
    });
    const cases = [
      {
        label: "ts-unresolved-import",
        expectedCode: "unresolved-import" as const,
        manifest: singleSeam("src/a.ts", "f"),
        files: new Map([
          [
            "src/a.ts",
            'import { x } from "./missing.ts";\nexport const f = () => x;\n',
          ],
        ]),
      },
      {
        label: "lean-unresolved-import",
        expectedCode: "unresolved-import" as const,
        manifest: singleSeam("lean/A.lean", "f"),
        files: new Map([
          ["lean/A.lean", "import MissingMod\ndef f : Nat := 1\n"],
        ]),
      },
      {
        label: "lean-multi-import-second-unresolved",
        expectedCode: "unresolved-import" as const,
        manifest: singleSeam("lean/A.lean", "f"),
        files: new Map([
          ["lean/A.lean", "import PresentMod MissingMod\ndef f : Nat := 1\n"],
          ["lean/PresentMod.lean", "def p : Nat := 1\n"],
        ]),
      },
      {
        label: "lean-import-comma-unsupported",
        expectedCode: "unparseable-source" as const,
        manifest: singleSeam("lean/A.lean", "f"),
        files: new Map([
          ["lean/A.lean", "import SubA, SubB\ndef f : Nat := 1\n"],
        ]),
      },
      {
        label: "lean-import-guillemet-unsupported",
        expectedCode: "unparseable-source" as const,
        manifest: singleSeam("lean/A.lean", "f"),
        files: new Map([["lean/A.lean", "import «SubA»\ndef f : Nat := 1\n"]]),
      },
      {
        label: "lean-import-hiding-unsupported",
        expectedCode: "unparseable-source" as const,
        manifest: singleSeam("lean/A.lean", "f"),
        files: new Map([
          ["lean/A.lean", "import SubA hiding foo\ndef f : Nat := 1\n"],
        ]),
      },
      {
        label: "lean-import-all-missing-module",
        expectedCode: "unparseable-source" as const,
        manifest: singleSeam("lean/A.lean", "f"),
        files: new Map([["lean/A.lean", "import all\ndef f : Nat := 1\n"]]),
      },
      {
        label: "lean-import-private-modifier",
        expectedCode: "unparseable-source" as const,
        manifest: singleSeam("lean/A.lean", "f"),
        files: new Map([
          ["lean/A.lean", "private import SubA\ndef f : Nat := 1\n"],
        ]),
      },
      {
        label: "lean-import-trailing-dot",
        expectedCode: "unparseable-source" as const,
        manifest: singleSeam("lean/A.lean", "f"),
        files: new Map([["lean/A.lean", "import SubA.\ndef f : Nat := 1\n"]]),
      },
      {
        label: "lean-import-empty-line",
        expectedCode: "unparseable-source" as const,
        manifest: singleSeam("lean/A.lean", "f"),
        files: new Map([["lean/A.lean", "import\nSubA\ndef f : Nat := 1\n"]]),
      },
      {
        label: "rust-unresolved-mod",
        expectedCode: "unresolved-import" as const,
        manifest: singleSeam("src/lib.rs", "f"),
        files: new Map([
          ["src/lib.rs", "mod missing;\npub fn f() -> u32 { 1 }\n"],
        ]),
      },
      {
        label: "ts-dynamic-import",
        expectedCode: "dynamic-import" as const,
        manifest: singleSeam("src/a.ts", "f"),
        files: new Map([
          ["src/a.ts", "export const f = (p: string) => import(p);\n"],
        ]),
      },
      {
        label: "ts-dynamic-require",
        expectedCode: "dynamic-import" as const,
        manifest: singleSeam("src/a.ts", "f"),
        files: new Map([
          ["src/a.ts", 'export const f = () => require("./x");\n'],
        ]),
      },
      {
        label: "ts-unparseable",
        expectedCode: "unparseable-source" as const,
        manifest: singleSeam("src/a.ts", "f"),
        files: new Map([["src/a.ts", "export function f( { return 1;"]]),
      },
      {
        label: "lean-unclosed-comment",
        expectedCode: "unparseable-source" as const,
        manifest: singleSeam("lean/A.lean", "f"),
        files: new Map([["lean/A.lean", "/- unclosed\ndef f : Nat := 1\n"]]),
      },
      {
        label: "rust-unbalanced-braces",
        expectedCode: "unparseable-source" as const,
        manifest: singleSeam("src/lib.rs", "f"),
        files: new Map([["src/lib.rs", "pub fn f() -> u32 { 1\n"]]),
      },
      {
        label: "missing-source-file",
        expectedCode: "missing-source-file" as const,
        manifest: singleSeam("src/absent.ts", "f"),
        files: new Map<string, string>(),
      },
      {
        label: "unresolved-symbol-anchor",
        expectedCode: "unresolved-symbol-anchor" as const,
        manifest: singleSeam("src/a.ts", "missingSym"),
        files: new Map([["src/a.ts", "export const presentSym = 1;\n"]]),
      },
      {
        label: "ambiguous-symbol-anchor",
        expectedCode: "ambiguous-symbol-anchor" as const,
        manifest: singleSeam("src/barrel.ts", "dup"),
        files: new Map([
          [
            "src/barrel.ts",
            'export * from "./left.ts";\nexport * from "./right.ts";\n',
          ],
          ["src/left.ts", "export const dup = 1;\n"],
          ["src/right.ts", "export const dup = 2;\n"],
        ]),
      },
      {
        label: "reexport-cycle",
        expectedCode: "reexport-cycle" as const,
        manifest: singleSeam("src/a.ts", "loop"),
        files: new Map([
          ["src/a.ts", 'export { loop } from "./b.ts";\n'],
          ["src/b.ts", 'export { loop } from "./a.ts";\n'],
        ]),
      },
    ] as const;

    const verdict = yield* exhaustive({
      axes: { tc: cases },
      prop: ({ tc }) =>
        Effect.sync(() => {
          const report = scopeChangedSeams({
            manifest: tc.manifest,
            headFiles: tc.files,
            changedFiles: [...tc.files.keys()],
          });
          assert.isFalse(report.ok, tc.label);
          assert.deepStrictEqual(report.selectedSeams, [], tc.label);
          assert.isTrue(
            Arr.some(report.violations, (v) => v.code === tc.expectedCode),
            `${tc.label}: got ${JSON.stringify(report.violations)}`
          );
        }),
    });
    assert.strictEqual(verdict._tag, "Passed");

    const cycleRes = validateSeamDag([
      {
        id: "a",
        kind: "contract",
        anchors: [{ file: "src/a.ts", symbol: "a" }],
        dependsOn: ["b"],
      },
      {
        id: "b",
        kind: "contract",
        anchors: [{ file: "src/b.ts", symbol: "b" }],
        dependsOn: ["a"],
      },
    ]);
    assert.isTrue(Result.isFailure(cycleRes));
    if (Result.isFailure(cycleRes)) {
      assert.isTrue(
        Arr.some(cycleRes.failure, (v) => v.code === "seam-dep-cycle")
      );
    }

    const missingDepRes = validateSeamDag([
      {
        id: "a",
        kind: "contract",
        anchors: [{ file: "src/a.ts", symbol: "a" }],
        dependsOn: ["ghost"],
      },
    ]);
    assert.isTrue(Result.isFailure(missingDepRes));
    if (Result.isFailure(missingDepRes)) {
      assert.isTrue(
        Arr.some(missingDepRes.failure, (v) => v.code === "missing-seam-dep")
      );
    }

    const overlapManifest = decodeSeamRunnerManifestJson(
      JSON.stringify({
        schemaVersion: SEAM_RUNNER_SCHEMA_VERSION,
        seams: [
          {
            id: "s1",
            kind: "wasm",
            anchors: [{ file: "src/a.ts", symbol: "a" }],
            artifacts: [{ relPath: "out/shared.wasm", kind: "wasm" }],
          },
          {
            id: "s2",
            kind: "wasm",
            anchors: [{ file: "src/b.ts", symbol: "b" }],
            artifacts: [{ relPath: "out/shared.wasm", kind: "wasm" }],
          },
        ],
      })
    );
    assert.isTrue(Result.isFailure(overlapManifest));
  });
