import { assert, describe, it } from "@effect/vitest";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import { exhaustive } from "../exhaustive.fake.ts";
import {
  ARTIFACT_CACHE_SCHEMA_VERSION,
  type BuildArtifactKind,
  computeArtifactCacheManifestDigest,
  computeSeamArtifactCacheKey,
  decodeSeamRunnerManifestJson,
  parseLeanModule,
  scopeChangedSeams,
  SEAM_RUNNER_SCHEMA_VERSION,
  type SeamRunnerManifest,
  signArtifactCacheEntry,
  validateArtifactCacheEntry,
  validateArtifactMagicBytes,
  validateSeamDag,
  verifyArtifactCacheEntryHmac,
} from "./seam-runner.ts";
import { sha256Digest } from "./text.ts";

const settled = <A, E>(r: Result.Result<A, E>): A =>
  Result.isFailure(r)
    ? assert.fail(`unexpected failure: ${String(r.failure)}`)
    : r.success;

const TS_MANIFEST: SeamRunnerManifest = {
  schemaVersion: SEAM_RUNNER_SCHEMA_VERSION,
  globalInvalidators: ["bun.lock", "tsconfig.json"],
  seams: [
    {
      id: "seam-add",
      kind: "contract",
      anchors: [{ file: "src/math.ts", symbol: "add" }],
      extraFiles: ["fixtures/add.json"],
      cache: {
        toolchain: { node: "22" },
        extraInputs: ["config/cache-only.json"],
      },
    },
    {
      id: "seam-mul",
      kind: "wasm",
      anchors: [{ file: "src/math.ts", symbol: "mul" }],
      artifacts: [{ relPath: "out/mul.wasm", kind: "wasm" }],
    },
    {
      id: "seam-downstream",
      kind: "trace",
      anchors: [{ file: "src/report.ts", symbol: "summarize" }],
      dependsOn: ["seam-add"],
    },
  ],
};

const makeTsBase = (): ReadonlyMap<string, string> =>
  new Map([
    [
      "src/helper.ts",
      "export const BASE_STEP = 1;\nexport const UNUSED = 9;\n",
    ],
    [
      "src/math.ts",
      [
        'import { BASE_STEP } from "./helper.ts";',
        "const ADD_BIAS = 2;",
        "export function add(a: number, b: number) { return a + b + ADD_BIAS + BASE_STEP; }",
        "export function mul(a: number, b: number) { return a * b; }",
      ].join("\n"),
    ],
    [
      "src/report.ts",
      "export function summarize(x: number) { return x + 1; }\n",
    ],
  ]);

type TsEditKind =
  | "none"
  | "mul-body"
  | "add-bias"
  | "helper-used"
  | "helper-unused"
  | "extra-file"
  | "cache-extra-input"
  | "global-lock";

const makeTsSplitHead = (opts: {
  readonly barrelStyle: "named" | "star";
  readonly edit: TsEditKind;
}): {
  readonly files: ReadonlyMap<string, string>;
  readonly changedFiles?: ReadonlyArray<string> | undefined;
} => {
  const helperUsed = opts.edit === "helper-used" ? 2 : 1;
  const helperUnused = opts.edit === "helper-unused" ? 99 : 9;
  const addBias = opts.edit === "add-bias" ? 3 : 2;
  const mulBody = opts.edit === "mul-body" ? "a * b * 2" : "a * b";
  const barrel =
    opts.barrelStyle === "named"
      ? 'export { add } from "./add.ts";\nexport { mul } from "./mul.ts";\n'
      : 'export * from "./add.ts";\nexport * from "./mul.ts";\n';
  const files = new Map<string, string>([
    [
      "src/helper.ts",
      `export const BASE_STEP = ${String(helperUsed)};\nexport const UNUSED = ${String(helperUnused)};\n`,
    ],
    [
      "src/add.ts",
      [
        'import { BASE_STEP } from "./helper.ts";',
        `const ADD_BIAS = ${String(addBias)};`,
        "export function add(a: number, b: number) { return a + b + ADD_BIAS + BASE_STEP; }",
      ].join("\n"),
    ],
    [
      "src/mul.ts",
      `export function mul(a: number, b: number) { return ${mulBody}; }\n`,
    ],
    ["src/math.ts", barrel],
    [
      "src/report.ts",
      "export function summarize(x: number) { return x + 1; }\n",
    ],
  ]);
  if (opts.edit === "extra-file")
    return { files, changedFiles: ["fixtures/add.json"] };
  if (opts.edit === "cache-extra-input")
    return { files, changedFiles: ["config/cache-only.json"] };
  if (opts.edit === "global-lock") return { files, changedFiles: ["bun.lock"] };
  return { files };
};

const expectedTsSelection = (edit: TsEditKind): ReadonlyArray<string> => {
  if (edit === "none" || edit === "helper-unused") return [];
  if (edit === "mul-body") return ["seam-mul"];
  if (
    edit === "add-bias" ||
    edit === "helper-used" ||
    edit === "extra-file" ||
    edit === "cache-extra-input"
  )
    return ["seam-add", "seam-downstream"];
  return ["seam-add", "seam-downstream", "seam-mul"];
};

describe("@proofseam/core/contract seam-runner MBT", () => {
  it.effect(
    "survives TS, Lean, and Rust file splits without over-selecting unrelated seams across exhaustive edit matrices",
    () =>
      Effect.gen(function* () {
        const baseFiles = makeTsBase();
        const tsVerdict = yield* exhaustive({
          axes: {
            barrelStyle: ["named", "star"] as const,
            edit: [
              "none",
              "mul-body",
              "add-bias",
              "helper-used",
              "helper-unused",
              "extra-file",
              "cache-extra-input",
              "global-lock",
            ] as const,
          },
          prop: ({ barrelStyle, edit }) =>
            Effect.sync(() => {
              const head = makeTsSplitHead({ barrelStyle, edit });
              const report = scopeChangedSeams({
                manifest: TS_MANIFEST,
                baseFiles,
                headFiles: head.files,
                changedFiles: head.changedFiles,
              });
              assert.isTrue(report.ok, JSON.stringify(report.violations));
              assert.deepStrictEqual(
                report.selectedSeams,
                expectedTsSelection(edit),
                `${barrelStyle}/${edit}`
              );
              for (const entry of report.entries) {
                assert.include(
                  entry.transitiveFiles,
                  "bun.lock",
                  `${entry.seamId} must include globalInvalidators in transitiveFiles`
                );
                assert.include(
                  entry.transitiveFiles,
                  "tsconfig.json",
                  `${entry.seamId} must include globalInvalidators in transitiveFiles`
                );
              }
              const addEntry = report.entries.find(
                (e) => e.seamId === "seam-add"
              );
              assert.isDefined(addEntry);
              assert.include(
                addEntry.transitiveFiles,
                "config/cache-only.json"
              );
              assert.strictEqual(
                addEntry.resolvedAnchors[0]?.resolvedFile,
                "src/add.ts"
              );
              assert.isTrue(addEntry.resolvedAnchors[0]?.moved);
            }),
        });
        assert.strictEqual(tsVerdict._tag, "Passed");

        const cacheExtraChangedOnly = scopeChangedSeams({
          manifest: TS_MANIFEST,
          headFiles: makeTsSplitHead({ barrelStyle: "named", edit: "none" })
            .files,
          changedFiles: ["config/cache-only.json"],
        });
        assert.isTrue(cacheExtraChangedOnly.ok);
        assert.deepStrictEqual(cacheExtraChangedOnly.selectedSeams, [
          "seam-add",
          "seam-downstream",
        ]);
        assert.deepStrictEqual(cacheExtraChangedOnly.skippedSeams, [
          "seam-mul",
        ]);

        const leanManifest: SeamRunnerManifest = {
          schemaVersion: SEAM_RUNNER_SCHEMA_VERSION,
          seams: [
            {
              id: "lean-alpha",
              kind: "lean-olean",
              anchors: [{ file: "lean/Main.lean", symbol: "Alpha.theoremA" }],
            },
            {
              id: "lean-beta",
              kind: "lean-olean",
              anchors: [{ file: "lean/Main.lean", symbol: "Beta.theoremB" }],
            },
          ],
        };
        const leanBase = new Map<string, string>([
          [
            "lean/Main.lean",
            [
              "namespace Alpha",
              "theorem theoremA : Nat := 1",
              "end Alpha",
              "namespace Beta",
              "theorem theoremB : Nat := 2",
              "end Beta",
            ].join("\n"),
          ],
        ]);
        const leanImportHeaders = [
          "import SubA\nimport SubB\n",
          "import SubA SubB\n",
          "public import SubA SubB\n",
          "meta import SubA SubB\n",
          "public meta import all SubA SubB\n",
          "import all SubA SubB\n",
          "import SubA import SubB\n",
        ] as const;
        const leanVerdict = yield* exhaustive({
          axes: {
            header: leanImportHeaders,
            editBeta: [false, true] as const,
          },
          prop: ({ editBeta, header }) =>
            Effect.sync(() => {
              const parsed = settled(
                parseLeanModule({ file: "lean/Main.lean", source: header })
              );
              assert.deepStrictEqual(parsed.imports, ["SubA", "SubB"], header);
              const head = new Map<string, string>([
                ["lean/Main.lean", header],
                [
                  "lean/SubA.lean",
                  "namespace Alpha\ntheorem theoremA : Nat := 1\nend Alpha\n",
                ],
                [
                  "lean/SubB.lean",
                  `namespace Beta\ntheorem theoremB : Nat := ${editBeta ? "3" : "2"}\nend Beta\n`,
                ],
              ]);
              const rep = scopeChangedSeams({
                manifest: leanManifest,
                baseFiles: leanBase,
                headFiles: head,
              });
              assert.isTrue(
                rep.ok,
                `${header}: ${JSON.stringify(rep.violations)}`
              );
              assert.deepStrictEqual(
                rep.selectedSeams,
                editBeta ? ["lean-beta"] : [],
                header
              );
              if (editBeta) {
                const changedRep = scopeChangedSeams({
                  manifest: leanManifest,
                  headFiles: head,
                  changedFiles: ["lean/SubB.lean"],
                });
                assert.isTrue(changedRep.ok, header);
                assert.deepStrictEqual(
                  changedRep.selectedSeams,
                  ["lean-beta"],
                  header
                );
              }
            }),
        });
        assert.strictEqual(leanVerdict._tag, "Passed");

        const rustManifest: SeamRunnerManifest = {
          schemaVersion: SEAM_RUNNER_SCHEMA_VERSION,
          seams: [
            {
              id: "rust-foo",
              kind: "native",
              anchors: [{ file: "crate/src/lib.rs", symbol: "foo" }],
            },
            {
              id: "rust-bar",
              kind: "native",
              anchors: [{ file: "crate/src/lib.rs", symbol: "bar" }],
            },
          ],
        };
        const rustBase = new Map<string, string>([
          [
            "crate/src/lib.rs",
            "pub fn foo(x: u64) -> u64 { x + 1 }\npub fn bar(x: u64) -> u64 { x + 2 }\n",
          ],
        ]);
        const rustSplitHead = (editBar: boolean) =>
          new Map<string, string>([
            [
              "crate/src/lib.rs",
              "mod foo_mod;\nmod bar_mod;\npub use crate::foo_mod::foo;\npub use crate::bar_mod::bar;\n",
            ],
            ["crate/src/foo_mod.rs", "pub fn foo(x: u64) -> u64 { x + 1 }\n"],
            [
              "crate/src/bar_mod.rs",
              `pub fn bar(x: u64) -> u64 { x + ${editBar ? "9" : "2"} }\n`,
            ],
          ]);
        const rustNoEdit = scopeChangedSeams({
          manifest: rustManifest,
          baseFiles: rustBase,
          headFiles: rustSplitHead(false),
        });
        assert.isTrue(rustNoEdit.ok, JSON.stringify(rustNoEdit.violations));
        assert.deepStrictEqual(rustNoEdit.selectedSeams, []);
        const rustBarEdit = scopeChangedSeams({
          manifest: rustManifest,
          baseFiles: rustBase,
          headFiles: rustSplitHead(true),
        });
        assert.isTrue(rustBarEdit.ok, JSON.stringify(rustBarEdit.violations));
        assert.deepStrictEqual(rustBarEdit.selectedSeams, ["rust-bar"]);
      })
  );

  it.effect(
    "fails closed on every incomplete import graph, dynamic import, syntax error, unresolved or ambiguous anchor, and seam DAG cycle",
    () =>
      Effect.gen(function* () {
        const singleSeam = (
          file: string,
          symbol: string
        ): SeamRunnerManifest => ({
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
              [
                "lean/A.lean",
                "import PresentMod MissingMod\ndef f : Nat := 1\n",
              ],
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
            files: new Map([
              ["lean/A.lean", "import «SubA»\ndef f : Nat := 1\n"],
            ]),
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
            files: new Map([
              ["lean/A.lean", "import SubA.\ndef f : Nat := 1\n"],
            ]),
          },
          {
            label: "lean-import-empty-line",
            expectedCode: "unparseable-source" as const,
            manifest: singleSeam("lean/A.lean", "f"),
            files: new Map([
              ["lean/A.lean", "import\nSubA\ndef f : Nat := 1\n"],
            ]),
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
            files: new Map([
              ["lean/A.lean", "/- unclosed\ndef f : Nat := 1\n"],
            ]),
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
            Arr.some(
              missingDepRes.failure,
              (v) => v.code === "missing-seam-dep"
            )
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
      })
  );

  it.effect(
    "keys content-addressed seam caches by full input digest and validates artifact headers and cache manifests fail-closed",
    () =>
      Effect.gen(function* () {
        const baseKeyInput = {
          seamId: "seam-wasm",
          kind: "wasm" as const,
          toolchain: { rustc: "1.85.0", wasm: "0.2" },
          flags: ["--release", "--target=wasm32"],
          argv: ["node", "check.js"],
          inputs: [
            { path: "src/a.rs", sha256: sha256Digest("a") },
            { path: "src/b.rs", sha256: sha256Digest("b") },
          ],
          dependencyArtifactDigests: [
            { seamId: "dep-1", sha256: sha256Digest("d1") },
            { seamId: "dep-2", sha256: sha256Digest("d2") },
          ],
          artifactPaths: ["out/mod.wasm", "out/mod.olean"],
        };
        const baseKey = computeSeamArtifactCacheKey(baseKeyInput);
        const reorderedKey = computeSeamArtifactCacheKey({
          ...baseKeyInput,
          toolchain: { wasm: "0.2", rustc: "1.85.0" },
          inputs: Arr.reverse(baseKeyInput.inputs),
          dependencyArtifactDigests: Arr.reverse(
            baseKeyInput.dependencyArtifactDigests
          ),
          artifactPaths: Arr.reverse(baseKeyInput.artifactPaths),
        });
        assert.strictEqual(reorderedKey.cacheKey, baseKey.cacheKey);
        assert.strictEqual(reorderedKey.inputDigest, baseKey.inputDigest);

        const perturbations = [
          { ...baseKeyInput, seamId: "seam-other" },
          { ...baseKeyInput, kind: "lean-olean" as const },
          { ...baseKeyInput, toolchain: { rustc: "1.86.0", wasm: "0.2" } },
          { ...baseKeyInput, flags: ["--release"] },
          { ...baseKeyInput, argv: ["node", "other.js"] },
          {
            ...baseKeyInput,
            flags: ["--release", "--target=wasm32", "node"],
            argv: ["check.js"],
          },
          {
            ...baseKeyInput,
            flags: ["--release"],
            argv: ["--target=wasm32", "node", "check.js"],
          },
          {
            ...baseKeyInput,
            inputs: [
              { path: "src/a.rs", sha256: sha256Digest("a-mod") },
              { path: "src/b.rs", sha256: sha256Digest("b") },
            ],
          },
          {
            ...baseKeyInput,
            dependencyArtifactDigests: [
              { seamId: "dep-1", sha256: sha256Digest("d1-mod") },
              { seamId: "dep-2", sha256: sha256Digest("d2") },
            ],
          },
          { ...baseKeyInput, artifactPaths: ["out/mod.wasm"] },
        ];
        for (const p of perturbations) {
          const next = computeSeamArtifactCacheKey(p);
          assert.notStrictEqual(next.cacheKey, baseKey.cacheKey);
        }

        const boundarySplits: ReadonlyArray<{
          readonly flags: ReadonlyArray<string>;
          readonly argv: ReadonlyArray<string>;
        }> = [
          { flags: [], argv: ["node", "check.js"] },
          { flags: ["node"], argv: ["check.js"] },
          { flags: ["node", "check.js"], argv: [] },
        ];
        const boundaryKeys = Arr.map(
          boundarySplits,
          (split) =>
            computeSeamArtifactCacheKey({
              ...baseKeyInput,
              flags: split.flags,
              argv: split.argv,
            }).cacheKey
        );
        assert.strictEqual(new Set(boundaryKeys).size, boundarySplits.length);

        const validBytes: Readonly<Record<BuildArtifactKind, Uint8Array>> = {
          wasm: new Uint8Array([
            0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00,
          ]),
          olean: new Uint8Array([0x6f, 0x6c, 0x65, 0x61, 0x6e, 0x00, 0x01]),
          native: new Uint8Array([0x7f, 0x45, 0x4c, 0x46, 0x02, 0x01]),
          file: new Uint8Array([0x41, 0x42]),
        };
        const magicVerdict = yield* exhaustive({
          axes: {
            kind: ["wasm", "olean", "native", "file"] as const,
            shape: ["valid", "empty", "bad-header"] as const,
          },
          prop: ({ kind, shape }) =>
            Effect.sync(() => {
              let bytes: Uint8Array;
              if (shape === "valid") bytes = validBytes[kind];
              else if (shape === "empty") bytes = new Uint8Array([]);
              else
                bytes = new Uint8Array([
                  0xde, 0xad, 0xbe, 0xef, 0x00, 0x00, 0x00, 0x00,
                ]);
              const res = validateArtifactMagicBytes({ kind, bytes });
              const expectOk =
                shape === "valid" ||
                (kind === "file" && shape === "bad-header");
              assert.strictEqual(
                Result.isSuccess(res),
                expectOk,
                `${kind}/${shape}`
              );
            }),
        });
        assert.strictEqual(magicVerdict._tag, "Passed");

        const baseManifestBody = {
          schemaVersion: ARTIFACT_CACHE_SCHEMA_VERSION,
          seamId: baseKeyInput.seamId,
          kind: baseKeyInput.kind,
          cacheKey: baseKey.cacheKey,
          inputDigest: baseKey.inputDigest,
          artifacts: [
            {
              relPath: "out/mod.wasm",
              kind: "wasm" as const,
              sizeBytes: 8,
              sha256: sha256Digest(validBytes.wasm),
            },
          ],
        };
        const manifestDigest =
          computeArtifactCacheManifestDigest(baseManifestBody);
        const signed = settled(
          signArtifactCacheEntry({
            entry: { ...baseManifestBody, manifestDigest },
            hmacKey: "secret-key",
          })
        );
        assert.isTrue(
          Result.isSuccess(
            verifyArtifactCacheEntryHmac({
              entry: signed,
              hmacKey: "secret-key",
            })
          )
        );
        assert.isTrue(
          Result.isFailure(
            verifyArtifactCacheEntryHmac({
              entry: signed,
              hmacKey: "wrong-key",
            })
          )
        );
        const flippedDigest = `${Str.slice(0, -1)(manifestDigest)}${Str.endsWith("0")(manifestDigest) ? "1" : "0"}`;
        const tamperCases = [
          {
            label: "valid",
            raw: signed,
            expectReason: null,
          },
          {
            label: "manifest-digest-mismatch",
            raw: { ...signed, manifestDigest: flippedDigest },
            expectReason: "manifest-digest-mismatch" as const,
          },
          {
            label: "seam-id-mismatch",
            raw: { ...signed, seamId: "other-seam" },
            expectReason: "seam-id-mismatch" as const,
          },
          {
            label: "key-mismatch",
            raw: { ...signed, cacheKey: sha256Digest("wrong-key") },
            expectReason: "key-mismatch" as const,
          },
          {
            label: "input-digest-mismatch",
            raw: { ...signed, inputDigest: sha256Digest("wrong-input") },
            expectReason: "input-digest-mismatch" as const,
          },
          {
            label: "hmac-rejected",
            raw: { ...signed, hmacSha256: sha256Digest("forged-hmac") },
            expectReason: "hmac-rejected" as const,
          },
          {
            label: "artifact-list-mismatch",
            raw: {
              ...baseManifestBody,
              artifacts: [],
              manifestDigest: computeArtifactCacheManifestDigest({
                ...baseManifestBody,
                artifacts: [],
              }),
              hmacSha256: settled(
                signArtifactCacheEntry({
                  entry: {
                    ...baseManifestBody,
                    artifacts: [],
                    manifestDigest: computeArtifactCacheManifestDigest({
                      ...baseManifestBody,
                      artifacts: [],
                    }),
                  },
                  hmacKey: "secret-key",
                })
              ).hmacSha256,
            },
            expectReason: "artifact-list-mismatch" as const,
          },
        ] as const;
        for (const tc of tamperCases) {
          const res = validateArtifactCacheEntry({
            raw: tc.raw,
            expectedCacheKey: baseKey.cacheKey,
            expectedInputDigest: baseKey.inputDigest,
            expectedSeamId: baseKeyInput.seamId,
            expectedArtifactPaths: ["out/mod.wasm"],
            hmacKey: "secret-key",
          });
          if (tc.expectReason === null) {
            assert.isTrue(Result.isSuccess(res), tc.label);
          } else {
            assert.isTrue(Result.isFailure(res), tc.label);
            if (Result.isFailure(res))
              assert.strictEqual(res.failure.reason, tc.expectReason, tc.label);
          }
        }
      })
  );
});
