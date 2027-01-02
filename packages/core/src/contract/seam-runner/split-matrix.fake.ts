import { assert } from "@effect/vitest";
import * as Effect from "effect/Effect";

import { exhaustive } from "../../exhaustive.fake.ts";
import {
  parseLeanModule,
  scopeChangedSeams,
  SEAM_RUNNER_SCHEMA_VERSION,
  type SeamRunnerManifest,
} from "../seam-runner.ts";
import { settled } from "./test-support.fake.ts";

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

export const testSplitSelectionMatrix = () =>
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
          const addEntry = report.entries.find((e) => e.seamId === "seam-add");
          assert.isDefined(addEntry);
          assert.include(addEntry.transitiveFiles, "config/cache-only.json");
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
      headFiles: makeTsSplitHead({ barrelStyle: "named", edit: "none" }).files,
      changedFiles: ["config/cache-only.json"],
    });
    assert.isTrue(cacheExtraChangedOnly.ok);
    assert.deepStrictEqual(cacheExtraChangedOnly.selectedSeams, [
      "seam-add",
      "seam-downstream",
    ]);
    assert.deepStrictEqual(cacheExtraChangedOnly.skippedSeams, ["seam-mul"]);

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
          assert.isTrue(rep.ok, `${header}: ${JSON.stringify(rep.violations)}`);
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
  });
