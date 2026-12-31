import { execFileSync, spawnSync } from "node:child_process";
import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";

import * as NodeServices from "@effect/platform-node/NodeServices";
import { assert, it } from "@effect/vitest";
import { loadSpecsManifest, selectFormalTargets } from "@milkenjoyer/formal";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Option from "effect/Option";
import * as Order from "effect/Order";
import * as R from "effect/Record";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import { exhaustive } from "../../core/src/exhaustive.fake.ts";
import { parseDogfoodArgs } from "./dogfood-self.ts";
import {
  ALL_SHARDS,
  CORE_SHARD_COUNT,
  DOGFOOD_SHARD_COUNT,
  FORMAL_SHARD_TARGET_SECONDS,
  MAX_CONCURRENT_JOBS,
  MAX_FORMAL_SHARDS,
  SCOPED_FORMAL_SHARD_TARGET_SECONDS,
  type FormalSuite,
  type SelectPlan,
  allLeanModules,
  buildReverseImports,
  buildSelectOutput,
  coreMbtFiles,
  diffSpecsJson,
  formalSuiteSeconds,
  isUnsafePath,
  leanReverseClosure,
  loadFormalSuites,
  loadSpecsTriggers,
  packCoreShards,
  packDogfoodShards,
  packFormalShards,
  parseFormalSuites,
  parseSpecsTriggers,
  readProductionModules,
  selectPlan,
  twinInputsOf,
  selectShards,
  splitOriginal,
} from "./select-shards.ts";

const REPO_ROOT = path.resolve(import.meta.dirname, "../../..");
const readPath = execFileSync("bash", ["-c", 'printf %s "$PATH"'], {
  encoding: "utf8",
});
const replaySuite = "packages/core/src/verifier/kcheck-replay.mbt.test.ts";
const EMPTY_TRIGGERS = new Set<string>();
const SUITES = Arr.map(
  loadFormalSuites(path.join(REPO_ROOT, "specs.json")),
  (suite) => ({
    ...suite,
    closure: suite.inputs,
  })
);
const LONGEST_SLOT_SECONDS = 100;
const BALANCE_SECONDS = 20;
const BREAKS = Arr.makeBy(40, () => ({
  file: "docs/a.md",
  find: "a",
  replace: "b",
}));
const TEST_TIMEOUT_MS = 60_000;
const EXTRACTED_SUITES = {
  "packages/core/src/witness/obligation-tautology.mbt.test.ts": {
    helper: "packages/core/src/witness/obligation-controls.fake.ts",
    suites: [],
  },
  "packages/cli/src/verify-assay-integration.mbt.test.ts": {
    helper: "packages/cli/src/verify-assay-harness.fake.ts",
    suites: ["packages/cli/src/verify-assay-check-integration.mbt.test.ts"],
  },
  "packages/core/src/verifier/assay-emitter-integration.mbt.test.ts": {
    helper: "packages/core/src/verifier/assay-harness.fake.ts",
    suites: [
      "packages/core/src/verifier/assay-universality.mbt.test.ts",
      "packages/core/src/verifier/assay-discovery.mbt.test.ts",
    ],
  },
  "packages/core/src/verifier/olean-roots.mbt.test.ts": {
    helper: undefined,
    suites: ["packages/core/src/verifier/olean-root-pins.mbt.test.ts"],
  },
};

const withTempRoot = <A>(fn: (root: string) => A): A => {
  const root = fs.mkdtempSync(path.join(os.tmpdir(), "select-shards-mbt-"));
  try {
    return fn(root);
  } finally {
    fs.rmSync(root, { recursive: true, force: true });
  }
};

const FAIL_CLOSED_PATHS = [
  "package.json",
  "apps/web/package.json",
  "packages/cli/package.json",
  "packages/core/package.json",
  "packages/ops/package.json",
  "packages/ops/src/unknown-guard.ts",
  "packages/ops/src/tcb-manifest-guard/unknown.json",
  "packages/ops/src/tcb-manifest-guard/custom.spec.json",
  "packages/ops/src/driver-catch-guard/notes.txt",
  "packages/ops/src/eager-import-guard/notes.json",
  "packages/ops/src/contract-mirror-guard/notes.json",
  "packages/ops/src/kcheck-optimize-gate/notes.json",
  "packages/core/src/exhaustive.fake.ts",
  "lean/lake-manifest.json",
  "lean/lakefile.toml",
  "lean/lean-toolchain",
  "specs.json",
  "tsconfig.json",
  "tsconfig.website.json",
  "apps/web/tsconfig.json",
  "packages/core/tsconfig.json",
  "vite.config.ts",
  "apps/web/vite.config.ts",
  "rust/Cargo.toml",
  "rust/proofseam-core/Cargo.toml",
  "rust/proofseam-kcheck/Cargo.toml",
  "rust/Cargo.lock",
  "rust-toolchain.toml",
  "bun.lock",
  "toolchain.manifest.json",
  ".node-version",
  ".github/workflows/ready.yml",
  ".github/workflows/stitch-guard.yml",
  ".github/workflows/release.yml",
  ".github/workflows/aeneas-main.yml",
  ".github/workflows/deploy-web.yml",
  ".github/workflows/nested/custom.yml",
  "packages/ops/src/select-shards.ts",
  ".github/contract-lock.json",
  "packages/core/src/index.ts",
  "packages/core/src/mem.ts",
  "packages/core/src/contract/index.ts",
  ".semguard/rules/core-domain-boundaries.dl",
  "packages/core/src/contract/receipt.ts",
  "packages/core/src/bun-runtime.ts",
  "scripts/unknown.ts",
  "anything/custom.spock",
  "anything/custom.spec.json",
] as const;

const UNSAFE_PATHS: ReadonlyArray<unknown> = [
  "",
  "/etc/passwd",
  "./package.json",
  "a\\b.ts",
  "a\nb.ts",
  "a\rb.ts",
  "packages/../specs.json",
  null,
  42,
];

const BAD_GLOB_PATHS = [
  "docs/guide*.md",
  "docs/guide?.md",
  "apps/web/[id].ts",
  "apps/web/id].ts",
  "docs/{a,b}.md",
  "docs/a}.md",
  "docs/!draft.md",
  "docs/#notes.md",
] as const;

const RAW_INVALID_SPECS_JSON = [
  '{"critical":["docs/a.md"],"critical":["docs/b.md"]}',
  '{"critical":["docs/a.md"],"crit\\u0069cal":["docs/b.md"]}',
  '{"mbt":{"formal/a.ts":{"covers":["docs/a.md"]},"formal/a.ts":{"covers":["docs/b.md"]}}}',
  '{"mbt":{"formal/a.ts":{"covers":["docs/a.md"],"covers":["docs/b.md"]}}}',
  '{"specs":{"formal/a.spock":{"synced":{"docs/a.md":"1","docs/a.md":"2"}}}}',
  '{"__proto__":{},"critical":["docs/a.md"]}',
  '{"critical":["docs/a.md"]} {}',
  '{"critical":["docs/guide*.md"]}',
  '{"critical":["../escape"]}',
  ...Arr.map(
    ['""', '" \\t"', "7", "null", "true", '["gate refuses"]'],
    (killedBy) =>
      `{"mbt":{"formal/a.ts":{"covers":["docs/a.md"],"breaks":[{"file":"docs/a.md","find":"a","replace":"b","killedBy":${killedBy}}]}}}`
  ),
];

const EXACT_ROUTES = [
  ["rust/proofseam-core/src/lib.rs", ["lean", "rust", "packages", "core-mbt"]],
  ["rust/proofseam-core/src/sdf.rs", ["lean", "rust", "packages", "core-mbt"]],
  ["rust/proofseam-core/tests/basic.rs", ["lean", "rust", "packages"]],
  ["rust/proofseam-kcheck/src/main.rs", ["lean", "rust", "core-mbt"]],
  [
    "rust/proofseam-kcheck-core/src/lib.rs",
    ["formal", "lean", "rust", "core-mbt"],
  ],
  ["rust/proofseam-kcheck/tests/suite.rs", ["rust"]],
  ["rust/proofseam-kcheck/tests/conformance/rules.rs", ["rust"]],
  [
    "rust/proofseam-kcheck/vectors/conformance.ndjson",
    ["lean", "rust", "core-mbt"],
  ],
  [
    "rust/proofseam-kcheck/vectors/whnf-boundary.ndjson",
    ["lean", "rust", "core-mbt"],
  ],
  ["rust/proofseam-kcheck/vectors/levels.ndjson", ["rust", "core-mbt"]],
  ["rust/other/helper.rs", ["rust"]],
  ["deny.toml", ["rust"]],
  ["lean/proofseam.lean", ["lean", "packages", "core-mbt"]],
  ["lean/proofseam/kcheck/session.lean", ["lean", "packages", "core-mbt"]],
  ["formal/seam-run.spock", ["formal"]],
  ["formal/notes.json", ["formal"]],
  ["docs/custom.spock", ["formal"]],
  ["docs/custom.spec.json", ["formal"]],
  ["apps/web/src/client.ts", []],
  ["apps/web/index.html", []],
  ["docs/overview.md", []],
  ["examples/demo.ts", []],
  ["examples/quickstart/run.ts", ["packages", "core-mbt"]],
  ["README.md", []],
  ["packages/ops/src/lean-check.ts", ["lean"]],
  ["packages/core/src/realize/sdf-equiv.mbt.test.ts", ["lean"]],
  ["packages/ops/src/select-shards.mbt.test.ts", ["packages", "core-mbt"]],
  ["packages/ops/src/specs-anchors-harness.fake.ts", ["packages", "core-mbt"]],
  ["packages/core/src/verifier/lean-services.fake.ts", ["core-mbt"]],
  ["packages/cli/src/cli.ts", ["packages", "core-mbt"]],
  ["packages/ops/src/dogfood-self.ts", ["packages", "core-mbt"]],
  [
    "packages/ops/src/fixtures/lake/upstream/upstream.lean",
    ["packages", "core-mbt"],
  ],
  ["packages/ops/src/tcb-manifest-guard.ts", ["packages"]],
  ["packages/ops/src/tcb-manifest-guard/tcb.manifest.json", ["packages"]],
  ["packages/ops/src/bug-replay.ts", ["packages"]],
  ["packages/ops/src/bug-replay.manifest.json", ["packages"]],
  ["packages/ops/src/tcb-manifest-guard/check.ts", ["packages"]],
  ["packages/ops/src/tcb-manifest-guard/scan.ts", ["packages"]],
  ["packages/ops/src/tcb-manifest-guard/schema.ts", ["packages"]],
  ["packages/ops/src/eager-import-guard.ts", ["packages"]],
  ["packages/ops/src/eager-import-guard/analyze.ts", ["packages"]],
  ["packages/ops/src/eager-import-guard/check.ts", ["packages"]],
  ["packages/ops/src/eager-import-guard/debt.ts", ["packages"]],
  ["packages/ops/src/eager-import-guard/policy.ts", ["packages"]],
  ["packages/ops/src/eager-import-guard/syntax.ts", ["packages"]],
  ["packages/ops/src/contract-mirror-guard.ts", ["packages"]],
  ["packages/ops/src/contract-mirror-guard/check.ts", ["packages"]],
  ["packages/ops/src/kcheck-alloc-guard.ts", ["packages"]],
  ["packages/ops/src/driver-catch-guard.ts", ["core-mbt"]],
  ["packages/ops/src/driver-catch-guard/scan.ts", ["core-mbt"]],
  ["packages/ops/src/driver-catch-guard/source.ts", ["core-mbt"]],
  ["packages/ops/src/kcheck-self-check.ts", ["lean", "packages", "core-mbt"]],
  [
    "packages/ops/src/kcheck-optimize-gate/boundaries.ts",
    ["lean", "packages", "core-mbt"],
  ],
  [
    "packages/ops/src/kcheck-optimize-gate/llbc.ts",
    ["lean", "packages", "core-mbt"],
  ],
  [
    "packages/ops/src/kcheck-optimize-gate/realize.ts",
    ["lean", "packages", "core-mbt"],
  ],
  ["packages/ops/src/workflow-lock.ts", ["packages", "core-mbt"]],
  ["packages/ops/src/workflow-observer.ts", ["packages", "core-mbt"]],
  ["packages/core/src/realize/rust-guard.ts", ["packages"]],
  ["packages/core/src/realize/vectors.mbt.test.ts", ["packages"]],
  ["packages/core/src/witness/core.ts", ["packages", "core-mbt"]],
  ["packages/core/src/witness/witness-staging.mbt.test.ts", ["core-mbt"]],
  ["packages/core/src/verifier/sandbox.ts", ["packages", "core-mbt"]],
  ["packages/core/src/verifier/driver-cache.mbt.test.ts", ["core-mbt"]],
] as const;

const SCOPED_FORMAL_FILES = [
  "apps/web/src/deploy-checks.ts",
  "packages/ops/src/kcheck-realize.mbt.test.ts",
  "packages/ops/src/tcb-manifest-guard/tcb.manifest.json",
  "packages/ops/src/tcb-manifest-guard/check.ts",
  "packages/ops/src/eager-import-guard/check.ts",
  "packages/ops/src/contract-mirror-guard/check.ts",
  "packages/ops/src/driver-catch-guard/scan.ts",
  "packages/ops/src/kcheck-optimize-gate/realize.ts",
  "packages/core/src/realize/index.ts",
  "packages/core/src/witness/repro.ts",
  "packages/core/src/witness/witness-staging.mbt.test.ts",
  "packages/core/src/verifier/sandbox.ts",
  "rust/proofseam-kcheck-core/src/expr.rs",
  "packages/core/src/realize/sdf-equiv.mbt.test.ts",
  "docs/overview.md",
] as const;

const FULL_FORMAL_ONLY_FILES = [
  "formal/seam-run.spock",
  "formal/notes.json",
  "docs/custom.spock",
  "docs/custom.spec.json",
] as const;

const FULL_FORMAL_FALLBACK_FILES = [
  "specs.json",
  ".github/workflows/ready.yml",
  "package.json",
  "apps/web/package.json",
  "apps/web/vite.config.ts",
  "toolchain.manifest.json",
  "bun.lock",
  "lean/lakefile.toml",
  "rust/Cargo.toml",
  "tsconfig.json",
  "docs/guide*.md",
  "scripts/unknown.ts",
  ".semguard/rules/core-domain-boundaries.dl",
  "packages/core/src/contract/trajectory.ts",
] as const;

const FULL_FORMAL_FILES = [
  ...FULL_FORMAL_ONLY_FILES,
  ...FULL_FORMAL_FALLBACK_FILES,
] as const;

const SAFE_EXTRA_FILES = [
  "lean/proofseam.lean",
  "rust/other/helper.rs",
  "packages/cli/src/cli.ts",
  "apps/web/src/client.ts",
  "docs/overview.md",
] as const;

const PLAN_FAIL_PATHS: ReadonlyArray<unknown> = [
  ...UNSAFE_PATHS,
  ...BAD_GLOB_PATHS,
];

const unionShards = (
  a: ReadonlyArray<string>,
  b: ReadonlyArray<string>
): ReadonlyArray<string> => {
  const s = new Set([...a, ...b]);
  return Arr.filter(ALL_SHARDS, (id) => s.has(id));
};

const outputOf = (
  plan: SelectPlan,
  changed: ReadonlyArray<string> = [],
  suites: ReadonlyArray<FormalSuite> = SUITES
) => buildSelectOutput({ ...plan, suites, changed });

const IDLE = { formal: false, lean: false, core_mbt: false, dogfood: false };

const assertHostedChecks = (
  out: ReturnType<typeof buildSelectOutput>,
  ids: ReadonlyArray<string>,
  label: string,
  dogfoodModules?: ReadonlyArray<string>
): void => {
  const lean = Arr.contains(ids, "lean");
  const coreMbt = Arr.contains(ids, "core-mbt");
  const dogfoodEntries =
    dogfoodModules === undefined
      ? [
          {
            ...IDLE,
            id: "dogfood-1" as const,
            dogfood: true,
            dogfood_extras: true,
          },
        ]
      : Arr.map(
          dogfoodModules.length > 0 ? [Arr.join(dogfoodModules, ",")] : [],
          (joined) => ({
            ...IDLE,
            id: "dogfood-1" as const,
            dogfood: true,
            dogfood_modules: joined,
            dogfood_extras: false,
          })
        );
  assert.deepStrictEqual(
    Arr.filter(out.matrix, (entry) => !entry.formal),
    [
      ...(lean ? [{ ...IDLE, id: "lean" as const, lean: true }] : []),
      ...(coreMbt
        ? [
            ...Arr.makeBy(CORE_SHARD_COUNT, (idx) => ({
              ...IDLE,
              id: `core-${idx + 1}` as const,
              core_mbt: true,
              core_shard: `${idx + 1}/${CORE_SHARD_COUNT}`,
            })),
            ...dogfoodEntries,
          ]
        : []),
    ],
    label
  );
  for (const entry of out.matrix)
    if (entry.formal)
      assert.isFalse(entry.lean || entry.core_mbt || entry.dogfood, label);
  assert.strictEqual(
    new Set(Arr.map(out.matrix, (entry) => entry.id)).size,
    out.matrix.length,
    label
  );
  assert.include(out.payload, `matrix=${JSON.stringify(out.matrix)}\n`, label);
};

const assertFormalShards = (input: {
  readonly out: ReturnType<typeof buildSelectOutput>;
  readonly scoped: boolean;
  readonly total: number;
  readonly label: string;
}): void => {
  const { out, scoped, total, label } = input;
  const entries = Arr.filter(out.matrix, (entry) => entry.formal);
  assert.isAbove(entries.length, 0, label);
  assert.deepStrictEqual(
    Arr.map(entries, (entry) => entry.id),
    Arr.makeBy(entries.length, (index) => `formal-${index + 1}` as const),
    label
  );
  const slots = Arr.flatMap(entries, (entry) => {
    assert.strictEqual(entry.formal_scoped, scoped, label);
    assert.strictEqual(entry.formal_total, total, label);
    assert.match(
      entry.formal_slots ?? "",
      /^[1-9][0-9]*( [1-9][0-9]*)*$/u,
      label
    );
    return Arr.map(Str.split(" ")(entry.formal_slots ?? ""), Number);
  });
  assert.deepStrictEqual(
    Arr.sort(slots, Order.Number),
    Arr.range(1, total),
    label
  );
};

const assertScopedFormalShards = (
  out: ReturnType<typeof buildSelectOutput>,
  changed: ReadonlyArray<string>,
  label: string
): void => {
  const affected = Arr.filter(SUITES, ({ inputs, path: suite }) =>
    Arr.some(
      changed,
      (file) =>
        inputs.has(file) ||
        (suite === replaySuite &&
          (Str.startsWith("rust/proofseam-kcheck-core/")(file) ||
            Str.startsWith("rust/.cargo/")(file)))
    )
  );
  assertFormalShards({
    out,
    scoped: affected.length > 0,
    total: affected.length > 0 ? affected.length : SUITES.length,
    label,
  });
};

const assertFullFormalShards = (
  out: ReturnType<typeof buildSelectOutput>,
  label: string
): void => {
  assertFormalShards({ out, scoped: false, total: SUITES.length, label });
};

it.effect(
  "routes every config, manifest, workflow, glob, Rust, Lean, web, and unsafe path fail-closed",
  () =>
    Effect.gen(function* () {
      const failVerdict = yield* exhaustive({
        axes: {
          file: FAIL_CLOSED_PATHS,
          trigger: [false, true] as const,
        },
        prop: ({ file, trigger }) =>
          Effect.sync(() => {
            const tr = trigger ? new Set([file]) : EMPTY_TRIGGERS;
            assert.deepStrictEqual(
              selectShards({ files: [file], triggers: tr }),
              [...ALL_SHARDS],
              file
            );
          }),
      });
      assert.strictEqual(
        failVerdict._tag,
        "Passed",
        JSON.stringify(failVerdict)
      );

      const workflowFiles = Arr.map(
        fs.readdirSync(path.join(REPO_ROOT, ".github/workflows")),
        (name) => `.github/workflows/${name}`
      );
      assert.isTrue(workflowFiles.length > 0);
      for (const wfPath of workflowFiles) {
        assert.deepStrictEqual(
          selectShards({ files: [wfPath], triggers: EMPTY_TRIGGERS }),
          [...ALL_SHARDS],
          wfPath
        );
        assert.deepStrictEqual(
          selectShards({ files: [wfPath], triggers: new Set([wfPath]) }),
          [...ALL_SHARDS],
          wfPath
        );
      }

      const unsafeVerdict = yield* exhaustive({
        axes: {
          bad: UNSAFE_PATHS,
        },
        prop: ({ bad }) =>
          Effect.sync(() => {
            assert.isTrue(isUnsafePath(bad), String(bad));
            assert.deepStrictEqual(
              selectShards({ files: [bad], triggers: EMPTY_TRIGGERS }),
              [...ALL_SHARDS],
              String(bad)
            );
          }),
      });
      assert.strictEqual(
        unsafeVerdict._tag,
        "Passed",
        JSON.stringify(unsafeVerdict)
      );

      const globVerdict = yield* exhaustive({
        axes: {
          globPath: BAD_GLOB_PATHS,
          trigger: [false, true] as const,
        },
        prop: ({ globPath, trigger }) =>
          Effect.sync(() => {
            const tr = trigger ? new Set([globPath]) : EMPTY_TRIGGERS;
            assert.deepStrictEqual(
              selectShards({ files: [globPath], triggers: tr }),
              [...ALL_SHARDS],
              globPath
            );
            assert.deepStrictEqual(
              selectShards({
                files: ["docs/overview.md", globPath],
                triggers: tr,
              }),
              [...ALL_SHARDS],
              globPath
            );
            assert.throws(
              () => parseSpecsTriggers({ critical: [globPath] }),
              undefined,
              undefined,
              globPath
            );
            assert.throws(
              () => parseSpecsTriggers({ mbt: { [globPath]: { covers: [] } } }),
              undefined,
              undefined,
              globPath
            );
            assert.throws(
              () =>
                parseSpecsTriggers({
                  mbt: { "formal/a.ts": { covers: [globPath] } },
                }),
              undefined,
              undefined,
              globPath
            );
          }),
      });
      assert.strictEqual(
        globVerdict._tag,
        "Passed",
        JSON.stringify(globVerdict)
      );

      const routeVerdict = yield* exhaustive({
        axes: {
          route: EXACT_ROUTES,
          trigger: [false, true] as const,
        },
        prop: ({ route: [file, want], trigger }) =>
          Effect.sync(() => {
            const tr = trigger ? new Set([file]) : EMPTY_TRIGGERS;
            const expected = trigger ? unionShards(want, ["formal"]) : want;
            const actual = selectShards({ files: [file], triggers: tr });
            assert.deepStrictEqual(actual, [...expected], file);
            const out = outputOf({ ids: actual, fullFormal: false }, [file]);
            assertHostedChecks(out, actual, file);
            assert.strictEqual(out.has_shards, out.matrix.length > 0, file);
            assert.strictEqual(
              out.packages,
              Arr.contains(actual, "packages"),
              file
            );
            assert.strictEqual(out.rust, Arr.contains(actual, "rust"), file);
          }),
      });
      assert.strictEqual(
        routeVerdict._tag,
        "Passed",
        JSON.stringify(routeVerdict)
      );

      assert.deepStrictEqual(
        selectShards({ files: [], triggers: EMPTY_TRIGGERS }),
        [...ALL_SHARDS]
      );
      const triggers = loadSpecsTriggers(path.join(REPO_ROOT, "specs.json"));
      assert.isTrue(triggers.size > 0);
      const changed = ["examples/quickstart/src/risky.ts"];
      const quickstart = selectPlan({ files: changed, triggers });
      const { matrix } = buildSelectOutput({
        ...quickstart,
        changed,
        suites: SUITES,
      });
      assert.isTrue(Arr.some(matrix, (job) => job.core_mbt));
      assert.isTrue(
        Arr.some(matrix, (job) => job.dogfood && job.dogfood_extras === true)
      );

      for (const trig of triggers) {
        const res = selectShards({ files: [trig], triggers });
        assert.include(res, "formal", trig);
        const plan = selectPlan({ files: [trig], triggers });
        assert.deepStrictEqual([...plan.ids], res, trig);
        const out = outputOf(plan, [trig]);
        assertHostedChecks(out, plan.ids, trig, plan.dogfoodModules);
        if (plan.fullFormal) assertFullFormalShards(out, trig);
        else assertScopedFormalShards(out, [trig], trig);
      }

      const rawJsonVerdict = yield* exhaustive({
        axes: {
          rawJson: RAW_INVALID_SPECS_JSON,
        },
        prop: ({ rawJson }) =>
          Effect.sync(() => {
            withTempRoot((root) => {
              const specFile = path.join(root, "specs.json");
              fs.writeFileSync(specFile, rawJson, "utf8");
              assert.throws(
                () => loadSpecsTriggers(specFile),
                undefined,
                undefined,
                rawJson
              );
            });
          }),
      });
      assert.strictEqual(
        rawJsonVerdict._tag,
        "Passed",
        JSON.stringify(rawJsonVerdict)
      );

      withTempRoot((root) => {
        const validSpec = path.join(root, "specs.json");
        fs.writeFileSync(
          validSpec,
          '{"critical":["docs/a.md"],"mbt":{"formal/x.ts":{"covers":["docs/b.md"],"breaks":[{"file":"docs/b.md","find":"a","replace":"b","killedBy":"gate refuses"}]}}}',
          "utf8"
        );
        assert.deepStrictEqual([...loadSpecsTriggers(validSpec)].sort(), [
          "docs/a.md",
          "docs/b.md",
          "formal/x.ts",
        ]);
      });

      assert.throws(() => parseSpecsTriggers([]));
      assert.throws(() => parseSpecsTriggers({ unknown: [] }));
      assert.throws(() => parseSpecsTriggers({ critical: ["a/*.ts"] }));
      assert.throws(() => parseSpecsTriggers({ critical: ["../escape"] }));
      assert.throws(() =>
        parseSpecsTriggers({ mbt: { "a.ts": { covers: "bad" } } })
      );
      const wf = fs.readFileSync(
        path.join(REPO_ROOT, ".github/workflows/ready.yml"),
        "utf8"
      );
      assert.include(wf, "specs.json");
      assert.include(wf, "packages/ops/src/select-shards.ts");
      assert.include(wf, "node --run select:shards");
      assert.include(
        fs.readFileSync(path.join(REPO_ROOT, "package.json"), "utf8"),
        '"select:shards": "node packages/ops/src/select-shards.ts"'
      );
      assert.include(wf, "contents: read");
      assert.notInclude(wf, "statuses: write");
      assert.strictEqual(
        Str.split("mold-${{ env.MOLD_VERSION }}")(wf).length - 1,
        18
      );
      const steps = Str.split("\n      - ")(wf);
      const step = (name: string): string => {
        const found = Arr.filter(steps, Str.startsWith(`name: ${name}\n`));
        assert.strictEqual(found.length, 1, name);
        return found[0] ?? "";
      };
      const dogfoodStep = step("Dogfood");
      assert.include(dogfoodStep, "if: matrix.shard.dogfood == true");
      assert.include(
        dogfoodStep,
        "DOGFOOD_MODULES: ${{ matrix.shard.dogfood_modules }}"
      );
      assert.include(
        dogfoodStep,
        "DOGFOOD_EXTRAS: ${{ matrix.shard.dogfood_extras }}"
      );
      assert.include(dogfoodStep, 'vp run dogfood "${args[@]}"');
      assert.include(step("Check Lean"), "if: matrix.shard.lean == true");
      for (const command of [
        "vp run lean:check\n",
        "vp test run --project integration-sdf ",
        "vp run kcheck:self-check",
      ])
        assert.include(step("Check Lean"), command);
      const coreStep = step("Check core MBT");
      assert.include(coreStep, "if: matrix.shard.core_mbt == true");
      assert.include(coreStep, "CORE_SHARD: ${{ matrix.shard.core_shard }}");
      assert.include(coreStep, "CORE_FILES: ${{ matrix.shard.core_files }}");
      assert.include(
        coreStep,
        'vp test run --project integration-witness --project integration-verifier --maxWorkers=4 --reporter=default --reporter=github-actions "${files[@]}"'
      );
      assert.include(
        coreStep,
        'vp test run --project integration-witness --project integration-verifier --shard "$CORE_SHARD" --maxWorkers=4 --reporter=default --reporter=github-actions'
      );
      assert.include(
        step("Check formal models"),
        "if: matrix.shard.formal == true"
      );
      assert.include(
        wf,
        "fetch-depth: ${{ (matrix.shard.dogfood == true || (matrix.shard.formal == true && matrix.shard.formal_scoped == true && !matrix.shard.formal_targets)) && '0' || '1' }}"
      );
      assert.include(step("Check formal models"), 'CARGO_INCREMENTAL: "1"');
      const formalStep = step("Check formal models");
      for (const line of [
        'FORMAL_JOBS: "3"',
        "FORMAL_SCOPED: ${{ matrix.shard.formal_scoped }}",
        "FORMAL_SLOTS: ${{ matrix.shard.formal_slots }}",
        "FORMAL_TOTAL: ${{ matrix.shard.formal_total }}",
        "FORMAL_TARGETS: ${{ matrix.shard.formal_targets }}",
      ])
        assert.include(formalStep, line);
      const body = Str.replaceAll(
        /^ {10}/gmu,
        ""
      )(Str.split("run: |\n")(formalStep)[1] ?? "");
      const runFormalStep = (input: {
        readonly slots: string;
        readonly scoped: string;
        readonly base: string;
        readonly failing: string;
        readonly targets?: string;
      }) =>
        withTempRoot((root) => {
          const calls = path.join(root, "calls");
          fs.writeFileSync(calls, "");
          fs.writeFileSync(
            path.join(root, "vp"),
            '#!/usr/bin/env bash\nprintf "%s\\n" "$*" >> "$CALLS"\n[ "${*: -1}" != "$FAILING" ]\n',
            { mode: 0o755 }
          );
          fs.writeFileSync(
            path.join(root, "git"),
            '#!/usr/bin/env bash\nif [ "$1" = merge-base ]; then printf "%s" "$BASE"; else printf "%s\\0" "$DIFF"; fi\n',
            { mode: 0o755 }
          );
          const result = spawnSync("bash", ["-c", body], {
            encoding: "utf8",
            env: {
              PATH: `${root}:${readPath}`,
              CALLS: calls,
              FAILING: input.failing,
              BASE: input.base,
              DIFF: "packages/core/src/verifier/sandbox.ts",
              FORMAL_JOBS: "3",
              FORMAL_SCOPED: input.scoped,
              FORMAL_SLOTS: input.slots,
              FORMAL_TOTAL: "9",
              FORMAL_TARGETS: input.targets ?? "",
            },
          });
          return {
            ok: result.status === 0,
            calls: Arr.filter(
              Str.split("\n")(fs.readFileSync(calls, "utf8")),
              Str.isNonEmpty
            ).sort(),
          };
        });
      const stepVerdict = yield* exhaustive({
        axes: {
          slots: ["2", "1 4 7 9", "", "1 x", "0 1"] as const,
          scoped: ["true", "false", ""] as const,
          base: ["", "base"] as const,
          failing: ["", "4/9"] as const,
        },
        prop: ({ slots, scoped, base, failing }) =>
          Effect.sync(() => {
            const label = JSON.stringify({ slots, scoped, base, failing });
            const valid = slots === "2" || slots === "1 4 7 9";
            const unsharded = scoped === "true" && base === "";
            const prefix =
              scoped === "true"
                ? "exec formal --changed packages/core/src/verifier/sandbox.ts --shard "
                : "exec formal --shard ";
            const got = runFormalStep({ slots, scoped, base, failing });
            assert.strictEqual(
              got.ok,
              valid &&
                (unsharded || !(failing === "4/9" && slots === "1 4 7 9")),
              label
            );
            const expected = unsharded
              ? ["exec formal"]
              : Arr.map(Str.split(" ")(slots), (slot) => `${prefix}${slot}/9`);
            assert.deepStrictEqual(got.calls, valid ? expected : [], label);
          }),
      });
      assert.strictEqual(
        stepVerdict._tag,
        "Passed",
        JSON.stringify(stepVerdict)
      );
      const targeted = runFormalStep({
        slots: "1",
        scoped: "true",
        base: "",
        failing: "",
        targets: "packages/core/src/contract/solana-tx-envelope.mbt.test.ts",
      });
      assert.isTrue(targeted.ok);
      assert.deepStrictEqual(targeted.calls, [
        "exec formal --changed packages/core/src/contract/solana-tx-envelope.mbt.test.ts --shard 1/9",
      ]);
      const actions = Arr.fromIterable(
        Str.matchAll(wf, /^\s*(?:- )?uses: (\S+)$/gmu)
      );
      assert.isAbove(actions.length, 0);
      for (const [, action] of actions)
        assert.match(action ?? "", /^[\w./-]+@[0-9a-f]{40}$/u);
      assert.notMatch(wf, /:\s*write(?:-all)?\b/u);
    }),
  TEST_TIMEOUT_MS
);

it.effect(
  "satisfies union, permutation, idempotence, dominance, and output laws",
  () =>
    Effect.gen(function* () {
      const pool = Arr.map(EXACT_ROUTES, ([file]) => file);
      const defaultRoute = pool[0];
      const defaultFail = FAIL_CLOSED_PATHS[0];
      const verdict = yield* checkTape({
        seed: 0x51a_2d5e,
        runs: 64,
        gen: (t) => ({
          a: Arr.makeBy(t.int(1, 4), () => t.pick(pool) ?? defaultRoute),
          b: Arr.makeBy(t.int(1, 4), () => t.pick(pool) ?? defaultRoute),
          failFile: t.pick(FAIL_CLOSED_PATHS) ?? defaultFail,
          withFail: t.int(0, 3) === 0,
          withTrigger: t.int(0, 1) === 1,
        }),
        prop: ({ a, b, failFile, withFail, withTrigger }) =>
          Effect.sync(() => {
            const tr = withTrigger ? new Set([a[0]]) : EMPTY_TRIGGERS;
            const sa = selectShards({ files: a, triggers: tr });
            const sb = selectShards({ files: b, triggers: tr });
            const sab = selectShards({ files: [...a, ...b], triggers: tr });
            const sba = selectShards({ files: [...b, ...a], triggers: tr });
            const sdup = selectShards({
              files: [...a, ...a, ...b, ...b],
              triggers: tr,
            });
            assert.deepStrictEqual(sab, unionShards(sa, sb));
            assert.deepStrictEqual(sab, sba);
            assert.deepStrictEqual(sab, sdup);
            if (withFail) {
              assert.deepStrictEqual(
                selectShards({ files: [...a, failFile], triggers: tr }),
                [...ALL_SHARDS]
              );
            }
            const out = outputOf({ ids: sab, fullFormal: false }, [...a, ...b]);
            const set = new Set(sab);
            assertHostedChecks(out, sab, Arr.join(a, ","));
            assert.strictEqual(out.has_shards, out.matrix.length > 0);
            assert.strictEqual(out.packages, set.has("packages"));
            assert.strictEqual(out.rust, set.has("rust"));
            assert.strictEqual(
              Arr.some(out.matrix, (m) => m.formal),
              set.has("formal")
            );
            assert.strictEqual(
              Arr.some(out.matrix, (m) => m.lean || m.core_mbt),
              set.has("lean") || set.has("core-mbt")
            );
            assert.include(out.payload, `has_shards=${String(out.has_shards)}`);
            assert.include(out.payload, `packages=${String(out.packages)}`);
            assert.include(out.payload, `rust=${String(out.rust)}`);
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  TEST_TIMEOUT_MS
);

it.effect(
  "partitions every scoped and full formal slot across contiguous shards",
  () =>
    Effect.gen(function* () {
      const root = "packages/ops/src/a.mbt.test.ts";
      const other = "packages/ops/src/b.mbt.test.ts";
      const helper = "packages/ops/src/h.fake.ts";
      const suite = { path: root, inputs: new Set([root, helper]), breaks: 1 };
      const closed = { ...suite, closure: suite.inputs };
      const second = {
        path: other,
        inputs: new Set([other]),
        closure: new Set([other]),
        breaks: 2,
      };
      const normal = [closed, second];
      const fallbacks: ReadonlyArray<
        readonly [string, ReadonlyArray<FormalSuite>, ReadonlyArray<string>]
      > = [
        ["incomplete import closure", [suite, second], [root]],
        [
          "incomplete import closure",
          [closed, { ...second, closure: new Set<string>() }],
          [root],
        ],
        [
          "incomplete import closure",
          [{ ...suite, closure: new Set([root]) }, second],
          [root],
        ],
        ["unsafe target", normal, [root, "../other"]],
        ["no reached suites", normal, ["unknown"]],
        ["unmatched target unknown", normal, [root, "unknown"]],
        ["empty targets", normal, []],
        ["ambiguous suite paths", [closed, closed, second], [root]],
      ];
      for (const [label, suites, formalTargets] of fallbacks) {
        const out = buildSelectOutput({
          ids: ["formal"],
          fullFormal: false,
          suites,
          formalTargets,
          changed: formalTargets.length === 0 ? [root] : ["specs.json"],
        });
        assert.include(out.summary, label);
        assertFormalShards({ out, scoped: false, total: suites.length, label });
        for (const entry of out.matrix)
          assert.isUndefined(entry.formal_targets);
      }
      const scopedVerdict = yield* exhaustive({
        axes: {
          file: SCOPED_FORMAL_FILES,
        },
        prop: ({ file }) =>
          Effect.sync(() => {
            const triggers = new Set([file]);
            const plan = selectPlan({ files: [file], triggers });
            assert.include(plan.ids, "formal", file);
            assert.isFalse(plan.fullFormal, file);
            assert.deepStrictEqual(
              [...plan.ids],
              selectShards({ files: [file], triggers }),
              file
            );
            assertScopedFormalShards(outputOf(plan, [file]), [file], file);
          }),
      });
      assert.strictEqual(
        scopedVerdict._tag,
        "Passed",
        JSON.stringify(scopedVerdict)
      );

      const unionFiles = [
        "apps/web/src/deploy-checks.ts",
        "lean/proofseam.lean",
        "rust/other/helper.rs",
        "packages/cli/src/cli.ts",
      ];
      const unionPlan = selectPlan({
        files: unionFiles,
        triggers: new Set(["apps/web/src/deploy-checks.ts"]),
      });
      assert.deepStrictEqual([...unionPlan.ids], [...ALL_SHARDS]);
      assert.isFalse(unionPlan.fullFormal);
      const unionOut = outputOf(unionPlan, unionFiles);
      assertScopedFormalShards(unionOut, unionFiles, "union");
      assertHostedChecks(unionOut, unionPlan.ids, "union");

      const fullOnlyVerdict = yield* exhaustive({
        axes: {
          file: FULL_FORMAL_ONLY_FILES,
          trigger: [false, true] as const,
        },
        prop: ({ file, trigger }) =>
          Effect.sync(() => {
            const tr = trigger ? new Set([file]) : EMPTY_TRIGGERS;
            const plan = selectPlan({ files: [file], triggers: tr });
            assert.deepStrictEqual([...plan.ids], ["formal"], file);
            assert.isTrue(plan.fullFormal, file);
            const out = outputOf(plan);
            assertFullFormalShards(out, file);
            assertHostedChecks(out, plan.ids, file);
          }),
      });
      assert.strictEqual(
        fullOnlyVerdict._tag,
        "Passed",
        JSON.stringify(fullOnlyVerdict)
      );

      const fallbackVerdict = yield* exhaustive({
        axes: {
          file: FULL_FORMAL_FALLBACK_FILES,
          trigger: [false, true] as const,
        },
        prop: ({ file, trigger }) =>
          Effect.sync(() => {
            const tr = trigger ? new Set([file]) : EMPTY_TRIGGERS;
            const plan = selectPlan({ files: [file], triggers: tr });
            assert.deepStrictEqual([...plan.ids], [...ALL_SHARDS], file);
            assert.isTrue(plan.fullFormal, file);
            const out = outputOf(plan);
            assertFullFormalShards(out, file);
            assertHostedChecks(out, plan.ids, file);
          }),
      });
      assert.strictEqual(
        fallbackVerdict._tag,
        "Passed",
        JSON.stringify(fallbackVerdict)
      );

      const failVerdict = yield* exhaustive({
        axes: {
          bad: PLAN_FAIL_PATHS,
        },
        prop: ({ bad }) =>
          Effect.sync(() => {
            const plan = selectPlan({
              files: [bad],
              triggers: EMPTY_TRIGGERS,
            });
            assert.deepStrictEqual([...plan.ids], [...ALL_SHARDS], String(bad));
            assert.isTrue(plan.fullFormal, String(bad));
            const out = outputOf(plan);
            assertFullFormalShards(out, String(bad));
            assertHostedChecks(out, plan.ids, String(bad));
          }),
      });
      assert.strictEqual(
        failVerdict._tag,
        "Passed",
        JSON.stringify(failVerdict)
      );

      const emptyPlan = selectPlan({ files: [], triggers: EMPTY_TRIGGERS });
      assert.deepStrictEqual([...emptyPlan.ids], [...ALL_SHARDS]);
      assert.isTrue(emptyPlan.fullFormal);
      assertFullFormalShards(outputOf(emptyPlan), "empty");

      const mixedPlan = selectPlan({
        files: [
          "formal/notes.json",
          "packages/cli/src/cli.ts",
          "docs/overview.md",
        ],
        triggers: EMPTY_TRIGGERS,
      });
      assert.deepStrictEqual(
        [...mixedPlan.ids],
        ["formal", "packages", "core-mbt"]
      );
      assert.isTrue(mixedPlan.fullFormal);
      const mixedOut = outputOf(mixedPlan);
      assertFullFormalShards(mixedOut, "mixed");
      assert.strictEqual(
        mixedOut.matrix.length,
        packFormalShards(SUITES).length + CORE_SHARD_COUNT + 1,
        "mixed"
      );
      assertHostedChecks(mixedOut, mixedPlan.ids, "mixed");
      assert.isTrue(mixedOut.packages, "mixed");
    }),
  TEST_TIMEOUT_MS
);

it.effect(
  "partitions adaptive formal shards for every generated full and scoped trigger mix",
  () =>
    Effect.gen(function* () {
      const verdict = yield* checkTape({
        seed: 0x198_f0a4,
        runs: 128,
        gen: (t) => {
          const full = t.int(0, 1) === 1;
          return {
            full,
            triggerFile: full
              ? (t.pick(FULL_FORMAL_FILES) ?? "specs.json")
              : (t.pick(SCOPED_FORMAL_FILES) ?? "docs/overview.md"),
            extras: Arr.makeBy(
              t.int(0, 3),
              () => t.pick(SAFE_EXTRA_FILES) ?? "docs/overview.md"
            ),
          };
        },
        prop: ({ full, triggerFile, extras }) =>
          Effect.sync(() => {
            const files = [triggerFile, ...extras];
            const triggers = full ? EMPTY_TRIGGERS : new Set([triggerFile]);
            const plan = selectPlan({ files, triggers });
            const ids = selectShards({ files, triggers });
            assert.deepStrictEqual([...plan.ids], ids, triggerFile);
            assert.strictEqual(plan.fullFormal, full, triggerFile);
            const out = outputOf(plan, files);
            assert.strictEqual(
              out.has_shards,
              out.matrix.length > 0,
              triggerFile
            );
            assert.strictEqual(
              out.packages,
              Arr.contains(ids, "packages"),
              triggerFile
            );
            assert.strictEqual(
              out.rust,
              Arr.contains(ids, "rust"),
              triggerFile
            );
            if (full) assertFullFormalShards(out, triggerFile);
            else assertScopedFormalShards(out, files, triggerFile);
            assertHostedChecks(out, ids, triggerFile, plan.dogfoodModules);
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  TEST_TIMEOUT_MS
);

const modelSchedule = (suites: ReadonlyArray<FormalSuite>, count: number) => {
  const shards = Arr.makeBy(count, (id) => ({
    id,
    seconds: 0,
    slots: new Array<number>(),
  }));
  const workers = Arr.flatMap(shards, (shard) =>
    Arr.makeBy(3, () => ({ shard, free: 0 }))
  );
  const numbered = [...suites].sort((a, b) =>
    a.breaks === b.breaks ? Order.String(a.path, b.path) : b.breaks - a.breaks
  );
  const jobs = Arr.map(numbered, (suite, index) => ({
    slot: index + 1,
    cost: formalSuiteSeconds(suite),
  }));
  for (const job of jobs.sort((a, b) => b.cost - a.cost)) {
    const [worker] = workers.sort((a, b) => {
      if (a.free !== b.free) return a.free - b.free;
      if (a.shard.seconds !== b.shard.seconds)
        return a.shard.seconds - b.shard.seconds;
      return a.shard.id - b.shard.id;
    });
    assert.isDefined(worker);
    worker.free += job.cost;
    worker.shard.seconds += job.cost;
    worker.shard.slots.push(job.slot);
  }
  return Arr.map(shards, ({ slots }) => slots);
};

const assertBalanced = (suites: ReadonlyArray<FormalSuite>) => {
  const shards = packFormalShards(suites);
  const work = Arr.reduce(
    suites,
    0,
    (sum, suite) => sum + formalSuiteSeconds(suite)
  );
  const expectedCount = Math.max(
    1,
    Math.min(
      suites.length,
      MAX_FORMAL_SHARDS,
      Math.ceil(work / FORMAL_SHARD_TARGET_SECONDS)
    )
  );
  assert.strictEqual(shards.length, expectedCount);
  const average = work / expectedCount;
  for (const { seconds } of shards) {
    assert.closeTo(seconds, average, BALANCE_SECONDS);
    if (expectedCount < MAX_FORMAL_SHARDS)
      assert.closeTo(seconds, FORMAL_SHARD_TARGET_SECONDS, BALANCE_SECONDS);
  }
  assert.deepStrictEqual(
    Arr.map(shards, ({ slots }) => slots),
    modelSchedule(suites, expectedCount)
  );
};

const assertGrowthBalance = (ordered: ReadonlyArray<FormalSuite>) => {
  const suites = Arr.map(ordered, (suite) => ({ ...suite }));
  let added = 0;
  while (added < 500) {
    const before = added;
    for (const suite of suites) {
      if (
        formalSuiteSeconds({ ...suite, breaks: suite.breaks + 1 }) >
        LONGEST_SLOT_SECONDS
      )
        continue;
      suite.breaks += 1;
      added += 1;
      if (added === 50 || added === 200 || added === 500)
        assertBalanced(suites);
      if (added === 500) return;
    }
    assert.isAbove(added, before);
  }
};

it.effect(
  "packs every generated manifest into balanced shards that run each slot once",
  () =>
    Effect.gen(function* () {
      const manifest = yield* loadSpecsManifest(
        path.join(REPO_ROOT, "specs.json")
      );
      assert.deepStrictEqual([...manifest.problems], []);
      const entries = R.values(manifest.file.mbt ?? {});
      assert.strictEqual(SUITES.length, entries.length);
      assert.strictEqual(
        Arr.reduce(SUITES, 0, (sum, suite) => sum + suite.breaks),
        Arr.reduce(entries, 0, (sum, entry) => sum + entry.breaks.length)
      );
      assert.strictEqual(packFormalShards(SUITES).length, 25);
      assertBalanced(SUITES);
      const byCost = [...SUITES].sort(
        (a, b) => formalSuiteSeconds(a) - formalSuiteSeconds(b)
      );
      assertGrowthBalance(SUITES);
      assertGrowthBalance(byCost);
      assertGrowthBalance(byCost.reverse());
      assertBalanced(
        Arr.makeBy(210, (index) => ({
          path: `formal/uncapped-${index}.test.ts`,
          breaks: 19,
          inputs: EMPTY_TRIGGERS,
        }))
      );
      const known = Arr.map(SUITES, ({ path: suite }) => suite);
      const verdict = yield* checkTape({
        seed: 0x222_5107,
        runs: 200,
        gen: (t) =>
          Arr.take(
            Arr.makeBy(90, (index) => ({
              name:
                t.int(0, 1) === 1
                  ? (known[index] ?? `formal/s${index}.test.ts`)
                  : `formal/s${index}.test.ts`,
              breaks: t.int(0, 40),
            })),
            t.int(0, 90)
          ),
        prop: (entries) =>
          Effect.sync(() => {
            const suites = parseFormalSuites({
              mbt: R.fromEntries(
                Arr.map(entries, ({ name, breaks }) => [
                  name,
                  {
                    covers: ["docs/a.md"],
                    breaks: Arr.take(BREAKS, breaks),
                  },
                ])
              ),
            });
            assert.deepStrictEqual(
              Arr.map(suites, ({ breaks }) => breaks),
              Arr.map(entries, ({ breaks }) => breaks)
            );
            const plan = { ids: ["formal"], fullFormal: true };
            assertFormalShards({
              out: outputOf(plan, [], suites),
              scoped: false,
              total: Math.max(1, suites.length),
              label: "generated",
            });
            const shards = packFormalShards(suites);
            assert.deepStrictEqual(
              packFormalShards([...suites].reverse()),
              shards
            );
            if (suites.length > 0)
              assert.deepStrictEqual(
                Arr.map(shards, ({ slots }) => slots),
                modelSchedule(suites, shards.length)
              );
            const longest = Math.max(0, ...Arr.map(suites, formalSuiteSeconds));
            for (const { seconds } of shards)
              assert.isAtMost(seconds, FORMAL_SHARD_TARGET_SECONDS + longest);
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      for (const suite of SUITES)
        assert.isAtMost(
          formalSuiteSeconds(suite),
          LONGEST_SLOT_SECONDS,
          suite.path
        );
    }).pipe(Effect.provide(NodeServices.layer)),
  TEST_TIMEOUT_MS
);

it.effect(
  "selects every break of a split family when its original, split, or helper file changes",
  () =>
    Effect.gen(function* () {
      const manifest = yield* loadSpecsManifest(
        path.join(REPO_ROOT, "specs.json")
      );
      assert.deepStrictEqual([...manifest.problems], []);
      const mbt = manifest.file.mbt ?? {};
      const suites = R.keys(mbt);
      const wrappers = Arr.flatMap(suites, (wrapper) =>
        Arr.filterMap(
          Arr.fromIterable(
            Str.matchAll(
              fs.readFileSync(path.join(REPO_ROOT, wrapper), "utf8"),
              /["'](\.{1,2}\/[^"'\n]+\.test\.ts)["']/gu
            )
          ),
          ([, specifier]) => {
            const original = path.posix.join(
              path.posix.dirname(wrapper),
              specifier ?? ""
            );
            return Arr.contains(suites, original)
              ? Result.succeed({ original, wrapper })
              : Result.failVoid;
          }
        )
      );
      const groupOf = (original: string): ReadonlyArray<string> => [
        original,
        ...Arr.map(
          Arr.filter(wrappers, (edge) => edge.original === original),
          (edge) => edge.wrapper
        ),
      ];
      const originals = Arr.dedupe(Arr.map(wrappers, (edge) => edge.original));
      const parts = Arr.filter(
        suites,
        (suite) => splitOriginal(suite) !== suite
      );
      assert.deepStrictEqual(
        wrappers,
        Arr.map(parts, (wrapper) => ({
          original: splitOriginal(wrapper),
          wrapper,
        }))
      );
      assert.deepStrictEqual(
        Arr.map(SUITES, ({ path: key, breaks }) => [key, breaks]),
        Arr.map(suites, (key) => [key, mbt[key]?.breaks.length])
      );
      const triples = (keys: ReadonlyArray<string>) =>
        Arr.flatMap(keys, (key) =>
          Arr.map(mbt[key]?.breaks ?? [], ({ file, find, replace }) =>
            JSON.stringify([file, find, replace])
          )
        );
      const identities = triples(suites);
      assert.strictEqual(new Set(identities).size, identities.length);
      const repo = {
        root: REPO_ROOT,
        tracked: [],
        file: manifest.file,
        manifestFiles: manifest.files,
        spockSpecs: [],
        decodeErrors: [],
      };

      const extracted = R.toEntries(EXTRACTED_SUITES);
      const extractedSuites: ReadonlyArray<string> = Arr.flatMap(
        extracted,
        ([original, family]) => [original, ...family.suites]
      );
      const families = [
        ...Arr.map(extracted, ([original, { suites: parts, ...family }]) => ({
          ...family,
          members: Arr.flatMap([original, ...parts], groupOf),
        })),
        ...Arr.map(
          Arr.filter(
            originals,
            (original) => !Arr.contains(extractedSuites, original)
          ),
          (original) => ({
            helper: undefined,
            members: groupOf(original),
          })
        ),
      ];
      const assigned = Arr.flatMap(families, ({ members }) => members);
      const expected = Arr.dedupe([...parts, ...originals, ...extractedSuites]);
      assert.deepStrictEqual(
        Arr.sort(assigned, Order.String),
        Arr.sort(expected, Order.String)
      );
      for (const { helper, members } of families) {
        assert.isAbove(members.length, 1);
        if (helper === undefined) continue;
        const importers = Arr.flatMap(
          Arr.filter(
            suites,
            (suite) =>
              path.posix.dirname(suite) === path.posix.dirname(helper) &&
              Str.includes(`"./${path.posix.basename(helper)}"`)(
                fs.readFileSync(path.join(REPO_ROOT, suite), "utf8")
              )
          ),
          groupOf
        );
        assert.isAbove(importers.length, 0, helper);
        for (const suite of importers) assert.include(members, suite, helper);
      }
      const edits = Arr.flatMap(families, (family) =>
        Arr.map(
          [
            ...family.members,
            ...(family.helper === undefined ? [] : [family.helper]),
          ],
          (file) => ({ ...family, file })
        )
      );

      const coverageVerdict = yield* exhaustive({
        axes: {
          edit: edits,
          extra: [undefined, ...SAFE_EXTRA_FILES, ...originals],
        },
        prop: ({ edit: { file, members }, extra }) =>
          Effect.sync(() => {
            const selection = selectFormalTargets(repo, {
              changed: extra === undefined ? [file] : [extra, file],
            });
            assert.isFalse(selection.all, file);
            assert.isFalse(selection.fallbackToAll, file);
            const selected = Arr.filter(members, (suite) =>
              Arr.contains(selection.mbt, suite)
            );
            assert.deepStrictEqual(selected, [...members], file);
            assert.deepStrictEqual(triples(selected), triples(members), file);
          }),
      });
      assert.strictEqual(
        coverageVerdict._tag,
        "Passed",
        JSON.stringify(coverageVerdict)
      );

      const omissions = Arr.flatMap(edits, ({ file, members }) =>
        Arr.map(
          Arr.filter(members, (suite) => suite !== file),
          (suite) => ({ file, members, suite })
        )
      );
      const omissionVerdict = yield* exhaustive({
        axes: {
          omission: omissions,
        },
        prop: ({ omission: { file, members, suite } }) =>
          Effect.sync(() => {
            const entry = mbt[suite];
            assert.isDefined(entry);
            const [head, ...tail] = Arr.filter(
              entry.covers,
              (covered) => covered !== file
            );
            assert.isDefined(head);
            const selection = selectFormalTargets(
              {
                ...repo,
                file: {
                  ...manifest.file,
                  mbt: {
                    ...mbt,
                    [suite]: { ...entry, covers: [head, ...tail] },
                  },
                },
              },
              { changed: [file] }
            );
            assert.deepStrictEqual(
              Arr.filter(members, (member) =>
                Arr.contains(selection.mbt, member)
              ),
              Arr.filter(members, (member) => member !== suite),
              `${suite} without ${file}`
            );
          }),
      });
      assert.strictEqual(
        omissionVerdict._tag,
        "Passed",
        JSON.stringify(omissionVerdict)
      );
    }).pipe(Effect.provide(NodeServices.layer)),
  TEST_TIMEOUT_MS
);

it.effect(
  "scopes specs.json, contract/*, core MBT, and dogfood soundly and fails closed on every unsafe input",
  () =>
    Effect.gen(function* () {
      const baseSpecs = JSON.stringify({
        critical: ["packages/core/src/index.ts"],
        specs: { "formal/a.spock": { covers: ["docs/a.md"] } },
        mbt: {
          "packages/core/src/a.mbt.test.ts": {
            covers: ["packages/core/src/a.ts"],
            breaks: [
              { file: "packages/core/src/a.ts", find: "1", replace: "2" },
            ],
          },
          "packages/core/src/b.mbt.test.ts": {
            covers: ["packages/core/src/b.ts"],
            breaks: [
              { file: "packages/core/src/b.ts", find: "x", replace: "y" },
            ],
          },
        },
      });
      const addedBreak = JSON.stringify({
        critical: ["packages/core/src/index.ts"],
        specs: { "formal/a.spock": { covers: ["docs/a.md"] } },
        mbt: {
          "packages/core/src/a.mbt.test.ts": {
            covers: ["packages/core/src/a.ts"],
            breaks: [
              {
                file: "packages/core/src/a.ts",
                find: "1",
                replace: "2",
                killedBy: "a",
              },
              { file: "packages/core/src/a.ts", find: "3", replace: "4" },
            ],
          },
          "packages/core/src/b.mbt.test.ts": {
            covers: ["packages/core/src/b.ts"],
            breaks: [
              { file: "packages/core/src/b.ts", find: "x", replace: "y" },
            ],
          },
        },
      });
      assert.deepStrictEqual(
        diffSpecsJson({ baseRaw: baseSpecs, headRaw: addedBreak }),
        {
          affectedSuites: ["packages/core/src/a.mbt.test.ts"],
        }
      );
      const addedSuite = JSON.stringify({
        critical: ["packages/core/src/index.ts"],
        specs: { "formal/a.spock": { covers: ["docs/a.md"] } },
        mbt: {
          "packages/core/src/a.mbt.test.ts": {
            covers: ["packages/core/src/a.ts"],
            breaks: [
              { file: "packages/core/src/a.ts", find: "1", replace: "2" },
            ],
          },
          "packages/core/src/b.mbt.test.ts": {
            covers: ["packages/core/src/b.ts"],
            breaks: [
              { file: "packages/core/src/b.ts", find: "x", replace: "y" },
            ],
          },
          "packages/core/src/c.mbt.test.ts": {
            covers: ["packages/core/src/c.ts"],
          },
        },
      });
      assert.deepStrictEqual(
        diffSpecsJson({ baseRaw: baseSpecs, headRaw: addedSuite }),
        {
          affectedSuites: ["packages/core/src/c.mbt.test.ts"],
        }
      );
      const unsafeSpecs = [
        baseSpecs,
        "{",
        JSON.stringify({ critical: ["other.ts"], specs: {}, mbt: {} }),
        Str.replace(
          '{"file":"packages/core/src/b.ts","find":"x","replace":"y"}',
          ""
        )(addedBreak),
        JSON.stringify({
          critical: ["packages/core/src/index.ts"],
          specs: { "formal/a.spock": { covers: ["docs/b.md"] } },
          mbt: {
            "packages/core/src/a.mbt.test.ts": {
              covers: ["packages/core/src/a.ts"],
              breaks: [
                { file: "packages/core/src/a.ts", find: "1", replace: "2" },
              ],
            },
            "packages/core/src/b.mbt.test.ts": {
              covers: ["packages/core/src/b.ts"],
              breaks: [
                { file: "packages/core/src/b.ts", find: "x", replace: "y" },
              ],
            },
          },
        }),
        JSON.stringify({
          critical: ["packages/core/src/index.ts"],
          specs: { "formal/a.spock": { covers: ["docs/a.md"] } },
          mbt: {
            "packages/core/src/a.mbt.test.ts": {
              covers: ["packages/core/src/a.ts"],
              breaks: [
                { file: "packages/core/src/a.ts", find: "1", replace: "2" },
              ],
            },
          },
        }),
      ];
      const badSpecsVerdict = yield* exhaustive({
        axes: { bad: unsafeSpecs },
        prop: ({ bad }) =>
          Effect.sync(() => {
            assert.isUndefined(
              diffSpecsJson({ baseRaw: baseSpecs, headRaw: bad }),
              bad
            );
          }),
      });
      assert.strictEqual(
        badSpecsVerdict._tag,
        "Passed",
        JSON.stringify(badSpecsVerdict)
      );

      const walk = (dir: string): Array<string> =>
        Arr.flatMap(
          fs.readdirSync(path.join(REPO_ROOT, dir), { withFileTypes: true }),
          (entry) => {
            const rel = `${dir}/${entry.name}`;
            if (entry.isDirectory())
              return entry.name === "node_modules" || entry.name === "dist"
                ? []
                : walk(rel);
            return [rel];
          }
        );
      const files = new Set<string>([
        "tsconfig.json",
        "specs.json",
        "package.json",
        "packages/core/package.json",
        "packages/cli/package.json",
        "packages/ops/package.json",
        ...Arr.flatMap(
          [
            "packages/core/src",
            "packages/cli/src",
            "packages/ops/src",
            "lean/proofseam",
          ],
          walk
        ),
      ]);
      const tree = {
        files,
        symlinks: new Set<string>(),
        read: (file: string) =>
          fs.readFileSync(path.join(REPO_ROOT, file), "utf8"),
      };
      const pkgSources = Arr.map(
        Arr.filter(
          [...files],
          (file) =>
            /\.[cm]?[jt]sx?$/u.test(file) &&
            /^packages\/(?:core|cli|ops)\/src\//u.test(file) &&
            !Str.startsWith("packages/ops/src/fixtures/")(file)
        ),
        (file) => [file, tree.read(file)] as const
      );
      const dependents = buildReverseImports({
        tree,
        modules: readProductionModules(pkgSources),
      });
      const coreCandidates = coreMbtFiles(tree);
      const leanModules = allLeanModules(tree);
      const triggers = loadSpecsTriggers(path.join(REPO_ROOT, "specs.json"));
      const ctx = { tree, dependents, coreCandidates, leanModules };

      const fullCore = packCoreShards({
        files: coreCandidates,
        maxShards: CORE_SHARD_COUNT,
      });
      assert.strictEqual(fullCore.length, CORE_SHARD_COUNT);
      assert.deepStrictEqual(
        Arr.sort(
          Arr.flatMap(fullCore, (s) => [...s.files]),
          Order.String
        ),
        [...coreCandidates]
      );
      const coreTimes = Arr.map(fullCore, (s) => s.seconds);
      const maxTime = Arr.reduce(coreTimes, 0, (a, b) => (b > a ? b : a));
      const minTime = Arr.reduce(coreTimes, maxTime, (a, b) => (b < a ? b : a));
      assert.isAtMost(maxTime - minTime, 15);

      const fullDog = packDogfoodShards({
        modules: leanModules,
        maxShards: DOGFOOD_SHARD_COUNT,
      });
      assert.strictEqual(fullDog.length, DOGFOOD_SHARD_COUNT);
      assert.strictEqual(Arr.filter(fullDog, (s) => s.extras).length, 1);
      const extrasShard = Option.getOrUndefined(
        Arr.findFirst(fullDog, (s) => s.extras)
      );
      assert.isDefined(extrasShard);
      assert.isFalse(
        Arr.some(
          extrasShard.modules,
          (m) =>
            m === "proofseam.tsconformance" ||
            m === "proofseam.kcheck.conformance"
        )
      );
      const full = buildSelectOutput({
        ids: ALL_SHARDS,
        fullFormal: true,
        changed: [],
        suites: SUITES,
        coreCandidates,
        leanModules,
      });
      assertFullFormalShards(full, "full matrix");
      assert.strictEqual(Arr.filter(full.matrix, (job) => job.lean).length, 1);
      assert.strictEqual(
        Arr.filter(full.matrix, (job) => job.core_mbt).length,
        CORE_SHARD_COUNT
      );
      assert.strictEqual(
        Arr.filter(full.matrix, (job) => job.dogfood).length,
        DOGFOOD_SHARD_COUNT
      );
      assert.strictEqual(
        Arr.filter(full.matrix, (job) => job.formal).length,
        25
      );
      assert.strictEqual(7 + full.matrix.length, 40);
      assert.strictEqual(MAX_FORMAL_SHARDS, 25);
      assert.strictEqual(MAX_CONCURRENT_JOBS, 40);
      const realizeFiles = ["packages/ops/src/kcheck-optimize-gate/realize.ts"];
      const realizeOut = outputOf(
        selectPlan({ files: realizeFiles, triggers }),
        realizeFiles
      );
      const realizeFormal = Arr.filter(realizeOut.matrix, (m) => m.formal);
      const realizeWork = Arr.reduce(
        Arr.filter(SUITES, (s) => s.inputs.has(realizeFiles[0] ?? "")),
        0,
        (sum, s) => sum + formalSuiteSeconds(s)
      );
      assert.strictEqual(
        realizeFormal.length,
        Math.min(
          MAX_FORMAL_SHARDS,
          Math.ceil(realizeWork / SCOPED_FORMAL_SHARD_TARGET_SECONDS)
        )
      );
      assert.isAtLeast(realizeFormal.length, 3);
      assert.isAtMost(realizeFormal.length, MAX_FORMAL_SHARDS);
      assert.isAtMost(7 + realizeOut.matrix.length, MAX_CONCURRENT_JOBS);
      assert.deepStrictEqual(
        Arr.sort(
          Arr.flatMap(fullDog, (s) => [...s.modules]),
          Order.String
        ),
        [...leanModules]
      );

      const dogfoodVerdict = yield* checkTape({
        seed: 0x222_d06f,
        runs: 64,
        gen: (t) => {
          const picked = Arr.filter(leanModules, () => t.int(0, 1) === 1);
          const withMints =
            t.int(0, 1) === 1
              ? [
                  ...picked,
                  "proofseam.tsconformance",
                  "proofseam.kcheck.conformance",
                ]
              : picked;
          return withMints;
        },
        prop: (mods) =>
          Effect.sync(() => {
            const shards = packDogfoodShards({
              modules: mods,
              maxShards: DOGFOOD_SHARD_COUNT,
              includeExtras: true,
            });
            assert.strictEqual(Arr.filter(shards, (s) => s.extras).length, 1);
            const hasMint = (s: { readonly modules: ReadonlyArray<string> }) =>
              Arr.some(
                s.modules,
                (m) =>
                  m === "proofseam.tsconformance" ||
                  m === "proofseam.kcheck.conformance"
              );
            const mintPenalty = (s: {
              readonly modules: ReadonlyArray<string>;
            }): number => (hasMint(s) ? 30 : 0);
            const extrasBin = Option.getOrUndefined(
              Arr.findFirst(shards, (s) => s.extras)
            );
            assert.isDefined(extrasBin);
            const extrasBase = extrasBin.seconds - 30;
            for (const s of shards) {
              if (s === extrasBin) continue;
              assert.isAtMost(
                extrasBase + mintPenalty(extrasBin),
                s.seconds + mintPenalty(s)
              );
            }
          }),
      });
      assert.strictEqual(
        dogfoodVerdict._tag,
        "Passed",
        JSON.stringify(dogfoodVerdict)
      );

      assert.deepStrictEqual(
        leanReverseClosure({
          tree,
          changedLean: ["lean/proofseam/anchor.lean"],
        }),
        ["proofseam.anchor"]
      );
      assert.isUndefined(
        leanReverseClosure({
          tree,
          changedLean: ["lean/proofseam.lean"],
        })
      );
      assert.isUndefined(
        leanReverseClosure({
          tree,
          changedLean: ["lean/proofseam/nonexistent.lean"],
        })
      );

      const specsPlan = selectPlan({
        files: ["specs.json"],
        triggers,
        context: {
          ...ctx,
          specsAffected: [
            "packages/core/src/contract/solana-tx-envelope.mbt.test.ts",
          ],
        },
      });
      assert.deepStrictEqual([...specsPlan.ids], ["formal"]);
      assert.isFalse(specsPlan.fullFormal);
      assert.deepStrictEqual(specsPlan.formalTargets, [
        "packages/core/src/contract/solana-tx-envelope.mbt.test.ts",
      ]);
      const specsOut = buildSelectOutput({
        ...specsPlan,
        suites: SUITES,
        changed: ["specs.json"],
        coreCandidates,
        leanModules,
      });
      assert.strictEqual(specsOut.matrix.length, 1);
      assert.strictEqual(specsOut.matrix[0]?.formal_scoped, true);
      assert.strictEqual(
        specsOut.matrix[0]?.formal_targets,
        "packages/core/src/contract/solana-tx-envelope.mbt.test.ts"
      );

      const contractIndexPlan = selectPlan({
        files: ["packages/core/src/contract/index.ts"],
        triggers,
        context: ctx,
      });
      assert.deepStrictEqual([...contractIndexPlan.ids], [...ALL_SHARDS]);
      assert.isTrue(contractIndexPlan.fullFormal);

      const auditLeaf = selectPlan({
        files: ["packages/core/src/contract/solana-tx-envelope.ts"],
        triggers,
        context: ctx,
      });
      assert.isFalse(auditLeaf.fullFormal);
      assert.notInclude(auditLeaf.ids, "rust");
      assert.include(auditLeaf.ids, "lean");
      const narrowLeaf = selectPlan({
        files: ["packages/core/src/contract/solana-tx-envelope.mbt.test.ts"],
        triggers,
        context: ctx,
      });
      assert.isFalse(narrowLeaf.fullFormal);
      assert.notInclude(narrowLeaf.ids, "rust");
      assert.notInclude(narrowLeaf.ids, "lean");

      const auditPath =
        "packages/core/src/realize/strict-lean-audit.mbt.test.ts";
      const auditSuite = Option.getOrUndefined(
        Arr.findFirst(SUITES, (suite) => suite.path === auditPath)
      );
      assert.isDefined(auditSuite);
      assert.isTrue(auditSuite.inputs.has(auditPath));
      for (const target of auditSuite.inputs) {
        for (const source of [
          "packages/core/src/contract/input.ts",
          "packages/core/src/realize/input.ts",
        ]) {
          const middle = "packages/core/src/realize/helper.ts";
          const edges = new Map([
            [source, new Set([middle])],
            [middle, new Set([target])],
          ]);
          const plan = selectPlan({
            files: [source],
            triggers,
            context: { ...ctx, dependents: edges },
          });
          assert.include(plan.ids, "lean", target);
          assert.include(plan.ids, "packages", target);
          assert.isFalse(plan.fullFormal);
        }
      }
      const opsTestPlan = selectPlan({
        files: ["packages/ops/src/select-shards.mbt.test.ts"],
        triggers,
        context: ctx,
      });
      assert.deepStrictEqual(opsTestPlan.coreFiles, []);
      assert.deepStrictEqual(opsTestPlan.dogfoodModules, []);

      const arenaPlan = selectPlan({
        files: [
          "packages/ops/src/arena-kcheck.ts",
          "packages/ops/src/arena-kcheck.mbt.test.ts",
        ],
        triggers,
        context: ctx,
      });
      assert.deepStrictEqual([...arenaPlan.ids], ["packages", "core-mbt"]);
      assert.isFalse(arenaPlan.fullFormal);
      assert.deepStrictEqual(arenaPlan.coreFiles, []);
      assert.deepStrictEqual(arenaPlan.dogfoodModules, []);
      const arenaOut = buildSelectOutput({
        ...arenaPlan,
        suites: SUITES,
        changed: ["packages/ops/src/arena-kcheck.ts"],
        coreCandidates,
        leanModules,
      });
      assert.deepStrictEqual([...arenaOut.matrix], []);
      assert.isFalse(arenaOut.has_shards);
      assert.isTrue(arenaOut.packages);
      assert.isFalse(arenaOut.rust);

      const kcheckBenchPlan = selectPlan({
        files: ["packages/ops/src/kcheck-bench.ts"],
        triggers,
        context: ctx,
      });
      assert.deepStrictEqual([...kcheckBenchPlan.ids], ["formal", "packages"]);
      assert.isFalse(kcheckBenchPlan.fullFormal);
      assert.isUndefined(kcheckBenchPlan.coreFiles);
      assert.deepStrictEqual(kcheckBenchPlan.dogfoodModules, []);
      const bugReplayPlan = selectPlan({
        files: ["packages/ops/src/bug-replay.ts"],
        triggers,
        context: ctx,
      });
      assert.deepStrictEqual([...bugReplayPlan.ids], ["formal", "packages"]);
      assert.isFalse(bugReplayPlan.fullFormal);
      assert.isUndefined(bugReplayPlan.coreFiles);
      assert.deepStrictEqual(bugReplayPlan.dogfoodModules, []);
      const bugReplayManifestPlan = selectPlan({
        files: ["packages/ops/src/bug-replay.manifest.json"],
        triggers,
        context: ctx,
      });
      assert.deepStrictEqual(
        [...bugReplayManifestPlan.ids],
        ["formal", "packages"]
      );
      assert.isFalse(bugReplayManifestPlan.fullFormal);
      assert.isUndefined(bugReplayManifestPlan.coreFiles);
      assert.deepStrictEqual(bugReplayManifestPlan.dogfoodModules, []);

      const manifest = yield* loadSpecsManifest(
        path.join(REPO_ROOT, "specs.json")
      );
      const specsRepo = {
        root: REPO_ROOT,
        tracked: [],
        file: manifest.file,
        manifestFiles: manifest.files,
        spockSpecs: [],
        decodeErrors: [],
      };
      const mixedLevelFiles = [
        "packages/ops/src/arena-kcheck.ts",
        "rust/proofseam-kcheck-core/src/level.rs",
        "specs.json",
      ];
      const deploySuite = "apps/web/src/deploy-preflight.mbt.test.ts";
      const mixedLevelPlan = selectPlan({
        files: mixedLevelFiles,
        triggers,
        context: {
          ...ctx,
          specsAffected: [deploySuite],
        },
      });
      assert.deepStrictEqual([...mixedLevelPlan.ids], [...ALL_SHARDS]);
      assert.isFalse(mixedLevelPlan.fullFormal);
      assert.deepStrictEqual(mixedLevelPlan.formalTargets, [
        deploySuite,
        replaySuite,
        "rust/proofseam-kcheck-core/src/level.rs",
      ]);
      const expectedLevelSuites = Arr.sort(
        Arr.map(
          Arr.filter(
            SUITES,
            (s) =>
              s.path === deploySuite ||
              s.path === replaySuite ||
              s.inputs.has("rust/proofseam-kcheck-core/src/level.rs")
          ),
          (s) => s.path
        ),
        Order.String
      );
      assert.strictEqual(expectedLevelSuites.length, 19);
      const assertFormalMatrixCovers = (
        plan: SelectPlan,
        changedFiles: ReadonlyArray<string>,
        expectedSuites: ReadonlyArray<string>,
        label: string
      ) => {
        const out = buildSelectOutput({
          ...plan,
          suites: SUITES,
          changed: changedFiles,
          coreCandidates,
          leanModules,
        });
        const formalEntries = Arr.filter(out.matrix, (entry) => entry.formal);
        assert.isAbove(formalEntries.length, 0, label);
        const orderedAll = Arr.sort(
          SUITES,
          Order.combine(
            Order.mapInput(
              Order.flip(Order.Number),
              (s: FormalSuite) => s.breaks
            ),
            Order.mapInput(Order.String, (s: FormalSuite) => s.path)
          )
        );
        const first = formalEntries[0];
        assert.isDefined(first, label);
        if (first.formal_scoped === true) {
          const targetArg = first.formal_targets ?? "";
          assert.isTrue(Str.isNonEmpty(targetArg), label);
          const targetList = Str.split(" ")(targetArg);
          const runnerSelected = selectFormalTargets(specsRepo, {
            changed: targetList,
          });
          assert.isFalse(runnerSelected.all, label);
          assert.isFalse(runnerSelected.fallbackToAll, label);
          const pool = Arr.filter(orderedAll, (s) =>
            Arr.contains(runnerSelected.mbt, s.path)
          );
          const covered = Arr.flatMap(formalEntries, (entry) => {
            assert.strictEqual(entry.formal_scoped, true, label);
            assert.strictEqual(entry.formal_targets, targetArg, label);
            assert.strictEqual(entry.formal_total, pool.length, label);
            return Arr.map(
              Str.split(" ")(entry.formal_slots ?? ""),
              (slot) => pool[Number(slot) - 1]?.path ?? slot
            );
          });
          assert.strictEqual(covered.length, pool.length, label);
          const coveredSorted = Arr.sort(covered, Order.String);
          for (const suite of expectedSuites)
            assert.include(coveredSorted, suite, label);
        } else {
          const covered = Arr.flatMap(formalEntries, (entry) => {
            assert.strictEqual(entry.formal_scoped, false, label);
            assert.isUndefined(entry.formal_targets, label);
            assert.strictEqual(entry.formal_total, orderedAll.length, label);
            return Arr.map(
              Str.split(" ")(entry.formal_slots ?? ""),
              (slot) => orderedAll[Number(slot) - 1]?.path ?? slot
            );
          });
          assert.strictEqual(covered.length, orderedAll.length, label);
          assert.deepStrictEqual(
            Arr.sort(covered, Order.String),
            Arr.sort(
              Arr.map(orderedAll, (s) => s.path),
              Order.String
            ),
            label
          );
        }
      };
      assertFormalMatrixCovers(
        mixedLevelPlan,
        mixedLevelFiles,
        expectedLevelSuites,
        "mixed arena-kcheck + level.rs + specs.json"
      );
      const mixedLevelDirectOut = buildSelectOutput({
        ...specsPlan,
        suites: SUITES,
        changed: mixedLevelFiles,
        coreCandidates,
        leanModules,
      });
      const mixedLevelDirectEntries = Arr.filter(
        mixedLevelDirectOut.matrix,
        (entry) => entry.formal
      );
      assert.isAbove(mixedLevelDirectEntries.length, 0);
      assert.strictEqual(
        mixedLevelDirectEntries[0]?.formal_targets,
        "packages/core/src/contract/solana-tx-envelope.mbt.test.ts rust/proofseam-kcheck-core/src/level.rs"
      );
      assertFormalMatrixCovers(
        specsPlan,
        mixedLevelFiles,
        Arr.sort(
          Arr.map(
            Arr.filter(
              SUITES,
              (s) =>
                s.path ===
                  "packages/core/src/contract/solana-tx-envelope.mbt.test.ts" ||
                s.inputs.has("rust/proofseam-kcheck-core/src/level.rs")
            ),
            (s) => s.path
          ),
          Order.String
        ),
        "buildSelectOutput direct union with changed"
      );

      const mixedCoreTsFiles = [
        "specs.json",
        "packages/core/src/contract/solana-tx-envelope.ts",
      ];
      const mixedCoreTsPlan = selectPlan({
        files: mixedCoreTsFiles,
        triggers,
        context: {
          ...ctx,
          specsAffected: [deploySuite],
        },
      });
      assert.include(mixedCoreTsPlan.ids, "formal");
      assert.include(mixedCoreTsPlan.ids, "packages");
      assert.isFalse(mixedCoreTsPlan.fullFormal);
      assert.include(mixedCoreTsPlan.formalTargets ?? [], deploySuite);
      assert.include(
        mixedCoreTsPlan.formalTargets ?? [],
        "packages/core/src/contract/solana-tx-envelope.ts"
      );
      const reverseOnlyCoreTsSuite =
        "packages/core/src/verifier/lean-ts-conformance.mbt.test.ts";
      const directOnlyCoreTsSelected = selectFormalTargets(specsRepo, {
        changed: [
          deploySuite,
          "packages/core/src/contract/solana-tx-envelope.ts",
        ],
      });
      assert.isFalse(directOnlyCoreTsSelected.all);
      assert.isFalse(directOnlyCoreTsSelected.fallbackToAll);
      assert.notInclude(directOnlyCoreTsSelected.mbt, reverseOnlyCoreTsSuite);
      const expectedDirectCoreTsSuites = Arr.sort(
        Arr.map(
          Arr.filter(
            SUITES,
            (s) =>
              s.path === deploySuite ||
              s.inputs.has("packages/core/src/contract/solana-tx-envelope.ts")
          ),
          (s) => s.path
        ),
        Order.String
      );
      assert.deepStrictEqual(
        Arr.sort([...directOnlyCoreTsSelected.mbt], Order.String),
        expectedDirectCoreTsSuites
      );
      assert.isAbove(expectedDirectCoreTsSuites.length, 1);
      const coreTsReached = new Set<string>([
        "packages/core/src/contract/solana-tx-envelope.ts",
      ]);
      for (const current of coreTsReached) {
        const nextDeps = dependents.get(current);
        if (nextDeps === undefined) continue;
        for (const dep of nextDeps) coreTsReached.add(dep);
      }
      const expectedCoreTsTargets = Arr.sort(
        Arr.dedupe([
          deploySuite,
          "packages/core/src/contract/solana-tx-envelope.ts",
          ...Arr.filter(
            [...coreTsReached],
            (dep) =>
              dep !== "packages/core/src/contract/index.ts" &&
              dep !== "packages/core/src/index.ts" &&
              dep !== "packages/core/src/mem.ts" &&
              triggers.has(dep)
          ),
        ]),
        Order.String
      );
      const expectedCoreTsSelected = selectFormalTargets(specsRepo, {
        changed: expectedCoreTsTargets,
      });
      assert.isFalse(expectedCoreTsSelected.all);
      assert.isFalse(expectedCoreTsSelected.fallbackToAll);
      const expectedCoreTsSuites = Arr.sort(
        [...expectedCoreTsSelected.mbt],
        Order.String
      );
      assert.include(expectedCoreTsSuites, reverseOnlyCoreTsSuite);
      assert.isAbove(
        expectedCoreTsSuites.length,
        expectedDirectCoreTsSuites.length
      );
      assertFormalMatrixCovers(
        mixedCoreTsPlan,
        mixedCoreTsFiles,
        expectedCoreTsSuites,
        "mixed specs.json + core contract ts"
      );
      const mixedCoreTsOut = buildSelectOutput({
        ...mixedCoreTsPlan,
        suites: SUITES,
        changed: mixedCoreTsFiles,
        coreCandidates,
        leanModules,
      });
      const mixedCoreTsFormalEntries = Arr.filter(
        mixedCoreTsOut.matrix,
        (entry) => entry.formal
      );
      assert.isAbove(mixedCoreTsFormalEntries.length, 0);
      const mixedCoreTsTargetArg =
        mixedCoreTsFormalEntries[0]?.formal_targets ?? "";
      assert.isTrue(Str.isNonEmpty(mixedCoreTsTargetArg));
      const mixedCoreTsSelected = selectFormalTargets(specsRepo, {
        changed: Str.split(" ")(mixedCoreTsTargetArg),
      });
      assert.isFalse(mixedCoreTsSelected.all);
      assert.isFalse(mixedCoreTsSelected.fallbackToAll);
      assert.include(mixedCoreTsSelected.mbt, reverseOnlyCoreTsSuite);
      assert.deepStrictEqual(
        Arr.sort([...mixedCoreTsSelected.mbt], Order.String),
        expectedCoreTsSuites
      );
      assert.strictEqual(
        mixedCoreTsFormalEntries[0]?.formal_total,
        expectedCoreTsSuites.length
      );
      assert.strictEqual(
        Arr.flatMap(mixedCoreTsFormalEntries, (entry) =>
          Str.split(" ")(entry.formal_slots ?? "")
        ).length,
        expectedCoreTsSuites.length
      );

      const mixedClosureSuites = [
        {
          path: deploySuite,
          breaks: 1,
          inputs: new Set([deploySuite]),
          closure: new Set([
            deploySuite,
            "packages/core/src/contract/helper-only.ts",
          ]),
        },
        ...Arr.filter(
          loadFormalSuites(path.join(REPO_ROOT, "specs.json")),
          (s) => s.path !== deploySuite
        ),
      ];
      const mixedClosureFallbackOut = buildSelectOutput({
        ids: ["formal"],
        fullFormal: false,
        formalTargets: ["packages/core/src/contract/helper-only.ts"],
        suites: mixedClosureSuites,
        changed: ["specs.json", "packages/core/src/contract/helper-only.ts"],
        coreCandidates,
        leanModules,
      });
      const fallbackEntries = Arr.filter(
        mixedClosureFallbackOut.matrix,
        (entry) => entry.formal
      );
      assert.isAbove(fallbackEntries.length, 0);
      assert.strictEqual(fallbackEntries[0]?.formal_scoped, false);
      assert.isUndefined(fallbackEntries[0]?.formal_targets);
      assert.strictEqual(
        fallbackEntries[0]?.formal_total,
        mixedClosureSuites.length
      );
      assert.strictEqual(
        Arr.flatMap(fallbackEntries, (entry) =>
          Str.split(" ")(entry.formal_slots ?? "")
        ).length,
        mixedClosureSuites.length
      );

      for (const input of [
        "rust/proofseam-kcheck-core/src/nbe/value.rs",
        "rust/proofseam-kcheck-core/src/nbe/infer.rs",
        "rust/proofseam-kcheck-core/src/nbe/model/text.tape",
        "rust/.cargo/config.toml",
      ]) {
        const plan = selectPlan({ files: [input], triggers, context: ctx });
        assert.include(plan.coreFiles ?? [], replaySuite, input);
        assertFormalMatrixCovers(plan, [input], [replaySuite], input);
      }
      const kcheckCorePlan = selectPlan({
        files: ["rust/proofseam-kcheck-core/src/nbe/natural.rs"],
        triggers,
        context: ctx,
      });
      assert.deepStrictEqual(
        [...kcheckCorePlan.ids],
        ["formal", "lean", "rust", "core-mbt"]
      );
      assert.deepStrictEqual(kcheckCorePlan.coreFiles, [
        replaySuite,
        "packages/ops/src/kcheck-realize.mbt.test.ts",
      ]);
      const expectedKcheckMods = Arr.sort(
        Arr.filter(leanModules, Str.startsWith("proofseam.kcheck.")),
        Order.String
      );
      assert.isAbove(expectedKcheckMods.length, 0);
      assert.deepStrictEqual(kcheckCorePlan.dogfoodModules, expectedKcheckMods);
      const kcheckCoreOut = buildSelectOutput({
        ...kcheckCorePlan,
        suites: SUITES,
        changed: ["rust/proofseam-kcheck-core/src/nbe/natural.rs"],
        coreCandidates,
        leanModules,
      });
      const kcheckDogfoodEntries = Arr.filter(
        kcheckCoreOut.matrix,
        (entry) => entry.dogfood
      );
      assert.isAbove(kcheckDogfoodEntries.length, 0);
      assert.isTrue(
        Arr.every(
          kcheckDogfoodEntries,
          (entry) => entry.dogfood_extras === false
        )
      );
      const emittedKcheckMods = Arr.flatMap(kcheckDogfoodEntries, (entry) =>
        entry.dogfood_modules === undefined || entry.dogfood_modules === ""
          ? []
          : Str.split(",")(entry.dogfood_modules)
      );
      assert.strictEqual(emittedKcheckMods.length, expectedKcheckMods.length);
      assert.deepStrictEqual(
        Arr.sort(emittedKcheckMods, Order.String),
        expectedKcheckMods
      );
      const kcheckCoreFallback = selectPlan({
        files: ["rust/proofseam-kcheck-core/src/nbe/natural.rs"],
        triggers,
        context: {
          ...ctx,
          coreCandidates: Arr.filter(
            coreCandidates,
            (file) => file !== "packages/ops/src/kcheck-realize.mbt.test.ts"
          ),
        },
      });
      assert.isUndefined(kcheckCoreFallback.coreFiles);

      const tcbPlusRustFiles = [
        "packages/ops/src/tcb-manifest-guard/tcb.manifest.json",
        "rust/proofseam-kcheck-core/src/nbe/natural.rs",
      ];
      const tcbPlusRustPlan = selectPlan({
        files: tcbPlusRustFiles,
        triggers,
        context: ctx,
      });
      assert.deepStrictEqual([...tcbPlusRustPlan.ids], [...ALL_SHARDS]);
      assert.isFalse(tcbPlusRustPlan.fullFormal);
      assert.deepStrictEqual(tcbPlusRustPlan.coreFiles, [
        replaySuite,
        "packages/ops/src/kcheck-realize.mbt.test.ts",
      ]);
      assert.deepStrictEqual(
        tcbPlusRustPlan.dogfoodModules,
        expectedKcheckMods
      );
      const tcbPlusRustOut = buildSelectOutput({
        ...tcbPlusRustPlan,
        suites: SUITES,
        changed: tcbPlusRustFiles,
        coreCandidates,
        leanModules,
      });
      assertScopedFormalShards(
        tcbPlusRustOut,
        tcbPlusRustFiles,
        "tcb.manifest.json + rust/proofseam-kcheck-core/*"
      );

      const tcbCheckPlan = selectPlan({
        files: ["packages/ops/src/tcb-manifest-guard/check.ts"],
        triggers,
        context: ctx,
      });
      assert.deepStrictEqual([...tcbCheckPlan.ids], ["formal", "packages"]);
      assert.isFalse(tcbCheckPlan.fullFormal);
      assert.isUndefined(tcbCheckPlan.coreFiles);
      assert.deepStrictEqual(tcbCheckPlan.dogfoodModules, []);
      const syntheticDeps = new Map(dependents);
      syntheticDeps.set(
        "packages/ops/src/tcb-manifest-guard/check.ts",
        new Set([
          ...(dependents.get("packages/ops/src/tcb-manifest-guard/check.ts") ??
            []),
          "packages/ops/src/step-limit.mbt.test.ts",
        ])
      );
      const tcbImportedByCore = selectPlan({
        files: ["packages/ops/src/tcb-manifest-guard/check.ts"],
        triggers,
        context: { ...ctx, dependents: syntheticDeps },
      });
      assert.deepStrictEqual(
        [...tcbImportedByCore.ids],
        ["formal", "packages", "core-mbt"]
      );
      assert.isFalse(tcbImportedByCore.fullFormal);
      assert.deepStrictEqual(tcbImportedByCore.coreFiles, [
        "packages/ops/src/step-limit.mbt.test.ts",
      ]);
      assert.deepStrictEqual(tcbImportedByCore.dogfoodModules, []);

      const driverCatchCases = [
        [
          "packages/ops/src/driver-catch-guard.ts",
          ["packages/ops/src/driver-catch-guard.mbt.test.ts"],
        ],
        [
          "packages/ops/src/driver-catch-guard/source.ts",
          ["packages/ops/src/driver-catch-guard.mbt.test.ts"],
        ],
        [
          "packages/ops/src/driver-catch-guard/scan.ts",
          [
            "packages/ops/src/driver-catch-guard.mbt.test.ts",
            "packages/ops/src/driver-keywords.mbt.test.ts",
          ],
        ],
      ] as const;
      for (const [file, wantCore] of driverCatchCases) {
        const plan = selectPlan({ files: [file], triggers, context: ctx });
        assert.deepStrictEqual([...plan.ids], ["formal", "core-mbt"], file);
        assert.isFalse(plan.fullFormal, file);
        assert.deepStrictEqual(plan.coreFiles, [...wantCore], file);
        assert.deepStrictEqual(plan.dogfoodModules, [], file);
      }
      const driverCatchFallback = selectPlan({
        files: ["packages/ops/src/driver-catch-guard.ts"],
        triggers,
        context: {
          ...ctx,
          coreCandidates: Arr.filter(
            coreCandidates,
            (file) => file !== "packages/ops/src/driver-catch-guard.mbt.test.ts"
          ),
        },
      });
      assert.isUndefined(driverCatchFallback.coreFiles);

      const kcheckGateFiles = [
        ["packages/ops/src/kcheck-self-check.ts", false],
        ["packages/ops/src/kcheck-optimize-gate/boundaries.ts", true],
        ["packages/ops/src/kcheck-optimize-gate/llbc.ts", true],
        ["packages/ops/src/kcheck-optimize-gate/realize.ts", true],
      ] as const;
      for (const [file, hasFormal] of kcheckGateFiles) {
        const plan = selectPlan({ files: [file], triggers, context: ctx });
        assert.deepStrictEqual(
          [...plan.ids],
          hasFormal
            ? ["formal", "lean", "packages", "core-mbt"]
            : ["lean", "packages", "core-mbt"],
          file
        );
        assert.isFalse(plan.fullFormal, file);
        assert.deepStrictEqual(
          plan.coreFiles,
          ["packages/ops/src/kcheck-realize.mbt.test.ts"],
          file
        );
        assert.deepStrictEqual(plan.dogfoodModules, [], file);
      }
      const kcheckSelfCheckFallback = selectPlan({
        files: ["packages/ops/src/kcheck-self-check.ts"],
        triggers,
        context: {
          ...ctx,
          coreCandidates: Arr.filter(
            coreCandidates,
            (file) => file !== "packages/ops/src/kcheck-realize.mbt.test.ts"
          ),
        },
      });
      assert.isUndefined(kcheckSelfCheckFallback.coreFiles);

      for (const file of [
        "packages/ops/src/workflow-lock.ts",
        "packages/ops/src/workflow-observer.ts",
      ]) {
        const plan = selectPlan({ files: [file], triggers, context: ctx });
        assert.deepStrictEqual(
          [...plan.ids],
          ["formal", "packages", "core-mbt"],
          file
        );
        assert.isFalse(plan.fullFormal, file);
        assert.deepStrictEqual(plan.coreFiles, [], file);
        assert.deepStrictEqual(plan.dogfoodModules, [], file);
      }

      const opsFiles = Arr.filter(
        [...files],
        (file) =>
          Str.startsWith("packages/ops/src/")(file) &&
          file !== "packages/ops/src/select-shards.ts"
      );
      assert.isAbove(opsFiles.length, 0);
      for (const opsFile of opsFiles) {
        const plan = selectPlan({ files: [opsFile], triggers, context: ctx });
        assert.isFalse(plan.fullFormal, opsFile);
      }

      assert.isTrue(
        Result.isSuccess(
          parseDogfoodArgs([
            "--modules",
            "proofseam.anchor,proofseam.merkle",
            "--skip-extras",
          ])
        )
      );
      assert.isTrue(Result.isSuccess(parseDogfoodArgs([])));
      const badArgsVerdict = yield* exhaustive({
        axes: {
          badArgs: [
            ["--bogus"],
            ["--update-statements"],
            ["--modules"],
            ["--modules", ""],
            ["--modules", "other.mod"],
            ["--modules", "proofseam.anchor,proofseam.anchor"],
            ["--modules", "proofseam.anchor", "--modules", "proofseam.merkle"],
          ],
        },
        prop: ({ badArgs }) =>
          Effect.sync(() => {
            assert.isTrue(
              Result.isFailure(parseDogfoodArgs(badArgs)),
              Arr.join(badArgs, " ")
            );
          }),
      });
      assert.strictEqual(
        badArgsVerdict._tag,
        "Passed",
        JSON.stringify(badArgsVerdict)
      );
    }).pipe(Effect.provide(NodeServices.layer)),
  TEST_TIMEOUT_MS
);

it.effect(
  "selects required projects for affected Spock twins across scoped changes",
  () =>
    Effect.gen(function* () {
      const model = "formal/check.spock";
      const target = "packages/core/src/contract/twin.test.ts";
      const covered = "packages/core/src/contract/source.ts";
      const helper = "packages/core/src/contract/helper.ts";
      const unrelated = "packages/core/src/contract/other.ts";
      const twinInputs = twinInputsOf({
        specs: {
          [model]: {
            covers: [covered],
            twinTestRef: { path: target, test: "named" },
          },
        },
      });
      const verdict = yield* exhaustive({
        axes: {
          file: [target, covered, helper, model, unrelated],
          manifest: [false, true],
        },
        prop: ({ file, manifest }) =>
          Effect.sync(() => {
            const plan = selectPlan({
              files: [manifest ? "specs.json" : file],
              triggers: twinInputs,
              context: {
                twinInputs,
                dependents: new Map([[helper, new Set([target])]]),
                specsAffected: [file],
              },
            });
            if (file === unrelated) assert.isFalse(plan.fullFormal);
            else assert.deepStrictEqual(plan.ids, ALL_SHARDS);
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    })
);
