import { execFileSync } from "node:child_process";
import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";

import * as NodeServices from "@effect/platform-node/NodeServices";
import { assert, it } from "@effect/vitest";
import { loadSpecsManifest, selectFormalTargets } from "@milkenjoyer/formal";
import { checkTape, exhaustive } from "@milkenjoyer/formal/mbt";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as R from "effect/Record";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import {
  ALL_SHARDS,
  CORE_SHARD_SPECS,
  DOGFOOD_SHARD_SPECS,
  FORMAL_SHARD_COUNT,
  FORMAL_SHARD_SPECS,
  buildSelectOutput,
  isUnsafePath,
  loadSpecsTriggers,
  parseSpecsTriggers,
  selectPlan,
  selectShards,
} from "../../../../.github/scripts/select-shards.ts";

const REPO_ROOT = path.resolve(import.meta.dirname, "../../../..");
const EMPTY_TRIGGERS = new Set<string>();
const EXPECTED_FORMAL_SHARDS = [
  "1/11",
  "2/11",
  "3/11",
  "4/11",
  "5/11",
  "6/11",
  "7/11",
  "8/11",
  "9/11",
  "10/11",
  "11/11",
] as const;
const TEST_TIMEOUT_MS = 60_000;
const SPLIT_SUITES = {
  "packages/core/test/verifier/kcheck-realize-mbt.test.ts": {
    suites: 6,
    breaks: 88,
  },
  "packages/core/test/verifier/assay-universality-mbt.test.ts": {
    suites: 3,
    breaks: 12,
  },
  "packages/core/test/verifier/vacuity-premise-mbt.test.ts": {
    suites: 3,
    breaks: 11,
  },
  "packages/core/test/verifier/axiom-closure-mbt.test.ts": {
    suites: 2,
    breaks: 7,
  },
  "packages/core/test/verifier/kcheck-conformance-mutants.test.ts": {
    suites: 2,
    breaks: 10,
  },
  "packages/core/test/verifier/olean-extension-mbt.test.ts": {
    suites: 2,
    breaks: 22,
  },
  "packages/cli/test/check-assay-integration-mbt.test.ts": {
    suites: 2,
    breaks: 3,
  },
  "packages/core/test/verifier/kcheck-rules-mutants.test.ts": {
    suites: 3,
    breaks: 17,
  },
};
const VERIFIER_TESTS = "packages/core/test/verifier";
const PARTITIONED_SUITES = [
  {
    breaks: 24,
    harness: [`${VERIFIER_TESTS}/assay-harness.ts`],
    suites: [
      `${VERIFIER_TESTS}/assay-emitter-integration-mbt.test.ts`,
      `${VERIFIER_TESTS}/assay-metadata-mbt.test.ts`,
      `${VERIFIER_TESTS}/assay-output-mbt.test.ts`,
      `${VERIFIER_TESTS}/assay-refusal-mbt.test.ts`,
      `${VERIFIER_TESTS}/assay-universality-2-mbt.test.ts`,
      `${VERIFIER_TESTS}/assay-universality-3-mbt.test.ts`,
      `${VERIFIER_TESTS}/assay-universality-mbt.test.ts`,
    ],
  },
  {
    breaks: 5,
    harness: [
      "packages/core/test/fail-fast.ts",
      `${VERIFIER_TESTS}/olean-harness.ts`,
      `${VERIFIER_TESTS}/olean-reuse-harness.ts`,
    ],
    suites: [
      `${VERIFIER_TESTS}/olean-reuse-refusal.mbt.test.ts`,
      `${VERIFIER_TESTS}/olean-reuse.mbt.test.ts`,
    ],
  },
  {
    breaks: 2,
    harness: [
      "packages/core/test/fail-fast.ts",
      `${VERIFIER_TESTS}/olean-harness.ts`,
    ],
    suites: [
      `${VERIFIER_TESTS}/olean-pins.mbt.test.ts`,
      `${VERIFIER_TESTS}/olean-roots.mbt.test.ts`,
    ],
  },
  {
    breaks: 4,
    harness: [],
    suites: [
      "packages/cli/test/check-assay-integration-2-mbt.test.ts",
      "packages/cli/test/check-assay-integration-mbt.test.ts",
      "packages/cli/test/verify-assay-integration-mbt.test.ts",
    ],
  },
] as const;
const UNROUTED_PATHS: ReadonlyArray<string> = [
  "packages/core/src/bun-runtime.ts",
  "scripts/unknown.ts",
];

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
  ".github/scripts/select-shards.ts",
  "packages/core/src/index.ts",
  "packages/core/src/mem.ts",
  ".semguard/rules/layer-isolation.dl",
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
] as const;

const EXACT_ROUTES = [
  ["rust/proofseam-core/src/lib.rs", ["lean", "rust", "packages", "core-mbt"]],
  ["rust/proofseam-core/src/sdf.rs", ["lean", "rust", "packages", "core-mbt"]],
  ["rust/proofseam-core/tests/basic.rs", ["lean", "rust", "packages"]],
  ["rust/proofseam-kcheck/src/main.rs", ["lean", "rust", "core-mbt"]],
  ["rust/proofseam-kcheck-core/src/lib.rs", ["lean", "rust", "core-mbt"]],
  ["rust/proofseam-kcheck/tests/suite.rs", ["rust"]],
  ["rust/proofseam-kcheck/tests/conformance.jsonl", ["lean", "rust"]],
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
  ["examples/quickstart/run.ts", ["core-mbt"]],
  ["README.md", []],
  ["packages/core/scripts/lean-check.ts", ["lean"]],
  ["packages/core/test/realize/sdf-equiv.test.ts", ["lean"]],
  ["packages/cli/test/package-smoke.test.ts", ["packages"]],
  ["packages/cli/src/cli.ts", ["packages", "core-mbt"]],
  ["packages/core/src/realize/rust-guard.ts", ["packages"]],
  ["packages/core/test/realize/vectors.test.ts", ["packages"]],
  ["packages/core/src/witness/core.ts", ["packages", "core-mbt"]],
  ["packages/core/test/witness/transcript-binding-mbt.test.ts", ["core-mbt"]],
  ["packages/core/src/verifier/sandbox.ts", ["packages", "core-mbt"]],
  ["packages/core/test/verifier/driver-cache-mbt.test.ts", ["core-mbt"]],
] as const;

const SCOPED_FORMAL_FILES = [
  "apps/web/deploy/preflight.ts",
  "packages/core/test/verifier/kcheck-gate-mbt.test.ts",
  "packages/core/src/realize/index.ts",
  "packages/core/src/witness/repro.ts",
  "packages/core/test/witness/transcript-binding-mbt.test.ts",
  "packages/core/src/verifier/sandbox.ts",
  "rust/proofseam-kcheck-core/src/expr.rs",
  "packages/core/test/realize/sdf-equiv.test.ts",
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
  ".semguard/rules/layer-isolation.dl",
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

const assertHostedChecks = (
  out: ReturnType<typeof buildSelectOutput>,
  ids: ReadonlyArray<string>,
  label: string
): void => {
  const lean = Arr.contains(ids, "lean");
  const coreMbt = Arr.contains(ids, "core-mbt");
  const idle = { formal: false, lean: false, core_mbt: false, dogfood: false };
  const whole = lean ? [{ ...idle, id: "core" as const, lean }] : [];
  const expected: ReturnType<typeof buildSelectOutput>["matrix"] = coreMbt
    ? [
        {
          ...idle,
          id: "core-1",
          lean,
          core_mbt: true,
          core_shard: "1/2",
        },
        { ...idle, id: "core-2", core_mbt: true, core_shard: "2/2" },
        { ...idle, id: "dogfood-1", dogfood: true, dogfood_shard: "1/2" },
        { ...idle, id: "dogfood-2", dogfood: true, dogfood_shard: "2/2" },
      ]
    : whole;
  assert.deepStrictEqual(
    Arr.filter(out.matrix, (entry) => !entry.formal),
    [...expected],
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

const assertSingleFormalShard = (
  out: ReturnType<typeof buildSelectOutput>,
  label: string
): void => {
  const entries = Arr.filter(out.matrix, (entry) => entry.formal);
  assert.strictEqual(entries.length, 1, label);
  const entry = entries[0];
  assert.isDefined(entry, label);
  assert.strictEqual(entry.id, "formal", label);
  assert.strictEqual(entry.formal_shard, undefined, label);
  assert.isFalse("formal_shard" in entry, label);
};

const assertFullFormalShards = (
  out: ReturnType<typeof buildSelectOutput>,
  label: string
): void => {
  const entries = Arr.filter(out.matrix, (entry) => entry.formal);
  assert.strictEqual(FORMAL_SHARD_COUNT, 11, label);
  assert.deepStrictEqual(
    [...FORMAL_SHARD_SPECS],
    [...EXPECTED_FORMAL_SHARDS],
    label
  );
  assert.strictEqual(entries.length, 11, label);
  assert.deepStrictEqual(
    Arr.map(entries, (entry) => entry.formal_shard),
    [...FORMAL_SHARD_SPECS],
    label
  );
  assert.deepStrictEqual(
    Arr.map(entries, (entry) => entry.id),
    Array.from(
      { length: FORMAL_SHARD_COUNT },
      (_, index) => `formal-${index + 1}`
    ),
    label
  );
  const indices: Array<number> = [];
  for (let position = 0; position < FORMAL_SHARD_COUNT; position += 1) {
    const entry = entries[position];
    assert.isDefined(entry, label);
    assert.strictEqual(entry.formal, true, label);
    const spec = entry.formal_shard ?? "";
    const match = /^([1-9]\d*)\/([1-9]\d*)$/u.exec(spec);
    assert.isNotNull(match, `${label}:${spec}`);
    const shardIndex = Number(match[1]);
    const total = Number(match[2]);
    assert.strictEqual(total, FORMAL_SHARD_COUNT, label);
    assert.strictEqual(shardIndex, position + 1, label);
    indices.push(shardIndex);
  }
  assert.strictEqual(new Set(indices).size, FORMAL_SHARD_COUNT, label);
  assert.deepStrictEqual(
    indices,
    Array.from({ length: FORMAL_SHARD_COUNT }, (_, index) => index + 1),
    label
  );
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
            const out = buildSelectOutput(actual);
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
      for (const trig of triggers) {
        const res = selectShards({ files: [trig], triggers });
        assert.include(res, "formal", trig);
        const plan = selectPlan({ files: [trig], triggers });
        assert.deepStrictEqual([...plan.ids], res, trig);
        const out = buildSelectOutput(plan);
        assertHostedChecks(out, plan.ids, trig);
        if (plan.fullFormal) assertFullFormalShards(out, trig);
        else assertSingleFormalShard(out, trig);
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
          '{"critical":["docs/a.md"],"mbt":{"formal/x.ts":{"covers":["docs/b.md"]}}}',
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
      assert.include(wf, ".github/scripts/select-shards.ts");
      assert.include(wf, "node .github/scripts/select-shards.ts");
      assert.include(wf, "contents: read");
      assert.notInclude(wf, "statuses: write");
      assert.include(wf, "matrix.shard.formal_shard");
      assert.include(
        wf,
        'vp exec formal --shard "${{ matrix.shard.formal_shard }}"'
      );
      assert.strictEqual(
        Str.split("mold-${{ env.MOLD_VERSION }}")(wf).length - 1,
        6
      );
      const steps = Str.split("\n      - ")(wf);
      const step = (name: string): string => {
        const found = Arr.filter(steps, Str.startsWith(`name: ${name}\n`));
        assert.strictEqual(found.length, 1, name);
        return found[0] ?? "";
      };
      assert.strictEqual(
        step("Dogfood"),
        'name: Dogfood\n        if: matrix.shard.dogfood == true\n        run: vp run dogfood --shard "${{ matrix.shard.dogfood_shard }}"'
      );
      assert.include(
        step("Check Lean and core MBT"),
        "if: matrix.shard.lean == true || matrix.shard.core_mbt == true"
      );
      assert.include(
        step("Check Lean and core MBT"),
        "CORE_SHARD: ${{ matrix.shard.core_shard }}"
      );
      assert.include(
        step("Check Lean and core MBT"),
        'vp test run --project integration-witness --project integration-verifier --shard "$CORE_SHARD" '
      );
      const config = fs.readFileSync(
        path.join(REPO_ROOT, "vite.config.ts"),
        "utf8"
      );
      for (const dir of [VERIFIER_TESTS, "packages/cli/test"])
        assert.strictEqual(
          Str.split(`"${dir}/*-[2-9]-mbt.test.ts"`)(config).length - 1,
          2
        );
      for (const dir of [VERIFIER_TESTS, "packages/cli/test"]) {
        const tests = fs.readdirSync(path.join(REPO_ROOT, dir));
        const slices = Arr.filter(tests, (name) =>
          /-[2-9]-mbt\.test\.ts$/u.test(name)
        );
        assert.isAbove(slices.length, 0);
        for (const name of slices) {
          const original = Str.replace(/-[2-9]-mbt/u, "-mbt")(name);
          assert.include(tests, original);
          assert.strictEqual(
            fs.readFileSync(path.join(REPO_ROOT, dir, name), "utf8"),
            `import "./${original}";\n`,
            name
          );
        }
      }
      assert.deepStrictEqual([...CORE_SHARD_SPECS], ["1/2", "2/2"]);
      assert.deepStrictEqual([...DOGFOOD_SHARD_SPECS], ["1/2", "2/2"]);
      assert.include(
        step("Check formal models"),
        "if: matrix.shard.formal == true"
      );
      assert.include(step("Check formal models"), 'CARGO_INCREMENTAL: "1"');
      const actions = Arr.fromIterable(
        Str.matchAll(wf, /^\s*(?:- )?uses: (\S+)$/gmu)
      );
      assert.isAbove(actions.length, 0);
      for (const [, action] of actions)
        assert.match(action ?? "", /^[\w./-]+@[0-9a-f]{40}$/u);
      assert.notMatch(wf, /:\s*write(?:-all)?\b/u);

      const fallback =
        /case "\$lower" in\n([\s\S]*?\))\n\s*use_full=1\n\s*;;\n\s*esac/u.exec(
          wf
        );
      assert.isNotNull(fallback);
      const fallbackVerdict = (files: ReadonlyArray<string>) =>
        Str.split("\n")(
          Str.trim(
            execFileSync(
              "bash",
              [
                "-c",
                `for file in "$@"; do\nlower="$(printf '%s' "$file" | tr '[:upper:]' '[:lower:]')"\ncase "$lower" in\n${fallback[1] ?? ""}\necho full\n;;\n*) echo scoped ;;\nesac\ndone`,
                "bash",
                ...files,
              ],
              { encoding: "utf8" }
            )
          )
        );
      const fullFiles = Arr.filter(
        [
          ...FAIL_CLOSED_PATHS,
          ...BAD_GLOB_PATHS,
          ...FULL_FORMAL_FILES,
          ...workflowFiles,
        ],
        (file) => !Arr.contains(UNROUTED_PATHS, file)
      );
      assert.deepStrictEqual(
        fallbackVerdict(fullFiles),
        Arr.map(fullFiles, () => "full")
      );
      assert.deepStrictEqual(
        fallbackVerdict(SCOPED_FORMAL_FILES),
        Arr.map(SCOPED_FORMAL_FILES, () => "scoped")
      );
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
            const out = buildSelectOutput(sab);
            const set = new Set(sab);
            assertHostedChecks(out, sab, Arr.join(a, ","));
            assert.strictEqual(out.has_shards, out.matrix.length > 0);
            assert.strictEqual(out.packages, set.has("packages"));
            assert.strictEqual(out.rust, set.has("rust"));
            assert.strictEqual(
              Arr.some(out.matrix, (m) => m.id === "formal"),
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
  "emits one scoped formal shard and complete contiguous full formal shards",
  () =>
    Effect.gen(function* () {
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
            assertSingleFormalShard(buildSelectOutput(plan), file);
          }),
      });
      assert.strictEqual(
        scopedVerdict._tag,
        "Passed",
        JSON.stringify(scopedVerdict)
      );

      const unionPlan = selectPlan({
        files: [
          "apps/web/deploy/preflight.ts",
          "lean/proofseam.lean",
          "rust/other/helper.rs",
          "packages/cli/src/cli.ts",
        ],
        triggers: new Set(["apps/web/deploy/preflight.ts"]),
      });
      assert.deepStrictEqual([...unionPlan.ids], [...ALL_SHARDS]);
      assert.isFalse(unionPlan.fullFormal);
      const unionOut = buildSelectOutput(unionPlan);
      assertSingleFormalShard(unionOut, "union");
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
            const out = buildSelectOutput(plan);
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
            const out = buildSelectOutput(plan);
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
            const out = buildSelectOutput(plan);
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
      assertFullFormalShards(buildSelectOutput(emptyPlan), "empty");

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
      const mixedOut = buildSelectOutput(mixedPlan);
      assertFullFormalShards(mixedOut, "mixed");
      assert.strictEqual(
        mixedOut.matrix.length,
        FORMAL_SHARD_COUNT + 4,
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
            const out = buildSelectOutput(plan);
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
            else assertSingleFormalShard(out, triggerFile);
            assertHostedChecks(out, ids, triggerFile);
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  TEST_TIMEOUT_MS
);

it.effect(
  "selects every break of a split suite when its original test file changes",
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
      const breaksOf = (keys: ReadonlyArray<string>): number =>
        Arr.reduce(
          keys,
          0,
          (total, key) => total + (mbt[key]?.breaks.length ?? 0)
        );
      const originals = Arr.dedupe(Arr.map(wrappers, (edge) => edge.original));
      assert.deepStrictEqual(
        R.fromEntries(
          Arr.map(originals, (original) => {
            const group = groupOf(original);
            return [
              original,
              { suites: group.length, breaks: breaksOf(group) },
            ];
          })
        ),
        SPLIT_SUITES
      );
      const repo = {
        root: REPO_ROOT,
        tracked: [],
        file: manifest.file,
        manifestFiles: manifest.files,
        spockSpecs: [],
        decodeErrors: [],
      };

      const coverageVerdict = yield* exhaustive({
        axes: {
          split: R.toEntries(SPLIT_SUITES),
          extra: [undefined, ...SAFE_EXTRA_FILES, ...originals],
        },
        prop: ({ split: [original, expected], extra }) =>
          Effect.sync(() => {
            const selection = selectFormalTargets(repo, {
              changed: extra === undefined ? [original] : [extra, original],
            });
            assert.isFalse(selection.all, original);
            assert.isFalse(selection.fallbackToAll, original);
            const group = groupOf(original);
            const selected = Arr.filter(group, (suite) =>
              Arr.contains(selection.mbt, suite)
            );
            assert.deepStrictEqual(selected, [...group], original);
            assert.strictEqual(breaksOf(selected), expected.breaks, original);
          }),
      });
      assert.strictEqual(
        coverageVerdict._tag,
        "Passed",
        JSON.stringify(coverageVerdict)
      );

      const partitionVerdict = yield* exhaustive({
        axes: { partition: PARTITIONED_SUITES },
        prop: ({ partition: { breaks, harness, suites: parts } }) =>
          Effect.sync(() => {
            const [first] = parts;
            assert.strictEqual(breaksOf(parts), breaks, first);
            const sourcesOf = (suite: string): ReadonlyArray<string> =>
              Arr.filter(mbt[suite]?.covers ?? [], (file) =>
                Str.includes("/src/")(file)
              );
            for (const part of parts)
              assert.deepStrictEqual(sourcesOf(part), sourcesOf(first), part);
            for (const file of [...sourcesOf(first), ...harness])
              assert.includeMembers(
                [...selectFormalTargets(repo, { changed: [file] }).mbt],
                [...parts],
                file
              );
          }),
      });
      assert.strictEqual(
        partitionVerdict._tag,
        "Passed",
        JSON.stringify(partitionVerdict)
      );

      const omissionVerdict = yield* exhaustive({
        axes: { edge: wrappers },
        prop: ({ edge: { original, wrapper } }) =>
          Effect.sync(() => {
            const entry = mbt[wrapper];
            assert.isDefined(entry);
            const [head, ...tail] = Arr.filter(
              entry.covers,
              (file) => file !== original
            );
            assert.isDefined(head);
            const selection = selectFormalTargets(
              {
                ...repo,
                file: {
                  ...manifest.file,
                  mbt: {
                    ...mbt,
                    [wrapper]: { ...entry, covers: [head, ...tail] },
                  },
                },
              },
              { changed: [original] }
            );
            assert.deepStrictEqual(
              Arr.filter(groupOf(original), (suite) =>
                Arr.contains(selection.mbt, suite)
              ),
              Arr.filter(groupOf(original), (suite) => suite !== wrapper),
              wrapper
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
