import { execFileSync, spawnSync } from "node:child_process";
import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";

import { parse } from "@babel/parser";
import * as NodeServices from "@effect/platform-node/NodeServices";
import { assert, it } from "@effect/vitest";
import { loadSpecsManifest, selectFormalTargets } from "@milkenjoyer/formal";
import { checkTape, exhaustive } from "@milkenjoyer/formal/mbt";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Order from "effect/Order";
import * as P from "effect/Predicate";
import * as R from "effect/Record";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import {
  ALL_SHARDS,
  FORMAL_SHARD_TARGET_SECONDS,
  type FormalSuite,
  type SelectPlan,
  type SourceTree,
  buildSelectOutput,
  closeFormalSuites,
  closeTriggers,
  helperFiles,
  formalSuiteSeconds,
  isUnsafePath,
  loadFormalSuites,
  loadSpecsTriggers,
  packFormalShards,
  readModules,
  parseFormalSuites,
  parseSpecsTriggers,
  selectPlan,
  selectShards,
} from "../../../../.github/scripts/select-shards.ts";

const REPO_ROOT = path.resolve(import.meta.dirname, "../../../..");
const readPath = execFileSync("bash", ["-c", 'printf %s "$PATH"'], {
  encoding: "utf8",
});
const EMPTY_TRIGGERS = new Set<string>();
const SUITES = loadFormalSuites(path.join(REPO_ROOT, "specs.json"));
const LONGEST_SLOT_SECONDS = 105;
const BREAKS = Arr.makeBy(40, () => ({
  file: "docs/a.md",
  find: "a",
  replace: "b",
}));
const TEST_TIMEOUT_MS = 60_000;
const SPLIT_SUITES = {
  "packages/cli/test/contract-lock-self-mbt.test.ts": {
    suites: 2,
    breaks: 51,
  },
  "packages/core/test/verifier/anti-theater-mint-mbt.test.ts": {
    suites: 2,
    breaks: 5,
  },
  "packages/core/test/verifier/assay-emitter-integration-mbt.test.ts": {
    suites: 3,
    breaks: 6,
  },
  "packages/core/test/verifier/assay-universality-mbt.test.ts": {
    suites: 2,
    breaks: 12,
  },
  "packages/core/test/verifier/choice-spec.mbt.test.ts": {
    suites: 2,
    breaks: 7,
  },
  "packages/core/test/verifier/closure-budget-show.mbt.test.ts": {
    suites: 2,
    breaks: 2,
  },
  "packages/core/test/verifier/generated-entry.mbt.test.ts": {
    suites: 5,
    breaks: 46,
  },
  "packages/core/test/verifier/kcheck-realize-mbt.test.ts": {
    suites: 8,
    breaks: 88,
  },
  "packages/core/test/verifier/kcheck-rules-mutants.test.ts": {
    suites: 3,
    breaks: 17,
  },
  "packages/core/test/verifier/lean-options.mbt.test.ts": {
    suites: 2,
    breaks: 11,
  },
  "packages/core/test/verifier/olean-extension-mbt.test.ts": {
    suites: 4,
    breaks: 29,
  },
  "packages/core/test/verifier/olean-reuse.mbt.test.ts": {
    suites: 2,
    breaks: 5,
  },
  "packages/core/test/verifier/vacuity-premise-mbt.test.ts": {
    suites: 2,
    breaks: 26,
  },
};
const EXTRACTED_SUITES = {
  "packages/cli/test/verify-assay-integration-mbt.test.ts": {
    helper: "packages/cli/test/verify-assay-harness.ts",
    suites: ["packages/cli/test/verify-assay-check-integration-mbt.test.ts"],
    breaks: 4,
  },
  "packages/core/test/verifier/assay-emitter-integration-mbt.test.ts": {
    helper: "packages/core/test/verifier/assay-harness.ts",
    suites: [
      "packages/core/test/verifier/assay-universality-mbt.test.ts",
      "packages/core/test/verifier/assay-discovery-mbt.test.ts",
    ],
    breaks: 24,
  },
  "packages/core/test/verifier/olean-roots.mbt.test.ts": {
    helper: undefined,
    suites: ["packages/core/test/verifier/olean-root-pins.mbt.test.ts"],
    breaks: 2,
  },
};
const UNROUTED_PATHS: ReadonlyArray<string> = [
  ".github/contract-lock.json",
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
  ".github/contract-lock.json",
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
  ["lean/statement-baseline.json", ["lean", "packages", "core-mbt"]],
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
  ["packages/cli/scripts/dogfood-self.ts", ["packages", "core-mbt"]],
  [
    "packages/cli/fixtures/lake/upstream/upstream.lean",
    ["packages", "core-mbt"],
  ],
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

const outputOf = (
  plan: SelectPlan,
  changed: ReadonlyArray<string> = [],
  suites: ReadonlyArray<FormalSuite> = SUITES
) => buildSelectOutput({ ...plan, suites, changed });

const IDLE = { formal: false, lean: false, core_mbt: false, dogfood: false };

const assertHostedChecks = (
  out: ReturnType<typeof buildSelectOutput>,
  ids: ReadonlyArray<string>,
  label: string
): void => {
  const lean = Arr.contains(ids, "lean");
  const coreMbt = Arr.contains(ids, "core-mbt");
  assert.deepStrictEqual(
    Arr.filter(out.matrix, (entry) => !entry.formal),
    [
      ...(lean ? [{ ...IDLE, id: "lean" as const, lean: true }] : []),
      ...(coreMbt
        ? [
            ...Arr.map([1, 2], (index) => ({
              ...IDLE,
              id: `core-${index}` as const,
              core_mbt: true,
              core_shard: `${index}/2`,
            })),
            { ...IDLE, id: "dogfood" as const, dogfood: true },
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
  const affected = Arr.filter(SUITES, ({ inputs }) =>
    Arr.some(changed, (file) => inputs.has(file))
  );
  assertFormalShards({
    out,
    scoped: true,
    total: Math.max(1, affected.length),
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
      for (const trig of triggers) {
        const res = selectShards({ files: [trig], triggers });
        assert.include(res, "formal", trig);
        const plan = selectPlan({ files: [trig], triggers });
        assert.deepStrictEqual([...plan.ids], res, trig);
        const out = outputOf(plan, [trig]);
        assertHostedChecks(out, plan.ids, trig);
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
        "name: Dogfood\n        if: matrix.shard.dogfood == true\n        run: vp run dogfood"
      );
      assert.include(step("Check Lean"), "if: matrix.shard.lean == true");
      for (const command of [
        "vp run lean:check\n",
        "vp test run --project integration-sdf ",
        "bun run packages/core/scripts/kcheck-self-check.ts",
      ])
        assert.include(step("Check Lean"), command);
      const coreStep = step("Check core MBT");
      assert.include(coreStep, "if: matrix.shard.core_mbt == true");
      assert.include(coreStep, "CORE_SHARD: ${{ matrix.shard.core_shard }}");
      assert.include(
        coreStep,
        'run: vp test run --project integration-witness --project integration-verifier --shard "$CORE_SHARD" '
      );
      assert.include(
        step("Check formal models"),
        "if: matrix.shard.formal == true"
      );
      assert.include(step("Check formal models"), 'CARGO_INCREMENTAL: "1"');
      const formalStep = step("Check formal models");
      for (const line of [
        'FORMAL_JOBS: "3"',
        "FORMAL_SCOPED: ${{ matrix.shard.formal_scoped }}",
        "FORMAL_SLOTS: ${{ matrix.shard.formal_slots }}",
        "FORMAL_TOTAL: ${{ matrix.shard.formal_total }}",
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
        "apps/web/deploy/preflight.ts",
        "lean/proofseam.lean",
        "rust/other/helper.rs",
        "packages/cli/src/cli.ts",
      ];
      const unionPlan = selectPlan({
        files: unionFiles,
        triggers: new Set(["apps/web/deploy/preflight.ts"]),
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
        packFormalShards(SUITES).length + 3,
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
            assertHostedChecks(out, ids, triggerFile);
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  TEST_TIMEOUT_MS
);

it.effect(
  "packs every generated manifest into balanced shards that run each slot once",
  () =>
    Effect.gen(function* () {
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
    }),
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
            R.toEntries(SPLIT_SUITES),
            ([original]) => !Arr.contains(extractedSuites, original)
          ),
          ([original, { breaks }]) => ({
            helper: undefined,
            breaks,
            members: groupOf(original),
          })
        ),
      ];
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
        prop: ({ edit: { file, members, breaks }, extra }) =>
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
            assert.strictEqual(breaksOf(selected), breaks, file);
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

const WITNESS = "packages/core/test/witness";
const PRODUCTION = "packages/core/src/witness";
const HIDDEN_IMPORTS: ReadonlyArray<(specifier: string) => string> = [
  (s) => `const of = 12; const n = of / [await import("${s}")].length / 2;`,
  (s) =>
    `const async = 1; const n = async / [await import("${s}")].length / 2;`,
  (s) => `let get = 4; const n = get++ / [await import("${s}")].length / 2;`,
  (s) => `const from = 2; const n = from / 2; const q = "/"; import("${s}");`,
  (s) => `const o = {}; if (o) /"/u.test("a"); import("${s}"); const q = '"';`,
  (s) => `const f = () => { return\n/'/u.test("'") || import("${s}"); };`,
  (s) => `const f = async () => { await /* " */ import /* ( */ ("${s}"); };`,
];
const IMPORT_FORMS: ReadonlyArray<(specifier: string, id: number) => string> = [
  (s, id) => `import { a as a${id} } from "${s}";`,
  (s, id) => `import type {\n  A${id},\n  B${id},\n} from '${s}';`,
  (s, id) => `import d${id}, * as ns${id} from "${s}";`,
  (s) => `import "${s}";`,
  (s, id) => `export { a as b${id}, type C${id} } from "${s}";`,
  (s, id) => `export type { A as E${id} } from "${s}";`,
  (s) => `export * from "${s}";`,
  (s, id) => `export * as out${id} from "${s}";`,
  (s, id) => `type T${id} = import("${s}").T;`,
  (s, id) => `const later${id} = () => import("${s}");`,
  (s, id) => `const later${id} = \`\${await import(\`${s}\`)}\`;`,
  (s, id) => `const later${id} = () => require("${s}");`,
  (s, id) => `const later${id} = require /* ( */ ?. /* " */ ("${s}");`,
  ...Arr.map(HIDDEN_IMPORTS, (form) => (s: string) => `{ ${form(s)} }`),
];
const DECOYS = [
  '// import "./missing.ts";',
  '/* export * from "./missing.ts"; */',
  'const t = `import "./missing.ts"; ${[`export * from "./missing.ts"`].length}`;',
  "const q = 'import \"./missing.ts\"';",
  'const r = /[/"`]import "\\.\\/missing\\.ts"/u;',
  'const o = { import: "./missing.ts" }; o.import;',
  'const u = "import(\'./missing.ts\')"; // import("./missing.ts")',
  'const v = /import("\\.\\/missing\\.ts")/u;',
  "const local = 1; export { local }; export const half = (4 / 2) / 1;",
] as const;
const MALFORMED_SOURCES = [
  "export const value = ;",
  'import { a b } from "./leaf.ts";',
  'import { a, , b } from "./leaf.ts";',
  'import {} {} from "./leaf.ts";',
  'import a b from "./leaf.ts";',
  'import * from "./leaf.ts";',
  'export * as from "./leaf.ts";',
  'export { a b } from "./leaf.ts";',
  'import type { , } from "./leaf.ts";',
] as const;
const UNLOADABLE_SOURCES = [
  "export const value = ;",
  'import { a b } from "./second.ts";',
] as const;
const ERASED_IMPORTS: ReadonlyArray<string> = [
  'import type { T } from "./le\\u0061f.ts";',
  "import type { T } from './le\\x61f.ts';",
  'import type { T } from "./le\\\naf.ts";',
  'import type T from /* " */ "./leaf.ts";',
  'import type // don\'t\n * as T from "./leaf.ts";',
  'import type { /* don\'t; */ from, type as as } from "./leaf.ts";',
  'import type { \\u0061 as b, "b-c" as c, 名前 } from "./leaf.ts"',
  'import { type T } from "./le\\u0061f.ts";',
  'export type { T } from "./le\\u0061f.ts";',
  'export type { "a;b" as T } from "./leaf.ts";',
  'export type /* = */ * from "./le\\u0061f.ts";',
  'export type * as T from "./leaf.ts";',
  'type T = import(/* " */ "./le\\u0061f.ts").T;',
  'let a: typeof import("./leaf.ts", { with: { "resolution-mode": "require" } });',
  'declare module "x" { import { T } from "./leaf.ts"; }',
  'type A = 1; export type { A }\nimport type { T } from "./leaf.ts";',
  'const later = import(/* a */ "./le\\u0061f.ts" /* b */);',
];
const BAD_SOURCES = [
  'import "./leaf.ts" "./leaf.ts";',
  "const a = 1 const b = 2;",
  "export const value;",
  ...MALFORMED_SOURCES,
  'import { a } from "./missing.ts";',
  'export * from "./missing.ts";',
  'export { a } from "./missing.ts";',
  'import "./missing.ts";',
  'const later = import("./missing.ts");',
  'import a from "@proofseam/unknown";',
  'import a from "#internal";',
  'import a from "@proofseam/core/source/missing";',
  'export * from "../../src/witness/missing.ts";',
  'import a from "/packages/core/test/witness/leaf.ts";',
  'import a from "../../../../../leaf.ts";',
  'import a = require("./leaf.ts");',
  'const flag = 1; const a = await import(/* first */ flag ? "./hop1.ts" : /* second */ "./leaf.ts");',
  'const flag = 1; const a = await import(// "./leaf.ts")\n flag ? "./hop1.ts" : "./leaf.ts");',
  'const flag = 1; const a = await import(/* "./leaf.ts") */ flag);',
  'type T = import(/* "./leaf.ts") */ typeof name).T;',
  'import type { T } from "./miss\\u0069ng.ts";',
  'export type { T } from "./miss\\u0069ng.ts";',
  'export type * from "./miss\\u0069ng.ts";',
  'import { type T } from "./miss\\u0069ng.ts";',
  'type T = import("./miss\\u0069ng.ts").T;',
  'declare module "x" { import a = require("./leaf.ts"); }',
  'declare module "x" { import { T } from "./miss\\u0069ng.ts"; }',
  "const later = import(name);",
  "const later = require(name);",
  "const later = require?.(name);",
  'const later = require?.("./leaf.ts" + name);',
  'const later = require?.call(null, "./leaf.ts");',
  'const later = require.call(null, "./leaf.ts");',
  'const later = (0, require)("./leaf.ts");',
  'const load = require; load("./leaf.ts");',
  'const later = require?.["call"](null, "./leaf.ts");',
  'import { createRequire as make } from "node:module"; make(import.meta.url)("./leaf.ts");',
  'const later = require("./opaque");',
  'const later = require?.("./opaque.txt");',
  'import a from "./opaque.css";',
  "const of = 1; const n = of / [await import(name)].length / 2;",
  'const later = import("./leaf.ts" + name);',
  "const later = import(`./${name}.ts`);",
  "import { a } from",
  "export * from leaf;",
  "const s = 'open",
  "const t = `open",
  "const t = `${open`;",
  "const r = /open",
  "/* open",
  "const o = { a: [1) };",
  "const o = {",
] as const;
const GOOD_TARGETS = [
  ["./leaf.ts", [`${WITNESS}/leaf.ts`]],
  ["./le\\u0061f.ts", [`${WITNESS}/leaf.ts`]],
  ["./leaf", [`${WITNESS}/leaf.ts`]],
  ["./leaf.js", [`${WITNESS}/leaf.ts`]],
  ["./leaf.ts?raw", [`${WITNESS}/leaf.ts`]],
  ["./nested", [`${WITNESS}/nested/index.ts`]],
  ["../witness/data.json", [`${WITNESS}/data.json`]],
  ["@proofseam/core/witness", [`${WITNESS}/nested/index.ts`]],
  ["@proofseam/core/witness/leaf", [`${WITNESS}/leaf.ts`]],
  ["@proofseam/core/source/leaf", []],
  ["../../src/witness/leaf.ts", []],
  ["effect/Array", []],
  ["node:fs", []],
] as const;
const TWIN_ENDINGS = {
  js: [".js", ".jsx", ".ts", ".tsx", ".d.ts"],
  mjs: [".mjs", ".mts", ".d.mts"],
  cjs: [".cjs", ".cts", ".d.cts"],
} as const;
const EVERY_ENDING = [...R.values(TWIN_ENDINGS).flat(), ".json"];
const TWIN_IMPORTS: ReadonlyArray<
  readonly [source: string, files: ReadonlyArray<string>]
> = [
  ...Arr.flatMap(R.toEntries(TWIN_ENDINGS), ([ending, twins]) =>
    Arr.map(
      [
        `import { a } from "./twin.${ending}";`,
        `import type { T } from "./tw\\u0069n.${ending}";`,
        `export type * from "./twin.${ending}";`,
        `const a = await import("@proofseam/core/helpers/twin.${ending}");`,
      ],
      (source) => [source, Arr.map(twins, (twin) => `twin${twin}`)] as const
    )
  ),
  [
    'import type { T } from "./twin";',
    Arr.map(EVERY_ENDING, (ending) => `twin${ending}`),
  ],
  [
    'import { a } from "./folder";',
    Arr.map(EVERY_ENDING, (ending) => `folder/index${ending}`),
  ],
  ['import a from "./page.css";', ["page.d.css.ts"]],
];
const FIXTURE_TSCONFIG = JSON.stringify({
  compilerOptions: {
    paths: {
      "@proofseam/core/*": ["./packages/core/absent/*.ts"],
      "@proofseam/core/witness": [`./${WITNESS}/nested/index.ts`],
      "@proofseam/core/witness/*": [`./${WITNESS}/*.ts`],
      "@proofseam/core/helpers/*": [`./${WITNESS}/*`],
      "@proofseam/core/source/*": [`./${PRODUCTION}/*.ts`],
    },
  },
});

const decodeMatrix = S.decodeUnknownSync(
  S.fromJsonString(
    S.Array(
      S.Struct({
        formal: S.Boolean,
        formal_scoped: S.optionalKey(S.Boolean),
        formal_slots: S.optionalKey(S.String),
        formal_total: S.optionalKey(S.Number),
      })
    )
  )
);

const closeAll = (
  cases: ReadonlyArray<{
    readonly suites: ReadonlyArray<FormalSuite>;
    readonly tree: SourceTree;
  }>
): ReadonlyArray<() => ReadonlyArray<FormalSuite>> => {
  const modules = readModules(
    Arr.flatMap(cases, ({ tree }, index) =>
      Arr.map(
        helperFiles(tree),
        ([file, source]) => [`${index}/${file}`, source] as const
      )
    )
  );
  return Arr.map(
    cases,
    ({ suites, tree }, index) =>
      () =>
        closeFormalSuites({
          suites,
          tree,
          modules: new Map(
            Arr.flatMap([...modules], ([key, parsed]) =>
              Str.startsWith(`${index}/`)(key)
                ? [[Str.slice(`${index}/`.length)(key), parsed] as const]
                : []
            )
          ),
        })
  );
};

const presentIn = (
  suites: ReadonlyArray<FormalSuite> | undefined,
  tree: SourceTree
): ReadonlyArray<string> =>
  Arr.filter([...(suites?.[0]?.closure ?? [])], (file) => tree.files.has(file));

const treeOf = (sources: Readonly<Record<string, string>>): SourceTree => {
  const all = new Map([
    ["tsconfig.json", FIXTURE_TSCONFIG],
    ...R.toEntries(sources),
  ]);
  return {
    files: new Set(all.keys()),
    read: (file) => {
      const source = all.get(file);
      assert.isDefined(source, file);
      return source;
    },
  };
};

const repoTree = (): SourceTree => {
  const files = new Set<string>(
    Arr.filter(fs.readdirSync(REPO_ROOT), (name) => Str.includes(".")(name))
  );
  const visit = (dir: string): void => {
    for (const entry of fs.readdirSync(path.join(REPO_ROOT, dir), {
      withFileTypes: true,
    })) {
      const file = `${dir}/${entry.name}`;
      if (entry.isFile()) files.add(file);
      else if (
        entry.isDirectory() &&
        !Arr.contains(["node_modules", "dist"], entry.name)
      )
        visit(file);
    }
  };
  for (const dir of [".github", "apps", "packages"]) visit(dir);
  return {
    files,
    read: (file) => fs.readFileSync(path.join(REPO_ROOT, file), "utf8"),
  };
};

const babelSpecifiers = (file: string, source: string): Array<string> => {
  const found = new Set<string>();
  const visit = (node: unknown): void => {
    if (Arr.isArray(node)) {
      for (const child of node) visit(child);
      return;
    }
    if (!P.isObject(node)) return;
    const type = P.hasProperty(node, "type") ? node.type : undefined;
    const key = type === "TSImportType" ? "argument" : "source";
    const request = P.hasProperty(node, key) ? node[key] : undefined;
    if (
      typeof type === "string" &&
      /^(?:Import|Export|TSImportType)/u.test(type) &&
      P.hasProperty(request, "value") &&
      typeof request.value === "string"
    )
      found.add(request.value);
    for (const child of R.values({ ...node })) visit(child);
  };
  visit(
    parse(source, {
      sourceType: "module",
      createImportExpressions: true,
      plugins: Str.endsWith("x")(file) ? ["typescript", "jsx"] : ["typescript"],
    }).program
  );
  return [...found].sort();
};

const slotsOf = (
  file: string,
  suites: ReadonlyArray<FormalSuite>
): ReadonlyArray<string> => {
  const plan = selectPlan({
    files: [file],
    triggers: closeTriggers({ triggers: EMPTY_TRIGGERS, suites: suites }),
  });
  assert.include(plan.ids, "formal", file);
  const out = outputOf(plan, [file], suites);
  const ordered = Arr.sort(
    suites,
    Order.combine(
      Order.mapInput(Order.flip(Order.Number), (s: FormalSuite) => s.breaks),
      Order.mapInput(Order.String, (s: FormalSuite) => s.path)
    )
  );
  const entries = Arr.filter(out.matrix, (entry) => entry.formal);
  const pool =
    entries[0]?.formal_scoped === true
      ? Arr.filter(ordered, ({ inputs }) => inputs.has(file))
      : ordered;
  return Arr.flatMap(entries, (entry) => {
    assert.strictEqual(entry.formal_total, pool.length, file);
    return Arr.map(
      Str.split(" ")(entry.formal_slots ?? ""),
      (slot) => pool[Number(slot) - 1]?.path ?? slot
    );
  }).sort();
};

it.effect(
  "selects a suite for exactly the files its generated import graph reaches",
  () =>
    Effect.gen(function* () {
      const suiteFile = (index: number): string =>
        `${WITNESS}/n${index}.mbt.test.ts`;
      const plan = ({
        size,
        edges,
        aliased,
        decoy,
        covered,
        production,
        broken,
      }: {
        readonly size: number;
        readonly edges: ReadonlyArray<number>;
        readonly aliased: boolean;
        readonly decoy: number;
        readonly covered: number;
        readonly production: number;
        readonly broken: number;
      }) => {
        const nodeFile = (index: number): string => {
          if (index < 2) return suiteFile(index);
          const dir = index === production ? PRODUCTION : WITNESS;
          return `${dir}/n${index}.ts`;
        };
        const nodes = Arr.makeBy(size, (index) => index);
        const specifierOf = (from: number, to: number): string => {
          const file = nodeFile(to);
          if (aliased) {
            const scope = to === production ? "source" : "witness";
            return `@proofseam/core/${scope}/${path.posix.basename(file, ".ts")}`;
          }
          const dir = path.posix.dirname(nodeFile(from));
          const relative = path.posix.relative(dir, file);
          return Str.startsWith(".")(relative) ? relative : `./${relative}`;
        };
        const sources = R.fromEntries(
          Arr.map(nodes, (from) => [
            nodeFile(from),
            Arr.join(
              [
                DECOYS[(decoy + from) % DECOYS.length] ?? "",
                ...Arr.map(nodes, (to) => {
                  const form = IMPORT_FORMS[(edges[from * size + to] ?? 0) - 1];
                  return form === undefined
                    ? ""
                    : form(specifierOf(from, to), to);
                }),
                from === broken ? 'export * from "./missing.ts";' : "",
              ],
              "\n"
            ),
          ])
        );
        const reach = (roots: ReadonlyArray<number>) => {
          let seen = new Set(roots);
          for (const _ of nodes)
            seen = new Set([
              ...seen,
              ...Arr.filter(
                nodes,
                (to) =>
                  to !== production &&
                  Arr.some(
                    nodes,
                    (from) =>
                      from !== production &&
                      seen.has(from) &&
                      (edges[from * size + to] ?? 0) > 0
                  )
              ),
            ]);
          return seen;
        };
        const reached: ReadonlyArray<ReadonlySet<number>> = [
          reach([0, covered]),
          reach([1]),
        ];
        const suites = parseFormalSuites({
          mbt: {
            [nodeFile(0)]: { covers: [nodeFile(covered)] },
            [nodeFile(1)]: { covers: ["docs/a.md"], breaks: BREAKS },
          },
        });
        return {
          nodes,
          nodeFile,
          reached,
          suites,
          tree: treeOf(sources),
          fails:
            broken !== production &&
            Arr.some(reached, (set) => set.has(broken)),
        };
      };
      const verdict = yield* checkTape({
        seed: 0x246_0002,
        runs: 10,
        gen: (t) =>
          Arr.makeBy(20, () => {
            const size = t.int(3, 8);
            return {
              size,
              edges: Arr.makeBy(size * size, () =>
                t.int(0, 3) === 0 ? t.int(1, IMPORT_FORMS.length) : 0
              ),
              aliased: t.int(0, 1) === 1,
              decoy: t.int(0, DECOYS.length - 1),
              covered: t.int(2, size - 1),
              production: t.int(0, 1) === 1 ? t.int(2, size - 1) : -1,
              broken: t.int(0, 2) === 0 ? t.int(0, size - 1) : -1,
            };
          }),
        prop: (graphs) =>
          Effect.sync(() => {
            const plans = Arr.map(graphs, plan);
            const closers = closeAll(plans);
            for (const [
              index,
              { nodes, nodeFile, reached, fails },
            ] of plans.entries()) {
              const close = closers[index];
              assert.isDefined(close);
              if (fails) {
                assert.throws(close, /unresolved local import/u);
                continue;
              }
              const closed = close();
              for (const node of nodes) {
                const file = nodeFile(node);
                const expected = Arr.filter(
                  [0, 1],
                  (suite) => reached[suite]?.has(node) === true
                );
                if (expected.length > 0)
                  assert.deepStrictEqual(
                    slotsOf(file, closed),
                    Arr.map(expected, nodeFile),
                    file
                  );
                else
                  assert.isFalse(
                    closeTriggers({
                      triggers: EMPTY_TRIGGERS,
                      suites: closed,
                    }).has(file),
                    file
                  );
              }
            }
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));

      const suitePath = `${WITNESS}/root.mbt.test.ts`;
      const caseOf = (source: string, hops = 0) => ({
        suites: parseFormalSuites({
          mbt: { [suitePath]: { covers: [suitePath] } },
        }),
        tree: treeOf({
          [suitePath]: hops === 0 ? source : 'import "./hop1.ts";',
          [`${WITNESS}/hop1.ts`]:
            hops === 1 ? source : 'export * from "./hop2.ts";',
          [`${WITNESS}/hop2.ts`]: source,
          [`${WITNESS}/leaf.ts`]: "export {};",
          [`${PRODUCTION}/leaf.ts`]: 'export * from "./missing.ts";',
          [`${WITNESS}/data.json`]: "{ not code",
          ...R.fromEntries(
            Arr.map(["", ".txt", ".css"], (ending) => [
              `${WITNESS}/opaque${ending}`,
              'module.exports = require("./leaf.js");',
            ])
          ),
          [`${WITNESS}/nested/index.ts`]: "export {};",
        }),
      });
      const badCases = Arr.flatMap(BAD_SOURCES, (source) =>
        Arr.map([0, 1, 2], (hops) => ({ source, hops }))
      );
      const badClosers = closeAll(
        Arr.map(badCases, ({ source, hops }) => caseOf(source, hops))
      );
      const badVerdict = yield* exhaustive({
        axes: { index: Arr.range(0, badCases.length - 1) },
        prop: ({ index }) =>
          Effect.sync(() => {
            const close = badClosers[index];
            assert.isDefined(close);
            assert.throws(close, undefined, undefined, badCases[index]?.source);
          }),
      });
      assert.strictEqual(badVerdict._tag, "Passed", JSON.stringify(badVerdict));
      const goodCases = [
        ...Arr.map(GOOD_TARGETS, ([specifier, files]) => ({
          source: `import "${specifier}";`,
          files: [...files],
        })),
        ...Arr.map(HIDDEN_IMPORTS, (form) => ({
          source: form("./leaf.ts"),
          files: [`${WITNESS}/leaf.ts`],
        })),
        ...Arr.map(ERASED_IMPORTS, (source) => ({
          source,
          files: [`${WITNESS}/leaf.ts`],
        })),
        ...Arr.map(
          [...DECOYS, "type A = 1; export type { A };", "export type B = {};"],
          (source) => ({ source, files: [] })
        ),
      ];
      const goodClosers = closeAll(
        Arr.map(goodCases, ({ source }) => caseOf(source))
      );
      const goodVerdict = yield* exhaustive({
        axes: { index: Arr.range(0, goodCases.length - 1) },
        prop: ({ index }) =>
          Effect.sync(() => {
            const { source, files } = goodCases[index] ?? {};
            assert.deepStrictEqual(
              presentIn(goodClosers[index]?.(), caseOf(source ?? "").tree),
              [suitePath, ...(files ?? [])],
              source
            );
          }),
      });
      assert.strictEqual(
        goodVerdict._tag,
        "Passed",
        JSON.stringify(goodVerdict)
      );
      const twinFiles = Arr.dedupe(
        Arr.flatMap(TWIN_IMPORTS, ([, files]) => files)
      );
      const twinCases = Arr.flatMap(TWIN_IMPORTS, ([source, files]) =>
        Arr.map([twinFiles, ...Arr.map(files, Arr.of)], (present) => ({
          source,
          present,
          watched: Arr.map(files, (file) => `${WITNESS}/${file}`),
          expected: Arr.map(
            Arr.filter(present, (file) => Arr.contains(files, file)),
            (file) => `${WITNESS}/${file}`
          ).sort(),
        }))
      );
      const twinTree = (source: string, present: ReadonlyArray<string>) => ({
        ...caseOf(source),
        tree: treeOf({
          [suitePath]: source,
          ...R.fromEntries(
            Arr.map(
              present,
              (file) => [`${WITNESS}/${file}`, "export {};"] as const
            )
          ),
        }),
      });
      const twinClosers = closeAll(
        Arr.map(twinCases, ({ source, present }) => twinTree(source, present))
      );
      const twinVerdict = yield* exhaustive({
        axes: { index: Arr.range(0, twinCases.length - 1) },
        prop: ({ index }) =>
          Effect.sync(() => {
            const twin = twinCases[index];
            assert.isDefined(twin);
            const { source, present, watched, expected } = twin;
            const closed = twinClosers[index]?.() ?? [];
            assert.isAbove(expected.length, 0, source);
            assert.deepStrictEqual(
              Arr.filter(
                presentIn(closed, twinTree(source, present).tree),
                (file) => file !== suitePath
              ).sort(),
              expected,
              source
            );
            for (const file of watched)
              assert.deepStrictEqual(slotsOf(file, closed), [suitePath], file);
          }),
      });
      assert.strictEqual(
        twinVerdict._tag,
        "Passed",
        JSON.stringify(twinVerdict)
      );
      const [closePackage] = closeAll([
        twinTree('import "./folder";', [
          "folder/index.ts",
          "folder/package.json",
        ]),
      ]);
      assert.isDefined(closePackage);
      assert.throws(closePackage, /unsupported package import/u);
      assert.throws(
        () =>
          closeFormalSuites({
            suites: parseFormalSuites({
              mbt: { [suitePath]: { covers: [`${WITNESS}/gone.ts`] } },
            }),
            tree: treeOf({ [suitePath]: "" }),
          }),
        /missing source file/u
      );
    }),
  TEST_TIMEOUT_MS
);

it.effect(
  "closes every repository suite and selects it for undeclared harness edits",
  () =>
    Effect.gen(function* () {
      const tree = repoTree();
      const modules = readModules(helperFiles(tree));
      const closed = closeFormalSuites({ suites: SUITES, tree, modules });
      assert.strictEqual(closed.length, SUITES.length);
      const reached = Arr.filter(
        [...closeTriggers({ triggers: EMPTY_TRIGGERS, suites: closed })],
        (file) => /\.[cm]?[jt]sx?$/u.test(file) && tree.files.has(file)
      );
      const verdict = yield* exhaustive({
        axes: { file: reached },
        prop: ({ file }) =>
          Effect.sync(() => {
            const source = tree.read(file);
            const parsed = modules.get(file);
            if (parsed !== undefined) {
              assert.strictEqual(parsed.error, "", file);
              assert.deepStrictEqual(
                [...parsed.specifiers].sort(),
                babelSpecifiers(file, source),
                file
              );
            }
            const plan = selectPlan({
              files: [file],
              triggers: new Set([file]),
            });
            if (!plan.fullFormal)
              assert.deepStrictEqual(
                slotsOf(file, closed),
                Arr.map(
                  Arr.filter(
                    closed,
                    ({ closure }) => closure?.has(file) === true
                  ),
                  (suite) => suite.path
                ).sort(),
                file
              );
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));

      const isProduction = (file: string): boolean =>
        /^packages\/[^/]+\/src\//u.test(file);
      for (const { path: suite, inputs, closure = inputs } of closed)
        assert.deepStrictEqual(
          Arr.filter([...closure], isProduction),
          Arr.filter([...inputs], isProduction),
          suite
        );
      for (const file of [
        "packages/core/src/verifier/sandbox.ts",
        "packages/core/src/verifier/index.ts",
      ]) {
        const declared = Arr.map(
          Arr.filter(SUITES, ({ inputs }) => inputs.has(file)),
          (suite) => suite.path
        ).sort();
        assert.isAbove(declared.length, 0, file);
        assert.isBelow(declared.length, SUITES.length / 4, file);
        assert.deepStrictEqual(slotsOf(file, closed), declared, file);
      }

      const harnesses = Arr.filter(reached, (file) =>
        /^packages\/[^/]+\/test\/.*-harness\.ts$/u.test(file)
      );
      assert.isAbove(harnesses.length, 3);
      for (const harness of harnesses) {
        const undeclared = closeFormalSuites({
          suites: Arr.map(SUITES, (suite) => ({
            ...suite,
            inputs: new Set(
              Arr.filter([...suite.inputs], (file) => file !== harness)
            ),
          })),
          tree,
          modules,
        });
        const declared = Arr.map(
          Arr.filter(SUITES, ({ inputs }) => inputs.has(harness)),
          (suite) => suite.path
        ).sort();
        assert.isAbove(declared.length, 0, harness);
        assert.includeMembers(
          Arr.map(
            Arr.filter(
              undeclared,
              ({ closure }) => closure?.has(harness) === true
            ),
            (suite) => suite.path
          ),
          declared,
          harness
        );
        const { fullFormal } = selectPlan({
          files: [harness],
          triggers: EMPTY_TRIGGERS,
        });
        if (!fullFormal)
          assert.deepStrictEqual(
            slotsOf(harness, undeclared),
            declared,
            harness
          );
      }
    }),
  TEST_TIMEOUT_MS
);

it.effect(
  "selects suites from committed helper edits in full and blobless sparse clones",
  () =>
    Effect.gen(function* () {
      const suite = (name: string): string => `${WITNESS}/${name}.mbt.test.ts`;
      const script = ".github/scripts/select-shards.ts";
      const sources = {
        "tsconfig.json": FIXTURE_TSCONFIG,
        "docs/a.md": "a",
        "docs/b.md": "b",
        [script]: fs.readFileSync(path.join(REPO_ROOT, script), "utf8"),
        [suite("wide")]: "export {};",
        [suite("deep")]: 'import { a } from "./direct.ts";',
        [suite("alias")]: 'import "@proofseam/core/witness/aliased";',
        [`${WITNESS}/direct.ts`]: 'export * from "./second.ts";',
        [`${WITNESS}/second.ts`]: 'import "./cycle.ts"; export const a = 1;',
        [`${WITNESS}/cycle.ts`]: 'import "./second.ts"; import "./plain.js";',
        [`${WITNESS}/plain.js`]: HIDDEN_IMPORTS[0]?.("./hidden.js") ?? "",
        [`${WITNESS}/hidden.js`]: "export {};",
        [`${WITNESS}/plain.ts`]: "export {};",
        [`${WITNESS}/opaque`]: 'module.exports = require("./hidden.js");',
        [`${WITNESS}/aliased.ts`]: "export {};",
        "specs.json": JSON.stringify({
          mbt: {
            [suite("wide")]: {
              covers: ["docs/a.md"],
              breaks: Arr.take(BREAKS, 3),
            },
            [suite("deep")]: {
              covers: [suite("deep")],
              breaks: Arr.map(Arr.take(BREAKS, 2), (edit) => ({
                ...edit,
                file: suite("deep"),
              })),
            },
            [suite("alias")]: { covers: [suite("alias")] },
          },
        }),
      };
      const unscoped = (slots: string) => ({ scoped: false, slots, total: 3 });
      const cases = [
        [`${WITNESS}/direct.ts`, " ", unscoped("2")],
        [`${WITNESS}/second.ts`, " ", unscoped("2")],
        [`${WITNESS}/cycle.ts`, " ", unscoped("2")],
        [`${WITNESS}/aliased.ts`, " ", unscoped("3")],
        [`${WITNESS}/cycle.ts`, 'import "./missing.ts";', unscoped("1 2 3")],
        ...Arr.map(
          UNLOADABLE_SOURCES,
          (source) =>
            [`${WITNESS}/cycle.ts`, source, unscoped("1 2 3")] as const
        ),
        [`${WITNESS}/plain.js`, " ", unscoped("2")],
        [`${WITNESS}/hidden.js`, " ", unscoped("2")],
        [`${WITNESS}/plain.js`, undefined, unscoped("2")],
        [`${WITNESS}/plain.ts`, undefined, unscoped("2")],
        [
          `${WITNESS}/plain.js`,
          'const helper = require("./opaque");',
          unscoped("1 2 3"),
        ],
        [`${WITNESS}/hidden.js`, undefined, unscoped("1 2 3")],
        [
          `${WITNESS}/plain.js`,
          "export interface Bad { value: number }",
          unscoped("1 2 3"),
        ],
        ["docs/a.md", " ", { scoped: true, slots: "1", total: 1 }],
        ["docs/b.md", " ", undefined],
      ] as const;
      const verdict = yield* exhaustive({
        axes: { blobless: [false, true] },
        prop: ({ blobless }) =>
          Effect.sync(() => {
            withTempRoot((root) => {
              const env = {
                PATH: readPath,
                HOME: root,
                GIT_CONFIG_GLOBAL: "/dev/null",
                GIT_CONFIG_NOSYSTEM: "1",
                GIT_AUTHOR_NAME: "t",
                GIT_AUTHOR_EMAIL: "t@example.com",
                GIT_COMMITTER_NAME: "t",
                GIT_COMMITTER_EMAIL: "t@example.com",
              };
              const origin = path.join(root, "origin");
              const git = (
                cwd: string,
                ...args: ReadonlyArray<string>
              ): string =>
                Str.trim(
                  execFileSync("git", [...args], {
                    cwd,
                    env,
                    encoding: "utf8",
                    stdio: ["ignore", "pipe", "pipe"],
                  })
                );
              fs.mkdirSync(origin);
              git(origin, "init", "-q", "-b", "main");
              git(origin, "config", "uploadpack.allowFilter", "true");
              for (const [file, source] of R.toEntries(sources)) {
                fs.mkdirSync(path.join(origin, path.dirname(file)), {
                  recursive: true,
                });
                fs.writeFileSync(path.join(origin, file), source);
              }
              git(origin, "add", "-A");
              git(origin, "commit", "-q", "-m", "base");
              const base = git(origin, "rev-parse", "HEAD");
              const select = (cwd: string, label: string) => {
                const result = spawnSync(process.execPath, [script], {
                  cwd,
                  env: {
                    ...env,
                    EVENT_NAME: "pull_request",
                    BASE: base,
                    GIT_NO_LAZY_FETCH: "1",
                  },
                  encoding: "utf8",
                });
                assert.strictEqual(
                  result.status,
                  0,
                  `${label}: ${result.stderr}`
                );
                const matrix = /^matrix=(.*)$/mu.exec(result.stdout)?.[1] ?? "";
                const formal = Arr.filter(
                  decodeMatrix(matrix),
                  (entry) => entry.formal
                );
                assert.isAtMost(formal.length, 1, label);
                return {
                  fallback: Str.includes("selecting every shard")(
                    result.stderr
                  ),
                  formal: Arr.map(formal, (entry) => ({
                    scoped: entry.formal_scoped,
                    slots: entry.formal_slots,
                    total: entry.formal_total,
                  }))[0],
                };
              };
              for (const [index, [file, extra, formal]] of cases.entries()) {
                if (blobless && index !== 1 && index !== 5) continue;
                git(origin, "reset", "-q", "--hard", base);
                if (extra === undefined) fs.rmSync(path.join(origin, file));
                else fs.appendFileSync(path.join(origin, file), `\n${extra}\n`);
                git(origin, "commit", "-q", "-a", "-m", "edit");
                const clone = path.join(root, `clone-${index}`);
                if (blobless) {
                  git(
                    root,
                    "clone",
                    "-q",
                    "--filter=blob:none",
                    "--no-checkout",
                    `file://${origin}`,
                    clone
                  );
                  git(
                    clone,
                    "sparse-checkout",
                    "set",
                    "--no-cone",
                    "specs.json",
                    script
                  );
                  git(clone, "checkout", "-q", "main");
                  assert.isFalse(
                    fs.existsSync(path.join(clone, "tsconfig.json"))
                  );
                }
                assert.deepStrictEqual(
                  select(blobless ? clone : origin, file),
                  { fallback: formal?.slots === "1 2 3", formal },
                  file
                );
              }
            });
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  TEST_TIMEOUT_MS
);
