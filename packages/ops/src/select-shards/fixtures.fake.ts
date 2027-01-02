import { execFileSync } from "node:child_process";
import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";

import * as Arr from "effect/Array";

import { loadFormalSuites } from "../select-shards.ts";

export const REPO_ROOT = path.resolve(import.meta.dirname, "../../../..");
export const readPath = execFileSync("bash", ["-c", 'printf %s "$PATH"'], {
  encoding: "utf8",
});
export const replaySuite =
  "packages/core/src/verifier/kcheck-replay.mbt.test.ts";
export const EMPTY_TRIGGERS = new Set<string>();
export const SUITES = Arr.map(
  loadFormalSuites(path.join(REPO_ROOT, "specs.json")),
  (suite) => ({
    ...suite,
    closure: suite.inputs,
  })
);
export const LONGEST_SLOT_SECONDS = 100;
export const BALANCE_SECONDS = 20;
export const BREAKS = Arr.makeBy(40, () => ({
  file: "docs/a.md",
  find: "a",
  replace: "b",
}));
export const EXTRACTED_SUITES = {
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

export const withTempRoot = <A>(fn: (root: string) => A): A => {
  const root = fs.mkdtempSync(path.join(os.tmpdir(), "select-shards-mbt-"));
  try {
    return fn(root);
  } finally {
    fs.rmSync(root, { recursive: true, force: true });
  }
};

export const FAIL_CLOSED_PATHS = [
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
  "packages/ops/src/select-shards-lib/routing.ts",
  "packages/ops/src/select-shards-lib/matrix.ts",
  "packages/ops/src/select-shards-lib/cli.ts",
  "packages/ops/src/select-shards-lib/weights-run.ts",
  "packages/ops/src/select-shards-lib/weights-verifier.ts",
  "packages/ops/src/select-shards-lib/imports-parse.ts",
  "packages/ops/src/select-shards-lib/packing.ts",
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

export const UNSAFE_PATHS: ReadonlyArray<unknown> = [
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

export const BAD_GLOB_PATHS = [
  "docs/guide*.md",
  "docs/guide?.md",
  "apps/web/[id].ts",
  "apps/web/id].ts",
  "docs/{a,b}.md",
  "docs/a}.md",
  "docs/!draft.md",
  "docs/#notes.md",
] as const;

export const RAW_INVALID_SPECS_JSON = [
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

export const EXACT_ROUTES = [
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
    "rust/proofseam-kcheck/vectors/conformance/part-01.ndjson",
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
  ["packages/ops/src/eager-import-guard/policy.ts", ["packages"]],
  ["packages/ops/src/eager-import-guard/syntax.ts", ["packages"]],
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
