export const ALL_SHARDS: ReadonlyArray<string> = Object.freeze([
  "formal",
  "lean",
  "rust",
  "packages",
  "core-mbt",
]);

export const FAIL = new Set<string>([
  "packages/core/src/specs-anchors-runner.fake.ts",
  "bun.lock",
  "toolchain.manifest.json",
  ".node-version",
  ".github/workflows/ready.yml",
  "packages/ops/src/select-shards.ts",
  "lean/lakefile.toml",
  "lean/lake-manifest.json",
  "lean/lean-toolchain",
  "rust/Cargo.lock",
  "rust-toolchain.toml",
  "packages/core/src/index.ts",
  "packages/core/src/mem.ts",
  "packages/core/src/contract/index.ts",
]);

export const FAIL_BASENAME =
  /(^|\/)(package\.json|tsconfig[^/]*\.json|vite\.config\.ts|Cargo\.toml)$/u;

export const BAD_GLOB = /[*?[\]{}!#]/u;

export const FORMAL_SHARD_TARGET_SECONDS = 320;
export const SCOPED_FORMAL_SHARD_TARGET_SECONDS = 100;
export const MAX_FORMAL_SHARDS = 25;
export const MAX_CONCURRENT_JOBS = 40;
export const CORE_SHARD_COUNT = 5;
export const CORE_SHARD_TARGET_SECONDS = 80;
export const DOGFOOD_SHARD_COUNT = 2;

export const CLI_VERIFIER_SUITES: ReadonlySet<string> = new Set([
  "packages/cli/src/verify-assay-integration.mbt.test.ts",
  "packages/cli/src/verify-assay-check-integration.mbt.test.ts",
  "packages/cli/src/base-statements.mbt.test.ts",
  "packages/cli/src/empty-check.mbt.test.ts",
  "packages/cli/src/empty-run.mbt.test.ts",
  "packages/cli/src/verify-refusal.mbt.test.ts",
  "packages/cli/src/policy-check-integration.mbt.test.ts",
  "packages/cli/src/policy-diff-integration.mbt.test.ts",
  "packages/cli/src/policy-mint-integration.mbt.test.ts",
]);

export const KCHECK_REPLAY =
  "packages/core/src/verifier/kcheck-replay.mbt.test.ts";

export const OPS_VERIFIER_SUITES: ReadonlySet<string> = new Set([
  "packages/ops/src/driver-catch-guard.mbt.test.ts",
  "packages/ops/src/driver-keywords.mbt.test.ts",
  "packages/ops/src/kcheck-realize.mbt.test.ts",
  "packages/ops/src/step-limit.mbt.test.ts",
]);

export const DOGFOOD_MINT_ARTIFACTS: ReadonlyArray<readonly [string, string]> =
  [
    [
      "packages/core/src/verifier/lean-ts-conformance.jsonl",
      "proofseam.tsconformance",
    ],
    [
      "rust/proofseam-kcheck/vectors/conformance.ndjson",
      "proofseam.kcheck.conformance",
    ],
  ];

export const DOGFOOD_WEIGHTS: ReadonlyMap<string, number> = new Map([
  ["proofseam.kcheck.session", 60],
  ["proofseam.kcheck.whnfconformance", 33],
  ["proofseam.kcheck.arena", 31],
  ["proofseam.tsconformance", 34],
  ["proofseam.kcheck.conformance", 24],
  ["proofseam.kcheck.jsoncodec", 22],
  ["proofseam.strengthening", 13],
  ["proofseam.transcript", 19],
  ["proofseam.witnesssound", 8],
  ["proofseam.scope", 8],
  ["proofseam.bindingcomp", 7],
  ["proofseam.controlmatrix", 7],
  ["proofseam.quorum", 7],
  ["proofseam.kcheck.whnf", 6],
  ["proofseam.kcheck.policy", 5],
  ["proofseam.binding", 5],
  ["proofseam.sdf", 5],
  ["proofseam.rustemit", 4],
  ["proofseam.kcheck.subst", 3],
]);

export const DEFAULT_DOGFOOD_SECONDS = 2;
export const DOGFOOD_EXTRAS_SECONDS = 30;
export const DOGFOOD_MINT_STAGE_SECONDS = 30;
export const DOGFOOD_MINT_MODULES: ReadonlySet<string> = new Set(
  DOGFOOD_MINT_ARTIFACTS.map(([, mod]) => mod)
);

export const SPLIT_SUFFIX = /-\d+(?=(?:-mutants)?\.mbt\.test\.ts$)/u;
export const SUITE_START_SECONDS = 1;
export const DEFAULT_RUN_SECONDS = 0.7;

export const MAX_BUFFER = 256 * 1024 * 1024;
export const CODE_FILE = /\.[cm]?[jt]sx?$/u;
export const FOLLOWED_FILE = /\.(?:[cm]?[jt]sx?|json)$/u;
export const TYPESCRIPT_FILE = /\.(?:[cm]?ts|tsx)$/u;
export const SOURCE_ENDINGS: ReadonlyArray<string> = [
  ".ts",
  ".tsx",
  ".d.ts",
  ".js",
  ".jsx",
  ".mts",
  ".d.mts",
  ".mjs",
  ".cts",
  ".d.cts",
  ".cjs",
  ".json",
];
export const PROOF_SOURCE = /\.(?:test|fake)\.[cm]?[jt]sx?$/u;
export const CLI_TOOLING =
  /^packages\/ops\/src\/(?:compile-native|contract-lock|dogfood-|fixtures\/|merge-base|specs-anchor|vite-tasks|workflow-)/u;
export const PARSE_MODULES = "--parse-modules";
export const QUOTED =
  /"(?:[^"\\\r\n]|\\[\s\S])*"|'(?:[^'\\\r\n]|\\[\s\S])*'/uy;
export const PLAIN_TEMPLATE = /`[^`\\$]*`/uy;
export const NAME = /(?:[\p{ID_Continue}$\u200c\u200d]|\\u)+/uy;
export const PKG_CODE = /^packages\/(?:core|cli|ops)\/src\//u;

export const TCB_MANIFEST_PATH =
  "packages/ops/src/tcb-manifest-guard/tcb.manifest.json";
export const CONTRACT_LOCK_PATH = ".github/contract-lock.json";
export const BUG_REPLAY_MANIFEST_PATH =
  "packages/ops/src/bug-replay.manifest.json";
export const SPECS_PATH = "specs.json";
export const PROMISOR_KEY = "remote.origin.promisor";

export const kcheckTargets: Readonly<Record<string, ReadonlyArray<string>>> = {
  arena_boundary: ["arena"],
  conformance: ["conformance", "rules"],
  session_boundary: ["session"],
  whnf_boundary: ["whnf"],
  cli: ["stream"],
};

export const leanAuditInputs: ReadonlySet<string> = new Set([
  "packages/core/src/realize/strict-lean-audit.mbt.test.ts",
  "packages/core/src/realize/rust-crate-lean.ts",
  "packages/core/src/realize/rust-crate-exec.ts",
  "packages/core/src/verifier/verdict-axioms.ts",
  "packages/core/src/verifier/statement-inspect.ts",
  "lean/lean-toolchain",
  "packages/core/src/realize/arith-parity.mbt.test.ts",
]);
