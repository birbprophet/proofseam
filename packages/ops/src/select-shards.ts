import { execFileSync } from "node:child_process";
import { appendFileSync, readFileSync, realpathSync } from "node:fs";
import { stripTypeScriptTypes } from "node:module";
import { posix, resolve } from "node:path";
import { fileURLToPath } from "node:url";
import * as vm from "node:vm";

export const ALL_SHARDS: ReadonlyArray<string> = Object.freeze([
  "formal",
  "lean",
  "rust",
  "packages",
  "core-mbt",
]);

const FAIL = new Set<string>([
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

const FAIL_BASENAME =
  /(^|\/)(package\.json|tsconfig[^/]*\.json|vite\.config\.ts|Cargo\.toml)$/u;

const BAD_GLOB = /[*?[\]{}!#]/u;

export const FORMAL_SHARD_TARGET_SECONDS = 320;
export const SCOPED_FORMAL_SHARD_TARGET_SECONDS = 100;
export const MAX_FORMAL_SHARDS = 25;
export const MAX_CONCURRENT_JOBS = 40;
const FIXED_NON_SHARD_JOBS = 7;
export const CORE_SHARD_COUNT = 5;
export const CORE_SHARD_TARGET_SECONDS = 80;
export const DOGFOOD_SHARD_COUNT = 2;

const CLI_VERIFIER_SUITES: ReadonlySet<string> = new Set([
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

const KCHECK_REPLAY = "packages/core/src/verifier/kcheck-replay.mbt.test.ts";

const OPS_VERIFIER_SUITES: ReadonlySet<string> = new Set([
  "packages/ops/src/driver-catch-guard.mbt.test.ts",
  "packages/ops/src/driver-keywords.mbt.test.ts",
  "packages/ops/src/kcheck-realize.mbt.test.ts",
  "packages/ops/src/step-limit.mbt.test.ts",
]);

const DOGFOOD_MINT_ARTIFACTS: ReadonlyArray<readonly [string, string]> = [
  [
    "packages/core/src/verifier/lean-ts-conformance.jsonl",
    "proofseam.tsconformance",
  ],
  [
    "rust/proofseam-kcheck/vectors/conformance.ndjson",
    "proofseam.kcheck.conformance",
  ],
];

const DOGFOOD_WEIGHTS: ReadonlyMap<string, number> = new Map([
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
const DEFAULT_DOGFOOD_SECONDS = 2;
const DOGFOOD_EXTRAS_SECONDS = 30;
const DOGFOOD_MINT_STAGE_SECONDS = 30;
const DOGFOOD_MINT_MODULES: ReadonlySet<string> = new Set(
  DOGFOOD_MINT_ARTIFACTS.map(([, mod]) => mod)
);

const SPLIT_SUFFIX = /-\d+(?=(?:-mutants)?\.mbt\.test\.ts$)/u;
const SUITE_START_SECONDS = 1;
const DEFAULT_RUN_SECONDS = 0.7;
const RUN_SECONDS: ReadonlyMap<string, number> = new Map([
  ["apps/web/src/deploy-preflight.mbt.test.ts", 0.36],
  ["packages/cli/src/adversarial-revert-cost-gate.mbt.test.ts", 1.21],
  ["packages/cli/src/analyze-rust.mbt.test.ts", 1.53],
  ["packages/cli/src/analyze-scope.mbt.test.ts", 0.85],
  ["packages/cli/src/audit-timeout-cli.mbt.test.ts", 3.28],
  ["packages/cli/src/base-statements-2.mbt.test.ts", 12.63],
  ["packages/cli/src/base-statements.mbt.test.ts", 29.24],
  ["packages/cli/src/cache-hmac.mbt.test.ts", 1.38],
  ["packages/cli/src/cache-scope-key-gate.mbt.test.ts", 1.7],
  ["packages/cli/src/check-config.mbt.test.ts", 1.16],
  ["packages/cli/src/check-declared-checks.mbt.test.ts", 3.66],
  ["packages/cli/src/check-math-paths.mbt.test.ts", 1.82],
  ["packages/cli/src/cli-modes.mbt.test.ts", 1.48],
  ["packages/cli/src/config-parity-gate.mbt.test.ts", 1.37],
  ["packages/cli/src/contract-export.mbt.test.ts", 1.08],
  ["packages/cli/src/contract-gates.mbt.test.ts", 2.72],
  ["packages/cli/src/coverage.mbt.test.ts", 1.22],
  ["packages/cli/src/empty-check.mbt.test.ts", 4.78],
  ["packages/cli/src/empty-run-2.mbt.test.ts", 9.28],
  ["packages/cli/src/empty-run.mbt.test.ts", 8.71],
  ["packages/cli/src/env-binding-gate.mbt.test.ts", 1.62],
  ["packages/cli/src/formal-runner.mbt.test.ts", 3.79],
  ["packages/cli/src/host-premise-witness-gate.mbt.test.ts", 1.87],
  ["packages/cli/src/lock-command.mbt.test.ts", 1.34],
  ["packages/cli/src/planted-fault-gate.mbt.test.ts", 2.05],
  ["packages/cli/src/policy-check-integration-2.mbt.test.ts", 16.33],
  ["packages/cli/src/policy-check-integration.mbt.test.ts", 16.38],
  ["packages/cli/src/policy-diff-integration.mbt.test.ts", 32.86],
  ["packages/cli/src/policy-mint-integration.mbt.test.ts", 10.02],
  ["packages/cli/src/refinement-precondition-gate.mbt.test.ts", 1.89],
  ["packages/cli/src/stateful-drift-kinds.mbt.test.ts", 1.31],
  ["packages/cli/src/targeted-mutation-gate.mbt.test.ts", 1.33],
  ["packages/cli/src/test-receipt-integrity-gate.mbt.test.ts", 1.4],
  ["packages/cli/src/verify-assay-check-integration.mbt.test.ts", 10.84],
  ["packages/cli/src/verify-assay-integration.mbt.test.ts", 16.93],
  ["packages/cli/src/verify-assay.mbt.test.ts", 2.08],
  ["packages/cli/src/verify-deps.mbt.test.ts", 1.1],
  ["packages/cli/src/verify-refusal-2.mbt.test.ts", 9.58],
  ["packages/cli/src/verify-refusal-3.mbt.test.ts", 14.66],
  ["packages/cli/src/verify-refusal-4.mbt.test.ts", 7.44],
  ["packages/cli/src/verify-refusal.mbt.test.ts", 18.91],
  ["packages/cli/src/watch-cache-hmac.mbt.test.ts", 2.19],
  ["packages/cli/src/zero-magic-constant-cli.mbt.test.ts", 1.34],
  ["packages/core/src/contract/abi-schema-digest.mbt.test.ts", 0.37],
  ["packages/core/src/contract/adversarial-revert-cost-seam.mbt.test.ts", 0.24],
  ["packages/core/src/contract/adversarial-seam-harness-2.mbt.test.ts", 0.35],
  ["packages/core/src/contract/adversarial-seam-harness.mbt.test.ts", 0.42],
  ["packages/core/src/contract/anti-theater.mbt.test.ts", 0.46],
  ["packages/core/src/contract/cache-scope-key-seam.mbt.test.ts", 0.2],
  ["packages/core/src/contract/condition-expression.mbt.test.ts", 0.11],
  ["packages/core/src/contract/config-parity-seam.mbt.test.ts", 0.31],
  ["packages/core/src/contract/conservation-outflow-seam.mbt.test.ts", 0.28],
  ["packages/core/src/contract/contract-lock.mbt.test.ts", 0.31],
  ["packages/core/src/contract/contract.mbt.test.ts", 0.95],
  ["packages/core/src/contract/coverage-drop.mbt.test.ts", 0.48],
  ["packages/core/src/contract/cross-target-oracle.mbt.test.ts", 0.23],
  ["packages/core/src/contract/env-binding-seam.mbt.test.ts", 0.27],
  ["packages/core/src/contract/fault-strength-diff.mbt.test.ts", 0.71],
  ["packages/core/src/contract/host-premise-witness-seam.mbt.test.ts", 0.32],
  ["packages/core/src/contract/non-interference-seam.mbt.test.ts", 0.28],
  ["packages/core/src/contract/policy.mbt.test.ts", 0.98],
  ["packages/core/src/contract/proofseam-config-declared.mbt.test.ts", 0.4],
  ["packages/core/src/contract/quorum.mbt.test.ts", 0.44],
  ["packages/core/src/contract/real-entrypoint-audit.mbt.test.ts", 0.36],
  ["packages/core/src/contract/receipt-hmac.mbt.test.ts", 0.32],
  ["packages/core/src/contract/receipt-premises.mbt.test.ts", 0.23],
  ["packages/core/src/contract/receipt-reuse.mbt.test.ts", 0.38],
  [
    "packages/core/src/contract/reconciliation-convergence-seam-2.mbt.test.ts",
    0.66,
  ],
  [
    "packages/core/src/contract/reconciliation-convergence-seam.mbt.test.ts",
    0.55,
  ],
  ["packages/core/src/contract/refinement-precondition-seam.mbt.test.ts", 0.3],
  ["packages/core/src/contract/revert-persistence-seam.mbt.test.ts", 0.34],
  ["packages/core/src/contract/seek-equivalence.mbt.test.ts", 0.31],
  ["packages/core/src/contract/shell-scan-2.mbt.test.ts", 0.42],
  ["packages/core/src/contract/shell-scan.mbt.test.ts", 0.29],
  ["packages/core/src/contract/solana-tx-envelope.mbt.test.ts", 0.25],
  ["packages/core/src/contract/source-glob.mbt.test.ts", 0.27],
  ["packages/core/src/contract/step-order.mbt.test.ts", 0.6],
  ["packages/core/src/contract/strict-json.prop.test.ts", 0.28],
  ["packages/core/src/contract/targeted-mutation.mbt.test.ts", 0.43],
  ["packages/core/src/contract/test-receipt-integrity-seam.mbt.test.ts", 0.26],
  ["packages/core/src/contract/totality-seam.mbt.test.ts", 0.46],
  ["packages/core/src/contract/transcript.mbt.test.ts", 0.43],
  ["packages/core/src/contract/two-phase-oracle.mbt.test.ts", 0.35],
  ["packages/core/src/contract/workflow-pins.mbt.test.ts", 0.3],
  ["packages/core/src/contract/workflow-yaml-diff.mbt.test.ts", 0.19],
  ["packages/core/src/harness/split-suite.mbt.test.ts", 0.17],
  ["packages/core/src/realize/audit-allowlist-2.mbt.test.ts", 0.94],
  ["packages/core/src/realize/audit-allowlist.mbt.test.ts", 0.97],
  ["packages/core/src/realize/audit-runner.mbt.test.ts", 0.69],
  ["packages/core/src/realize/diff-fuzz.mbt.test.ts", 0.68],
  ["packages/core/src/realize/proc-staging-2.mbt.test.ts", 6],
  ["packages/core/src/realize/proc-staging.mbt.test.ts", 2.99],
  ["packages/core/src/realize/raw-ident.mbt.test.ts", 0.49],
  ["packages/core/src/realize/rust-guard.mbt.test.ts", 0.51],
  ["packages/core/src/realize/rust-realize-sequences.mbt.test.ts", 3.55],
  ["packages/core/src/realize/rust-realize-vectors.mbt.test.ts", 5.36],
  ["packages/core/src/realize/rust-syntax-lazy.mbt.test.ts", 0.92],
  ["packages/core/src/realize/sdf-equiv.mbt.test.ts", 3.29],
  ["packages/core/src/realize/sequence-vectors.mbt.test.ts", 0.39],
  ["packages/core/src/realize/toolchain-pins.mbt.test.ts", 0.41],
  ["packages/core/src/realize/trace-revisit.mbt.test.ts", 0.52],
  ["packages/core/src/realize/vector-policy.mbt.test.ts", 0.3],
  ["packages/core/src/realize/vectors.mbt.test.ts", 0.74],
  ["packages/core/src/realize/wasm-abi.mbt.test.ts", 0.3],
  ["packages/core/src/verifier/anti-theater-evidence.mbt.test.ts", 0.26],
  ["packages/core/src/verifier/anti-theater-mint-2.mbt.test.ts", 9.88],
  ["packages/core/src/verifier/anti-theater-mint-3.mbt.test.ts", 19.89],
  ["packages/core/src/verifier/anti-theater-mint.mbt.test.ts", 13.35],
  ["packages/core/src/verifier/assay-discovery.mbt.test.ts", 3.82],
  ["packages/core/src/verifier/assay-emitter-integration-2.mbt.test.ts", 3.15],
  ["packages/core/src/verifier/assay-emitter-integration-3.mbt.test.ts", 3.67],
  ["packages/core/src/verifier/assay-emitter-integration-4.mbt.test.ts", 8.98],
  ["packages/core/src/verifier/assay-emitter-integration.mbt.test.ts", 16.18],
  ["packages/core/src/verifier/assay-external-flags.mbt.test.ts", 0.69],
  ["packages/core/src/verifier/assay-libs.mbt.test.ts", 2.05],
  ["packages/core/src/verifier/assay-provision.mbt.test.ts", 1.34],
  ["packages/core/src/verifier/assay-universality-2.mbt.test.ts", 4.75],
  ["packages/core/src/verifier/assay-universality.mbt.test.ts", 5.18],
  ["packages/core/src/verifier/audit-rows.mbt.test.ts", 0.46],
  ["packages/core/src/verifier/axiom-closure-2.mbt.test.ts", 7.76],
  ["packages/core/src/verifier/axiom-closure-3.mbt.test.ts", 4.24],
  ["packages/core/src/verifier/axiom-closure-4.mbt.test.ts", 5.52],
  ["packages/core/src/verifier/axiom-closure.mbt.test.ts", 9.75],
  ["packages/core/src/verifier/axiom-rows.mbt.test.ts", 0.36],
  ["packages/core/src/verifier/axiom-types-2.mbt.test.ts", 14.333],
  ["packages/core/src/verifier/axiom-types.mbt.test.ts", 14.99],
  ["packages/core/src/verifier/choice-spec-2.mbt.test.ts", 9.3],
  ["packages/core/src/verifier/choice-spec-3.mbt.test.ts", 10.23],
  ["packages/core/src/verifier/choice-spec-4.mbt.test.ts", 11.84],
  ["packages/core/src/verifier/choice-spec-5.mbt.test.ts", 10.44],
  ["packages/core/src/verifier/choice-spec.mbt.test.ts", 15.47],
  ["packages/core/src/verifier/choice-target-2.mbt.test.ts", 8.44],
  ["packages/core/src/verifier/choice-target.mbt.test.ts", 3.4],
  ["packages/core/src/verifier/closure-budget-show-2.mbt.test.ts", 18.18],
  ["packages/core/src/verifier/closure-budget-show.mbt.test.ts", 16.22],
  ["packages/core/src/verifier/closure-budget.mbt.test.ts", 23.45],
  ["packages/core/src/verifier/decidable-audit-2.mbt.test.ts", 17.06],
  ["packages/core/src/verifier/decidable-audit-3.mbt.test.ts", 2.42],
  ["packages/core/src/verifier/decidable-audit-4.mbt.test.ts", 12.61],
  ["packages/core/src/verifier/decidable-audit.mbt.test.ts", 21.59],
  ["packages/core/src/verifier/driver-cache.mbt.test.ts", 3.34],
  ["packages/core/src/verifier/executable-identity.mbt.test.ts", 2.39],
  ["packages/core/src/verifier/executable-toctou.mbt.test.ts", 0.88],
  ["packages/core/src/verifier/forbidden-closure-2.mbt.test.ts", 6.51],
  ["packages/core/src/verifier/forbidden-closure.mbt.test.ts", 5.47],
  ["packages/core/src/verifier/forbidden-seam.mbt.test.ts", 27.667],
  ["packages/core/src/verifier/generated-entry-2.mbt.test.ts", 10.05],
  ["packages/core/src/verifier/generated-entry-3.mbt.test.ts", 7.73],
  ["packages/core/src/verifier/generated-entry-4.mbt.test.ts", 7.06],
  ["packages/core/src/verifier/generated-entry-5.mbt.test.ts", 6.8],
  ["packages/core/src/verifier/generated-entry-6.mbt.test.ts", 5.167],
  ["packages/core/src/verifier/generated-entry-7.mbt.test.ts", 7.17],
  ["packages/core/src/verifier/generated-entry-8.mbt.test.ts", 6.58],
  ["packages/core/src/verifier/generated-entry-9.mbt.test.ts", 7.22],
  ["packages/core/src/verifier/generated-entry.mbt.test.ts", 6.57],
  ["packages/core/src/verifier/immutability-report.mbt.test.ts", 0.31],
  ["packages/core/src/verifier/immutability-scope.mbt.test.ts", 0.67],
  ["packages/core/src/verifier/independent-kernel-receipt-2.mbt.test.ts", 6.67],
  ["packages/core/src/verifier/independent-kernel-receipt.mbt.test.ts", 3.7],
  ["packages/core/src/verifier/independent-kernel-signing.mbt.test.ts", 6.34],
  ["packages/core/src/verifier/independent-kernel.mbt.test.ts", 0.49],
  ["packages/core/src/verifier/kcheck-arena-2-mutants.mbt.test.ts", 5.79],
  ["packages/core/src/verifier/kcheck-arena-mutants.mbt.test.ts", 5.35],
  [
    "packages/core/src/verifier/kcheck-conformance-2-mutants.mbt.test.ts",
    19.333,
  ],
  [
    "packages/core/src/verifier/kcheck-conformance-3-mutants.mbt.test.ts",
    22.32,
  ],
  [
    "packages/core/src/verifier/kcheck-conformance-4-mutants.mbt.test.ts",
    25.19,
  ],
  [
    "packages/core/src/verifier/kcheck-conformance-5-mutants.mbt.test.ts",
    25.66,
  ],
  ["packages/core/src/verifier/kcheck-conformance-6-mutants.mbt.test.ts", 48],
  ["packages/core/src/verifier/kcheck-conformance-mutants.mbt.test.ts", 20.8],
  ["packages/core/src/verifier/kcheck-rules-2-mutants.mbt.test.ts", 6.66],
  ["packages/core/src/verifier/kcheck-rules-3-mutants.mbt.test.ts", 7.18],
  ["packages/core/src/verifier/kcheck-rules-4-mutants.mbt.test.ts", 10.57],
  ["packages/core/src/verifier/kcheck-rules-5-mutants.mbt.test.ts", 7.64],
  ["packages/core/src/verifier/kcheck-rules-6-mutants.mbt.test.ts", 8.4],
  ["packages/core/src/verifier/kcheck-rules-mutants.mbt.test.ts", 8.93],
  ["packages/core/src/verifier/kcheck-session-2-mutants.mbt.test.ts", 9],
  ["packages/core/src/verifier/kcheck-session-mutants.mbt.test.ts", 4.99],
  ["packages/core/src/verifier/kcheck-whnf-mutants.mbt.test.ts", 3.68],
  ["packages/core/src/verifier/lean-options-2.mbt.test.ts", 9.65],
  ["packages/core/src/verifier/lean-options-3.mbt.test.ts", 14.667],
  ["packages/core/src/verifier/lean-options-4.mbt.test.ts", 10.78],
  ["packages/core/src/verifier/lean-options.mbt.test.ts", 10.17],
  ["packages/core/src/verifier/lean-services.mbt.test.ts", 1.21],
  ["packages/core/src/verifier/lean-ts-conformance.mbt.test.ts", 0.33],
  ["packages/core/src/verifier/meta-compare-2.mbt.test.ts", 9.67],
  ["packages/core/src/verifier/meta-compare-3.mbt.test.ts", 14.9],
  ["packages/core/src/verifier/meta-compare-4.mbt.test.ts", 15.15],
  ["packages/core/src/verifier/meta-compare-5.mbt.test.ts", 3.49],
  ["packages/core/src/verifier/meta-compare-6.mbt.test.ts", 5.72],
  ["packages/core/src/verifier/meta-compare.mbt.test.ts", 31.35],
  ["packages/core/src/verifier/meta-deps-2.mbt.test.ts", 4.85],
  ["packages/core/src/verifier/meta-deps-3.mbt.test.ts", 20.1],
  ["packages/core/src/verifier/meta-deps-4.mbt.test.ts", 24.31],
  ["packages/core/src/verifier/meta-deps-5.mbt.test.ts", 24.5],
  ["packages/core/src/verifier/meta-deps.mbt.test.ts", 33.63],
  ["packages/core/src/verifier/meta-inert.mbt.test.ts", 4.42],
  ["packages/core/src/verifier/meta-policy.mbt.test.ts", 0.33],
  ["packages/core/src/verifier/meta-provenance-2.mbt.test.ts", 7.69],
  ["packages/core/src/verifier/meta-provenance.mbt.test.ts", 19.31],
  ["packages/core/src/verifier/meta-source-2.mbt.test.ts", 17.79],
  ["packages/core/src/verifier/meta-source.mbt.test.ts", 14.16],
  ["packages/core/src/verifier/module-graph-2.mbt.test.ts", 12.63],
  ["packages/core/src/verifier/module-graph.mbt.test.ts", 22.09],
  ["packages/core/src/verifier/module-workers.mbt.test.ts", 0.33],
  ["packages/core/src/verifier/name-grammar.mbt.test.ts", 0.47],
  ["packages/core/src/verifier/olean-boundary-2.mbt.test.ts", 20.55],
  ["packages/core/src/verifier/olean-boundary.mbt.test.ts", 21.13],
  ["packages/core/src/verifier/olean-deps.mbt.test.ts", 0.3],
  ["packages/core/src/verifier/olean-extension-2.mbt.test.ts", 4.3],
  ["packages/core/src/verifier/olean-extension-3.mbt.test.ts", 4.39],
  ["packages/core/src/verifier/olean-extension-4.mbt.test.ts", 5.52],
  ["packages/core/src/verifier/olean-extension.mbt.test.ts", 4.04],
  ["packages/core/src/verifier/olean-hostile.mbt.test.ts", 16.1],
  ["packages/core/src/verifier/olean-parts-2.mbt.test.ts", 14.96],
  ["packages/core/src/verifier/olean-parts.mbt.test.ts", 20.667],
  ["packages/core/src/verifier/olean-reuse-2.mbt.test.ts", 11.82],
  ["packages/core/src/verifier/olean-reuse-3.mbt.test.ts", 16.55],
  ["packages/core/src/verifier/olean-reuse.mbt.test.ts", 28],
  ["packages/core/src/verifier/olean-root-pins.mbt.test.ts", 10.31],
  ["packages/core/src/verifier/olean-roots.mbt.test.ts", 9.77],
  ["packages/core/src/verifier/option-scanner.mbt.test.ts", 0.38],
  ["packages/core/src/verifier/premise-enumeration-2.mbt.test.ts", 5.56],
  ["packages/core/src/verifier/premise-enumeration.mbt.test.ts", 4.04],
  ["packages/core/src/verifier/refusal-message.mbt.test.ts", 0.27],
  ["packages/core/src/verifier/simp-entry.mbt.test.ts", 5.58],
  ["packages/core/src/verifier/staged-exec.mbt.test.ts", 0.42],
  ["packages/core/src/verifier/statement-closure-2.mbt.test.ts", 11.98],
  ["packages/core/src/verifier/statement-closure-3.mbt.test.ts", 7.79],
  ["packages/core/src/verifier/statement-closure.mbt.test.ts", 18.46],
  ["packages/core/src/verifier/statement-immutability.mbt.test.ts", 0.25],
  ["packages/core/src/verifier/type-def-budget.mbt.test.ts", 14.94],
  ["packages/core/src/verifier/vacuity-abort.mbt.test.ts", 13.15],
  ["packages/core/src/verifier/vacuity-exhaustion-2.mbt.test.ts", 10.8],
  ["packages/core/src/verifier/vacuity-exhaustion.mbt.test.ts", 16.78],
  ["packages/core/src/verifier/vacuity-premise-2.mbt.test.ts", 6.82],
  ["packages/core/src/verifier/vacuity-premise-3.mbt.test.ts", 5.92],
  ["packages/core/src/verifier/vacuity-premise-4.mbt.test.ts", 8.8],
  ["packages/core/src/verifier/vacuity-premise-5.mbt.test.ts", 4.85],
  ["packages/core/src/verifier/vacuity-premise-6.mbt.test.ts", 7.4],
  ["packages/core/src/verifier/vacuity-premise.mbt.test.ts", 8.833],
  ["packages/core/src/witness/ast-walker.mbt.test.ts", 0.35],
  ["packages/core/src/witness/coverage.mbt.test.ts", 0.6],
  ["packages/core/src/witness/nondeterminism-2.mbt.test.ts", 0.57],
  ["packages/core/src/witness/nondeterminism-3.mbt.test.ts", 0.53],
  ["packages/core/src/witness/nondeterminism-4.mbt.test.ts", 0.37],
  ["packages/core/src/witness/nondeterminism.mbt.test.ts", 0.64],
  ["packages/core/src/witness/obligation-tautology-10.mbt.test.ts", 1.375],
  ["packages/core/src/witness/obligation-tautology-2.mbt.test.ts", 1.537],
  ["packages/core/src/witness/obligation-tautology-3.mbt.test.ts", 0.89],
  ["packages/core/src/witness/obligation-tautology-4.mbt.test.ts", 1.341],
  ["packages/core/src/witness/obligation-tautology-5.mbt.test.ts", 0.99],
  ["packages/core/src/witness/obligation-tautology-6.mbt.test.ts", 0.96],
  ["packages/core/src/witness/obligation-tautology-7.mbt.test.ts", 0.64],
  ["packages/core/src/witness/obligation-tautology-8.mbt.test.ts", 1.18],
  ["packages/core/src/witness/obligation-tautology-9.mbt.test.ts", 1.29],
  ["packages/core/src/witness/obligation-tautology.mbt.test.ts", 0.62],
  ["packages/core/src/witness/rust-std-analyze.mbt.test.ts", 0.41],
  ["packages/core/src/witness/stateful-drift.mbt.test.ts", 0.62],
  ["packages/core/src/witness/symlink-confinement.mbt.test.ts", 0.52],
  ["packages/core/src/witness/witness-staging.mbt.test.ts", 1.2],
  ["packages/core/src/witness/zero-magic-constant-2.mbt.test.ts", 0.86],
  ["packages/core/src/witness/zero-magic-constant-3.mbt.test.ts", 1.05],
  ["packages/core/src/witness/zero-magic-constant.mbt.test.ts", 1.171],
  ["packages/core/src/witness/zero-magic-limits.mbt.test.ts", 5.31],
  ["packages/ops/src/contract-lock-self-2.mbt.test.ts", 1.67],
  ["packages/ops/src/contract-lock-self.mbt.test.ts", 1.73],
  ["packages/ops/src/contract-mirror-guard.mbt.test.ts", 0.5],
  ["packages/ops/src/dogfood-lake.mbt.test.ts", 0.25],
  ["packages/ops/src/dogfood-mint-2.mbt.test.ts", 1.2],
  ["packages/ops/src/dogfood-mint.mbt.test.ts", 0.34],
  ["packages/ops/src/dogfood-receipt.mbt.test.ts", 0.43],
  ["packages/ops/src/dogfood-seal.mbt.test.ts", 1.8],
  ["packages/ops/src/dogfood-statements.mbt.test.ts", 0.23],
  ["packages/ops/src/driver-catch-guard-2.mbt.test.ts", 0.32],
  ["packages/ops/src/driver-catch-guard-3.mbt.test.ts", 0.63],
  ["packages/ops/src/driver-catch-guard-4.mbt.test.ts", 0.97],
  ["packages/ops/src/driver-catch-guard.mbt.test.ts", 0.94],
  ["packages/ops/src/driver-keywords.mbt.test.ts", 1.12],
  ["packages/ops/src/eager-import-guard.mbt.test.ts", 0.831],
  ["packages/ops/src/kcheck-realize-2.mbt.test.ts", 2.42],
  ["packages/ops/src/kcheck-realize-3.mbt.test.ts", 3.24],
  ["packages/ops/src/kcheck-realize-4.mbt.test.ts", 2.57],
  ["packages/ops/src/kcheck-realize-5.mbt.test.ts", 3.13],
  ["packages/ops/src/kcheck-realize-6.mbt.test.ts", 2.68],
  ["packages/ops/src/kcheck-realize-7.mbt.test.ts", 2.61],
  ["packages/ops/src/kcheck-realize-8.mbt.test.ts", 2.73],
  ["packages/ops/src/kcheck-realize.mbt.test.ts", 2.33],
  ["packages/ops/src/merge-base.mbt.test.ts", 2.64],
  ["packages/ops/src/rust-realize-kcheck.mbt.test.ts", 2.2],
  ["packages/ops/src/select-shards-git.mbt.test.ts", 7.36],
  ["packages/ops/src/select-shards-imports.mbt.test.ts", 2.114],
  ["packages/ops/src/select-shards.mbt.test.ts", 2.22],
  ["packages/ops/src/specs-anchors-2.mbt.test.ts", 1.99],
  ["packages/ops/src/specs-anchors-git.mbt.test.ts", 1.12],
  ["packages/ops/src/specs-anchors.mbt.test.ts", 1],
  ["packages/ops/src/step-limit.mbt.test.ts", 3.89],
  ["packages/ops/src/tcb-manifest-guard.mbt.test.ts", 0.54],
]);
const CORE_RUN_SECONDS: ReadonlyMap<string, number> = new Map([
  ["packages/cli/src/base-statements.mbt.test.ts", 60.6],
  ["packages/cli/src/empty-check.mbt.test.ts", 4.3],
  ["packages/cli/src/empty-run.mbt.test.ts", 6],
  ["packages/cli/src/policy-check-integration.mbt.test.ts", 12.2],
  ["packages/cli/src/policy-diff-integration.mbt.test.ts", 16.4],
  ["packages/cli/src/policy-mint-integration.mbt.test.ts", 11.1],
  ["packages/cli/src/verify-assay-check-integration.mbt.test.ts", 22.8],
  ["packages/cli/src/verify-assay-integration.mbt.test.ts", 21.1],
  ["packages/cli/src/verify-refusal.mbt.test.ts", 53.9],
  ["packages/core/src/verifier/anti-theater-evidence.mbt.test.ts", 0.4],
  ["packages/core/src/verifier/anti-theater-mint.mbt.test.ts", 29.9],
  ["packages/core/src/verifier/assay-discovery.mbt.test.ts", 2.1],
  ["packages/core/src/verifier/assay-emitter-integration.mbt.test.ts", 61.6],
  ["packages/core/src/verifier/assay-external-flags.mbt.test.ts", 1.1],
  ["packages/core/src/verifier/assay-libs.mbt.test.ts", 21.1],
  ["packages/core/src/verifier/assay-provision.mbt.test.ts", 5.2],
  ["packages/core/src/verifier/assay-universality.mbt.test.ts", 14.4],
  ["packages/core/src/verifier/audit-rows.mbt.test.ts", 0.7],
  ["packages/core/src/verifier/axiom-closure.mbt.test.ts", 22.7],
  ["packages/core/src/verifier/axiom-rows.mbt.test.ts", 1.5],
  ["packages/core/src/verifier/axiom-types.mbt.test.ts", 39.3],
  ["packages/core/src/verifier/choice-spec.mbt.test.ts", 22.2],
  ["packages/core/src/verifier/choice-target.mbt.test.ts", 6.1],
  ["packages/core/src/verifier/closure-budget-show.mbt.test.ts", 53.8],
  ["packages/core/src/verifier/closure-budget.mbt.test.ts", 61.8],
  ["packages/core/src/verifier/decidable-audit.mbt.test.ts", 40.1],
  ["packages/core/src/verifier/driver-cache.mbt.test.ts", 15.1],
  ["packages/core/src/verifier/executable-identity.mbt.test.ts", 0.2],
  ["packages/core/src/verifier/executable-toctou.mbt.test.ts", 1.9],
  ["packages/core/src/verifier/forbidden-closure.mbt.test.ts", 5.3],
  ["packages/core/src/verifier/forbidden-seam.mbt.test.ts", 40.6],
  ["packages/core/src/verifier/generated-entry.mbt.test.ts", 10.7],
  ["packages/core/src/verifier/immutability-report.mbt.test.ts", 0.7],
  ["packages/core/src/verifier/immutability-scope.mbt.test.ts", 7.4],
  ["packages/core/src/verifier/independent-kernel-receipt.mbt.test.ts", 4.6],
  ["packages/core/src/verifier/independent-kernel-signing.mbt.test.ts", 5.3],
  ["packages/core/src/verifier/independent-kernel.mbt.test.ts", 1.2],
  ["packages/core/src/verifier/lean-options.mbt.test.ts", 10.8],
  ["packages/core/src/verifier/lean-services.mbt.test.ts", 5.9],
  ["packages/core/src/verifier/lean-ts-conformance.mbt.test.ts", 0.2],
  ["packages/core/src/verifier/meta-compare.mbt.test.ts", 69.4],
  ["packages/core/src/verifier/meta-deps.mbt.test.ts", 61.9],
  ["packages/core/src/verifier/meta-inert.mbt.test.ts", 3.6],
  ["packages/core/src/verifier/meta-policy.mbt.test.ts", 0.6],
  ["packages/core/src/verifier/meta-provenance.mbt.test.ts", 42.2],
  ["packages/core/src/verifier/meta-source.mbt.test.ts", 46.5],
  ["packages/core/src/verifier/module-graph.mbt.test.ts", 17.3],
  ["packages/core/src/verifier/module-workers.mbt.test.ts", 0.1],
  ["packages/core/src/verifier/name-grammar.mbt.test.ts", 0.3],
  ["packages/core/src/verifier/olean-boundary.mbt.test.ts", 32.4],
  ["packages/core/src/verifier/olean-deps.mbt.test.ts", 2.4],
  ["packages/core/src/verifier/olean-extension.mbt.test.ts", 8.4],
  ["packages/core/src/verifier/olean-hostile.mbt.test.ts", 27.9],
  ["packages/core/src/verifier/olean-parts.mbt.test.ts", 21.1],
  ["packages/core/src/verifier/olean-reuse.mbt.test.ts", 38.9],
  ["packages/core/src/verifier/olean-root-pins.mbt.test.ts", 23.5],
  ["packages/core/src/verifier/olean-roots.mbt.test.ts", 7.3],
  ["packages/core/src/verifier/option-scanner.mbt.test.ts", 0.1],
  ["packages/core/src/verifier/premise-enumeration.mbt.test.ts", 11.5],
  ["packages/core/src/verifier/refusal-message.mbt.test.ts", 0.1],
  ["packages/core/src/verifier/simp-entry.mbt.test.ts", 16.9],
  ["packages/core/src/verifier/staged-exec.mbt.test.ts", 2.1],
  ["packages/core/src/verifier/statement-closure.mbt.test.ts", 19.7],
  ["packages/core/src/verifier/statement-immutability.mbt.test.ts", 0.8],
  ["packages/core/src/verifier/type-def-budget.mbt.test.ts", 19],
  ["packages/core/src/verifier/vacuity-abort.mbt.test.ts", 5.5],
  ["packages/core/src/verifier/vacuity-exhaustion.mbt.test.ts", 6.2],
  ["packages/core/src/verifier/vacuity-premise.mbt.test.ts", 9.7],
  ["packages/core/src/witness/ast-walker.mbt.test.ts", 1.5],
  ["packages/core/src/witness/nondeterminism.mbt.test.ts", 10.7],
  ["packages/core/src/witness/obligation-tautology.mbt.test.ts", 44.5],
  ["packages/core/src/witness/symlink-confinement.mbt.test.ts", 0.1],
  ["packages/core/src/witness/witness-staging.mbt.test.ts", 3.9],
  ["packages/core/src/witness/zero-magic-constant.mbt.test.ts", 15.1],
  ["packages/core/src/witness/zero-magic-limits.mbt.test.ts", 6],
  ["packages/ops/src/driver-catch-guard.mbt.test.ts", 12.5],
  ["packages/ops/src/driver-keywords.mbt.test.ts", 1.3],
  ["packages/ops/src/kcheck-realize.mbt.test.ts", 17.5],
  ["packages/ops/src/step-limit.mbt.test.ts", 26.8],
]);

type JsonValue =
  | null
  | boolean
  | number
  | string
  | ReadonlyArray<JsonValue>
  | { readonly [key: string]: JsonValue };

const parseStrictJson = (input: string): JsonValue => {
  let i = 0;
  const len = input.length;
  const skipWs = (): void => {
    while (i < len) {
      const ch = input.charCodeAt(i);
      if (ch === 0x20 || ch === 0x09 || ch === 0x0a || ch === 0x0d) i += 1;
      else break;
    }
  };
  const expect = (ch: string): void => {
    if (input[i] !== ch) throw new Error(`expected '${ch}' at offset ${i}`);
    i += 1;
  };
  const parseHex4 = (): number => {
    const slice = input.slice(i, i + 4);
    if (!/^[0-9a-fA-F]{4}$/u.test(slice))
      throw new Error(`invalid unicode escape at offset ${i}`);
    i += 4;
    return Number.parseInt(slice, 16);
  };
  const parseString = (): string => {
    expect('"');
    let out = "";
    while (i < len) {
      const code = input.charCodeAt(i);
      if (code === 0x22) {
        i += 1;
        return out;
      }
      if (code < 0x20)
        throw new Error(`unescaped control character at offset ${i}`);
      if (code === 0x5c) {
        i += 1;
        const esc = input[i];
        i += 1;
        if (esc === '"' || esc === "\\" || esc === "/") out += esc;
        else if (esc === "b") out += "\b";
        else if (esc === "f") out += "\f";
        else if (esc === "n") out += "\n";
        else if (esc === "r") out += "\r";
        else if (esc === "t") out += "\t";
        else if (esc === "u") {
          const unit = parseHex4();
          if (unit >> 10 === 0x36) {
            if (input[i] !== "\\" || input[i + 1] !== "u")
              throw new Error(`missing low surrogate at offset ${i}`);
            i += 2;
            const low = parseHex4();
            if (low >> 10 !== 0x37)
              throw new Error(`invalid low surrogate at offset ${i}`);
            out += String.fromCharCode(unit, low);
          } else if (unit >> 10 === 0x37) {
            throw new Error(`unexpected low surrogate at offset ${i}`);
          } else {
            out += String.fromCharCode(unit);
          }
        } else {
          throw new Error(`invalid escape at offset ${i}`);
        }
      } else {
        out += input[i] ?? "";
        i += 1;
      }
    }
    throw new Error("unterminated string");
  };
  const parseNumber = (): number => {
    const rest = input.slice(i);
    const match = /^-?(?:0|[1-9]\d*)(?:\.\d+)?(?:[eE][+-]?\d+)?/u.exec(rest);
    if (match === null) throw new Error(`invalid number at offset ${i}`);
    i += match[0].length;
    const value = Number(match[0]);
    if (!Number.isFinite(value))
      throw new Error(`non-finite number at offset ${i}`);
    return value;
  };
  const parseLiteral = (
    text: string,
    value: null | boolean
  ): null | boolean => {
    if (!input.startsWith(text, i))
      throw new Error(`unexpected token at offset ${i}`);
    i += text.length;
    return value;
  };
  const parseValue = (depth: number): JsonValue => {
    if (depth > 64) throw new Error("json nesting too deep");
    skipWs();
    const ch = input[i];
    if (ch === "{") {
      i += 1;
      const entries = new Map<string, JsonValue>();
      skipWs();
      if (input[i] === "}") {
        i += 1;
        return {};
      }
      for (;;) {
        skipWs();
        const key = parseString();
        if (key === "__proto__" || entries.has(key))
          throw new Error(`invalid or duplicate json key: ${key}`);
        skipWs();
        expect(":");
        entries.set(key, parseValue(depth + 1));
        skipWs();
        if (input[i] === "}") {
          i += 1;
          return Object.fromEntries(entries);
        }
        expect(",");
      }
    }
    if (ch === "[") {
      i += 1;
      const arr: Array<JsonValue> = [];
      skipWs();
      if (input[i] === "]") {
        i += 1;
        return arr;
      }
      for (;;) {
        arr.push(parseValue(depth + 1));
        skipWs();
        if (input[i] === "]") {
          i += 1;
          return arr;
        }
        expect(",");
      }
    }
    if (ch === '"') return parseString();
    if (ch === "t") return parseLiteral("true", true);
    if (ch === "f") return parseLiteral("false", false);
    if (ch === "n") return parseLiteral("null", null);
    return parseNumber();
  };
  const result = parseValue(0);
  skipWs();
  if (i !== len) throw new Error(`trailing json content at offset ${i}`);
  return result;
};

type JsonVal =
  | undefined
  | null
  | boolean
  | number
  | string
  | ReadonlyArray<JsonVal>
  | { readonly [key: string]: JsonVal };
type JsonRec = Readonly<Record<string, JsonVal>>;

const isRecord = (v: unknown): v is JsonRec =>
  v !== null && typeof v === "object" && !Array.isArray(v);

export const isUnsafePath = (f: unknown): boolean =>
  typeof f !== "string" ||
  /[\\\p{Cc}]/u.test(f) ||
  f.split("/").some((part) => part === "" || part === "." || part === "..");

const checkKeys = (obj: JsonRec, allowed: ReadonlyArray<string>): void => {
  for (const key of Object.keys(obj)) {
    if (!allowed.includes(key)) throw new Error(`unexpected key: ${key}`);
  }
};

const putTrigger = (p: unknown, triggers: Set<string>): void => {
  if (typeof p !== "string" || isUnsafePath(p) || BAD_GLOB.test(p))
    throw new Error(`invalid trigger path: ${String(p)}`);
  triggers.add(p);
};

const putTriggers = (arr: unknown, triggers: Set<string>): void => {
  if (!Array.isArray(arr)) throw new Error("expected trigger array");
  for (const p of arr) putTrigger(p, triggers);
};

export const parseSpecsTriggers = (raw: unknown): Set<string> => {
  const triggers = new Set<string>();
  if (!isRecord(raw)) throw new Error("specs.json must be an object");
  checkKeys(raw, ["critical", "specs", "mbt"]);
  if (raw["critical"] !== undefined) putTriggers(raw["critical"], triggers);
  const groups: ReadonlyArray<readonly [string, ReadonlyArray<string>]> = [
    [
      "specs",
      [
        "covers",
        "mode",
        "minStates",
        "minStatesReason",
        "designOnly",
        "timeoutSeconds",
        "conform",
        "mutations",
        "twinTestRef",
        "synced",
      ],
    ],
    ["mbt", ["covers", "breaks", "timeoutSeconds"]],
  ];
  for (const [group, entryKeys] of groups) {
    const section = raw[group];
    if (section === undefined) continue;
    if (!isRecord(section)) throw new Error(`${group} must be an object`);
    for (const [entryPath, entry] of Object.entries(section)) {
      putTrigger(entryPath, triggers);
      if (!isRecord(entry))
        throw new Error(`${group}.${entryPath} must be object`);
      checkKeys(entry, entryKeys);
      if (entry["covers"] !== undefined) putTriggers(entry["covers"], triggers);
      const timeoutSeconds = entry["timeoutSeconds"];
      if (
        timeoutSeconds !== undefined &&
        (typeof timeoutSeconds !== "number" ||
          !Number.isInteger(timeoutSeconds) ||
          timeoutSeconds < 1 ||
          timeoutSeconds > 120)
      )
        throw new Error("invalid timeoutSeconds");
      const conform = entry["conform"];
      if (conform !== undefined) {
        if (!isRecord(conform)) throw new Error("invalid conform");
        checkKeys(conform, [
          "model",
          "trace",
          "maxHidden",
          "requireAllFields",
          "requireAllActions",
          "requireActions",
        ]);
        putTrigger(conform["trace"], triggers);
      }
      const mutations = entry["mutations"];
      if (mutations !== undefined) {
        if (!isRecord(mutations)) throw new Error("invalid mutations");
        checkKeys(mutations, ["model", "switches"]);
        const switches = mutations["switches"];
        if (!Array.isArray(switches) || switches.length === 0)
          throw new Error("invalid switches");
        for (const fault of switches) {
          if (!isRecord(fault)) throw new Error("invalid switch");
          checkKeys(fault, ["const", "violates"]);
          if (
            typeof fault["const"] !== "string" ||
            typeof fault["violates"] !== "string"
          )
            throw new Error("invalid mutation target");
        }
      }
      const twin = entry["twinTestRef"];
      if (twin !== undefined) {
        if (!isRecord(twin)) throw new Error("twinTestRef must be an object");
        checkKeys(twin, ["path", "test"]);
        putTrigger(twin["path"], triggers);
      }
      const synced = entry["synced"];
      if (synced !== undefined) {
        if (!isRecord(synced)) throw new Error("synced must be an object");
        for (const syncedPath of Object.keys(synced))
          putTrigger(syncedPath, triggers);
      }
      const breaks = entry["breaks"];
      if (breaks !== undefined) {
        if (!Array.isArray(breaks)) throw new Error("breaks must be an array");
        for (const brk of breaks) {
          if (!isRecord(brk)) throw new Error("break must be an object");
          checkKeys(brk, ["file", "find", "replace", "killedBy"]);
          const killedBy = brk["killedBy"];
          if (
            killedBy !== undefined &&
            (typeof killedBy !== "string" || killedBy.trim() === "")
          )
            throw new Error("killedBy must be a non-blank string");
          putTrigger(brk["file"], triggers);
        }
      }
    }
  }
  return triggers;
};

export const twinInputsOf = (raw: unknown): ReadonlySet<string> => {
  if (!isRecord(raw) || !isRecord(raw["specs"])) return new Set();
  const specs = Object.fromEntries(
    Object.entries(raw["specs"]).filter(
      ([, entry]) => isRecord(entry) && entry["twinTestRef"] !== undefined
    )
  );
  return parseSpecsTriggers({ specs });
};

const readSpecs = (filePath: string): unknown =>
  parseStrictJson(readFileSync(filePath, "utf8"));

export const loadSpecsTriggers = (filePath = "specs.json"): Set<string> =>
  parseSpecsTriggers(readSpecs(filePath));

export interface FormalSuite {
  readonly path: string;
  readonly breaks: number;
  readonly inputs: ReadonlySet<string>;
  readonly closure?: ReadonlySet<string>;
}

export const parseFormalSuites = (raw: unknown): ReadonlyArray<FormalSuite> => {
  parseSpecsTriggers(raw);
  const mbt = isRecord(raw) ? raw["mbt"] : undefined;
  if (!isRecord(mbt)) return [];
  return Object.entries(mbt).map(([path, entry]) => {
    const inputs = parseSpecsTriggers({ mbt: { [path]: entry } });
    const breaks = isRecord(entry) ? entry["breaks"] : undefined;
    return { path, breaks: Array.isArray(breaks) ? breaks.length : 0, inputs };
  });
};

export const loadFormalSuites = (
  filePath = "specs.json"
): ReadonlyArray<FormalSuite> => parseFormalSuites(readSpecs(filePath));

const MAX_BUFFER = 256 * 1024 * 1024;
const CODE_FILE = /\.[cm]?[jt]sx?$/u;
const FOLLOWED_FILE = /\.(?:[cm]?[jt]sx?|json)$/u;
const TYPESCRIPT_FILE = /\.(?:[cm]?ts|tsx)$/u;
const SOURCE_ENDINGS: ReadonlyArray<string> = [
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
const PACKAGE_IMPORT =
  /^(?:(?:node|bun):)?(?:@[\w.~-]+\/)?[\w~-][\w.~-]*(?:\/(?!\.{1,2}(?:\/|$))[\w.+-]+)*$/u;
const PROOF_SOURCE = /\.(?:test|fake)\.[cm]?[jt]sx?$/u;
const PRODUCTION_SOURCE =
  /^packages\/(?!ops\/)[^/]+\/src\/(?!.*\.(?:test|fake)\.)/u;
const CLI_TOOLING =
  /^packages\/ops\/src\/(?:compile-native|contract-lock|dogfood-|fixtures\/|merge-base|specs-anchor|vite-tasks|workflow-)/u;
const PARSE_MODULES = "--parse-modules";
const GAPS: ReadonlyArray<RegExp> = [
  /\s+/uy,
  /\/\/[^\r\n\u2028\u2029]*/uy,
  /\/\*[\s\S]*?\*\//uy,
];
const QUOTED = /"(?:[^"\\\r\n]|\\[\s\S])*"|'(?:[^'\\\r\n]|\\[\s\S])*'/uy;
const PLAIN_TEMPLATE = /`[^`\\$]*`/uy;
const NAME = /(?:[\p{ID_Continue}$\u200c\u200d]|\\u)+/uy;

interface ModuleImports {
  readonly error: string;
  readonly specifiers: ReadonlyArray<string>;
}

const textAt = (pattern: RegExp, source: string, at: number): string => {
  pattern.lastIndex = at;
  return pattern.exec(source)?.[0] ?? "";
};

const skipGaps = (source: string, start: number): number => {
  let at = start;
  for (;;) {
    const from = at;
    for (const gap of GAPS) at += textAt(gap, source, at).length;
    if (at === from) return at;
  }
};

const decodeQuoted = (quoted: string): string => {
  const [request] = new vm.SourceTextModule(`import ${quoted}`).moduleRequests;
  if (request === undefined) throw new Error("unreadable module specifier");
  return request.specifier;
};

const callSpecifier = (source: string, open: number): string => {
  if (source[open] !== "(")
    throw new Error(`unsupported module loader at ${open}`);
  const at = skipGaps(source, open + 1);
  const quoted = textAt(QUOTED, source, at);
  const literal = quoted || textAt(PLAIN_TEMPLATE, source, at);
  const next = source[skipGaps(source, at + literal.length)] ?? "";
  if (literal === "" || !/[),]/u.test(next))
    throw new Error(`unsupported import call at ${open}`);
  return quoted === "" ? literal.slice(1, -1) : decodeQuoted(quoted);
};

const erasedSpecifier = (source: string, start: number): string | undefined => {
  let at = skipGaps(source, start);
  if (source[at] === "(") return callSpecifier(source, at);
  let previous = "from";
  for (;;) {
    const quoted = textAt(QUOTED, source, at);
    if (quoted !== "" && previous === "from") return decodeQuoted(quoted);
    const token =
      quoted || textAt(NAME, source, at) || textAt(/[{},*]/uy, source, at);
    if (previous === "}" && token !== "from" && token !== ",") return undefined;
    if (token === "") throw new Error(`unsupported type import at ${start}`);
    previous = token;
    at = skipGaps(source, at + token.length);
  }
};

const isErasedExportList = (source: string, start: number): boolean => {
  const at = skipGaps(source, start);
  const type = textAt(NAME, source, at) === "type" ? "type".length : 0;
  return /[{*]/u.test(source[skipGaps(source, at + type)] ?? "");
};

const parsesAsModule = (source: string): boolean => {
  try {
    return new vm.SourceTextModule(source).status === "unlinked";
  } catch {
    return false;
  }
};

const skipBackGaps = (source: string, index: number): number => {
  let at = index - 1;
  while (at >= 0 && /\s/u.test(source[at] ?? "")) at -= 1;
  return at;
};

const isPropertyKey = (code: string, index: number, open: number): boolean => {
  if (code[open] !== ":") return false;
  const prev = code[skipBackGaps(code, index)] ?? "";
  return prev === "{" || prev === ",";
};

const hasLocalRequireBinding = (code: string): boolean =>
  /(?:^|[;{}])\s*(?:const|let|var)\s+require\s*=\s*(?!require\b|createRequire\b|module\b)/mu.test(
    code
  );

const isExternalPackageSpecifier = (specifier: string): boolean =>
  PACKAGE_IMPORT.test(specifier) &&
  !/^@proofseam(?:\/|$)/u.test(specifier) &&
  !/^(?:node:)?module(?:\/|$)/u.test(specifier);

const isUnmaskedToken = (code: string, index: number, end: number): boolean =>
  !parsesAsModule(`${code.slice(0, index)}1 1${code.slice(end)}`);

const matchToken = (
  code: string,
  start: number,
  token: string
): number | undefined => {
  const at = skipGaps(code, start);
  if (!code.startsWith(token, at)) return undefined;
  const end = at + token.length;
  if (/^\w+$/u.test(token) && /[\p{ID_Continue}$]/u.test(code[end] ?? ""))
    return undefined;
  return end;
};

const matchImportMetaUrlCall = (
  code: string,
  open: number
): number | undefined => {
  if (code[open] !== "(") return undefined;
  let at: number | undefined = open + 1;
  for (const token of ["import", ".", "meta", ".", "url", ")"]) {
    at = matchToken(code, at, token);
    if (at === undefined) return undefined;
  }
  return at;
};

const isUnaliasedModuleCreateRequireImport = (
  code: string,
  index: number,
  end: number
): boolean => {
  const after = skipGaps(code, end);
  if (code[after] !== "," && code[after] !== "}") return false;
  const before = skipBackGaps(code, index);
  if (code[before] !== "{" && code[before] !== ",") return false;
  let back = before;
  while (back >= 0 && code[back] !== "{") {
    const ch = code[back] ?? "";
    if (ch === "," || /[\p{ID_Continue}$]/u.test(ch)) {
      back = skipBackGaps(code, back);
      continue;
    }
    if (ch === '"' || ch === "'") {
      const quote = ch;
      back -= 1;
      while (back >= 0 && code[back] !== quote) {
        if (code[back - 1] === "\\") back -= 2;
        else back -= 1;
      }
      if (back < 0) return false;
      back = skipBackGaps(code, back);
      continue;
    }
    return false;
  }
  if (back < 0 || code[back] !== "{") return false;
  const beforeBrace = skipBackGaps(code, back);
  const importStart = beforeBrace - "import".length + 1;
  if (
    importStart < 0 ||
    !code.startsWith("import", importStart) ||
    /[\p{ID_Continue}$]/u.test(code[importStart - 1] ?? "")
  )
    return false;
  const prevBeforeImport = skipBackGaps(code, importStart);
  if (prevBeforeImport >= 0 && code[prevBeforeImport] === ".") return false;
  let fwd = after;
  while (fwd < code.length && code[fwd] !== "}") {
    const tok =
      textAt(QUOTED, code, fwd) ||
      textAt(NAME, code, fwd) ||
      textAt(/,/uy, code, fwd);
    if (tok === "") return false;
    fwd = skipGaps(code, fwd + tok.length);
  }
  if (code[fwd] !== "}") return false;
  const fromAt = matchToken(code, fwd + 1, "from");
  if (fromAt === undefined) return false;
  const specAt = skipGaps(code, fromAt);
  const quoted = textAt(QUOTED, code, specAt);
  if (quoted === "") return false;
  const spec = decodeQuoted(quoted);
  return spec === "node:module" || spec === "module";
};

const matchConstBindingBefore = (
  code: string,
  index: number
): { readonly name: string; readonly nameStart: number } | undefined => {
  const eq = skipBackGaps(code, index);
  if (eq < 0 || code[eq] !== "=") return undefined;
  const beforeEq = code[eq - 1] ?? "";
  if (
    beforeEq === "=" ||
    beforeEq === "!" ||
    beforeEq === "<" ||
    beforeEq === ">"
  )
    return undefined;
  const nameEnd = skipBackGaps(code, eq) + 1;
  if (nameEnd <= 0) return undefined;
  let nameStart = nameEnd;
  while (nameStart > 0 && /[\p{ID_Continue}$]/u.test(code[nameStart - 1] ?? ""))
    nameStart -= 1;
  const name = code.slice(nameStart, nameEnd);
  if (
    !/^[A-Za-z_$][A-Za-z0-9_$]*$/u.test(name) ||
    name === "require" ||
    name === "createRequire" ||
    name === "import" ||
    name === "export"
  )
    return undefined;
  const constEnd = skipBackGaps(code, nameStart) + 1;
  const constStart = constEnd - "const".length;
  if (
    constStart < 0 ||
    !code.startsWith("const", constStart) ||
    /[\p{ID_Continue}$]/u.test(code[constStart - 1] ?? "")
  )
    return undefined;
  if (!parsesAsModule(`${code.slice(0, constStart)};${code.slice(constStart)}`))
    return undefined;
  return { name, nameStart };
};

const collectCreateRequireSpecifiers = (
  code: string
): ReadonlyArray<string> => {
  let imported = false;
  const loaders = new Map<string, number>();
  const specifiers: Array<string> = [];
  for (const { 0: word, index } of code.matchAll(/\bcreateRequire\b/gu)) {
    const end = index + word.length;
    if (!isUnmaskedToken(code, index, end)) continue;
    if (isUnaliasedModuleCreateRequireImport(code, index, end)) {
      imported = true;
      continue;
    }
    if (code[skipBackGaps(code, index)] === ".")
      throw new Error(`unsupported module loader at ${index}`);
    const open = skipGaps(code, end);
    const afterCall = matchImportMetaUrlCall(code, open);
    if (afterCall === undefined)
      throw new Error(`unsupported module loader at ${open}`);
    const next = skipGaps(code, afterCall);
    if (code[next] === "(") {
      const spec = callSpecifier(code, next);
      if (!isExternalPackageSpecifier(spec))
        throw new Error(`unsupported module loader at ${next}`);
      specifiers.push(spec);
      continue;
    }
    if (code[next] === "." || code[next] === "?" || code[next] === "[")
      throw new Error(`unsupported module loader at ${next}`);
    const binding = matchConstBindingBefore(code, index);
    if (binding === undefined || loaders.has(binding.name))
      throw new Error(`unsupported module loader at ${index}`);
    loaders.set(binding.name, binding.nameStart);
  }
  if (!imported) throw new Error("unsupported module loader");
  for (const [name, declStart] of loaders) {
    const escaped = name.replaceAll("$", "\\$");
    const identPattern = new RegExp(
      `(?<![\\p{ID_Continue}$])${escaped}(?![\\p{ID_Continue}$])`,
      "gu"
    );
    for (const { index: pos } of code.matchAll(identPattern)) {
      if (pos === declStart) continue;
      if (!isUnmaskedToken(code, pos, pos + name.length)) continue;
      if (code[skipBackGaps(code, pos)] === ".")
        throw new Error(`unsupported module loader at ${pos}`);
      let open = skipGaps(code, pos + name.length);
      if (code.startsWith("?.", open)) open = skipGaps(code, open + 2);
      const spec = callSpecifier(code, open);
      if (!isExternalPackageSpecifier(spec))
        throw new Error(`unsupported module loader at ${open}`);
      specifiers.push(spec);
    }
  }
  return specifiers;
};

const erasedKeywordOffsets = (
  source: string,
  code: string
): ReadonlySet<number> => {
  const offsets = new Set<number>();
  let i = 0;
  while (i < source.length) {
    if (source[i] === code[i]) {
      i += 1;
      continue;
    }
    let j = i;
    let lastDiff = i;
    while (j < source.length) {
      if (source[j] !== code[j]) lastDiff = j;
      else if (!/\s/u.test(source[j] ?? "")) break;
      j += 1;
    }
    const spanEnd = lastDiff + 1;
    let at = i;
    const templateBraces: Array<number> = [];
    const scanTemplate = (start: number): number => {
      let pos = start;
      while (pos < spanEnd) {
        const ch = source[pos];
        if (ch === "\\") {
          pos += 2;
          continue;
        }
        if (ch === "`") return pos + 1;
        if (ch === "$" && source[pos + 1] === "{") {
          templateBraces.push(0);
          return pos + 2;
        }
        pos += 1;
      }
      throw new Error(`unterminated type template at ${start}`);
    };
    while (at < spanEnd) {
      const ch = source[at] ?? "";
      if (/\s/u.test(ch)) {
        at += 1;
        continue;
      }
      if (source.startsWith("//", at)) {
        at += 2;
        while (at < spanEnd && !/[\r\n\u2028\u2029]/u.test(source[at] ?? ""))
          at += 1;
        continue;
      }
      if (source.startsWith("/*", at)) {
        const close = source.indexOf("*/", at + 2);
        if (close < 0 || close + 2 > spanEnd)
          throw new Error(`unterminated type comment at ${at}`);
        at = close + 2;
        continue;
      }
      if (ch === '"' || ch === "'") {
        const quote = ch;
        let pos = at + 1;
        let closed = false;
        while (pos < spanEnd) {
          const c = source[pos];
          if (c === "\\") {
            pos += 2;
            continue;
          }
          if (c === quote) {
            pos += 1;
            closed = true;
            break;
          }
          if (c === "\r" || c === "\n") break;
          pos += 1;
        }
        if (!closed) throw new Error(`unterminated type string at ${at}`);
        at = pos;
        continue;
      }
      if (ch === "`") {
        at = scanTemplate(at + 1);
        continue;
      }
      if (templateBraces.length > 0) {
        const top = templateBraces.length - 1;
        if (ch === "{") {
          templateBraces[top] = (templateBraces[top] ?? 0) + 1;
          at += 1;
          continue;
        }
        if (ch === "}") {
          const depth = templateBraces[top] ?? 0;
          if (depth === 0) {
            templateBraces.pop();
            at = scanTemplate(at + 1);
          } else {
            templateBraces[top] = depth - 1;
            at += 1;
          }
          continue;
        }
      }
      const ident = textAt(NAME, source, at);
      if (ident !== "") {
        if (ident === "import" || ident === "export") offsets.add(at);
        at += ident.length;
        continue;
      }
      at += 1;
    }
    if (templateBraces.length > 0)
      throw new Error(`unterminated type template at ${i}`);
    i = spanEnd;
  }
  return offsets;
};

const findSpecifiers = (
  file: string,
  source: string,
  allowProdRequire = false
): ReadonlySet<string> => {
  const code = TYPESCRIPT_FILE.test(file)
    ? stripTypeScriptTypes(source)
    : source;
  if (code.length !== source.length)
    throw new Error("type stripping moved the source");
  for (const { 0: escape, 1: short, 2: long, index } of code.matchAll(
    /\\u(?:00([0-7][\da-f])|\{0*([0-7]?[\da-f])\})/giu
  )) {
    const hex = `\\x${(short ?? long ?? "").padStart(2, "0")}`;
    const end = index + escape.length;
    if (!parsesAsModule(`${code.slice(0, index)}${hex}${code.slice(end)}`))
      throw new Error(`unsupported escaped name at ${index}`);
  }
  const { moduleRequests } = new vm.SourceTextModule(code);
  const found = new Set(moduleRequests.map(({ specifier }) => specifier));
  const importsModule = [...found].some(
    (s) => s === "module" || s === "node:module"
  );
  const localRequire =
    allowProdRequire && !importsModule && hasLocalRequireBinding(code);
  let erasedKeywords: ReadonlySet<number> | undefined;
  let hasCreateRequire = false;
  for (const { 0: word, index } of source.matchAll(
    /\b(?:import|export|require|createRequire)\b/gu
  )) {
    const end = index + word.length;
    if (!code.startsWith(word, index)) {
      if (word === "require" || word === "createRequire") continue;
      erasedKeywords ??= erasedKeywordOffsets(source, code);
      if (!erasedKeywords.has(index)) continue;
      if (word === "export" && !isErasedExportList(source, end)) continue;
      const erased = erasedSpecifier(source, end);
      if (erased !== undefined) found.add(erased);
      continue;
    }
    if (word === "createRequire") {
      if (isUnmaskedToken(code, index, end)) hasCreateRequire = true;
      continue;
    }
    let open = skipGaps(code, end);
    if (word === "require" && code.startsWith("?.", open))
      open = skipGaps(code, open + 2);
    if (word === "export" || (word === "import" && code[open] !== "("))
      continue;
    if (
      allowProdRequire &&
      word === "require" &&
      (localRequire || isPropertyKey(code, index, open))
    )
      continue;
    const masked = `${code.slice(0, index)}1 1${code.slice(end)}`;
    if (!parsesAsModule(masked)) found.add(callSpecifier(code, open));
  }
  if (hasCreateRequire)
    for (const spec of collectCreateRequireSpecifiers(code)) found.add(spec);
  return found;
};

const parseTexts = (
  input: string,
  width: number
): ReadonlyArray<ReadonlyArray<string>> => {
  const rows = parseStrictJson(input);
  if (!Array.isArray(rows)) throw new Error("expected module rows");
  return rows.map((row: unknown) => {
    const texts: ReadonlyArray<unknown> = Array.isArray(row) ? row : [];
    const strings = texts.filter((text) => typeof text === "string");
    if (strings.length < width || strings.length !== texts.length)
      throw new Error("invalid module row");
    return strings;
  });
};

const parseModules = (input: string, allowProdRequire = false): string =>
  JSON.stringify(
    parseTexts(input, 2).map(([file = "", source = ""]) => {
      try {
        return [
          file,
          "",
          ...findSpecifiers(
            file,
            source,
            allowProdRequire && PRODUCTION_SOURCE.test(file)
          ),
        ];
      } catch (cause) {
        return [file, String(cause)];
      }
    })
  );

const runReadModules = (
  sources: ReadonlyArray<readonly [file: string, source: string]>,
  allowProdRequire: boolean
): ReadonlyMap<string, ModuleImports> => {
  const output = execFileSync(
    process.execPath,
    [
      "--no-warnings",
      "--experimental-vm-modules",
      fileURLToPath(import.meta.url),
      PARSE_MODULES,
      ...(allowProdRequire ? ["--production"] : []),
    ],
    {
      encoding: "utf8",
      input: JSON.stringify(sources),
      maxBuffer: MAX_BUFFER,
      stdio: ["pipe", "pipe", "pipe"],
    }
  );
  return new Map(
    parseTexts(output, 2).map(([file = "", error = "", ...specifiers]) => [
      file,
      { error, specifiers },
    ])
  );
};

export const readModules = (
  sources: ReadonlyArray<readonly [file: string, source: string]>
): ReadonlyMap<string, ModuleImports> => runReadModules(sources, false);

export const readProductionModules = (
  sources: ReadonlyArray<readonly [file: string, source: string]>
): ReadonlyMap<string, ModuleImports> => runReadModules(sources, true);

export interface SourceTree {
  readonly files: ReadonlySet<string>;
  readonly symlinks: ReadonlySet<string>;
  readonly read: (path: string) => string;
}

const refuseSymlink = (path: string, symlinks: ReadonlySet<string>): void => {
  const segments = path.split("/");
  const linked = segments.some((_, index) =>
    symlinks.has(segments.slice(0, index + 1).join("/"))
  );
  if (linked) throw new Error(`unsupported symbolic link: ${path}`);
};

export const helperFiles = (
  tree: SourceTree
): ReadonlyArray<readonly [file: string, source: string]> =>
  [...tree.files]
    .filter((file) => CODE_FILE.test(file) && !PRODUCTION_SOURCE.test(file))
    .map((file) => [file, tree.read(file)]);

const readAliases = (
  tree: SourceTree
): ReadonlyArray<readonly [string, string]> => {
  const config = parseStrictJson(tree.read("tsconfig.json"));
  const options = isRecord(config) ? config["compilerOptions"] : undefined;
  const paths = isRecord(options) ? options["paths"] : undefined;
  if (!isRecord(paths)) throw new Error("tsconfig.json must declare paths");
  return Object.entries(paths).map(([alias, targets]) => {
    const target: unknown = Array.isArray(targets) ? targets[0] : undefined;
    if (
      !Array.isArray(targets) ||
      targets.length !== 1 ||
      typeof target !== "string" ||
      !target.startsWith("./") ||
      alias.split("*").length > 2 ||
      alias.split("*").length !== target.split("*").length
    )
      throw new Error(`unsupported tsconfig path: ${alias}`);
    return [alias, target.slice(2)] as const;
  });
};

const resolveAlias = (
  specifier: string,
  aliases: ReadonlyArray<readonly [string, string]>
): string | undefined => {
  const exact = aliases.find(([alias]) => alias === specifier);
  if (exact !== undefined) return exact[1];
  let best: { readonly size: number; readonly path: string } | undefined;
  for (const [alias, target] of aliases) {
    const [head = "", tail] = alias.split("*");
    if (
      tail !== undefined &&
      head.length > (best?.size ?? -1) &&
      specifier.length >= head.length + tail.length &&
      specifier.startsWith(head) &&
      specifier.endsWith(tail)
    )
      best = {
        size: head.length,
        path: target
          .split("*")
          .join(specifier.slice(head.length, specifier.length - tail.length)),
      };
  }
  return best?.path;
};

const candidateTargets = (input: {
  readonly importer: string;
  readonly specifier: string;
  readonly aliases: ReadonlyArray<readonly [string, string]>;
  readonly tree: SourceTree;
}): ReadonlyArray<string> => {
  const { importer, specifier, aliases, tree } = input;
  const { files, symlinks } = tree;
  const aliased = resolveAlias(specifier, aliases);
  if (aliased === undefined && !/^\.{1,2}\//u.test(specifier)) {
    if (
      PACKAGE_IMPORT.test(specifier) &&
      !/^@proofseam(?:\/|$)/u.test(specifier)
    )
      return [];
    throw new Error(`unsupported package path ${specifier} in ${importer}`);
  }
  if (/[?#%\\]/u.test(specifier))
    throw new Error(`unsupported import path ${specifier} in ${importer}`);
  const base =
    aliased ??
    posix.join(posix.dirname(importer), specifier).replace(/\/$/u, "");
  if (files.has(`${base}/package.json`))
    throw new Error(`unsupported package import ${specifier} in ${importer}`);
  const [, stem, flavor] = /^(.*)\.([cm]?)jsx?$/u.exec(base) ?? [];
  const candidates = [
    base,
    `${base}/package.json`,
    base.replace(/\.([^./]+)$/u, ".d.$1.ts"),
    ...(stem === undefined
      ? []
      : SOURCE_ENDINGS.filter((ending) => {
          const [, kind] = /\.([cm]?)[jt]sx?$/u.exec(ending) ?? [];
          return kind === flavor;
        }).map((ending) => `${stem}${ending}`)),
    ...SOURCE_ENDINGS.flatMap((ending) => [
      `${base}${ending}`,
      `${base}/index${ending}`,
    ]),
  ];
  for (const candidate of candidates) refuseSymlink(candidate, symlinks);
  if (!candidates.some((candidate) => files.has(candidate)))
    throw new Error(`unresolved local import ${specifier} in ${importer}`);
  const opaque = candidates.find(
    (candidate) => files.has(candidate) && !FOLLOWED_FILE.test(candidate)
  );
  if (opaque !== undefined)
    throw new Error(`unsupported file ${opaque} imported by ${importer}`);
  return candidates;
};

const requireParsedImports = (
  importer: string,
  modules: ReadonlyMap<string, ModuleImports>
): ModuleImports => {
  const parsed = modules.get(importer);
  if (parsed === undefined) throw new Error(`missing source file: ${importer}`);
  if (parsed.error !== "") throw new Error(`${importer}: ${parsed.error}`);
  return parsed;
};

export const closeFormalSuites = ({
  suites,
  tree,
  modules = readModules(helperFiles(tree)),
}: {
  readonly suites: ReadonlyArray<FormalSuite>;
  readonly tree: SourceTree;
  readonly modules?: ReadonlyMap<string, ModuleImports>;
}): ReadonlyArray<FormalSuite> => {
  const aliases = readAliases(tree);
  const edges = new Map<string, ReadonlyArray<string>>();
  const importsOf = (importer: string): ReadonlyArray<string> => {
    const known = edges.get(importer);
    if (known !== undefined) return known;
    const parsed = requireParsedImports(importer, modules);
    const targets = parsed.specifiers.flatMap((specifier) =>
      candidateTargets({ importer, specifier, aliases, tree })
    );
    edges.set(importer, targets);
    return targets;
  };
  return suites.map((suite) => {
    for (const input of suite.inputs) refuseSymlink(input, tree.symlinks);
    const closure = new Set(suite.inputs);
    const readable = (file: string): boolean =>
      CODE_FILE.test(file) &&
      !PRODUCTION_SOURCE.test(file) &&
      (tree.files.has(file) || suite.inputs.has(file));
    for (const file of closure)
      if (readable(file))
        for (const target of importsOf(file))
          if (!PRODUCTION_SOURCE.test(target)) closure.add(target);
    return { ...suite, closure };
  });
};

export const closeTriggers = ({
  triggers,
  suites,
}: {
  readonly triggers: ReadonlySet<string>;
  readonly suites: ReadonlyArray<FormalSuite>;
}): ReadonlySet<string> =>
  new Set([
    ...triggers,
    ...suites.flatMap(({ inputs, closure }) => [...(closure ?? inputs)]),
  ]);

export const splitOriginal = (path: string): string =>
  path.replace(SPLIT_SUFFIX, "");

export const formalSuiteSeconds = ({
  path,
  breaks,
}: Pick<FormalSuite, "path" | "breaks">): number =>
  SUITE_START_SECONDS +
  (breaks + 1) *
    (RUN_SECONDS.get(path) ??
      RUN_SECONDS.get(splitOriginal(path)) ??
      DEFAULT_RUN_SECONDS);

export interface FormalShard {
  readonly slots: ReadonlyArray<number>;
  readonly total: number;
  readonly seconds: number;
}

const packSlots = ({
  suites,
  numbered,
  targetSeconds = FORMAL_SHARD_TARGET_SECONDS,
  maxShards,
}: {
  readonly suites: ReadonlyArray<FormalSuite>;
  readonly numbered: ReadonlyArray<FormalSuite>;
  readonly targetSeconds?: number | undefined;
  readonly maxShards?: number | undefined;
}): ReadonlyArray<FormalShard> => {
  const bySlot = (a: FormalSuite, b: FormalSuite): number => {
    if (a.breaks !== b.breaks) return b.breaks - a.breaks;
    return a.path < b.path ? -1 : 1;
  };
  const chosen = new Set(suites.map(({ path }) => path));
  const costs = [...numbered]
    .sort(bySlot)
    .flatMap((suite, index) =>
      chosen.has(suite.path)
        ? [{ slot: index + 1, seconds: formalSuiteSeconds(suite) }]
        : []
    );
  if (costs.length !== suites.length)
    throw new Error("every packed suite needs exactly one slot");
  if (costs.length === 0) return [{ slots: [1], total: 1, seconds: 0 }];
  const work = costs.reduce((sum, { seconds }) => sum + seconds, 0);
  const desired = Math.max(1, Math.ceil(work / targetSeconds));
  const bounded = maxShards !== undefined && maxShards > 1 ? maxShards : 1;
  const limit = maxShards === undefined ? desired : bounded;
  const capped = desired < limit ? desired : limit;
  const count = costs.length < capped ? costs.length : capped;
  const nextStart = (workers: ReadonlyArray<number>): number =>
    workers.reduce((earliest, time) => (time < earliest ? time : earliest));
  const bins = Array.from({ length: count }, () => ({
    slots: new Array<number>(),
    workers: new Array<number>(0, 0, 0),
    seconds: 0,
  }));
  for (const { slot, seconds } of costs.sort((a, b) => b.seconds - a.seconds)) {
    const lightest = bins.reduce((best, bin) =>
      nextStart(bin.workers) < nextStart(best.workers) ||
      (nextStart(bin.workers) === nextStart(best.workers) &&
        bin.seconds < best.seconds)
        ? bin
        : best
    );
    const start = nextStart(lightest.workers);
    lightest.workers[lightest.workers.indexOf(start)] = start + seconds;
    lightest.slots.push(slot);
    lightest.seconds += seconds;
  }
  return bins.map(({ slots, seconds }) => ({
    slots,
    seconds,
    total: numbered.length,
  }));
};

export const packFormalShards = (
  suites: ReadonlyArray<FormalSuite>
): ReadonlyArray<FormalShard> =>
  packSlots({ suites, numbered: suites, maxShards: MAX_FORMAL_SHARDS });

const canonicalJsonValue = (value: unknown): string => {
  if (value === null || typeof value !== "object") return JSON.stringify(value);
  if (Array.isArray(value))
    return `[${value.map(canonicalJsonValue).join(",")}]`;
  const rec: JsonRec = isRecord(value) ? value : {};
  const entries = Object.keys(rec)
    .sort()
    .map((key) => `${JSON.stringify(key)}:${canonicalJsonValue(rec[key])}`);
  return `{${entries.join(",")}}`;
};

const breakIdentity = (raw: unknown): string | undefined => {
  if (!isRecord(raw)) return undefined;
  const file = raw["file"];
  const find = raw["find"];
  const replace = raw["replace"];
  if (
    typeof file !== "string" ||
    typeof find !== "string" ||
    typeof replace !== "string"
  )
    return undefined;
  return JSON.stringify([file, find, replace]);
};

export const diffSpecsJson = ({
  baseRaw,
  headRaw,
}: {
  readonly baseRaw: string;
  readonly headRaw: string;
}): { readonly affectedSuites: ReadonlyArray<string> } | undefined => {
  try {
    const base = parseStrictJson(baseRaw);
    const head = parseStrictJson(headRaw);
    parseSpecsTriggers(base);
    parseSpecsTriggers(head);
    if (!isRecord(base) || !isRecord(head)) return undefined;
    if (
      canonicalJsonValue(base["critical"] ?? []) !==
      canonicalJsonValue(head["critical"] ?? [])
    )
      return undefined;
    if (
      canonicalJsonValue(base["specs"] ?? {}) !==
      canonicalJsonValue(head["specs"] ?? {})
    )
      return undefined;
    const baseMbt = isRecord(base["mbt"]) ? base["mbt"] : {};
    const headMbt = isRecord(head["mbt"]) ? head["mbt"] : {};
    const affected = new Set<string>();
    for (const [suite, baseEntry] of Object.entries(baseMbt)) {
      if (!Object.hasOwn(headMbt, suite)) return undefined;
      const headEntry = headMbt[suite] ?? null;
      if (canonicalJsonValue(baseEntry) === canonicalJsonValue(headEntry))
        continue;
      if (!isRecord(baseEntry) || !isRecord(headEntry)) return undefined;
      const baseBreaks: ReadonlyArray<unknown> = Array.isArray(
        baseEntry["breaks"]
      )
        ? baseEntry["breaks"]
        : [];
      const headBreaks: ReadonlyArray<unknown> = Array.isArray(
        headEntry["breaks"]
      )
        ? headEntry["breaks"]
        : [];
      const headSet = new Set<string>();
      for (const brk of headBreaks) {
        const key = breakIdentity(brk);
        if (key === undefined) return undefined;
        headSet.add(key);
      }
      for (const brk of baseBreaks) {
        const key = breakIdentity(brk);
        if (key === undefined || !headSet.has(key)) return undefined;
      }
      affected.add(suite);
    }
    for (const suite of Object.keys(headMbt))
      if (!Object.hasOwn(baseMbt, suite)) affected.add(suite);
    if (affected.size === 0) return undefined;
    return { affectedSuites: [...affected].sort() };
  } catch {
    return undefined;
  }
};

export const coreMbtFiles = (tree: SourceTree): ReadonlyArray<string> =>
  [...tree.files]
    .filter((file) => {
      if (!file.endsWith(".test.ts")) return false;
      if (CLI_VERIFIER_SUITES.has(file) || OPS_VERIFIER_SUITES.has(file))
        return true;
      if (/-\d+\.mbt\.test\.ts$/u.test(file)) return false;
      if (file.startsWith("packages/core/src/witness/")) return true;
      return (
        file.startsWith("packages/core/src/verifier/") &&
        !/\/kcheck-[^/]*-mutants\.mbt\.test\.ts$/u.test(file)
      );
    })
    .sort();

const PKG_CODE = /^packages\/(?:core|cli|ops)\/src\//u;

export const buildReverseImports = ({
  tree,
  modules,
}: {
  readonly tree: SourceTree;
  readonly modules: ReadonlyMap<string, ModuleImports>;
}): ReadonlyMap<string, ReadonlySet<string>> => {
  const aliases = readAliases(tree);
  const reverse = new Map<string, Set<string>>();
  for (const importer of tree.files) {
    if (
      !CODE_FILE.test(importer) ||
      !PKG_CODE.test(importer) ||
      importer.startsWith("packages/ops/src/fixtures/")
    )
      continue;
    const parsed = requireParsedImports(importer, modules);
    for (const specifier of parsed.specifiers) {
      const targets = candidateTargets({ importer, specifier, aliases, tree });
      for (const target of targets) {
        if (!tree.files.has(target)) continue;
        const set = reverse.get(target) ?? new Set<string>();
        set.add(importer);
        reverse.set(target, set);
      }
    }
  }
  return reverse;
};

const reverseClosureOf = (
  roots: ReadonlyArray<string>,
  dependents: ReadonlyMap<string, ReadonlySet<string>>
): Set<string> => {
  const seen = new Set(roots);
  for (const file of seen) {
    const next = dependents.get(file);
    if (next === undefined) continue;
    for (const dep of next) seen.add(dep);
  }
  return seen;
};

export interface CoreShard {
  readonly files: ReadonlyArray<string>;
  readonly seconds: number;
}

const coreSuiteSeconds = (file: string): number =>
  CORE_RUN_SECONDS.get(file) ?? RUN_SECONDS.get(file) ?? DEFAULT_RUN_SECONDS;

export const packCoreShards = ({
  files,
  maxShards = CORE_SHARD_COUNT,
  targetSeconds,
}: {
  readonly files: ReadonlyArray<string>;
  readonly maxShards?: number;
  readonly targetSeconds?: number;
}): ReadonlyArray<CoreShard> => {
  if (files.length === 0) return [];
  const costs = [...new Set(files)]
    .map((file) => ({ file, seconds: coreSuiteSeconds(file) }))
    .sort((a, b) => {
      if (b.seconds !== a.seconds) return b.seconds - a.seconds;
      return a.file < b.file ? -1 : 1;
    });
  const total = costs.reduce((sum, { seconds }) => sum + seconds, 0);
  const desired =
    targetSeconds === undefined
      ? maxShards
      : Math.max(1, Math.ceil(total / targetSeconds));
  const count = Math.min(costs.length, maxShards, desired);
  const bins = Array.from({ length: count }, () => ({
    files: new Array<string>(),
    seconds: 0,
  }));
  for (const { file, seconds } of costs) {
    const lightest = bins.reduce((best, bin) =>
      bin.seconds < best.seconds ? bin : best
    );
    lightest.files.push(file);
    lightest.seconds += seconds;
  }
  return bins
    .filter((bin) => bin.files.length > 0)
    .map((bin) => ({ files: bin.files.sort(), seconds: bin.seconds }));
};

const leanPathToModule = (file: string): string | undefined =>
  file.startsWith("lean/proofseam/") && file.endsWith(".lean")
    ? file.slice("lean/".length, -".lean".length).replaceAll("/", ".")
    : undefined;

export const allLeanModules = (tree: SourceTree): ReadonlyArray<string> =>
  [...tree.files]
    .flatMap((file) => {
      const mod = leanPathToModule(file);
      return mod === undefined ? [] : [mod];
    })
    .sort();

const leanImports = (tree: SourceTree, file: string): ReadonlyArray<string> =>
  tree
    .read(file)
    .split("\n")
    .flatMap((line) => {
      if (!/\bimport\b/u.test(line)) return [];
      const names = /^\s*(?:public\s+)?import\s+([\w. \t]+)$/u
        .exec(line)?.[1]
        ?.trim();
      if (!names) throw new Error(`unresolved Lean import in ${file}`);
      return names.split(/\s+/u);
    });

export const leanReverseClosure = ({
  tree,
  changedLean,
}: {
  readonly tree: SourceTree;
  readonly changedLean: ReadonlyArray<string>;
}): ReadonlyArray<string> | undefined => {
  const allFiles = [...tree.files].filter(
    (file) => file.startsWith("lean/proofseam/") && file.endsWith(".lean")
  );
  if (allFiles.length === 0) return undefined;
  const reverse = new Map<string, Set<string>>();
  for (const file of allFiles) {
    const mod = leanPathToModule(file);
    if (mod === undefined) continue;
    for (const dep of leanImports(tree, file)) {
      const set = reverse.get(dep) ?? new Set<string>();
      set.add(mod);
      reverse.set(dep, set);
    }
  }
  const roots: Array<string> = [];
  for (const file of changedLean) {
    const mod = leanPathToModule(file);
    if (mod === undefined || !tree.files.has(file)) return undefined;
    roots.push(mod);
  }
  return [...reverseClosureOf(roots, reverse)].sort();
};

export interface DogfoodShard {
  readonly modules: ReadonlyArray<string>;
  readonly extras: boolean;
  readonly seconds: number;
}

const dogfoodModuleSeconds = (mod: string): number =>
  DOGFOOD_WEIGHTS.get(mod) ?? DEFAULT_DOGFOOD_SECONDS;

export const packDogfoodShards = ({
  modules,
  maxShards = DOGFOOD_SHARD_COUNT,
  includeExtras = true,
}: {
  readonly modules: ReadonlyArray<string>;
  readonly maxShards?: number;
  readonly includeExtras?: boolean;
}): ReadonlyArray<DogfoodShard> => {
  const unique = [...new Set(modules)].sort();
  if (unique.length === 0)
    return includeExtras
      ? [{ modules: [], extras: true, seconds: DOGFOOD_EXTRAS_SECONDS }]
      : [];
  const costs = unique
    .map((mod) => ({ mod, seconds: dogfoodModuleSeconds(mod) }))
    .sort((a, b) => {
      if (b.seconds !== a.seconds) return b.seconds - a.seconds;
      return a.mod < b.mod ? -1 : 1;
    });
  const count = Math.min(costs.length, maxShards <= 1 ? 1 : maxShards);
  const bins = Array.from({ length: count }, () => ({
    modules: new Array<string>(),
    seconds: 0,
  }));
  for (const { mod, seconds } of costs) {
    const lightest = bins.reduce((best, bin) =>
      bin.seconds < best.seconds ? bin : best
    );
    lightest.modules.push(mod);
    lightest.seconds += seconds;
  }
  const extrasScore = (bin: {
    readonly modules: ReadonlyArray<string>;
    readonly seconds: number;
  }): number =>
    bin.seconds +
    (bin.modules.some((mod) => DOGFOOD_MINT_MODULES.has(mod))
      ? DOGFOOD_MINT_STAGE_SECONDS
      : 0);
  let extrasIndex = 0;
  for (let i = 1; i < bins.length; i += 1) {
    const cur = bins[i];
    const best = bins[extrasIndex];
    if (
      cur !== undefined &&
      best !== undefined &&
      extrasScore(cur) < extrasScore(best)
    )
      extrasIndex = i;
  }
  return bins.map((bin, index) => ({
    modules: bin.modules.sort(),
    extras: includeExtras && index === extrasIndex,
    seconds:
      bin.seconds +
      (includeExtras && index === extrasIndex ? DOGFOOD_EXTRAS_SECONDS : 0),
  }));
};

export interface RuntimeRule {
  readonly label: string;
  readonly match: (file: string) => boolean;
  readonly suites: ReadonlySet<string>;
}

export interface RuntimeDependents {
  readonly direct: ReadonlyMap<string, ReadonlySet<string>>;
  readonly rules: ReadonlyArray<RuntimeRule>;
}

const TCB_MANIFEST_PATH =
  "packages/ops/src/tcb-manifest-guard/tcb.manifest.json";
const CONTRACT_LOCK_PATH = ".github/contract-lock.json";
const BUG_REPLAY_MANIFEST_PATH = "packages/ops/src/bug-replay.manifest.json";
const SPECS_PATH = "specs.json";

const cargoRoots = (tree: SourceTree, roots: ReadonlyArray<string>) => {
  const dirs = new Set(roots);
  if (
    tree.files.has("rust/Cargo.toml") &&
    /\b(?:path|build)\b|\\/u.test(tree.read("rust/Cargo.toml"))
  )
    throw new Error("opaque Cargo workspace");
  for (const root of dirs) {
    const dir = posix.dirname(root);
    const file = dir + "/Cargo.toml";
    if (
      tree.files.has(dir + "/build.rs") ||
      tree.symlinks.has(dir + "/build.rs")
    )
      throw new Error(`Cargo build script in ${dir}`);
    if (tree.symlinks.has(file))
      throw new Error(`symlinked Cargo manifest ${file}`);
    if (!tree.files.has(file)) continue;
    for (const line of tree.read(file).split("\n")) {
      if (/\bbuild\b|\\/u.test(line))
        throw new Error(`opaque Cargo build: ${file}`);
      if (!/\bpath\b/u.test(line)) continue;
      const dep = /^[\w-]+\s*=\s*\{\s*path\s*=\s*"([\w./-]+)"\s*\}$/u.exec(
        line
      )?.[1];
      if (!dep || !tree.files.has(posix.join(dir, dep, "Cargo.toml")))
        throw new Error(`opaque Cargo path: ${file}`);
      dirs.add(posix.join(dir, dep, "src"));
    }
  }
  return [...dirs];
};

const rustTokens = (text: string, file: string): string => {
  const tokens =
    /\/\/[^\n]*|\/\*|\b[bc]?r(#*)"|"|'(?:\\(?:x[\da-fA-F]{2}|u\{[\da-fA-F_]+\}|.)|[^'\\])'|[{}]|\bmod\b/gu;
  const quoted = /(?:[^"\\]|\\[\s\S])*"/uy;
  const blocks = /\/\*|\*\//gu;
  const parts: Array<string> = [];
  let start = 0;
  let depth = 0;
  for (let token = tokens.exec(text); token; token = tokens.exec(text)) {
    parts.push(text.slice(start, token.index));
    const word = token[0];
    let value = " ";
    if (word === "/*") {
      blocks.lastIndex = tokens.lastIndex;
      let nesting = 1;
      while (nesting > 0) {
        const next = blocks.exec(text);
        if (!next) throw new Error(`unterminated Rust comment in ${file}`);
        nesting += next[0] === "/*" ? 1 : -1;
      }
      tokens.lastIndex = blocks.lastIndex;
    } else if (word === '"' || token[1] !== undefined) {
      const offset = tokens.lastIndex;
      const hashes = token[1];
      if (hashes === undefined) {
        quoted.lastIndex = offset;
        if (!quoted.test(text))
          throw new Error(`unterminated Rust string in ${file}`);
        tokens.lastIndex = quoted.lastIndex;
      } else {
        const end = text.indexOf('"' + hashes, offset);
        if (end < 0) throw new Error(`unterminated Rust raw string in ${file}`);
        tokens.lastIndex = end + 1 + hashes.length;
      }
      const literal = text.slice(
        offset,
        tokens.lastIndex - 1 - (hashes?.length ?? 0)
      );
      value = /^[\w./-]+$/u.test(literal) ? `"${literal}"` : '""';
    } else if (word === "{" || word === "}") {
      depth += word === "{" ? 1 : -1;
      value = word;
    } else if (word === "mod") {
      value = depth === 0 ? word : "nested_mod";
    }
    parts.push(value);
    start = tokens.lastIndex;
  }
  parts.push(text.slice(start));
  return parts.join("");
};

export const rustTargetClosure = ({
  tree,
  targetFile,
  crateSrcRoots = [],
}: {
  readonly tree: SourceTree;
  readonly targetFile: string;
  readonly crateSrcRoots?: ReadonlyArray<string>;
}): ReadonlySet<string> => {
  const found = new Set<string>();
  const queue: Array<string> = [];
  const bases = new Map<string, string | undefined>();
  const enqueue = (file: string, base?: string): void => {
    if (bases.has(file)) {
      if (bases.get(file) !== base)
        throw new Error(`conflicting Rust module bases in ${file}`);
      return;
    }
    bases.set(file, base);
    queue.push(file);
  };
  const roots = cargoRoots(tree, crateSrcRoots);
  for (const file of tree.files)
    if (
      file.endsWith(".rs") &&
      roots.some((root) => file.startsWith(root + "/"))
    )
      queue.push(file);
  for (const root of roots)
    for (const name of ["lib.rs", "main.rs"]) {
      const file = posix.join(root, name);
      if (tree.files.has(file)) enqueue(file, root);
    }
  enqueue(targetFile, posix.dirname(targetFile));
  const scanned = new Set<string>();
  while (queue.length > 0) {
    const file = queue.pop();
    if (file === undefined || scanned.has(file)) continue;
    scanned.add(file);
    const source = rustTokens(tree.read(file), file);
    const dir = posix.dirname(file);
    const resolveInput = (name: string): string => {
      const path = posix.join(dir, name);
      if (!tree.files.has(path))
        throw new Error(`missing Rust input ${name} in ${file}`);
      return path;
    };
    found.add(file);
    const includePattern =
      /\binclude(_str|_bytes)?\s*!\s*\(\s*"([\w./-]+)"\s*,?\s*\)/gu;
    const modPattern =
      /(?:#\s*\[\s*path\s*=\s*"([\w./-]+)"\s*\]\s*)?(?:pub(?:\s*\([^)]*\))?\s+)?\bmod\s+(?:r#)?(\w+)\s*;/gu;
    const rest = source
      .replace(includePattern, " ")
      .replace(modPattern, " ")
      .replace(/"[^"]*"/gu, " ")
      .replace(/\b(?:nested_)?mod\s+(?:r#)?\w+\s*\{/gu, "{")
      .replace(/\blet\s+path\s*=/gu, " ")
      .replace(/\bpath\b(?=\s*(?:[),.:{]|==|in\b))/gu, " ");
    if (/\binclude(?:_str|_bytes)?\b/u.test(rest))
      throw new Error(`unresolved include macro in ${file}`);
    if (/\b(?:mod|nested_mod|path)\b|\bfs\s*::\s*read\w*\b/u.test(rest))
      throw new Error(`opaque Rust input in ${file}`);
    for (const match of source.matchAll(includePattern)) {
      const path = resolveInput(match[2] ?? "");
      found.add(path);
      if (match[1] === undefined) enqueue(path);
    }
    for (const match of source.matchAll(modPattern)) {
      if (match[1] !== undefined) {
        enqueue(resolveInput(match[1]));
        continue;
      }
      const base = bases.get(file);
      if (base === undefined)
        throw new Error(`ambiguous Rust module base in ${file}`);
      const stem = posix.join(base, match[2] ?? "");
      const hits = [stem + ".rs", stem + "/mod.rs"].filter((path) =>
        tree.files.has(path)
      );
      if (hits.length !== 1 || hits[0] === undefined)
        throw new Error(`unresolved Rust module ${stem}`);
      enqueue(hits[0], stem);
    }
  }
  return found;
};

export const leanImportClosure = ({
  tree,
  rootFile,
}: {
  readonly tree: SourceTree;
  readonly rootFile: string;
}): ReadonlySet<string> => {
  const found = new Set<string>();
  if (!tree.files.has(rootFile))
    throw new Error(`missing Lean root ${rootFile}`);
  found.add(rootFile);
  for (const file of found) {
    for (const dep of leanImports(tree, file)) {
      const depFile = `lean/${dep.replaceAll(".", "/")}.lean`;
      if (!tree.files.has(depFile))
        throw new Error(`missing Lean import ${dep} in ${file}`);
      found.add(depFile);
    }
  }
  return found;
};

const readJsonObjectPaths = (
  tree: SourceTree,
  file: string,
  field: string,
  key = "path"
): ReadonlyArray<string> => {
  if (!tree.files.has(file)) return [];
  const parsed = parseStrictJson(tree.read(file));
  if (!isRecord(parsed)) throw new Error(`${file} must be a JSON object`);
  const list = parsed[field];
  if (list === undefined) return [];
  if (!Array.isArray(list))
    throw new Error(`${file}.${field} must be an array`);
  return list.map((item) => {
    if (
      !isRecord(item) ||
      typeof item[key] !== "string" ||
      isUnsafePath(item[key])
    )
      throw new Error(`invalid ${file}.${field} entry`);
    return item[key];
  });
};

const kcheckTargets = {
  arena_boundary: ["arena"],
  conformance: ["conformance", "rules"],
  session_boundary: ["session"],
  whnf_boundary: ["whnf"],
  cli: ["stream"],
};
export const deriveRuntimeDependents = ({
  tree,
  suites,
}: {
  readonly tree: SourceTree;
  readonly suites: ReadonlyArray<FormalSuite>;
}): RuntimeDependents => {
  const suitePaths = new Set(suites.map((suite) => suite.path));
  const present = (candidates: ReadonlyArray<string>): Set<string> =>
    new Set(candidates.filter((candidate) => suitePaths.has(candidate)));
  const direct = new Map<string, Set<string>>();
  const addDirect = (file: string, consumers: ReadonlySet<string>): void => {
    if (consumers.size === 0) return;
    const set = direct.get(file) ?? new Set<string>();
    for (const suite of consumers) set.add(suite);
    direct.set(file, set);
  };
  const rules: Array<RuntimeRule> = [];
  const addRule = (
    label: string,
    match: (file: string) => boolean,
    candidates: ReadonlyArray<string>
  ): void => {
    const consumers = present(candidates);
    if (consumers.size > 0) rules.push({ label, match, suites: consumers });
  };

  const native = (
    targetFile: string,
    crateSrcRoots: ReadonlyArray<string>,
    consumers: Set<string>
  ) => {
    if (consumers.size === 0) return;
    for (const file of rustTargetClosure({ tree, targetFile, crateSrcRoots }))
      addDirect(file, consumers);
  };
  const mutants = [...suitePaths].filter((path) =>
    /^packages\/core\/src\/verifier\/kcheck-.*-mutants\.mbt\.test\.ts$/u.test(
      path
    )
  );
  const sdf = "packages/core/src/realize/sdf-equiv.mbt.test.ts";
  const arithmetic =
    "packages/core/src/realize/rust-realize-arithmetic.mbt.test.ts";
  native(
    "rust/proofseam-core/src/lib.rs",
    ["rust/proofseam-core/src"],
    present([arithmetic])
  );

  for (const [target, families] of Object.entries(kcheckTargets)) {
    const consumers = new Set(
      mutants.filter((path) =>
        [...families, "harness"].some((name) =>
          splitOriginal(path).endsWith(`/kcheck-${name}-mutants.mbt.test.ts`)
        )
      )
    );
    native(
      `rust/proofseam-kcheck/tests/${target}.rs`,
      ["rust/proofseam-kcheck-core/src", "rust/proofseam-kcheck/src"],
      consumers
    );
  }
  native(
    "rust/proofseam-core/examples/sdf_eval.rs",
    ["rust/proofseam-core/src"],
    present([sdf])
  );
  addRule(
    "rust-kcheck-core-src",
    (file) =>
      file.startsWith("rust/proofseam-kcheck-core/src/") &&
      file.endsWith(".rs"),
    mutants
  );
  addRule(
    "rust-kcheck-bin-src",
    (file) =>
      file.startsWith("rust/proofseam-kcheck/src/") && file.endsWith(".rs"),
    mutants
  );
  addRule(
    "rust-core-src",
    (file) =>
      file.startsWith("rust/proofseam-core/src/") && file.endsWith(".rs"),
    [sdf, arithmetic]
  );

  addRule(
    "native-cli-build",
    (file) =>
      /^packages\/(?:cli|core)\/src\//u.test(file) &&
      CODE_FILE.test(file) &&
      !file.endsWith(".test.ts") &&
      !file.endsWith(".fake.ts"),
    ["packages/cli/src/runtime-loading.mbt.test.ts"]
  );
  addRule("cargo-config", (file) => file.startsWith("rust/.cargo/"), [
    ...mutants,
    arithmetic,
    sdf,
  ]);

  const sdfSuites = present([
    "packages/core/src/realize/sdf-equiv.mbt.test.ts",
  ]);
  if (sdfSuites.size > 0)
    for (const file of leanImportClosure({
      tree,
      rootFile: "lean/proofseam/sdf.lean",
    }))
      addDirect(file, sdfSuites);

  const tcbSuites = present([
    "packages/ops/src/tcb-manifest-guard.mbt.test.ts",
  ]);
  if (tcbSuites.size > 0) {
    addDirect("packages/core/src/verifier/lean-driver.ts", tcbSuites);
    for (const file of readJsonObjectPaths(tree, TCB_MANIFEST_PATH, "files"))
      addDirect(file, tcbSuites);
    addRule(
      "tcb-trust-roots",
      (file) =>
        (file.startsWith("lean/") &&
          file.endsWith(".lean") &&
          !file.startsWith("lean/.lake/") &&
          !file.startsWith("lean/pbt/")) ||
        (file.startsWith("rust/proofseam-kcheck-core/src/") &&
          file.endsWith(".rs")) ||
        (file.startsWith("packages/core/src/verifier/") &&
          file.endsWith(".ts") &&
          !file.endsWith(".test.ts") &&
          !file.endsWith(".fake.ts")),
      ["packages/ops/src/tcb-manifest-guard.mbt.test.ts"]
    );
  }

  addRule(
    "eager-import-guard",
    (file) =>
      file.startsWith("packages/core/src/") &&
      CODE_FILE.test(file) &&
      !file.endsWith(".test.ts") &&
      !file.endsWith(".fake.ts"),
    ["packages/ops/src/eager-import-guard.mbt.test.ts"]
  );

  addRule(
    "contract-mirror-guard",
    (file) =>
      file === "packages/core/src/contract/index.ts" ||
      file === "packages/cli/src/contract.ts",
    ["packages/ops/src/contract-mirror-guard.mbt.test.ts"]
  );

  const lockSelfSuites = present([
    "packages/ops/src/contract-lock-self.mbt.test.ts",
    "packages/ops/src/contract-lock-self-2.mbt.test.ts",
    "packages/ops/src/protocols.mbt.test.ts",
  ]);
  if (lockSelfSuites.size > 0) {
    for (const file of readJsonObjectPaths(
      tree,
      CONTRACT_LOCK_PATH,
      "governanceFiles"
    ))
      addDirect(file, lockSelfSuites);
    addDirect(CONTRACT_LOCK_PATH, lockSelfSuites);
  }

  const bugReplaySuites = present(["packages/ops/src/bug-replay.mbt.test.ts"]);
  if (bugReplaySuites.size > 0) {
    addDirect(BUG_REPLAY_MANIFEST_PATH, bugReplaySuites);
    for (const file of readJsonObjectPaths(
      tree,
      BUG_REPLAY_MANIFEST_PATH,
      "mutations",
      "file"
    ))
      addDirect(file, bugReplaySuites);
  }

  addDirect(
    SPECS_PATH,
    present([
      "packages/core/src/contract/coverage-drop.mbt.test.ts",
      "packages/core/src/contract/fault-strength-diff.mbt.test.ts",
      "packages/ops/src/select-shards.mbt.test.ts",
      "packages/ops/src/select-shards-imports.mbt.test.ts",
    ])
  );

  const selectShardsSuites = present([
    "packages/ops/src/select-shards.mbt.test.ts",
  ]);
  if (selectShardsSuites.size > 0)
    for (const suitePath of suitePaths)
      addDirect(suitePath, selectShardsSuites);

  addRule(
    "select-shards-walk",
    (file) =>
      (PKG_CODE.test(file) &&
        CODE_FILE.test(file) &&
        !file.startsWith("packages/ops/src/fixtures/")) ||
      (file.startsWith("lean/proofseam/") && file.endsWith(".lean")) ||
      file.startsWith(".github/workflows/"),
    ["packages/ops/src/select-shards.mbt.test.ts"]
  );
  const isWalkRoot = (file: string): boolean =>
    !file.includes("/") || /^(?:\.github|apps|packages)\//u.test(file);
  addRule(
    "select-shards-imports-walk",
    (file) =>
      CODE_FILE.test(file) &&
      (isWalkRoot(file) || file.startsWith("examples/")) &&
      !file.includes("/node_modules/") &&
      !file.includes("/dist/"),
    ["packages/ops/src/select-shards-imports.mbt.test.ts"]
  );

  return { direct, rules };
};

export const runtimeSuitesForFile = ({
  file,
  runtime,
}: {
  readonly file: string;
  readonly runtime: RuntimeDependents;
}): ReadonlySet<string> => {
  const matched = new Set<string>();
  const directHit = runtime.direct.get(file);
  if (directHit !== undefined)
    for (const suite of directHit) matched.add(suite);
  for (const rule of runtime.rules)
    if (rule.match(file)) for (const suite of rule.suites) matched.add(suite);
  return matched;
};

const under = (f: string, prefix: string): boolean =>
  f === prefix || f.startsWith(`${prefix}/`);
const below = (f: string, prefix: string): boolean =>
  f.startsWith(`${prefix}/`);

export interface ScopeContext {
  readonly dependents?: ReadonlyMap<string, ReadonlySet<string>>;
  readonly coreCandidates?: ReadonlyArray<string>;
  readonly leanModules?: ReadonlyArray<string>;
  readonly twinInputs?: ReadonlySet<string>;
  readonly specsAffected?: ReadonlyArray<string>;
  readonly tree?: SourceTree;
  readonly suites?: ReadonlyArray<FormalSuite>;
  readonly runtimeDependents?: RuntimeDependents;
}

const isDogfoodFullTrigger = (f: string): boolean =>
  under(f, "packages/cli") ||
  f === "lean/proofseam.lean" ||
  under(f, "packages/ops/src/fixtures") ||
  under(f, "rust/proofseam-core") ||
  (f.startsWith("packages/ops/src/dogfood-") && !PROOF_SOURCE.test(f)) ||
  ((below(f, "packages/core/src/verifier") ||
    below(f, "packages/core/src/witness")) &&
    !PROOF_SOURCE.test(f));

const leanAuditInputs = new Set([
  "packages/core/src/realize/strict-lean-audit.mbt.test.ts",
  "packages/core/src/realize/rust-crate-lean.ts",
  "packages/core/src/realize/rust-crate-exec.ts",
  "packages/core/src/verifier/verdict-axioms.ts",
  "packages/core/src/verifier/statement-inspect.ts",
  "lean/lean-toolchain",
  "packages/core/src/realize/arith-parity.mbt.test.ts",
]);

const routeFiles = (
  files: ReadonlyArray<unknown>,
  triggers: ReadonlySet<string>,
  context?: ScopeContext
): SelectPlan => {
  const selected = new Set<string>();
  let fullFormal = false;
  let reason = "";
  let fullCore = false;
  let fullDogfood = false;
  let usedSpecsDiff = false;
  const formalTargets = new Set<string>();
  const coreRoots = new Set<string>();
  const changedLean: Array<string> = [];
  const dogfoodRoots = new Set<string>();
  const add = (...ids: ReadonlyArray<string>): void => {
    for (const id of ids) selected.add(id);
  };
  const fallback = (cause: string): SelectPlan => ({
    reason: cause,
    ids: [...ALL_SHARDS],
    fullFormal: true,
  });
  const dependents = context?.dependents;
  const canScopeCore =
    dependents !== undefined && context?.coreCandidates !== undefined;

  const flags = {
    fullFormal,
    fullCore,
    fullDogfood,
    usedSpecsDiff,
    usedDerivedTargets: false,
  };
  const runtime =
    context?.runtimeDependents ??
    (context !== undefined &&
    context.tree !== undefined &&
    context.suites !== undefined
      ? deriveRuntimeDependents({ tree: context.tree, suites: context.suites })
      : undefined);
  const runtimeTargets = new Set<string>();
  let reverseOnly = false;
  const addRuntimeTargets = (f: string): void => {
    if (runtime === undefined) return;
    const hit = runtimeSuitesForFile({ file: f, runtime });
    if (hit.size === 0) return;
    flags.usedDerivedTargets = true;
    for (const suite of hit) runtimeTargets.add(suite);
  };
  const routeSingle = (f: string, fromClosure: boolean): boolean => {
    const lower = f.toLowerCase();
    if (!fromClosure) {
      if (
        triggers.has(f) ||
        lower.endsWith(".spock") ||
        lower.endsWith(".spec.json")
      ) {
        add("formal");
        if (lower.endsWith(".spock") || lower.endsWith(".spec.json")) {
          flags.fullFormal = true;
          reason = `formal input ${f}`;
        } else formalTargets.add(f);
      }
    }
    if (
      f === "packages/ops/src/lean-check.ts" ||
      f === "packages/ops/src/lean-check-static.ts" ||
      f === "packages/core/src/realize/sdf-equiv.mbt.test.ts"
    ) {
      add("lean");
      return true;
    }
    if (
      f === "packages/ops/src/arena-kcheck.ts" ||
      (below(f, "packages/ops/src/arena-kcheck") && CODE_FILE.test(f)) ||
      f === "packages/ops/src/kcheck-bench.ts" ||
      (below(f, "packages/ops/src/kcheck-bench") && CODE_FILE.test(f)) ||
      f === "packages/ops/src/bug-replay.ts" ||
      (below(f, "packages/ops/src/bug-replay") && CODE_FILE.test(f)) ||
      f === "packages/ops/src/bug-replay.manifest.json"
    ) {
      add("packages");
      return true;
    }
    if (under(f, "examples/quickstart")) {
      add("packages", "core-mbt");
      flags.fullDogfood = true;
      flags.fullCore = true;
      return true;
    }
    if (
      under(f, "docs") ||
      under(f, "apps/web") ||
      under(f, "examples") ||
      (!f.includes("/") && f.endsWith(".md"))
    )
      return true;
    if (f === "rust/proofseam-core/examples/arith_eval.rs") add("lean");
    if (f === "rust/proofseam-kcheck/vectors/conformance.ndjson") add("lean");
    if (f === "rust/proofseam-kcheck/vectors/whnf-boundary.ndjson") add("lean");
    for (const [artifact, mod] of DOGFOOD_MINT_ARTIFACTS)
      if (f === artifact) dogfoodRoots.add(mod);
    if (
      under(f, "packages/cli") ||
      CLI_TOOLING.test(f) ||
      (below(f, "packages/ops/src") && PROOF_SOURCE.test(f))
    ) {
      add("packages", "core-mbt");
      if (
        canScopeCore &&
        CODE_FILE.test(f) &&
        !under(f, "packages/ops/src/fixtures")
      )
        coreRoots.add(f);
      else flags.fullCore = true;
      if (isDogfoodFullTrigger(f)) flags.fullDogfood = true;
      return true;
    }
    if (
      f === "packages/ops/src/tcb-manifest-guard.ts" ||
      f === "packages/ops/src/tcb-manifest-guard/tcb.manifest.json" ||
      (below(f, "packages/ops/src/tcb-manifest-guard") && CODE_FILE.test(f)) ||
      f === "packages/ops/src/eager-import-guard.ts" ||
      (below(f, "packages/ops/src/eager-import-guard") && CODE_FILE.test(f)) ||
      f === "packages/ops/src/contract-mirror-guard.ts" ||
      (below(f, "packages/ops/src/contract-mirror-guard") &&
        CODE_FILE.test(f)) ||
      f === "packages/ops/src/kcheck-alloc-guard.ts" ||
      (below(f, "packages/ops/src/kcheck-alloc-guard") && CODE_FILE.test(f))
    ) {
      add("packages");
      if (canScopeCore && CODE_FILE.test(f)) {
        const candidateSet = new Set(context.coreCandidates);
        const reached = reverseClosureOf([f], dependents);
        if ([...reached].some((dep) => candidateSet.has(dep))) {
          add("core-mbt");
          coreRoots.add(f);
        }
      }
      return true;
    }
    if (
      f === "packages/ops/src/driver-catch-guard.ts" ||
      (below(f, "packages/ops/src/driver-catch-guard") && CODE_FILE.test(f))
    ) {
      add("core-mbt");
      if (
        canScopeCore &&
        context.coreCandidates.includes(
          "packages/ops/src/driver-catch-guard.mbt.test.ts"
        )
      ) {
        coreRoots.add(f);
        if (f === "packages/ops/src/driver-catch-guard.ts")
          coreRoots.add("packages/ops/src/driver-catch-guard.mbt.test.ts");
      } else flags.fullCore = true;
      return true;
    }
    if (
      f === "packages/ops/src/kcheck-self-check.ts" ||
      (below(f, "packages/ops/src/kcheck-optimize-gate") && CODE_FILE.test(f))
    ) {
      if (!fromClosure) add("lean");
      add("packages", "core-mbt");
      if (
        canScopeCore &&
        context.coreCandidates.includes(
          "packages/ops/src/kcheck-realize.mbt.test.ts"
        )
      ) {
        coreRoots.add(f);
        coreRoots.add("packages/ops/src/kcheck-realize.mbt.test.ts");
      } else flags.fullCore = true;
      return true;
    }
    if (below(f, "packages/core/src/realize")) {
      add("packages");
      return true;
    }
    if (
      below(f, "packages/core/src/witness") ||
      below(f, "packages/core/src/verifier")
    ) {
      add("core-mbt");
      if (!PROOF_SOURCE.test(f)) add("packages");
      if (canScopeCore && CODE_FILE.test(f)) coreRoots.add(f);
      else flags.fullCore = true;
      if (isDogfoodFullTrigger(f)) flags.fullDogfood = true;
      else if (
        f === "packages/core/src/verifier/lean-ts-conformance.mbt.test.ts"
      )
        dogfoodRoots.add("proofseam.tsconformance");
      return true;
    }
    if (under(f, "formal")) {
      add("formal");
      flags.fullFormal = true;
      reason = `formal input ${f}`;
    } else if (under(f, "lean")) add("lean", "packages", "core-mbt");
    else if (under(f, "rust") || f === "deny.toml") {
      add("rust");
      const isCargoConfig = under(f, "rust/.cargo");
      if (under(f, "rust/proofseam-kcheck-core") || isCargoConfig) {
        add("formal", "core-mbt");
        if (isCargoConfig) flags.fullFormal = true;
        else formalTargets.add(KCHECK_REPLAY);
        if (canScopeCore && context.coreCandidates.includes(KCHECK_REPLAY))
          coreRoots.add(KCHECK_REPLAY);
        else flags.fullCore = true;
      }
      if (below(f, "rust/proofseam-kcheck/vectors")) add("core-mbt");
      else if (!under(f, "rust/proofseam-kcheck/tests")) {
        if (
          under(f, "rust/proofseam-kcheck") ||
          under(f, "rust/proofseam-kcheck-core")
        )
          add("core-mbt", "lean");
        else if (under(f, "rust/proofseam-core/src")) add("core-mbt");
      }
      if (under(f, "rust/proofseam-core")) add("packages", "lean");
    } else return false;
    if (under(f, "lean")) {
      flags.fullCore = true;
      if (f.startsWith("lean/proofseam/") && f.endsWith(".lean"))
        changedLean.push(f);
      else flags.fullDogfood = true;
    } else if (under(f, "rust") || f === "deny.toml") {
      if (below(f, "rust/proofseam-kcheck/vectors")) flags.fullCore = true;
      else if (!under(f, "rust/proofseam-kcheck/tests")) {
        if (under(f, "rust/proofseam-kcheck")) {
          flags.fullCore = true;
          const kcheckMods = (context?.leanModules ?? []).filter((m) =>
            m.startsWith("proofseam.kcheck.")
          );
          if (kcheckMods.length > 0)
            for (const m of kcheckMods) dogfoodRoots.add(m);
          else flags.fullDogfood = true;
        } else if (under(f, "rust/proofseam-kcheck-core")) {
          if (
            canScopeCore &&
            context.coreCandidates.includes(
              "packages/ops/src/kcheck-realize.mbt.test.ts"
            )
          )
            coreRoots.add("packages/ops/src/kcheck-realize.mbt.test.ts");
          else flags.fullCore = true;
          const kcheckMods = (context?.leanModules ?? []).filter((m) =>
            m.startsWith("proofseam.kcheck.")
          );
          if (kcheckMods.length > 0)
            for (const m of kcheckMods) dogfoodRoots.add(m);
          else flags.fullDogfood = true;
        } else if (under(f, "rust/proofseam-core/src")) flags.fullCore = true;
      }
      if (under(f, "rust/proofseam-core")) flags.fullDogfood = true;
    }
    return true;
  };

  for (const f of files) {
    if (
      typeof f !== "string" ||
      isUnsafePath(f) ||
      BAD_GLOB.test(f) ||
      FAIL_BASENAME.test(f) ||
      under(f, ".github/workflows") ||
      under(f, ".semguard")
    )
      return fallback(`unsafe or global path ${JSON.stringify(f)}`);
    const twins = context?.twinInputs;
    if (twins && twins.size > 0) {
      if (dependents === undefined && CODE_FILE.test(f))
        return fallback("twin dependencies unavailable");
      const affected = f === "specs.json" ? (context.specsAffected ?? []) : [f];
      const reached =
        dependents === undefined
          ? affected
          : reverseClosureOf(affected, dependents);
      for (const file of reached)
        if (twins.has(file)) return fallback(`affected Spock twin via ${file}`);
    }
    if (
      leanAuditInputs.has(f) ||
      (dependents !== undefined &&
        !selected.has("lean") &&
        [...reverseClosureOf([f], dependents)].some((dep) =>
          leanAuditInputs.has(dep)
        ))
    )
      add("lean");
    if (FAIL.has(f)) return fallback(`FAIL path ${f}`);
    if (f === "specs.json") {
      if (
        context?.specsAffected === undefined ||
        context.specsAffected.length === 0
      )
        return fallback("specs.json diff unavailable or empty");
      add("formal");
      flags.usedSpecsDiff = true;
      for (const suite of context.specsAffected) formalTargets.add(suite);
      addRuntimeTargets(f);
      continue;
    }
    if (under(f, "packages/core/src/contract")) {
      if (dependents === undefined || !CODE_FILE.test(f))
        return fallback(
          `contract dependencies unavailable or non-code path ${f}`
        );
      add("packages");
      const reached = reverseClosureOf([f], dependents);
      for (const dep of reached) {
        if (dep === f || dep === "packages/core/src/contract/index.ts")
          continue;
        if (
          dep === "packages/core/src/index.ts" ||
          dep === "packages/core/src/mem.ts"
        )
          continue;
        if (triggers.has(dep)) {
          if (!triggers.has(f)) reverseOnly = true;
          add("formal");
          formalTargets.add(dep);
        }
        if (under(dep, "packages/core/src/contract")) continue;
        routeSingle(dep, true);
      }
      if (triggers.has(f)) {
        add("formal");
        formalTargets.add(f);
      }
      addRuntimeTargets(f);
      continue;
    }
    if (!routeSingle(f, false)) return fallback(`unrouted path ${f}`);
    addRuntimeTargets(f);
  }

  let coreFiles: ReadonlyArray<string> | undefined;
  if (
    selected.has("core-mbt") &&
    !flags.fullCore &&
    dependents !== undefined &&
    context?.coreCandidates !== undefined
  ) {
    const candidateSet = new Set(context.coreCandidates);
    const reached = reverseClosureOf([...coreRoots], dependents);
    coreFiles = [...reached].filter((file) => candidateSet.has(file)).sort();
  }

  let dogfoodModules: ReadonlyArray<string> | undefined;
  if (!flags.fullDogfood) {
    const collected = new Set<string>(dogfoodRoots);
    if (changedLean.length > 0) {
      const closed =
        context?.tree === undefined
          ? undefined
          : leanReverseClosure({ tree: context.tree, changedLean });
      if (closed === undefined) flags.fullDogfood = true;
      else for (const mod of closed) collected.add(mod);
    }
    if (!flags.fullDogfood) dogfoodModules = [...collected].sort();
  }

  const replay = formalTargets.has(KCHECK_REPLAY);
  if (flags.usedDerivedTargets) {
    if (selected.has("formal") && !flags.fullFormal) {
      const original = flags.usedSpecsDiff
        ? formalTargets
        : new Set(replay ? [...files, KCHECK_REPLAY] : files);
      const reached = context?.suites?.filter((suite) =>
        [...original].some(
          (file) =>
            typeof file === "string" &&
            (suite.closure ?? suite.inputs).has(file)
        )
      );
      if (
        (reverseOnly && !flags.usedSpecsDiff) ||
        reached === undefined ||
        reached.length === 0 ||
        reached.some((suite) =>
          [...original].some(
            (input) =>
              typeof input === "string" &&
              suite.closure?.has(input) === true &&
              !suite.inputs.has(input)
          )
        )
      ) {
        flags.fullFormal = true;
        reason = "runtime targets cannot replace a full fallback";
      }
    }
    add("formal");
    if (!flags.usedSpecsDiff && !replay) formalTargets.clear();
    for (const suite of runtimeTargets) formalTargets.add(suite);
  }
  const ids = ALL_SHARDS.filter((id) => selected.has(id));
  const includeFormalTargets =
    (flags.usedSpecsDiff || flags.usedDerivedTargets || replay) &&
    !flags.fullFormal;
  return {
    ids,
    fullFormal: flags.fullFormal,
    reason,
    ...(coreFiles === undefined ? {} : { coreFiles }),
    ...(dogfoodModules === undefined ? {} : { dogfoodModules }),
    ...(includeFormalTargets && formalTargets.size > 0
      ? { formalTargets: [...formalTargets].sort() }
      : {}),
  };
};

export const selectShards = (input: {
  readonly files: ReadonlyArray<unknown>;
  readonly triggers: ReadonlySet<string>;
}): Array<string> => {
  const { files, triggers } = input;
  if (!Array.isArray(files) || files.length === 0) return [...ALL_SHARDS];
  return [...routeFiles(files, triggers).ids];
};

export interface SelectPlan {
  readonly reason?: string;
  readonly ids: ReadonlyArray<string>;
  readonly fullFormal: boolean;
  readonly coreFiles?: ReadonlyArray<string>;
  readonly dogfoodModules?: ReadonlyArray<string>;
  readonly formalTargets?: ReadonlyArray<string>;
}

const fullRun = (cause: unknown): SelectPlan => ({
  ids: [...ALL_SHARDS],
  fullFormal: true,
  reason: String(cause),
});

export const selectPlan = (input: {
  readonly files: ReadonlyArray<unknown>;
  readonly triggers: ReadonlySet<string>;
  readonly context?: ScopeContext;
}): SelectPlan => {
  const { files, triggers, context } = input;
  if (!Array.isArray(files) || files.length === 0)
    return { ids: [...ALL_SHARDS], fullFormal: true, reason: "empty diff" };
  try {
    return routeFiles(files, triggers, context);
  } catch (cause) {
    return fullRun(cause);
  }
};

export interface SelectMatrixEntry {
  readonly id:
    | `formal-${number}`
    | "lean"
    | `core-${number}`
    | `dogfood-${number}`;
  readonly formal: boolean;
  readonly formal_scoped?: boolean;
  readonly formal_slots?: string;
  readonly formal_total?: number;
  readonly formal_targets?: string;
  readonly lean: boolean;
  readonly core_mbt: boolean;
  readonly core_shard?: string;
  readonly core_files?: string;
  readonly dogfood: boolean;
  readonly dogfood_modules?: string;
  readonly dogfood_extras?: boolean;
}

export interface SelectOutput {
  readonly matrix: ReadonlyArray<SelectMatrixEntry>;
  readonly has_shards: boolean;
  readonly packages: boolean;
  readonly rust: boolean;
  readonly payload: string;
  readonly summary: string;
}

export const buildSelectOutput = ({
  ids,
  reason,
  fullFormal,
  coreFiles,
  dogfoodModules,
  formalTargets,
  suites,
  changed,
  coreCandidates,
  leanModules,
}: SelectPlan & {
  readonly suites: ReadonlyArray<FormalSuite>;
  readonly changed: ReadonlyArray<string>;
  readonly coreCandidates?: ReadonlyArray<string>;
  readonly leanModules?: ReadonlyArray<string>;
}): SelectOutput => {
  const selected = new Set(ids);
  if (fullFormal && !selected.has("formal"))
    throw new Error("full formal run must include formal shard");
  const formalMatrix: Array<SelectMatrixEntry> = [];
  const otherMatrix: Array<SelectMatrixEntry> = [];
  const lean = selected.has("lean");
  const core_mbt = selected.has("core-mbt");
  const idle = { formal: false, lean: false, core_mbt: false, dogfood: false };
  if (lean) otherMatrix.push({ ...idle, id: "lean", lean });
  if (core_mbt) {
    if (coreFiles !== undefined) {
      const shards = packCoreShards({
        files: coreFiles,
        targetSeconds: CORE_SHARD_TARGET_SECONDS,
      });
      for (const [position, shard] of shards.entries())
        otherMatrix.push({
          ...idle,
          id: `core-${position + 1}`,
          core_mbt: true,
          core_files: shard.files.join(" "),
        });
    } else if (coreCandidates !== undefined && coreCandidates.length > 0) {
      const shards = packCoreShards({
        files: coreCandidates,
        maxShards: CORE_SHARD_COUNT,
      });
      for (const [position, shard] of shards.entries())
        otherMatrix.push({
          ...idle,
          id: `core-${position + 1}`,
          core_mbt: true,
          core_files: shard.files.join(" "),
        });
    } else {
      for (let index = 1; index <= CORE_SHARD_COUNT; index += 1)
        otherMatrix.push({
          ...idle,
          id: `core-${index}`,
          core_mbt: true,
          core_shard: `${index}/${CORE_SHARD_COUNT}`,
        });
    }
    if (dogfoodModules === undefined) {
      if (leanModules !== undefined && leanModules.length > 0) {
        const shards = packDogfoodShards({
          modules: leanModules,
          maxShards: DOGFOOD_SHARD_COUNT,
          includeExtras: true,
        });
        for (const [position, shard] of shards.entries())
          otherMatrix.push({
            ...idle,
            id: `dogfood-${position + 1}`,
            dogfood: true,
            dogfood_modules: shard.modules.join(","),
            dogfood_extras: shard.extras,
          });
      } else {
        otherMatrix.push({
          ...idle,
          id: "dogfood-1",
          dogfood: true,
          dogfood_extras: true,
        });
      }
    } else if (dogfoodModules.length > 0) {
      const shards = packDogfoodShards({
        modules: dogfoodModules,
        maxShards: DOGFOOD_SHARD_COUNT,
        includeExtras: false,
      });
      for (const [position, shard] of shards.entries())
        otherMatrix.push({
          ...idle,
          id: `dogfood-${position + 1}`,
          dogfood: true,
          dogfood_modules: shard.modules.join(","),
          dogfood_extras: shard.extras,
        });
    }
  }
  let summary = "formal skipped";
  if (selected.has("formal")) {
    const hasTargets = formalTargets !== undefined && formalTargets.length > 0;
    const matchesSuite = (
      suite: FormalSuite,
      file: string,
      useClosure: boolean
    ): boolean =>
      file === suite.path ||
      (useClosure ? (suite.closure ?? suite.inputs) : suite.inputs).has(file);
    const extraChanged = hasTargets
      ? changed.filter(
          (file) =>
            file !== "specs.json" &&
            !formalTargets.includes(file) &&
            suites.some((suite) => matchesSuite(suite, file, true))
        )
      : [];
    const targetFiles = hasTargets
      ? [...new Set([...formalTargets, ...extraChanged])].sort()
      : changed;
    const declared = suites.filter((suite) =>
      targetFiles.some((file) => matchesSuite(suite, file, false))
    );
    const reached = suites.filter((suite) =>
      targetFiles.some((file) => matchesSuite(suite, file, true))
    );
    const allTargetsSafe =
      !hasTargets ||
      targetFiles.every(
        (target) =>
          target !== "specs.json" &&
          /^[a-zA-Z0-9._/-]+$/u.test(target) &&
          !target.startsWith("-") &&
          !target.startsWith("/") &&
          !target.includes("..")
      );
    const fallbackReason = (): string | undefined => {
      if (fullFormal) return reason ?? "full plan";
      if (!allTargetsSafe) return "unsafe target";
      if (reached.length === 0) return "no reached suites";
      if (formalTargets?.length === 0) return "empty targets";
      if (new Set(suites.map((suite) => suite.path)).size !== suites.length)
        return "ambiguous suite paths";
      const missing = formalTargets?.find(
        (file) => !reached.some((suite) => matchesSuite(suite, file, true))
      );
      if (missing !== undefined) return `unmatched target ${missing}`;
      if (
        suites.some(
          ({ inputs, closure, path }) =>
            closure === undefined ||
            !closure.has(path) ||
            [...inputs].some((input) => !closure.has(input))
        )
      )
        return "incomplete import closure";
      if (reached.length !== declared.length) return "undeclared dependency";
      return undefined;
    };
    const fallback = fallbackReason();
    const scoped = fallback === undefined;
    const affected = reached;
    const numbered = scoped ? affected : suites;
    summary = `formal ${fallback === undefined ? "declared" : `full (${fallback})`}: declared=${declared.length} reached=${reached.length} selected=${numbered.length}/${suites.length}`;
    const headroom =
      MAX_CONCURRENT_JOBS - FIXED_NON_SHARD_JOBS - otherMatrix.length;
    const ceiling = headroom < MAX_FORMAL_SHARDS ? headroom : MAX_FORMAL_SHARDS;
    const maxShards = ceiling > 1 ? ceiling : 1;
    const shards = packSlots({
      suites: numbered,
      numbered,
      targetSeconds: scoped
        ? SCOPED_FORMAL_SHARD_TARGET_SECONDS
        : FORMAL_SHARD_TARGET_SECONDS,
      maxShards,
    });
    const targetArg = scoped && hasTargets ? targetFiles.join(" ") : undefined;
    for (const [position, shard] of shards.entries())
      formalMatrix.push({
        ...idle,
        id: `formal-${position + 1}`,
        formal: true,
        formal_scoped: scoped,
        formal_slots: shard.slots.join(" "),
        formal_total: shard.total,
        ...(targetArg === undefined ? {} : { formal_targets: targetArg }),
      });
  }
  const matrix = [...formalMatrix, ...otherMatrix];
  const has_shards = matrix.length > 0;
  const packages = selected.has("packages");
  const rust = selected.has("rust");
  const payload = `matrix=${JSON.stringify(matrix)}\nhas_shards=${has_shards ? "true" : "false"}\npackages=${packages ? "true" : "false"}\nrust=${rust ? "true" : "false"}\n`;
  return { matrix, has_shards, packages, rust, payload, summary };
};

const PROMISOR_KEY = "remote.origin.promisor";

const loadHeadTree = (fetchBlobs = true): SourceTree => {
  const git = (args: ReadonlyArray<string>, input = ""): Buffer =>
    execFileSync("git", [...args], {
      input,
      maxBuffer: MAX_BUFFER,
      stdio: ["pipe", "pipe", "pipe"],
    });
  const blobs = new Map<string, string>();
  const symlinks = new Set<string>();
  for (const entry of git(["ls-tree", "-r", "-z", "HEAD"])
    .toString("utf8")
    .split("\0")) {
    const match = /^100\d{3} blob ([0-9a-f]+)\t([\s\S]+)$/u.exec(entry);
    if (match !== null) blobs.set(match[2] ?? "", match[1] ?? "");
    const link = /^120000 blob [0-9a-f]+\t([\s\S]+)$/u.exec(entry)?.[1];
    if (link !== undefined) symlinks.add(link);
  }
  const sources = new Map<string, string>();
  if (fetchBlobs) {
    const paths = [...blobs.keys()].filter(
      (path) =>
        path === "tsconfig.json" ||
        path === "specs.json" ||
        path.endsWith("/Cargo.toml") ||
        path === TCB_MANIFEST_PATH ||
        path === CONTRACT_LOCK_PATH ||
        path === BUG_REPLAY_MANIFEST_PATH ||
        CODE_FILE.test(path) ||
        (path.startsWith("lean/") && path.endsWith(".lean")) ||
        (path.startsWith("rust/") && path.endsWith(".rs"))
    );
    const request = paths.map((path) => `${blobs.get(path) ?? ""}\n`).join("");
    const partial = git(["config", "--default", "", "--get", PROMISOR_KEY]);
    if (partial.toString("utf8").trim() === "true")
      git(
        [
          "-c",
          "fetch.negotiationAlgorithm=noop",
          "fetch",
          "origin",
          "--no-tags",
          "--no-write-fetch-head",
          "--recurse-submodules=no",
          "--filter=blob:none",
          "--stdin",
        ],
        request
      );
    const batch = git(["cat-file", "--batch"], request);
    let at = 0;
    for (const path of paths) {
      const end = batch.indexOf(0x0a, at);
      const header = batch.toString("utf8", at, end);
      const size = /^[0-9a-f]+ blob (\d+)$/u.exec(header)?.[1];
      if (end < 0 || size === undefined)
        throw new Error(`unreadable blob: ${path}`);
      at = end + 1 + Number(size);
      sources.set(path, batch.toString("utf8", end + 1, at));
      at += 1;
    }
  }
  return {
    files: new Set(blobs.keys()),
    symlinks,
    read: (path) => {
      const source = sources.get(path);
      if (source === undefined) throw new Error(`unreadable source: ${path}`);
      return source;
    },
  };
};

export const runCli = (
  env: Readonly<Record<string, string | undefined>> = process.env
): void => {
  const event = env["EVENT_NAME"] ?? "";
  const base = env["BASE"] ?? "";
  const mainPush = event === "push" && env["GITHUB_REF"] === "refs/heads/main";
  const canDiff =
    (event === "pull_request" || event === "push") &&
    !mainPush &&
    /^[0-9a-f]{40,64}$/iu.test(base) &&
    !/^0+$/u.test(base);
  const git = (args: ReadonlyArray<string>, trim = true): string => {
    const out = execFileSync("git", [...args], {
      encoding: "utf8",
      maxBuffer: MAX_BUFFER,
      stdio: ["ignore", "pipe", "pipe"],
    });
    return trim ? out.trim() : out;
  };
  let suites = loadFormalSuites();
  let changed: ReadonlyArray<string> = [];
  let coreCandidates: ReadonlyArray<string> | undefined;
  let leanModules: ReadonlyArray<string> | undefined;
  const defaultReason = (): string => {
    if (canDiff) return "sidecar or missing merge base";
    if (mainPush) return "main push";
    if (event === "pull_request" || event === "push") return "invalid base";
    return event;
  };
  let plan: SelectPlan = {
    ids: [...ALL_SHARDS],
    fullFormal: true,
    reason: defaultReason(),
  };
  try {
    const tree = loadHeadTree(canDiff);
    coreCandidates = coreMbtFiles(tree);
    leanModules = allLeanModules(tree);
    if (canDiff) {
      if (event === "push") git(["merge-base", "--is-ancestor", base, "HEAD"]);
      const mb =
        event === "push"
          ? base.toLowerCase()
          : git(["merge-base", base, "HEAD"]);
      const sidecars = [...tree.files].some((f) =>
        f.toLowerCase().endsWith(".spec.json")
      );
      if (mb.length > 0 && !sidecars) {
        const diff = git(
          ["diff", "--name-status", "--no-renames", "-z", mb, "HEAD"],
          false
        )
          .split("\0")
          .filter((f) => f.length > 0);
        if (diff.some((field, index) => index % 2 === 0 && field === "D"))
          throw new Error("deletion or rename");
        changed = diff.filter((_, index) => index % 2 === 1);
        const closed = closeFormalSuites({ suites, tree });
        let dependents: ReadonlyMap<string, ReadonlySet<string>> | undefined;
        try {
          const allPkgSources = [...tree.files]
            .filter(
              (file) =>
                CODE_FILE.test(file) &&
                PKG_CODE.test(file) &&
                !file.startsWith("packages/ops/src/fixtures/")
            )
            .map((file) => [file, tree.read(file)] as const);
          if (allPkgSources.length > 0)
            dependents = buildReverseImports({
              tree,
              modules: readProductionModules(allPkgSources),
            });
        } catch (cause) {
          process.stderr.write(`reverse closure fallback: ${String(cause)}\n`);
        }
        let specsAffected: ReadonlyArray<string> | undefined;
        if (changed.includes("specs.json")) {
          try {
            const baseRaw = git(["show", `${mb}:specs.json`], false);
            const headRaw = tree.read("specs.json");
            specsAffected = diffSpecsJson({ baseRaw, headRaw })?.affectedSuites;
          } catch (cause) {
            process.stderr.write(`specs diff fallback: ${String(cause)}\n`);
          }
        }
        const runtimeDependents = deriveRuntimeDependents({
          tree,
          suites: closed,
        });
        plan = selectPlan({
          files: changed,
          triggers: closeTriggers({
            triggers: loadSpecsTriggers(),
            suites: closed,
          }),
          context: {
            twinInputs: twinInputsOf(readSpecs("specs.json")),
            tree,
            suites: closed,
            runtimeDependents,
            coreCandidates,
            leanModules,
            ...(dependents === undefined ? {} : { dependents }),
            ...(specsAffected === undefined ? {} : { specsAffected }),
          },
        });
        suites = closed;
      }
    }
  } catch (cause) {
    process.stderr.write(`selecting every shard: ${String(cause)}\n`);
    plan = fullRun(cause);
  }
  const { payload, summary } = buildSelectOutput({
    ...plan,
    suites,
    changed,
    ...(coreCandidates === undefined ? {} : { coreCandidates }),
    ...(leanModules === undefined ? {} : { leanModules }),
  });
  process.stderr.write(`${JSON.stringify(summary)}\n`);
  const out = env["GITHUB_OUTPUT"];
  if (out !== undefined && out !== "") appendFileSync(out, payload, "utf8");
  else process.stdout.write(payload);
};

const isMain = (): boolean => {
  const argv1 = process.argv[1];
  if (argv1 === undefined || argv1 === "") return false;
  try {
    return (
      realpathSync(resolve(argv1)) ===
      realpathSync(fileURLToPath(import.meta.url))
    );
  } catch {
    return false;
  }
};

if (isMain()) {
  if (process.argv[2] === PARSE_MODULES)
    process.stdout.write(
      parseModules(readFileSync(0, "utf8"), process.argv[3] === "--production")
    );
  else runCli();
}
