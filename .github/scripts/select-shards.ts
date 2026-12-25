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
  "bun.lock",
  "toolchain.manifest.json",
  ".node-version",
  ".github/workflows/ready.yml",
  ".github/scripts/select-shards.ts",
  "specs.json",
  "lean/lakefile.toml",
  "lean/lake-manifest.json",
  "lean/lean-toolchain",
  "rust/Cargo.lock",
  "rust-toolchain.toml",
  "packages/core/src/index.ts",
  "packages/core/src/mem.ts",
]);

const FAIL_BASENAME =
  /(^|\/)(package\.json|tsconfig[^/]*\.json|vite\.config\.ts|Cargo\.toml)$/u;

const BAD_GLOB = /[*?[\]{}!#]/u;

export const FORMAL_SHARD_TARGET_SECONDS = 312;
export const CORE_SHARD_COUNT = 5;

const SPLIT_SUFFIX = /-\d+(?=(?:-mbt|\.mbt|-mutants)\.test\.ts$)/u;
const SUITE_START_SECONDS = 1;
const DEFAULT_RUN_SECONDS = 0.7;
const RUN_SECONDS: ReadonlyMap<string, number> = new Map([
  ["apps/web/test/deploy-preflight-mbt.test.ts", 1.4],
  ["packages/cli/test/analyze-scope.mbt.test.ts", 0.98],
  ["packages/cli/test/base-statements.mbt.test.ts", 19],
  ["packages/cli/test/cache-hmac.mbt.test.ts", 1.2],
  ["packages/cli/test/check-config-mbt.test.ts", 2.3],
  ["packages/cli/test/cli-modes.mbt.test.ts", 2],
  ["packages/cli/test/contract-gates.mbt.test.ts", 2.2],
  ["packages/cli/test/contract-lock-self-2-mbt.test.ts", 2.4],
  ["packages/cli/test/contract-lock-self-mbt.test.ts", 2.3],
  ["packages/cli/test/dogfood-lake-mbt.test.ts", 0.53],
  ["packages/cli/test/dogfood-mint-2-mbt.test.ts", 1.1],
  ["packages/cli/test/dogfood-mint-mbt.test.ts", 0.6],
  ["packages/cli/test/dogfood-receipt-mbt.test.ts", 0.92],
  ["packages/cli/test/dogfood-seal-mbt.test.ts", 2.5],
  ["packages/cli/test/dogfood-statements-2-mbt.test.ts", 2.9],
  ["packages/cli/test/dogfood-statements-mbt.test.ts", 0.64],
  ["packages/cli/test/empty-check.mbt.test.ts", 5.7],
  ["packages/cli/test/empty-run-2.mbt.test.ts", 12],
  ["packages/cli/test/empty-run.mbt.test.ts", 5.6],
  ["packages/cli/test/formal-runner-mbt.test.ts", 2.8],
  ["packages/cli/test/lock-command.mbt.test.ts", 1.4],
  ["packages/cli/test/merge-base-mbt.test.ts", 1.9],
  ["packages/cli/test/policy-check-integration-mbt.test.ts", 28],
  ["packages/cli/test/policy-diff-integration-mbt.test.ts", 33],
  ["packages/cli/test/policy-mint-integration-mbt.test.ts", 15],
  ["packages/cli/test/seam-manifest-gate.mbt.test.ts", 1.2],
  ["packages/cli/test/specs-anchors-git.mbt.test.ts", 1.6],
  ["packages/cli/test/specs-anchors.mbt.test.ts", 0.97],
  ["packages/cli/test/step-limit.mbt.test.ts", 5.2],
  ["packages/cli/test/verify-assay-check-integration-mbt.test.ts", 19],
  ["packages/cli/test/verify-assay-integration-mbt.test.ts", 18],
  ["packages/cli/test/verify-assay-mbt.test.ts", 0.89],
  ["packages/cli/test/verify-deps.mbt.test.ts", 0.96],
  ["packages/cli/test/verify-refusal-2.mbt.test.ts", 16],
  ["packages/cli/test/verify-refusal-3.mbt.test.ts", 28],
  ["packages/cli/test/verify-refusal.mbt.test.ts", 23],
  ["packages/cli/test/watch-cache-hmac.mbt.test.ts", 1.4],
  ["packages/cli/test/zero-magic-constant-cli.mbt.test.ts", 0.99],
  ["packages/core/test/contract/abi-schema-digest.mbt.test.ts", 0.43],
  ["packages/core/test/contract/adversarial-seam-harness.mbt.test.ts", 1.4],
  ["packages/core/test/contract/anti-theater.test.ts", 0.7],
  ["packages/core/test/contract/condition-expression.mbt.test.ts", 0.25],
  ["packages/core/test/contract/conservation-outflow-seam.mbt.test.ts", 0.25],
  ["packages/core/test/contract/contract-lock.mbt.test.ts", 0.57],
  ["packages/core/test/contract/contract.test.ts", 1.6],
  ["packages/core/test/contract/coverage-drop.mbt.test.ts", 0.45],
  ["packages/core/test/contract/cross-target-oracle.mbt.test.ts", 0.48],
  ["packages/core/test/contract/eager-import-guard.mbt.test.ts", 0.71],
  ["packages/core/test/contract/fault-strength-diff.mbt.test.ts", 3.1],
  ["packages/core/test/contract/non-interference-seam.mbt.test.ts", 0.31],
  ["packages/core/test/contract/policy.mbt.test.ts", 0.95],
  ["packages/core/test/contract/quorum.test.ts", 0.57],
  ["packages/core/test/contract/real-entrypoint-audit.mbt.test.ts", 0.6],
  ["packages/core/test/contract/receipt-hmac.mbt.test.ts", 0.31],
  ["packages/core/test/contract/receipt-premises.mbt.test.ts", 0.27],
  ["packages/core/test/contract/receipt-reuse.mbt.test.ts", 0.38],
  ["packages/core/test/contract/revert-persistence-seam.mbt.test.ts", 0.34],
  ["packages/core/test/contract/seam-manifest-ratchet.mbt.test.ts", 0.33],
  ["packages/core/test/contract/seek-equivalence.mbt.test.ts", 0.58],
  ["packages/core/test/contract/shell-scan.mbt.test.ts", 0.73],
  ["packages/core/test/contract/solana-tx-envelope.mbt.test.ts", 0.35],
  ["packages/core/test/contract/source-glob.mbt.test.ts", 0.47],
  ["packages/core/test/contract/step-order.mbt.test.ts", 0.93],
  ["packages/core/test/contract/strict-json.prop.test.ts", 0.73],
  ["packages/core/test/contract/totality-seam.mbt.test.ts", 0.39],
  ["packages/core/test/contract/transcript.test.ts", 1],
  ["packages/core/test/contract/two-phase-oracle.mbt.test.ts", 0.55],
  ["packages/core/test/contract/workflow-pins.mbt.test.ts", 0.33],
  ["packages/core/test/contract/workflow-yaml-diff.mbt.test.ts", 0.25],
  ["packages/core/test/harness/split-suite.mbt.test.ts", 0.37],
  ["packages/core/test/realize/audit-allowlist-2-mbt.test.ts", 2.4],
  ["packages/core/test/realize/audit-allowlist-mbt.test.ts", 3.2],
  ["packages/core/test/realize/counterexample-replay-mbt.test.ts", 5.8],
  ["packages/core/test/realize/diff-fuzz-mbt.test.ts", 1.2],
  ["packages/core/test/realize/proc-staging-2.mbt.test.ts", 7.2],
  ["packages/core/test/realize/proc-staging.mbt.test.ts", 4.4],
  ["packages/core/test/realize/raw-ident-mbt.test.ts", 1.1],
  ["packages/core/test/realize/rust-guard-mbt.test.ts", 0.92],
  ["packages/core/test/realize/rust-realize-kcheck.test.ts", 1.5],
  ["packages/core/test/realize/rust-realize-sequences.test.ts", 3.2],
  ["packages/core/test/realize/rust-realize-vectors.test.ts", 3.9],
  ["packages/core/test/realize/rust-syntax-lazy.mbt.test.ts", 1.1],
  ["packages/core/test/realize/sdf-equiv.test.ts", 1.9],
  ["packages/core/test/realize/select-shards-git-mbt.test.ts", 4.8],
  ["packages/core/test/realize/select-shards-imports-mbt.test.ts", 1.7],
  ["packages/core/test/realize/select-shards-mbt.test.ts", 1.5],
  ["packages/core/test/realize/sequence-vectors-mbt.test.ts", 0.57],
  ["packages/core/test/realize/toolchain-pins-mbt.test.ts", 0.79],
  ["packages/core/test/realize/vector-policy-mbt.test.ts", 0.61],
  ["packages/core/test/realize/vectors.test.ts", 1.8],
  ["packages/core/test/verifier/anti-theater-evidence-mbt.test.ts", 0.58],
  ["packages/core/test/verifier/anti-theater-mint-2-mbt.test.ts", 27],
  ["packages/core/test/verifier/anti-theater-mint-mbt.test.ts", 21],
  ["packages/core/test/verifier/assay-discovery-mbt.test.ts", 5],
  ["packages/core/test/verifier/assay-emitter-integration-2-mbt.test.ts", 2.9],
  ["packages/core/test/verifier/assay-emitter-integration-3-mbt.test.ts", 2.1],
  ["packages/core/test/verifier/assay-emitter-integration-4-mbt.test.ts", 9.6],
  ["packages/core/test/verifier/assay-emitter-integration-mbt.test.ts", 26],
  ["packages/core/test/verifier/assay-external-flags-mbt.test.ts", 1],
  ["packages/core/test/verifier/assay-libs-mbt.test.ts", 4.5],
  ["packages/core/test/verifier/assay-provision-mbt.test.ts", 1.8],
  ["packages/core/test/verifier/assay-universality-2-mbt.test.ts", 15],
  ["packages/core/test/verifier/assay-universality-mbt.test.ts", 14],
  ["packages/core/test/verifier/audit-rows.mbt.test.ts", 0.66],
  ["packages/core/test/verifier/axiom-closure-2-mbt.test.ts", 20],
  ["packages/core/test/verifier/axiom-closure-mbt.test.ts", 15],
  ["packages/core/test/verifier/axiom-rows.mbt.test.ts", 0.7],
  ["packages/core/test/verifier/axiom-types-2.mbt.test.ts", 8.8],
  ["packages/core/test/verifier/axiom-types.mbt.test.ts", 21],
  ["packages/core/test/verifier/choice-spec-2.mbt.test.ts", 15],
  ["packages/core/test/verifier/choice-spec.mbt.test.ts", 12],
  ["packages/core/test/verifier/choice-target.mbt.test.ts", 15],
  ["packages/core/test/verifier/closure-budget-show-2.mbt.test.ts", 32],
  ["packages/core/test/verifier/closure-budget-show.mbt.test.ts", 32],
  ["packages/core/test/verifier/closure-budget.mbt.test.ts", 29],
  ["packages/core/test/verifier/decidable-audit-2.mbt.test.ts", 15],
  ["packages/core/test/verifier/decidable-audit.mbt.test.ts", 22],
  ["packages/core/test/verifier/driver-cache-mbt.test.ts", 8.2],
  ["packages/core/test/verifier/driver-catch-guard-2.mbt.test.ts", 1.5],
  ["packages/core/test/verifier/driver-catch-guard-3.mbt.test.ts", 2.2],
  ["packages/core/test/verifier/driver-catch-guard-4.mbt.test.ts", 2],
  ["packages/core/test/verifier/driver-catch-guard.mbt.test.ts", 3.5],
  ["packages/core/test/verifier/driver-keywords.mbt.test.ts", 2.1],
  ["packages/core/test/verifier/executable-identity-mbt.test.ts", 1],
  ["packages/core/test/verifier/executable-toctou.mbt.test.ts", 1.2],
  ["packages/core/test/verifier/forbidden-closure-2.mbt.test.ts", 17],
  ["packages/core/test/verifier/forbidden-closure.mbt.test.ts", 19],
  ["packages/core/test/verifier/forbidden-seam.mbt.test.ts", 20],
  ["packages/core/test/verifier/generated-entry-2.mbt.test.ts", 7.3],
  ["packages/core/test/verifier/generated-entry-3.mbt.test.ts", 15],
  ["packages/core/test/verifier/generated-entry-4.mbt.test.ts", 7.4],
  ["packages/core/test/verifier/generated-entry-5.mbt.test.ts", 5.7],
  ["packages/core/test/verifier/generated-entry-6.mbt.test.ts", 9.7],
  ["packages/core/test/verifier/generated-entry-7.mbt.test.ts", 7.7],
  ["packages/core/test/verifier/generated-entry-8.mbt.test.ts", 7.3],
  ["packages/core/test/verifier/generated-entry-9.mbt.test.ts", 11],
  ["packages/core/test/verifier/generated-entry.mbt.test.ts", 6.8],
  ["packages/core/test/verifier/immutability-report.mbt.test.ts", 0.76],
  ["packages/core/test/verifier/immutability-scope.mbt.test.ts", 1.6],
  ["packages/core/test/verifier/independent-kernel-mbt.test.ts", 1.5],
  ["packages/core/test/verifier/independent-kernel-receipt-2.mbt.test.ts", 5.1],
  ["packages/core/test/verifier/independent-kernel-receipt.mbt.test.ts", 2.2],
  ["packages/core/test/verifier/independent-kernel-signing.mbt.test.ts", 9.1],
  ["packages/core/test/verifier/kcheck-arena-mutants.test.ts", 2.3],
  ["packages/core/test/verifier/kcheck-conformance-mutants.test.ts", 10],
  ["packages/core/test/verifier/kcheck-gate-mbt.test.ts", 1.1],
  ["packages/core/test/verifier/kcheck-realize-2-mbt.test.ts", 4.1],
  ["packages/core/test/verifier/kcheck-realize-3-mbt.test.ts", 5.3],
  ["packages/core/test/verifier/kcheck-realize-4-mbt.test.ts", 4.8],
  ["packages/core/test/verifier/kcheck-realize-5-mbt.test.ts", 3.2],
  ["packages/core/test/verifier/kcheck-realize-6-mbt.test.ts", 5.4],
  ["packages/core/test/verifier/kcheck-realize-7-mbt.test.ts", 4],
  ["packages/core/test/verifier/kcheck-realize-8-mbt.test.ts", 4.4],
  ["packages/core/test/verifier/kcheck-realize-mbt.test.ts", 4.7],
  ["packages/core/test/verifier/kcheck-rules-2-mutants.test.ts", 9.5],
  ["packages/core/test/verifier/kcheck-rules-3-mutants.test.ts", 8],
  ["packages/core/test/verifier/kcheck-rules-4-mutants.test.ts", 11],
  ["packages/core/test/verifier/kcheck-rules-5-mutants.test.ts", 16],
  ["packages/core/test/verifier/kcheck-rules-6-mutants.test.ts", 10],
  ["packages/core/test/verifier/kcheck-rules-mutants.test.ts", 8.6],
  ["packages/core/test/verifier/kcheck-session-mutants.test.ts", 3.4],
  ["packages/core/test/verifier/kcheck-whnf-mutants.test.ts", 3.6],
  ["packages/core/test/verifier/lean-options-2.mbt.test.ts", 19],
  ["packages/core/test/verifier/lean-options-3.mbt.test.ts", 20],
  ["packages/core/test/verifier/lean-options-4.mbt.test.ts", 22],
  ["packages/core/test/verifier/lean-options.mbt.test.ts", 17],
  ["packages/core/test/verifier/lean-services.mbt.test.ts", 0.77],
  ["packages/core/test/verifier/lean-ts-conformance.test.ts", 0.81],
  ["packages/core/test/verifier/meta-compare-2.mbt.test.ts", 28],
  ["packages/core/test/verifier/meta-compare.mbt.test.ts", 28],
  ["packages/core/test/verifier/meta-deps-2.mbt.test.ts", 7.9],
  ["packages/core/test/verifier/meta-deps-3.mbt.test.ts", 18],
  ["packages/core/test/verifier/meta-deps-4.mbt.test.ts", 34],
  ["packages/core/test/verifier/meta-deps-5.mbt.test.ts", 40],
  ["packages/core/test/verifier/meta-deps.mbt.test.ts", 34],
  ["packages/core/test/verifier/meta-inert.mbt.test.ts", 11],
  ["packages/core/test/verifier/meta-policy.mbt.test.ts", 0.65],
  ["packages/core/test/verifier/meta-provenance.mbt.test.ts", 34],
  ["packages/core/test/verifier/meta-source-2.mbt.test.ts", 12],
  ["packages/core/test/verifier/meta-source.mbt.test.ts", 28],
  ["packages/core/test/verifier/module-graph.mbt.test.ts", 26],
  ["packages/core/test/verifier/module-workers.mbt.test.ts", 0.56],
  ["packages/core/test/verifier/name-grammar.mbt.test.ts", 0.86],
  ["packages/core/test/verifier/olean-boundary.mbt.test.ts", 22],
  ["packages/core/test/verifier/olean-deps.mbt.test.ts", 0.85],
  ["packages/core/test/verifier/olean-extension-2-mbt.test.ts", 4.4],
  ["packages/core/test/verifier/olean-extension-3-mbt.test.ts", 3.8],
  ["packages/core/test/verifier/olean-extension-4-mbt.test.ts", 4],
  ["packages/core/test/verifier/olean-extension-mbt.test.ts", 5.9],
  ["packages/core/test/verifier/olean-hostile.mbt.test.ts", 18],
  ["packages/core/test/verifier/olean-parts-2.mbt.test.ts", 19],
  ["packages/core/test/verifier/olean-parts.mbt.test.ts", 18],
  ["packages/core/test/verifier/olean-reuse-2.mbt.test.ts", 10],
  ["packages/core/test/verifier/olean-reuse.mbt.test.ts", 21],
  ["packages/core/test/verifier/olean-root-pins.mbt.test.ts", 12],
  ["packages/core/test/verifier/olean-roots.mbt.test.ts", 12],
  ["packages/core/test/verifier/option-scanner.mbt.test.ts", 0.55],
  ["packages/core/test/verifier/premise-enumeration-2.mbt.test.ts", 16],
  ["packages/core/test/verifier/premise-enumeration.mbt.test.ts", 16],
  ["packages/core/test/verifier/refusal-message.mbt.test.ts", 0.52],
  ["packages/core/test/verifier/simp-entry.mbt.test.ts", 6.1],
  ["packages/core/test/verifier/staged-exec.mbt.test.ts", 1.1],
  ["packages/core/test/verifier/statement-closure.mbt.test.ts", 14],
  ["packages/core/test/verifier/statement-immutability.mbt.test.ts", 1],
  ["packages/core/test/verifier/type-def-budget-mbt.test.ts", 19],
  ["packages/core/test/verifier/vacuity-abort-mbt.test.ts", 11],
  ["packages/core/test/verifier/vacuity-exhaustion-2.mbt.test.ts", 23],
  ["packages/core/test/verifier/vacuity-exhaustion.mbt.test.ts", 12],
  ["packages/core/test/verifier/vacuity-premise-2-mbt.test.ts", 13],
  ["packages/core/test/verifier/vacuity-premise-3-mbt.test.ts", 15],
  ["packages/core/test/verifier/vacuity-premise-4-mbt.test.ts", 21],
  ["packages/core/test/verifier/vacuity-premise-5-mbt.test.ts", 11],
  ["packages/core/test/verifier/vacuity-premise-6-mbt.test.ts", 17],
  ["packages/core/test/verifier/vacuity-premise-mbt.test.ts", 12],
  ["packages/core/test/verifier/zygote-staging.mbt.test.ts", 2.5],
  ["packages/core/test/witness/ast-walker.mbt.test.ts", 0.77],
  ["packages/core/test/witness/nondeterminism-2.mbt.test.ts", 0.64],
  ["packages/core/test/witness/nondeterminism-3.mbt.test.ts", 0.74],
  ["packages/core/test/witness/nondeterminism-4.mbt.test.ts", 0.74],
  ["packages/core/test/witness/nondeterminism.mbt.test.ts", 1.2],
  ["packages/core/test/witness/obligation-tautology-2.mbt.test.ts", 1.3],
  ["packages/core/test/witness/obligation-tautology-3.mbt.test.ts", 0.66],
  ["packages/core/test/witness/obligation-tautology-4.mbt.test.ts", 0.84],
  ["packages/core/test/witness/obligation-tautology-5.mbt.test.ts", 0.88],
  ["packages/core/test/witness/obligation-tautology-6.mbt.test.ts", 1.4],
  ["packages/core/test/witness/obligation-tautology-7.mbt.test.ts", 1.1],
  ["packages/core/test/witness/obligation-tautology-8.mbt.test.ts", 1.8],
  ["packages/core/test/witness/obligation-tautology-9.mbt.test.ts", 1.2],
  ["packages/core/test/witness/obligation-tautology.mbt.test.ts", 1.9],
  ["packages/core/test/witness/transcript-binding-mbt.test.ts", 0.5],
  ["packages/core/test/witness/witness-staging.mbt.test.ts", 3.9],
  ["packages/core/test/witness/zero-magic-constant.mbt.test.ts", 0.89],
  ["packages/core/test/witness/zero-magic-limits.mbt.test.ts", 9],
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

const isRecord = (v: unknown): v is Readonly<Record<string, unknown>> =>
  v !== null && typeof v === "object" && !Array.isArray(v);

export const isUnsafePath = (f: unknown): boolean =>
  typeof f !== "string" ||
  /[\\\p{Cc}]/u.test(f) ||
  f.split("/").some((part) => part === "" || part === "." || part === "..");

const checkKeys = (
  obj: Readonly<Record<string, unknown>>,
  allowed: ReadonlyArray<string>
): void => {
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
        group === "mbt" &&
        timeoutSeconds !== undefined &&
        (typeof timeoutSeconds !== "number" ||
          !Number.isInteger(timeoutSeconds) ||
          timeoutSeconds < 1 ||
          timeoutSeconds > 120)
      )
        throw new Error("invalid timeoutSeconds");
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
const PRODUCTION_SOURCE = /^packages\/[^/]+\/src\//u;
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

const findSpecifiers = (file: string, source: string): ReadonlySet<string> => {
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
  for (const { 0: word, index } of source.matchAll(
    /\b(?:import|export|require|createRequire)\b/gu
  )) {
    const end = index + word.length;
    if (!code.startsWith(word, index)) {
      if (word === "require" || word === "createRequire") continue;
      if (word === "export" && !isErasedExportList(source, end)) continue;
      const erased = erasedSpecifier(source, end);
      if (erased !== undefined) found.add(erased);
      continue;
    }
    let open = skipGaps(code, end);
    if (word === "require" && code.startsWith("?.", open))
      open = skipGaps(code, open + 2);
    if (word === "export" || (word === "import" && code[open] !== "("))
      continue;
    const masked = `${code.slice(0, index)}1 1${code.slice(end)}`;
    if (!parsesAsModule(masked)) found.add(callSpecifier(code, open));
  }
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

const parseModules = (input: string): string =>
  JSON.stringify(
    parseTexts(input, 2).map(([file = "", source = ""]) => {
      try {
        return [file, "", ...findSpecifiers(file, source)];
      } catch (cause) {
        return [file, String(cause)];
      }
    })
  );

export const readModules = (
  sources: ReadonlyArray<readonly [file: string, source: string]>
): ReadonlyMap<string, ModuleImports> => {
  const output = execFileSync(
    process.execPath,
    [
      "--no-warnings",
      "--experimental-vm-modules",
      fileURLToPath(import.meta.url),
      PARSE_MODULES,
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
    const parsed = modules.get(importer);
    if (parsed === undefined)
      throw new Error(`missing source file: ${importer}`);
    if (parsed.error !== "") throw new Error(`${importer}: ${parsed.error}`);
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

export const formalSuiteSeconds = ({
  path,
  breaks,
}: Pick<FormalSuite, "path" | "breaks">): number =>
  SUITE_START_SECONDS +
  (breaks + 1) *
    (RUN_SECONDS.get(path) ??
      RUN_SECONDS.get(path.replace(SPLIT_SUFFIX, "")) ??
      DEFAULT_RUN_SECONDS);

export interface FormalShard {
  readonly slots: ReadonlyArray<number>;
  readonly total: number;
  readonly seconds: number;
}

const packSlots = ({
  suites,
  numbered,
}: {
  readonly suites: ReadonlyArray<FormalSuite>;
  readonly numbered: ReadonlyArray<FormalSuite>;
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
  const bins = Array.from(
    {
      length: Math.min(
        costs.length,
        Math.ceil(work / FORMAL_SHARD_TARGET_SECONDS)
      ),
    },
    () => ({ slots: new Array<number>(), seconds: 0 })
  );
  for (const { slot, seconds } of costs.sort((a, b) => b.seconds - a.seconds)) {
    const lightest = bins.reduce((best, bin) =>
      bin.seconds < best.seconds ? bin : best
    );
    lightest.slots.push(slot);
    lightest.seconds += seconds;
  }
  return bins.map((bin) => ({ ...bin, total: numbered.length }));
};

export const packFormalShards = (
  suites: ReadonlyArray<FormalSuite>
): ReadonlyArray<FormalShard> => packSlots({ suites, numbered: suites });

const under = (f: string, prefix: string): boolean =>
  f === prefix || f.startsWith(`${prefix}/`);
const below = (f: string, prefix: string): boolean =>
  f.startsWith(`${prefix}/`);

const routeFiles = (
  files: ReadonlyArray<unknown>,
  triggers: ReadonlySet<string>
): { readonly ids: ReadonlyArray<string>; readonly fullFormal: boolean } => {
  const selected = new Set<string>();
  let fullFormal = false;
  const add = (...ids: ReadonlyArray<string>): void => {
    for (const id of ids) selected.add(id);
  };
  for (const f of files) {
    if (
      typeof f !== "string" ||
      isUnsafePath(f) ||
      BAD_GLOB.test(f) ||
      FAIL.has(f) ||
      FAIL_BASENAME.test(f) ||
      under(f, ".github/workflows") ||
      under(f, ".semguard") ||
      under(f, "packages/core/src/contract")
    )
      return { ids: [...ALL_SHARDS], fullFormal: true };
    const lower = f.toLowerCase();
    if (
      triggers.has(f) ||
      lower.endsWith(".spock") ||
      lower.endsWith(".spec.json")
    ) {
      add("formal");
      if (lower.endsWith(".spock") || lower.endsWith(".spec.json"))
        fullFormal = true;
    }
    if (
      f === "packages/core/scripts/lean-check.ts" ||
      f === "packages/core/test/realize/sdf-equiv.test.ts"
    ) {
      add("lean");
      continue;
    }
    if (f === "packages/cli/test/package-smoke.test.ts") {
      add("packages");
      continue;
    }
    if (under(f, "examples/quickstart")) {
      add("core-mbt");
      continue;
    }
    if (
      under(f, "docs") ||
      under(f, "apps/web") ||
      under(f, "examples") ||
      (!f.includes("/") && f.endsWith(".md"))
    )
      continue;
    if (under(f, "packages/cli")) add("packages", "core-mbt");
    else if (
      below(f, "packages/core/src/realize") ||
      below(f, "packages/core/test/realize")
    )
      add("packages");
    else if (below(f, "packages/core/src/witness")) add("core-mbt", "packages");
    else if (below(f, "packages/core/test/witness")) add("core-mbt");
    else if (below(f, "packages/core/src/verifier"))
      add("core-mbt", "packages");
    else if (below(f, "packages/core/test/verifier")) add("core-mbt");
    else if (under(f, "formal")) {
      add("formal");
      fullFormal = true;
    } else if (under(f, "lean")) add("lean", "packages", "core-mbt");
    else if (under(f, "rust") || f === "deny.toml") {
      add("rust");
      if (under(f, "rust/proofseam-kcheck/tests")) {
        if (f === "rust/proofseam-kcheck/tests/conformance.jsonl") add("lean");
      } else {
        if (
          under(f, "rust/proofseam-kcheck") ||
          under(f, "rust/proofseam-kcheck-core")
        )
          add("core-mbt", "lean");
        else if (under(f, "rust/proofseam-core/src")) add("core-mbt");
      }
      if (under(f, "rust/proofseam-core")) add("packages", "lean");
    } else return { ids: [...ALL_SHARDS], fullFormal: true };
  }
  return {
    ids: ALL_SHARDS.filter((id) => selected.has(id)),
    fullFormal,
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
  readonly ids: ReadonlyArray<string>;
  readonly fullFormal: boolean;
}

export const selectPlan = (input: {
  readonly files: ReadonlyArray<unknown>;
  readonly triggers: ReadonlySet<string>;
}): SelectPlan => {
  const { files, triggers } = input;
  if (!Array.isArray(files) || files.length === 0)
    return { ids: [...ALL_SHARDS], fullFormal: true };
  return routeFiles(files, triggers);
};

export interface SelectMatrixEntry {
  readonly id: `formal-${number}` | "lean" | `core-${number}` | "dogfood";
  readonly formal: boolean;
  readonly formal_scoped?: boolean;
  readonly formal_slots?: string;
  readonly formal_total?: number;
  readonly lean: boolean;
  readonly core_mbt: boolean;
  readonly core_shard?: string;
  readonly dogfood: boolean;
}

export interface SelectOutput {
  readonly matrix: ReadonlyArray<SelectMatrixEntry>;
  readonly has_shards: boolean;
  readonly packages: boolean;
  readonly rust: boolean;
  readonly payload: string;
}

export const buildSelectOutput = ({
  ids,
  fullFormal,
  suites,
  changed,
}: SelectPlan & {
  readonly suites: ReadonlyArray<FormalSuite>;
  readonly changed: ReadonlyArray<string>;
}): SelectOutput => {
  const selected = new Set(ids);
  if (fullFormal && !selected.has("formal"))
    throw new Error("full formal run must include formal shard");
  const matrix: Array<SelectMatrixEntry> = [];
  const lean = selected.has("lean");
  const core_mbt = selected.has("core-mbt");
  const idle = { formal: false, lean: false, core_mbt: false, dogfood: false };
  if (selected.has("formal")) {
    const declared = suites.filter(({ inputs }) =>
      changed.some((file) => inputs.has(file))
    );
    const reached = suites.filter(({ inputs, closure = inputs }) =>
      changed.some((file) => closure.has(file))
    );
    const scoped = !fullFormal && reached.length === declared.length;
    const affected = fullFormal ? suites : reached;
    const numbered = scoped ? affected : suites;
    const shards = packSlots({ suites: affected, numbered });
    for (const [position, shard] of shards.entries())
      matrix.push({
        ...idle,
        id: `formal-${position + 1}`,
        formal: true,
        formal_scoped: scoped,
        formal_slots: shard.slots.join(" "),
        formal_total: shard.total,
      });
  }
  if (lean) matrix.push({ ...idle, id: "lean", lean });
  if (core_mbt) {
    for (let index = 1; index <= CORE_SHARD_COUNT; index += 1)
      matrix.push({
        ...idle,
        id: `core-${index}`,
        core_mbt,
        core_shard: `${index}/${CORE_SHARD_COUNT}`,
      });
    matrix.push({ ...idle, id: "dogfood", dogfood: true });
  }
  const has_shards = matrix.length > 0;
  const packages = selected.has("packages");
  const rust = selected.has("rust");
  const payload = `matrix=${JSON.stringify(matrix)}\nhas_shards=${has_shards ? "true" : "false"}\npackages=${packages ? "true" : "false"}\nrust=${rust ? "true" : "false"}\n`;
  return { matrix, has_shards, packages, rust, payload };
};

const PROMISOR_KEY = "remote.origin.promisor";

const loadHeadTree = (): SourceTree => {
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
  const paths = [...blobs.keys()].filter(
    (path) => path === "tsconfig.json" || CODE_FILE.test(path)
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
  const sources = new Map<string, string>();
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
  const canDiff =
    (event === "pull_request" || event === "push") &&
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
  let plan: SelectPlan = { ids: [...ALL_SHARDS], fullFormal: true };
  if (canDiff) {
    try {
      const mb = git(["merge-base", base, "HEAD"]);
      const sidecars = git(
        ["ls-tree", "-r", "-z", "--name-only", "HEAD"],
        false
      )
        .split("\0")
        .some((f) => f.toLowerCase().endsWith(".spec.json"));
      if (
        mb.length > 0 &&
        (event !== "push" || mb.toLowerCase() === base.toLowerCase()) &&
        !sidecars
      ) {
        changed = git(
          ["diff", "--name-only", "--no-renames", "-z", mb, "HEAD"],
          false
        )
          .split("\0")
          .filter((f) => f.length > 0);
        const tree = loadHeadTree();
        const closed = closeFormalSuites({ suites, tree });
        plan = selectPlan({
          files: changed,
          triggers: closeTriggers({
            triggers: loadSpecsTriggers(),
            suites: closed,
          }),
        });
        suites = closed;
      }
    } catch (cause) {
      process.stderr.write(`selecting every shard: ${String(cause)}\n`);
      plan = { ids: [...ALL_SHARDS], fullFormal: true };
    }
  }
  const { payload } = buildSelectOutput({ ...plan, suites, changed });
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
    process.stdout.write(parseModules(readFileSync(0, "utf8")));
  else runCli();
}
