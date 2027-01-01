import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";

import {
  type AuditScenario,
  realEntrypointAuditOps,
} from "./fixtures.fake.ts";

const { updateInv0, updateSeam0, updateTrace0 } = realEntrypointAuditOps;

export const CORE_SCENARIOS: ReadonlyArray<AuditScenario> = [
  {
    name: "not-built-yet-callee",
    mutate: (i) =>
      updateTrace0(i, (t) => ({ ...t, actualCallee: "NotBuiltYet" })),
    expectedCodes: ["shadowed-entrypoint", "stubbed-callee"],
  },
  {
    name: "not-built-yet-error-marker",
    mutate: (i) =>
      updateTrace0(i, (t) => ({
        ...t,
        errorMarker: "NotBuiltYet: rust artifact missing",
      })),
    expectedCodes: ["stubbed-callee"],
  },
  {
    name: "mock-builder-callee",
    mutate: (i) =>
      updateTrace0(i, (t) => ({
        ...t,
        actualCallee: `mockBuilder::${t.symbol}`,
      })),
    expectedCodes: ["module-path-mismatch", "stubbed-callee"],
  },
  {
    name: "stub-status-trace",
    mutate: (i) => updateTrace0(i, (t) => ({ ...t, status: "stubbed" })),
    expectedCodes: ["stubbed-callee"],
  },
  {
    name: "fake-shim-callee-chain",
    mutate: (i) =>
      updateTrace0(i, (t) => ({
        ...t,
        calleeChain: [t.actualCallee ?? t.symbol, "wasmShimFake"],
      })),
    expectedCodes: ["aliased-stub"],
  },
  {
    name: "test-only-callee-chain",
    mutate: (i) =>
      updateTrace0(i, (t) => ({
        ...t,
        calleeChain: ["packages/core/test/helpers/engine.ts"],
      })),
    expectedCodes: ["synthetic-implementation"],
  },
  {
    name: "inventory-test-only-flag",
    mutate: (i) => updateInv0(i, (r) => ({ ...r, isTestOnly: true })),
    expectedCodes: ["synthetic-implementation"],
  },
  {
    name: "inventory-stub-marker",
    mutate: (i) =>
      updateInv0(i, (r) => ({ ...r, implementationMarker: "NotBuiltYet" })),
    expectedCodes: ["stubbed-callee"],
  },
  {
    name: "aliased-stub-origin-symbol",
    mutate: (i) =>
      updateInv0(i, (r) => ({
        ...r,
        resolvedOriginSymbol: "stubCheckStream",
      })),
    expectedCodes: ["aliased-stub"],
  },
  {
    name: "aliased-stub-origin-test-only-path",
    mutate: (i) =>
      updateInv0(i, (r) => ({
        ...r,
        resolvedOriginPath: "packages/core/test/helpers/kcheck.ts",
      })),
    expectedCodes: ["aliased-stub"],
  },
  {
    name: "aliased-stub-origin-marker-path",
    mutate: (i) =>
      updateInv0(i, (r) => ({
        ...r,
        resolvedOriginPath: "packages/core/src/mock_kcheck.ts",
      })),
    expectedCodes: ["aliased-stub"],
  },
  {
    name: "reexported-stub-chain",
    mutate: (i) =>
      updateInv0(i, (r) => ({
        ...r,
        exportChain: [r.symbol, "internalAlias", "placeholderKernel"],
      })),
    expectedCodes: ["aliased-stub"],
  },
  {
    name: "shadowed-by-local-helper-flag",
    mutate: (i) =>
      updateTrace0(i, (t) => ({ ...t, shadowedByLocalHelper: true })),
    expectedCodes: ["shadowed-entrypoint"],
  },
  {
    name: "shadowed-by-wrong-leaf-callee",
    mutate: (i) =>
      updateTrace0(i, (t) => ({ ...t, actualCallee: "localHelperEval" })),
    expectedCodes: ["shadowed-entrypoint"],
  },
  {
    name: "shadowed-by-local-qualifier",
    mutate: (i) =>
      updateTrace0(i, (t) => ({
        ...t,
        actualCallee: `local_helper::${t.symbol}`,
      })),
    expectedCodes: ["shadowed-entrypoint"],
  },
  {
    name: "shadowed-callee-chain-qualifier",
    mutate: (i) =>
      updateTrace0(i, (t) => ({
        ...t,
        calleeChain: [t.actualCallee ?? t.symbol, `local_helper::${t.symbol}`],
      })),
    expectedCodes: ["shadowed-entrypoint"],
  },
  {
    name: "missing-from-inventory",
    mutate: (i) => ({ ...i, inventory: Arr.drop(i.inventory, 1) }),
    expectedCodes: ["missing-entrypoint"],
  },
  {
    name: "missing-inventory-digest",
    mutate: (i) => updateInv0(i, (r) => ({ ...r, artifactDigest: null })),
    expectedCodes: ["missing-artifact-digest"],
  },
  {
    name: "missing-trace-digest",
    mutate: (i) => updateTrace0(i, (t) => ({ ...t, artifactDigest: null })),
    expectedCodes: ["missing-artifact-digest"],
  },
  {
    name: "missing-declared-digest",
    mutate: (i) =>
      updateSeam0(i, (s) => ({ ...s, expectedArtifactDigest: null })),
    expectedCodes: ["missing-artifact-digest"],
  },
  {
    name: "inventory-digest-mismatch",
    mutate: (i) =>
      updateInv0(i, (r) => ({
        ...r,
        artifactDigest: C.sha256Digest("tampered-inventory-artifact"),
      })),
    expectedCodes: ["artifact-digest-mismatch"],
  },
  {
    name: "trace-digest-mismatch",
    mutate: (i) =>
      updateTrace0(i, (t) => ({
        ...t,
        artifactDigest: C.sha256Digest("tampered-runtime-artifact"),
      })),
    expectedCodes: ["artifact-digest-mismatch"],
  },
  {
    name: "colluding-inventory-and-trace-digest-mismatch",
    mutate: (i) => {
      const forged = C.sha256Digest("colluding-forged-artifact");
      return updateTrace0(
        updateInv0(i, (r) => ({ ...r, artifactDigest: forged })),
        (t) => ({ ...t, artifactDigest: forged })
      );
    },
    expectedCodes: ["artifact-digest-mismatch"],
  },
  {
    name: "inventory-module-mismatch",
    mutate: (i) =>
      updateInv0(i, (r) => ({ ...r, modulePath: "rust/other/src/lib.rs" })),
    expectedCodes: ["module-path-mismatch"],
  },
  {
    name: "trace-module-mismatch",
    mutate: (i) =>
      updateTrace0(i, (t) => ({
        ...t,
        actualModulePath: "rust/other/src/lib.rs",
      })),
    expectedCodes: ["module-path-mismatch"],
  },
  {
    name: "trace-module-omitted",
    mutate: (i) =>
      updateTrace0(i, (t) => ({
        seam: t.seam,
        target: t.target,
        symbol: t.symbol,
        artifactPath: t.artifactPath,
        artifactDigest: t.artifactDigest,
        actualCallee: t.actualCallee,
        executedVectors: t.executedVectors,
        status: t.status,
      })),
    expectedCodes: ["module-path-mismatch"],
  },
  {
    name: "trace-artifact-mismatch",
    mutate: (i) =>
      updateTrace0(i, (t) => ({
        ...t,
        artifactPath: "rust/target/release/libother.rlib",
      })),
    expectedCodes: ["artifact-path-mismatch"],
  },
];
