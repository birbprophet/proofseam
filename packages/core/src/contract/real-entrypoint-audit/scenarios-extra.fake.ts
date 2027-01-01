import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Str from "effect/String";

import {
  type AuditScenario,
  realEntrypointAuditOps,
} from "./fixtures.fake.ts";

const { updateInv0, updateSeam0, updateTrace0 } = realEntrypointAuditOps;

export const EXTRA_SCENARIOS: ReadonlyArray<AuditScenario> = [
  {
    name: "unexercised-entrypoint",
    mutate: (i) => ({ ...i, traces: Arr.drop(i.traces, 1) }),
    expectedCodes: ["unexercised-entrypoint"],
  },
  {
    name: "target-skipped-rust",
    mutate: (i) => updateTrace0(i, (t) => ({ ...t, status: "skipped" })),
    expectedCodes: ["target-skipped"],
  },
  {
    name: "target-skipped-wasm",
    mutate: (i) => ({
      ...i,
      traces: Arr.map(i.traces, (t) =>
        t.target === "wasm" ? { ...t, status: "skipped" as const } : t
      ),
    }),
    expectedCodes: ["target-skipped"],
  },
  {
    name: "target-skipped-ffi",
    mutate: (i) => ({
      ...i,
      traces: Arr.map(i.traces, (t) =>
        t.target === "ffi" ? { ...t, status: "skipped" as const } : t
      ),
    }),
    expectedCodes: ["target-skipped"],
  },
  {
    name: "zero-executed-vectors",
    mutate: (i) => updateTrace0(i, (t) => ({ ...t, executedVectors: 0 })),
    expectedCodes: ["zero-executed-vectors"],
  },
  {
    name: "inconclusive-trace",
    mutate: (i) => updateTrace0(i, (t) => ({ ...t, status: "inconclusive" })),
    expectedCodes: ["trace-not-executed"],
  },
  {
    name: "undeclared-seam-trace",
    mutate: (i) => ({
      ...i,
      traces: [
        ...i.traces,
        {
          ...Arr.getUnsafe(i.traces, 0),
          seam: "undeclared-shadow-seam",
        },
      ],
    }),
    expectedCodes: ["undeclared-seam-trace"],
  },
  {
    name: "duplicate-seam-declaration",
    mutate: (i) => ({
      ...i,
      seams: [...i.seams, Arr.getUnsafe(i.seams, 0)],
    }),
    expectedCodes: ["duplicate-declaration"],
  },
  {
    name: "duplicate-inventory-entry",
    mutate: (i) => ({
      ...i,
      inventory: [...i.inventory, Arr.getUnsafe(i.inventory, 0)],
    }),
    expectedCodes: ["duplicate-declaration"],
  },
  {
    name: "empty-inventory",
    mutate: (i) => ({ ...i, inventory: [] }),
    expectedCodes: ["empty-inventory", "missing-entrypoint"],
  },
  {
    name: "empty-seams",
    mutate: (i) => ({ ...i, seams: [] }),
    expectedCodes: [
      "empty-seams",
      "undeclared-seam-trace",
      "unexercised-entrypoint",
    ],
  },
  {
    name: "empty-traces",
    mutate: (i) => ({ ...i, traces: [] }),
    expectedCodes: ["empty-traces", "unexercised-entrypoint"],
  },
  {
    name: "malformed-path-escape",
    mutate: (i) =>
      updateSeam0(i, (s) => ({ ...s, modulePath: "../outside/lib.rs" })),
    expectedCodes: [
      "malformed-declaration",
      "undeclared-seam-trace",
      "unexercised-entrypoint",
    ],
  },
  {
    name: "wrong-crate-rust-callee",
    mutate: (i) =>
      updateTrace0(i, (t) => ({
        ...t,
        actualCallee: `other_crate::${t.symbol}`,
      })),
    expectedCodes: ["module-path-mismatch"],
  },
  {
    name: "wrong-submodule-rust-callee",
    mutate: (i) =>
      updateTrace0(i, (t) => ({
        ...t,
        actualCallee: `${
          Str.split("::")(t.actualCallee ?? "")[0]
        }::other_mod::${t.symbol}`,
      })),
    expectedCodes: ["module-path-mismatch"],
  },
  {
    name: "unqualified-rust-callee",
    mutate: (i) =>
      updateTrace0(i, (t) => ({
        ...t,
        actualCallee: t.symbol,
      })),
    expectedCodes: ["module-path-mismatch"],
  },
  {
    name: "wrong-namespace-wasm-callee",
    mutate: (i) => ({
      ...i,
      traces: Arr.map(i.traces, (t) =>
        t.target === "wasm"
          ? { ...t, actualCallee: `other_engine.${t.symbol}` }
          : t
      ),
    }),
    expectedCodes: ["module-path-mismatch"],
  },
  {
    name: "wrong-module-ts-callee",
    mutate: (i) => ({
      ...i,
      traces: Arr.map(i.traces, (t) =>
        t.target === "ts" ? { ...t, actualCallee: `other_gate#${t.symbol}` } : t
      ),
    }),
    expectedCodes: ["module-path-mismatch"],
  },
  {
    name: "wrong-crate-ffi-callee",
    mutate: (i) => ({
      ...i,
      traces: Arr.map(i.traces, (t) =>
        t.target === "ffi"
          ? { ...t, actualCallee: `other_native::${t.symbol}` }
          : t
      ),
    }),
    expectedCodes: ["module-path-mismatch"],
  },
  {
    name: "unexercised-extra-inventory-entry",
    mutate: (i) => ({
      ...i,
      inventory: [
        ...i.inventory,
        {
          target: "rust",
          symbol: "unreferenced_prod_fn",
          modulePath: "rust/kcheck_extra/src/lib.rs",
          artifactPath: "rust/target/release/libkcheck_extra.rlib",
          artifactDigest: C.sha256Digest("rust:libkcheck_extra.rlib"),
          resolvedOriginPath: "rust/kcheck_extra/src/lib.rs",
          resolvedOriginSymbol: "unreferenced_prod_fn",
          exportChain: ["unreferenced_prod_fn"],
          implementationMarker: "compiled-production",
          isTestOnly: false,
        },
      ],
    }),
    expectedCodes: ["unexercised-entrypoint"],
  },
  {
    name: "unexercised-inventory-null-digest-test-only",
    mutate: (i) => ({
      ...i,
      inventory: [
        ...i.inventory,
        {
          target: "rust",
          symbol: "orphan_prod_fn",
          modulePath: "rust/kcheck_orphan/src/lib.rs",
          artifactPath: "rust/target/release/libkcheck_orphan.rlib",
          artifactDigest: null,
          resolvedOriginPath: "rust/kcheck_orphan/src/lib.rs",
          resolvedOriginSymbol: "orphan_prod_fn",
          exportChain: ["orphan_prod_fn"],
          implementationMarker: "compiled-production",
          isTestOnly: true,
        },
      ],
    }),
    expectedCodes: [
      "missing-artifact-digest",
      "synthetic-implementation",
      "unexercised-entrypoint",
    ],
  },
  {
    name: "duplicate-inventory-differing-only-in-is-test-only",
    mutate: (i) => {
      const firstInv = Arr.getUnsafe(i.inventory, 0);
      return {
        ...i,
        inventory: [...i.inventory, { ...firstInv, isTestOnly: true }],
      };
    },
    expectedCodes: ["duplicate-declaration", "synthetic-implementation"],
  },
  {
    name: "concatenated-lowercase-notbuiltyet-origin",
    mutate: (i) =>
      updateInv0(i, (r) => ({
        ...r,
        resolvedOriginSymbol: "notbuiltyet",
      })),
    expectedCodes: ["aliased-stub"],
  },
  {
    name: "concatenated-lowercase-wasmshim-origin",
    mutate: (i) =>
      updateInv0(i, (r) => ({
        ...r,
        resolvedOriginSymbol: "wasmshim",
      })),
    expectedCodes: ["aliased-stub"],
  },
  {
    name: "concatenated-lowercase-placeholder-origin",
    mutate: (i) =>
      updateInv0(i, (r) => ({
        ...r,
        resolvedOriginSymbol: "placeholderkernel",
      })),
    expectedCodes: ["aliased-stub"],
  },
  {
    name: "concatenated-lowercase-todo-origin",
    mutate: (i) =>
      updateInv0(i, (r) => ({
        ...r,
        resolvedOriginSymbol: "kerneltodoverifier",
      })),
    expectedCodes: ["aliased-stub"],
  },
  {
    name: "camel-case-todo-origin",
    mutate: (i) =>
      updateInv0(i, (r) => ({
        ...r,
        resolvedOriginSymbol: "myTodoHelper",
      })),
    expectedCodes: ["aliased-stub"],
  },
  {
    name: "rust-index-rs-missing-index-qualifier",
    mutate: (i) => {
      const s0 = Arr.getUnsafe(i.seams, 0);
      const indexMod = Str.replace(
        "/src/lib.rs",
        "/src/index.rs"
      )(s0.modulePath);
      return updateTrace0(
        updateInv0(
          updateSeam0(i, (s) => ({ ...s, modulePath: indexMod })),
          (r) => ({
            ...r,
            modulePath: indexMod,
            resolvedOriginPath: indexMod,
          })
        ),
        (t) => ({ ...t, actualModulePath: indexMod })
      );
    },
    expectedCodes: ["module-path-mismatch"],
  },
  {
    name: "rust-artifact-derived-qualifier-override",
    mutate: (i) => {
      const s0 = Arr.getUnsafe(i.seams, 0);
      const subMod = Str.replace(
        "/src/lib.rs",
        "/src/verifier.rs"
      )(s0.modulePath);
      const crateName = Str.split("::")(
        Arr.getUnsafe(i.traces, 0).actualCallee ?? ""
      )[0];
      const shortArtifact = `${crateName}.rlib`;
      return updateTrace0(
        updateInv0(
          updateSeam0(i, (s) => ({
            ...s,
            modulePath: subMod,
            artifactPath: shortArtifact,
          })),
          (r) => ({
            ...r,
            modulePath: subMod,
            resolvedOriginPath: subMod,
            artifactPath: shortArtifact,
          })
        ),
        (t) => ({
          ...t,
          actualModulePath: subMod,
          artifactPath: shortArtifact,
        })
      );
    },
    expectedCodes: ["module-path-mismatch"],
  },
];
