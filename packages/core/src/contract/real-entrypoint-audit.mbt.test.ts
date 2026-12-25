import { assert, describe, it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Order from "effect/Order";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { checkTapeRuns, type Tape } from "../tape-replay.fake.ts";

type AuditInput = C.RealEntrypointAuditInput;
type Seam = C.SeamEntrypointContract;
type Inv = C.ProductionEntrypointRecord;
type Trace = C.SeamExecutionTrace;
type Target = C.EntrypointTargetKind;
type Code = C.RealEntrypointViolationCode;

const TARGETS: ReadonlyArray<Target> = ["rust", "wasm", "ffi", "ts"];

const codesOf = (v: C.RealEntrypointAuditVerdict): ReadonlyArray<Code> =>
  Arr.sort(Arr.dedupe(Arr.map(v.findings, (f) => f.code)), Order.String);

const evaluateBoth = (input: AuditInput): C.RealEntrypointAuditVerdict => {
  const verdict = C.evaluateRealEntrypointAudit(input);
  const raw = S.encodeSync(S.fromJsonString(C.RealEntrypointAuditInput))(input);
  assert.deepStrictEqual(C.evaluateRealEntrypointAuditJson(raw), verdict);
  assert.isTrue(
    Result.isSuccess(S.decodeResult(C.RealEntrypointAuditVerdict)(verdict))
  );
  return verdict;
};

const artifactFor = (target: Target, idx: number) => {
  if (target === "rust")
    return {
      modulePath: `rust/kcheck_${idx}/src/lib.rs`,
      artifactPath: `rust/target/release/libkcheck_${idx}.rlib`,
      symbol: `check_stream_${idx}`,
      callee: `kcheck_${idx}::check_stream_${idx}`,
    };
  if (target === "wasm")
    return {
      modulePath: `crates/engine_${idx}/src/wasm.rs`,
      artifactPath: `pkg/engine_${idx}_bg.wasm`,
      symbol: `wasm_eval_${idx}`,
      callee: `engine_${idx}.wasm_eval_${idx}`,
    };
  if (target === "ffi")
    return {
      modulePath: `crates/native_${idx}/src/ffi.rs`,
      artifactPath: `target/release/libnative_${idx}.so`,
      symbol: `ffi_verify_${idx}`,
      callee: `ffi_verify_${idx}`,
    };
  return {
    modulePath: `packages/core/src/contract/gate_${idx}.ts`,
    artifactPath: `packages/core/dist/contract/gate_${idx}.mjs`,
    symbol: `evaluateGate${idx}`,
    callee: `gate_${idx}#evaluateGate${idx}`,
  };
};

const genCleanInput = (t: Tape): AuditInput => {
  const base = t.int(1, 50) * 10;
  const seams: Array<Seam> = [];
  const inventory: Array<Inv> = [];
  const traces: Array<Trace> = [];
  for (let i = 0; i < TARGETS.length; i += 1) {
    const target = Arr.getUnsafe(TARGETS, i);
    const id = base + i;
    const spec = artifactFor(target, id);
    const digest = C.sha256Digest(`${target}:${spec.artifactPath}:${id}`);
    const seam = `seam-${target}-${id}`;
    const minVectors = t.int(1, 5);
    const executedVectors = minVectors + t.int(0, 20);
    seams.push({
      seam,
      target,
      symbol: spec.symbol,
      modulePath: spec.modulePath,
      artifactPath: spec.artifactPath,
      expectedArtifactDigest: digest,
      minVectors,
    });
    inventory.push({
      target,
      symbol: spec.symbol,
      modulePath: spec.modulePath,
      artifactPath: spec.artifactPath,
      artifactDigest: digest,
      resolvedOriginPath: spec.modulePath,
      resolvedOriginSymbol: spec.symbol,
      exportChain: [spec.symbol],
      implementationMarker: "compiled-production",
      isTestOnly: false,
    });
    traces.push({
      seam,
      target,
      symbol: spec.symbol,
      artifactPath: spec.artifactPath,
      artifactDigest: digest,
      actualCallee: spec.callee,
      actualModulePath: spec.modulePath,
      calleeChain: [spec.callee],
      executedVectors,
      status: "executed",
    });
  }
  return {
    schemaVersion: C.REAL_ENTRYPOINT_AUDIT_SCHEMA_VERSION,
    seams,
    inventory,
    traces,
  };
};

const updateTrace0 = (
  input: AuditInput,
  fn: (t: Trace) => Trace
): AuditInput => ({
  ...input,
  traces: Arr.map(input.traces, (tr, i) => (i === 0 ? fn(tr) : tr)),
});

const updateInv0 = (input: AuditInput, fn: (r: Inv) => Inv): AuditInput => ({
  ...input,
  inventory: Arr.map(input.inventory, (r, i) => (i === 0 ? fn(r) : r)),
});

const updateSeam0 = (input: AuditInput, fn: (s: Seam) => Seam): AuditInput => ({
  ...input,
  seams: Arr.map(input.seams, (s, i) => (i === 0 ? fn(s) : s)),
});

const SCENARIOS: ReadonlyArray<{
  readonly name: string;
  readonly mutate: (input: AuditInput) => AuditInput;
  readonly expectedCodes: ReadonlyArray<Code>;
}> = [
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
        actualCallee: `${Str.split("::")(t.actualCallee ?? "")[0]}::other_mod::${t.symbol}`,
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

const MALFORMED_JSON: ReadonlyArray<(valid: string) => string> = [
  () => "",
  () => "{broken",
  (j) => `${j} extra`,
  (j) =>
    Str.replace(
      '"schemaVersion":',
      '"schemaVersion":"real-entrypoint-audit/1","schemaVersion":'
    )(j),
  (j) => Str.replace("real-entrypoint-audit/1", "real-entrypoint-audit/999")(j),
  (j) => `{"unexpected":true,${Str.slice(1)(j)}`,
  (j) => `{"__proto__":{"evil":1},${Str.slice(1)(j)}`,
  (j) => `{"constructor":{"evil":1},${Str.slice(1)(j)}`,
  (j) => `{"prototype":{"evil":1},${Str.slice(1)(j)}`,
];

describe("real-entrypoint-audit MBT", () => {
  it.effect(
    "accepts real production bindings across rust/wasm/ffi/ts with order-invariant digests",
    () =>
      Effect.gen(function* () {
        const verdict = yield* checkTape({
          seed: 0x0285_2001,
          runs: 120,
          gen: (t) => genCleanInput(t),
          prop: (input) =>
            Effect.sync(() => {
              const v = evaluateBoth(input);
              assert.isTrue(v.accepted, JSON.stringify(v.findings));
              assert.strictEqual(v.auditedSeams.length, TARGETS.length);
              assert.strictEqual(v.exercisedSymbols.length, TARGETS.length);
              const expectedVectors = Arr.reduce(
                input.traces,
                0,
                (acc, tr) => acc + tr.executedVectors
              );
              assert.strictEqual(v.totalExecutedVectors, expectedVectors);

              const reversed: AuditInput = {
                schemaVersion: input.schemaVersion,
                seams: Arr.reverse(input.seams),
                inventory: Arr.reverse(input.inventory),
                traces: Arr.reverse(input.traces),
              };
              const vRev = evaluateBoth(reversed);
              assert.isTrue(vRev.accepted, JSON.stringify(vRev.findings));
              assert.strictEqual(vRev.verdictDigest, v.verdictDigest);
              assert.deepStrictEqual(vRev.auditedSeams, v.auditedSeams);
              assert.deepStrictEqual(vRev.exercisedSymbols, v.exercisedSymbols);

              const s0 = Arr.getUnsafe(input.seams, 0);
              const t0 = Arr.getUnsafe(input.traces, 0);
              const rustIndexMod = Str.replace(
                "/src/lib.rs",
                "/src/index.rs"
              )(s0.modulePath);
              const rustCrate = Str.split("::")(t0.actualCallee ?? "")[0];
              const rustIndexCallee = `${rustCrate}::index::${s0.symbol}`;
              const rustIndexValid = evaluateBoth(
                updateTrace0(
                  updateInv0(
                    updateSeam0(input, (s) => ({
                      ...s,
                      modulePath: rustIndexMod,
                    })),
                    (r) => ({
                      ...r,
                      modulePath: rustIndexMod,
                      resolvedOriginPath: rustIndexMod,
                    })
                  ),
                  (tr) => ({
                    ...tr,
                    actualModulePath: rustIndexMod,
                    actualCallee: rustIndexCallee,
                    calleeChain: [rustIndexCallee],
                  })
                )
              );
              assert.isTrue(
                rustIndexValid.accepted,
                JSON.stringify(rustIndexValid.findings)
              );

              const tsIdx = input.seams.length - 1;
              const tsSeam = Arr.getUnsafe(input.seams, tsIdx);
              const tsIndexMod = "packages/core/src/contract/index.ts";
              const tsIndexCallee = `contract#${tsSeam.symbol}`;
              const tsIndexValid = evaluateBoth({
                ...input,
                seams: Arr.map(input.seams, (s, idx) =>
                  idx === tsIdx ? { ...s, modulePath: tsIndexMod } : s
                ),
                inventory: Arr.map(input.inventory, (r, idx) =>
                  idx === tsIdx
                    ? {
                        ...r,
                        modulePath: tsIndexMod,
                        resolvedOriginPath: tsIndexMod,
                      }
                    : r
                ),
                traces: Arr.map(input.traces, (tr, idx) =>
                  idx === tsIdx
                    ? {
                        ...tr,
                        actualModulePath: tsIndexMod,
                        actualCallee: tsIndexCallee,
                        calleeChain: [tsIndexCallee],
                      }
                    : tr
                ),
              });
              assert.isTrue(
                tsIndexValid.accepted,
                JSON.stringify(tsIndexValid.findings)
              );

              for (const benignOrigin of [
                "toDouble",
                "toDomain",
                "toDoc",
                "toDown",
                "toDomNode",
                "todouble",
                "todomain",
                "todoc",
                "todown",
              ]) {
                const benignValid = evaluateBoth(
                  updateInv0(input, (r) => ({
                    ...r,
                    resolvedOriginSymbol: benignOrigin,
                  }))
                );
                assert.isTrue(
                  benignValid.accepted,
                  `${benignOrigin}: ${JSON.stringify(benignValid.findings)}`
                );
              }
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      }),
    30_000
  );

  it.effect(
    "fails closed on every stubbed, aliased, synthetic, shadowed, skipped, unexercised, and mismatched seam",
    () =>
      checkTapeRuns({
        seed: 0x0285_2002,
        runs: SCENARIOS.length * 3,
        concurrency: 1,
        gen: (t, run) => ({
          base: genCleanInput(t),
          scenario: Arr.getUnsafe(SCENARIOS, run % SCENARIOS.length),
        }),
        prop: ({ base, scenario }) =>
          Effect.sync(() => {
            const mutated = scenario.mutate(base);
            const v = evaluateBoth(mutated);
            assert.isFalse(v.accepted, scenario.name);
            assert.deepStrictEqual(
              codesOf(v),
              Arr.sort([...scenario.expectedCodes], Order.String),
              JSON.stringify({ name: scenario.name, findings: v.findings })
            );
            if (
              scenario.name === "colluding-inventory-and-trace-digest-mismatch"
            )
              assert.strictEqual(
                Arr.filter(
                  v.findings,
                  (f) => f.code === "artifact-digest-mismatch"
                ).length,
                2
              );
            if (scenario.name === "duplicate-inventory-entry") {
              const firstInv = Arr.getUnsafe(base.inventory, 0);
              const altInv: Inv = {
                ...firstInv,
                modulePath: "rust/alt/src/lib.rs",
              };
              const vA = evaluateBoth({
                ...base,
                inventory: [...base.inventory, altInv],
              });
              const vB = evaluateBoth({
                ...base,
                inventory: [altInv, ...base.inventory],
              });
              assert.strictEqual(vA.verdictDigest, vB.verdictDigest);
            }
            if (
              scenario.name ===
              "duplicate-inventory-differing-only-in-is-test-only"
            ) {
              const firstInv = Arr.getUnsafe(base.inventory, 0);
              const tiedTestOnly: Inv = { ...firstInv, isTestOnly: true };
              const vForward = evaluateBoth({
                ...base,
                inventory: [
                  firstInv,
                  tiedTestOnly,
                  ...Arr.drop(base.inventory, 1),
                ],
              });
              const vReversed = evaluateBoth({
                ...base,
                inventory: [
                  tiedTestOnly,
                  firstInv,
                  ...Arr.drop(base.inventory, 1),
                ],
              });
              assert.isFalse(vForward.accepted);
              assert.isFalse(vReversed.accepted);
              assert.deepStrictEqual(codesOf(vForward), [
                "duplicate-declaration",
                "synthetic-implementation",
              ]);
              assert.deepStrictEqual(vForward.findings, vReversed.findings);
              assert.strictEqual(
                vForward.verdictDigest,
                vReversed.verdictDigest
              );

              const tiedMarker: Inv = {
                ...firstInv,
                implementationMarker: "NotBuiltYet",
              };
              const vMarkerA = evaluateBoth({
                ...base,
                inventory: [
                  firstInv,
                  tiedMarker,
                  ...Arr.drop(base.inventory, 1),
                ],
              });
              const vMarkerB = evaluateBoth({
                ...base,
                inventory: [
                  tiedMarker,
                  firstInv,
                  ...Arr.drop(base.inventory, 1),
                ],
              });
              assert.strictEqual(
                vMarkerA.verdictDigest,
                vMarkerB.verdictDigest
              );
              assert.isTrue(codesOf(vMarkerA).includes("stubbed-callee"));
              assert.isTrue(
                codesOf(vMarkerA).includes("duplicate-declaration")
              );

              const tiedChain: Inv = {
                ...firstInv,
                exportChain: [firstInv.symbol, "notbuiltyet"],
              };
              const vChainA = evaluateBoth({
                ...base,
                inventory: [
                  firstInv,
                  tiedChain,
                  ...Arr.drop(base.inventory, 1),
                ],
              });
              const vChainB = evaluateBoth({
                ...base,
                inventory: [
                  tiedChain,
                  firstInv,
                  ...Arr.drop(base.inventory, 1),
                ],
              });
              assert.strictEqual(vChainA.verdictDigest, vChainB.verdictDigest);
              assert.isTrue(codesOf(vChainA).includes("aliased-stub"));
            }
            for (const f of v.findings) {
              assert.isAbove(f.seam.length, 0);
              assert.isAbove(f.symbol.length, 0);
              assert.isAbove(f.artifactPath.length, 0);
              assert.isAbove(f.message.length, 0);
            }
          }),
      }),
    30_000
  );

  it.effect(
    "detects stub markers across camelCase, snake_case, kebab-case, concatenated lowercase, and phrases without false positives",
    () =>
      Effect.gen(function* () {
        const badTokens = [
          "NotBuiltYet",
          "not_built_yet",
          "not-built-yet",
          "notbuiltyet",
          "NOTBUILTYET",
          "fn_notbuiltyet_v2",
          "notyetbuilt",
          "notimplemented",
          "createMockEngine",
          "mockengine",
          "stub_ffi_verify",
          "stubkernel",
          "fakeWasmRunner",
          "fakewasm",
          "wasmShimExport",
          "wasmshim",
          "shimwasm",
          "placeholderVerifier",
          "placeholderkernel",
          "place_holder",
          "DummyBuilder",
          "noopCheck",
          "noopcheck",
          "synthetic_harness",
          "unimplementedEntry",
          "unreachableKernel",
          "dryRunExecutor",
          "todo_kernel",
          "todokernel",
          "kerneltodoverifier",
          "MyModule::kerneltodoverifier",
          "myTodoHelper",
          "todoKernel",
          "todoDouble",
          "todoubletodo",
          "eval_to_do_gate",
          "evalToDoGate",
          "toDoVerifier",
          "kernelfakingverifier",
          "in_memory_fake_store",
          "inmemoryfake",
        ];
        const cleanTokens = [
          "check_stream",
          "wasm_eval_quote",
          "ffi_verify_proof",
          "evaluateContractLock",
          "realEntrypointAudit",
          "nonEmptyProof",
          "shimmering_light",
          "shimmer",
          "substituteExpr",
          "submitProof",
          "snoopChannel",
          "mastodonClient",
          "autodocGenerator",
          "protodomainCheck",
          "autodownloadArtifact",
          "toDouble",
          "toDomain",
          "toDoc",
          "toDown",
          "toDomNode",
          "toDotNotation",
          "toDocument",
          "convertToDouble",
          "to_double",
          "to_domain",
          "to_doc",
          "path/to/domain.ts",
          "todouble",
          "todomain",
          "todoc",
          "todown",
        ];
        yield* checkTapeRuns({
          seed: 0x0285_2003,
          runs: Math.max(badTokens.length, cleanTokens.length) * 3,
          concurrency: 1,
          gen: (t, run) => ({
            bad: Arr.getUnsafe(badTokens, run % badTokens.length),
            clean: Arr.getUnsafe(cleanTokens, run % cleanTokens.length),
            randBad: t.pick(badTokens) ?? "NotBuiltYet",
            randClean: t.pick(cleanTokens) ?? "check_stream",
          }),
          prop: ({ bad, clean, randBad, randClean }) =>
            Effect.sync(() => {
              assert.isDefined(C.detectStubMarker(bad), bad);
              assert.isUndefined(C.detectStubMarker(clean), clean);
              assert.isDefined(C.detectStubMarker(randBad), randBad);
              assert.isUndefined(C.detectStubMarker(randClean), randClean);
            }),
        });
      }),
    30_000
  );

  it.effect(
    "refuses malformed JSON, duplicate keys, excess properties, and prototype pollution",
    () =>
      checkTapeRuns({
        seed: 0x0285_2004,
        runs: MALFORMED_JSON.length * 2,
        concurrency: 1,
        gen: (t, run) => ({
          base: genCleanInput(t),
          corrupt: Arr.getUnsafe(MALFORMED_JSON, run % MALFORMED_JSON.length),
        }),
        prop: ({ base, corrupt }) =>
          Effect.sync(() => {
            const raw = JSON.stringify(base);
            const v = C.evaluateRealEntrypointAuditJson(corrupt(raw));
            assert.isFalse(v.accepted);
            assert.deepStrictEqual(codesOf(v), ["invalid-input"]);
            for (const key of ["__proto__", "constructor", "prototype"]) {
              const polluted = `{"${key}":{"evil":1},${Str.slice(1)(raw)}`;
              const pv = C.evaluateRealEntrypointAuditJson(polluted);
              assert.isFalse(pv.accepted);
              assert.deepStrictEqual(codesOf(pv), ["invalid-input"]);
              assert.isTrue(
                Str.includes("Disallowed prototype key")(
                  pv.findings[0]?.message ?? ""
                )
              );
            }
          }),
      }),
    30_000
  );
});
