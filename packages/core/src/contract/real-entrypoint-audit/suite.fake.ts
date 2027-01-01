import { assert, it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Order from "effect/Order";
import * as Str from "effect/String";

import { checkTapeRuns } from "../../tape-replay.fake.ts";
import {
  type AuditInput,
  codesOf,
  evaluateBoth,
  genCleanInput,
  type Inv,
  realEntrypointAuditOps,
  TARGETS,
} from "./fixtures.fake.ts";
import { CORE_SCENARIOS } from "./scenarios-core.fake.ts";
import { EXTRA_SCENARIOS } from "./scenarios-extra.fake.ts";

const { updateInv0, updateSeam0, updateTrace0 } = realEntrypointAuditOps;

const SCENARIOS = [...CORE_SCENARIOS, ...EXTRA_SCENARIOS];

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

export const registerRealEntrypointAuditTests = () => {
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
};
