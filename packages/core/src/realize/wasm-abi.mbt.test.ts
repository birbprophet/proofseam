import { assert, it } from "@effect/vitest";
import * as C from "@proofseam/core/contract";
import {
  checkWasmAbi,
  formatWasmAbiFindings,
  inspectWasmInterface,
  runCrateRustRealization,
} from "@proofseam/core/realize";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { exhaustive } from "../exhaustive.fake.ts";
import { checkTapeRuns } from "../tape-replay.fake.ts";
import {
  abiOf,
  ABIS,
  bodyless,
  descriptor,
  drawModule,
  PERTURB,
  SAMPLES,
  sectionsOf,
  VIOLATIONS,
  wasmAbiOps,
  weakened,
} from "./wasm-abi/fixtures.fake.ts";

const { assemble } = wasmAbiOps;

it.effect(
  "malformed, unsupported, and out-of-bounds binaries fail closed like the engine",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: { sample: SAMPLES },
        prop: ({ sample: { label, bytes, valid } }) =>
          Effect.sync(() => {
            const inspected = inspectWasmInterface(bytes);
            assert.strictEqual(Result.isSuccess(inspected), valid, label);
            if (label !== "tagSection" && label !== "component")
              assert.strictEqual(
                WebAssembly.validate(Uint8Array.from(bytes)),
                valid,
                label
              );
            if (!valid)
              assert.deepStrictEqual(
                Arr.map(checkWasmAbi({ bytes }).findings, (f) => f.code),
                ["malformed-binary"],
                label
              );
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    })
);

it.effect(
  "realize refuses an open or ambiguous ABI contract before it runs",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: { label: Rec.keys(ABIS) },
        prop: ({ label }) =>
          Effect.gen(function* () {
            const outcome = yield* runCrateRustRealization({
              workspaceRoot: import.meta.dirname,
              request: {},
              wasmAbi: ABIS[label],
            });
            assert.strictEqual(
              outcome._tag === "Rejected" ? outcome.stage : undefined,
              label === "closed" || label === "absent" ? "validate" : "wasm",
              label
            );
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    })
);

it.effect(
  "truncating or corrupting a module never yields a contract match the engine refuses",
  () =>
    checkTapeRuns({
      seed: 0x3320_9000,
      runs: 150,
      concurrency: 1,
      gen: (t) => {
        const module = bodyless(drawModule(t));
        const bytes = assemble(sectionsOf(module));
        return {
          module,
          bytes,
          cut: t.int(0, bytes.length - 1),
          at: t.int(0, bytes.length - 1),
          flip: t.int(1, 255),
        };
      },
      prop: ({ module, bytes, cut, at, flip }) =>
        Effect.sync(() => {
          const abi = abiOf(module);
          const accepts = (candidate: Uint8Array) =>
            checkWasmAbi({ bytes: candidate, abi }).accepted;
          assert.isTrue(accepts(bytes));
          const prefix = Uint8Array.from(bytes.subarray(0, cut));
          assert.isTrue(!accepts(prefix) || WebAssembly.validate(prefix));
          const corrupt = Uint8Array.from(bytes, (b, i) =>
            i === at ? b ^ flip : b
          );
          const inspected = inspectWasmInterface(corrupt);
          if (WebAssembly.validate(corrupt) && Result.isSuccess(inspected))
            assert.deepStrictEqual(
              Arr.map(inspected.success.exports, (x) => ({
                name: x.name,
                kind: descriptor(x.type),
              })),
              WebAssembly.Module.exports(new WebAssembly.Module(corrupt))
            );
        }),
    }),
  { timeout: 30_000 }
);

it.effect(
  "generated modules that match their closed ABI pass and agree with the engine",
  () =>
    checkTapeRuns({
      seed: 0x3320_0001,
      runs: 200,
      concurrency: 1,
      gen: (t) => ({
        module: bodyless(drawModule(t)),
        padded: t.int(0, 1) === 1,
      }),
      prop: ({ module, padded }) =>
        Effect.sync(() => {
          const bytes = assemble(sectionsOf(module), padded);
          const engine = new WebAssembly.Module(bytes);
          assert.deepStrictEqual(
            WebAssembly.Module.imports(engine),
            Arr.map(module.imports, (x) => ({
              module: x.module,
              name: x.name,
              kind: descriptor(x.type),
            }))
          );
          assert.deepStrictEqual(
            WebAssembly.Module.exports(engine),
            Arr.map(module.exports, (x) => ({
              name: x.name,
              kind: descriptor(x.type),
            }))
          );
          assert.deepStrictEqual(
            inspectWasmInterface(bytes),
            Result.succeed(module)
          );
          const abi = abiOf(module);
          assert.deepStrictEqual(C.decodeWasmAbiSpec(abi), Result.succeed(abi));
          const verdict = checkWasmAbi({ bytes, abi });
          assert.deepStrictEqual(verdict, {
            schemaVersion: C.WASM_ABI_SCHEMA_VERSION,
            accepted: true,
            findings: [],
          });
          assert.strictEqual(formatWasmAbiFindings(verdict), "");
          const closed = checkWasmAbi({ bytes });
          assert.isFalse(closed.accepted);
          assert.deepStrictEqual(
            Arr.map(closed.findings, (f) => [f.code, f.symbol]),
            Arr.map(module.imports, (x) => [
              "undeclared-import",
              C.wasmImportSymbol(x),
            ])
          );
          const pure = assemble(sectionsOf({ ...module, imports: [] }));
          assert.isTrue(checkWasmAbi({ bytes: pure }).accepted);
        }),
    }),
  { timeout: 30_000 }
);

it.effect(
  "every perturbation fails closed and refutes exactly the gate that ignores it",
  () =>
    Effect.gen(function* () {
      const refuted = new Set<C.WasmAbiViolationCode>();
      const verdict = yield* exhaustive({
        axes: { code: VIOLATIONS },
        prop: ({ code }) =>
          checkTapeRuns({
            seed: 0x3320_1000 + VIOLATIONS.indexOf(code) * 1000,
            runs: 60,
            concurrency: 1,
            gen: (t) => {
              const module = drawModule(t);
              return { module, changed: PERTURB[code](t, module) };
            },
            prop: ({ module, changed }) =>
              Effect.sync(() => {
                const abi = abiOf(module);
                const valid = { bytes: assemble(sectionsOf(module)), abi };
                const broken = { bytes: assemble(sectionsOf(changed)), abi };
                const got = checkWasmAbi(broken);
                assert.isFalse(got.accepted);
                assert.deepStrictEqual(
                  Arr.map(got.findings, (f) => f.code),
                  [code]
                );
                assert.isTrue(S.is(C.WasmAbiVerdict)(got));
                assert.isFalse(
                  S.is(C.WasmAbiVerdict)({ ...got, accepted: true })
                );
                assert.isTrue(
                  Str.startsWith(`${code} `)(formatWasmAbiFindings(got))
                );
                assert.isTrue(checkWasmAbi(valid).accepted);
                for (const ignored of VIOLATIONS) {
                  const weak = weakened(ignored);
                  assert.isTrue(weak(valid));
                  assert.strictEqual(weak(broken), ignored === code);
                  if (weak(broken)) refuted.add(ignored);
                }
              }),
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      assert.sameMembers([...refuted], VIOLATIONS);
    }),
  { timeout: 30_000 }
);
