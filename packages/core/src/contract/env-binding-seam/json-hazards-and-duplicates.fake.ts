import { assert, it } from "@effect/vitest";
import { checkTape, exhaustive } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import {
  baseValidInput,
  baseValidSources,
  envBindingOps,
} from "./fixtures.fake.ts";

const { hasCode, shuffleWith } = envBindingOps;

export const registerJsonHazards = (): void => {
  it.effect(
    "refuses strict JSON hazards, prototype pollution, excess keys, bounds violations, and malformed paths",
    () =>
      Effect.gen(function* () {
        const validRaw = JSON.stringify(baseValidInput());
        const cases = new Map<string, () => C.EnvBindingVerdict>([
          ["malformedJson", () => C.evaluateEnvBindingSeamJson("{")],
          [
            "duplicateKey",
            () =>
              C.evaluateEnvBindingSeamJson(
                `{"seamId":"dup",${Str.slice(1)(validRaw)}`
              ),
          ],
          [
            "unknownRootKey",
            () =>
              C.evaluateEnvBindingSeamJson(
                `{"accepted":true,${Str.slice(1)(validRaw)}`
              ),
          ],
          [
            "protoKey",
            () =>
              C.evaluateEnvBindingSeamJson(
                `{"__proto__":{"polluted":true},${Str.slice(1)(validRaw)}`
              ),
          ],
          [
            "constructorKey",
            () =>
              C.evaluateEnvBindingSeamJson(
                `{"constructor":1,${Str.slice(1)(validRaw)}`
              ),
          ],
          [
            "prototypeKey",
            () =>
              C.evaluateEnvBindingSeamJson(
                `{"prototype":1,${Str.slice(1)(validRaw)}`
              ),
          ],
          [
            "nonFiniteNumber",
            () => C.evaluateEnvBindingSeamJson('{"seamId":1e309}'),
          ],
          ["negativeZero", () => C.evaluateEnvBindingSeamJson('{"seamId":-0}')],
          ["nulByte", () => C.evaluateEnvBindingSeamJson(`${validRaw}\0`)],
          [
            "oversizedName",
            () =>
              C.evaluateEnvBindingSeam({
                ...baseValidInput(),
                runtimeBindings: [
                  {
                    name: Str.repeat(C.MAX_ENV_BINDING_NAME_LENGTH + 1)("A"),
                    kind: "env",
                    necessity: "required",
                  },
                ],
              }),
          ],
          [
            "tooManyRuntimeBindings",
            () =>
              C.evaluateEnvBindingSeam({
                ...baseValidInput(),
                runtimeBindings: Array.from(
                  { length: C.MAX_ENV_BINDINGS_PER_LAYER + 1 },
                  (_, i) => ({
                    name: `VAR_${String(i)}`,
                    kind: "env" as const,
                    necessity: "required" as const,
                  })
                ),
              }),
          ],
          [
            "tooManyStackBindings",
            () =>
              C.evaluateEnvBindingSeam({
                ...baseValidInput(),
                stackBindings: Array.from(
                  { length: C.MAX_ENV_BINDINGS_PER_LAYER + 1 },
                  (_, i) => ({
                    name: `VAR_${String(i)}`,
                    kind: "env" as const,
                  })
                ),
              }),
          ],
          [
            "tooManyWrappers",
            () =>
              C.evaluateEnvBindingSeam({
                ...baseValidInput(),
                deployWrappers: Array.from(
                  { length: C.MAX_ENV_WRAPPERS + 1 },
                  (_, i) => ({
                    wrapperId: `w-${String(i)}`,
                    mode: "passthrough" as const,
                    bindings: [],
                  })
                ),
              }),
          ],
          [
            "pathTraversal",
            () =>
              C.evaluateEnvBindingSeam({
                ...baseValidInput(),
                runtimeBindings: [
                  {
                    name: "API_ORIGIN",
                    kind: "env",
                    necessity: "required",
                    sourcePath: "../secret.ts",
                  },
                ],
              }),
          ],
          [
            "absolutePath",
            () =>
              C.evaluateEnvBindingSeam({
                ...baseValidInput(),
                runtimeBindings: [
                  {
                    name: "API_ORIGIN",
                    kind: "env",
                    necessity: "required",
                    sourcePath: "/etc/passwd",
                  },
                ],
              }),
          ],
          ["blankRefusal", () => C.refuseEnvBindingSeam("   ")],
          [
            "withSourcesInvalid",
            () =>
              C.evaluateEnvBindingSeamWithSources({
                input: { seamId: "bad-seam" },
                sources: [],
              }),
          ],
        ]);
        const verdict = yield* exhaustive({
          axes: { label: [...cases.keys()] },
          prop: ({ label }) =>
            Effect.sync(() => {
              const run = cases.get(label);
              assert.isDefined(run, label);
              const res = run();
              assert.isFalse(res.accepted, label);
              assert.isTrue(hasCode(res, "invalid-input"), label);
              assert.isNull(res.inputDigest, label);
              assert.isNull(res.sourcesDigest, label);
              if (label === "withSourcesInvalid") {
                assert.strictEqual(res.seamId, "bad-seam");
              }
              if (
                label === "protoKey" ||
                label === "constructorKey" ||
                label === "prototypeKey"
              ) {
                assert.include(
                  res.violations[0]?.message ?? "",
                  "Forbidden prototype-pollution key",
                  label
                );
              }
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
        assert.isTrue(Result.isSuccess(C.decodeEnvBindingInputJson(validRaw)));
        assert.isTrue(Result.isFailure(C.decodeEnvBindingInputJson("{")));
        assert.isTrue(
          Result.isFailure(
            C.decodeEnvBindingInputJson(
              `{"seamId":"dup",${Str.slice(1)(validRaw)}`
            )
          )
        );
      })
  );
};

export const registerDuplicateInvariance = (): void => {
  it.effect(
    "produces order-invariant verdict digests, violations, and totals on rejected manifests with duplicates",
    () =>
      Effect.gen(function* () {
        const verdict = yield* checkTape({
          seed: 0x0554_0002,
          runs: 60,
          gen: (t) => ({ permSeed: t.int(1, 50_000) }),
          prop: ({ permSeed }) =>
            Effect.sync(() => {
              const base = baseValidInput();
              const [rt0, rt1, rt2, rt3] = base.runtimeBindings;
              const [st0, st1, st2, st3] = base.stackBindings;
              const [w0, w1] = base.deployWrappers;
              const [g0, g1] = base.secretGrants;
              assert(
                rt0 && rt1 && rt2 && rt3,
                "Duplicate manifests require four runtime bindings"
              );
              assert(
                st0 && st1 && st2 && st3,
                "Duplicate manifests require four stack bindings"
              );
              assert(
                w0 && w1 && g0 && g1,
                "Duplicate manifests require two wrappers and two grants"
              );
              const badRt1: C.WorkerRuntimeBinding = {
                ...rt1,
                defaultExpression: 'Boolean(env.ENABLE_HEDGING ?? "false")',
              };
              const badRt0: C.WorkerRuntimeBinding = {
                name: rt0.name,
                kind: "secret",
                necessity: "required",
              };
              const badSt0: C.StackIacBinding = {
                ...st0,
                kind: "secret",
                source: "unset",
              };
              const badG1: C.SecretGrantEntry = {
                ...g1,
                status: "denied",
              };
              const dupInput: C.EnvBindingInput = {
                ...base,
                runtimeBindings: [rt0, badRt0, rt1, badRt1, rt2, rt3],
                stackBindings: [st0, badSt0, st1, st2, st3],
                deployWrappers: [
                  w0,
                  { ...w1, wrapperId: w0.wrapperId, denylist: ["API_ORIGIN"] },
                  w1,
                ],
                secretGrants: [g0, g1, badG1],
              };
              let cursor = permSeed;
              const pickIdx = (max: number) => {
                cursor = (cursor * 1664525 + 1013904223) >>> 0;
                return cursor % (max + 1);
              };
              const permuted: C.EnvBindingInput = {
                ...dupInput,
                runtimeBindings: shuffleWith(dupInput.runtimeBindings, pickIdx),
                stackBindings: shuffleWith(dupInput.stackBindings, pickIdx),
                deployWrappers: shuffleWith(dupInput.deployWrappers, pickIdx),
                secretGrants: shuffleWith(dupInput.secretGrants, pickIdx),
              };
              const v1 = C.evaluateEnvBindingSeam(dupInput);
              const v2 = C.evaluateEnvBindingSeam(permuted);
              assert.isFalse(v1.accepted);
              assert.isTrue(hasCode(v1, "duplicate-binding"));
              assert.isTrue(hasCode(v1, "truthy-default-expression"));
              assert.isTrue(hasCode(v1, "default-off-missing"));
              assert.isTrue(hasCode(v1, "missing-in-stack-iac"));
              assert.strictEqual(v1.totals.defaultOffChecked, 4);
              assert.strictEqual(v1.totals.defaultOffSatisfied, 2);
              assert.deepStrictEqual(v2, v1);
              assert.strictEqual(v2.inputDigest, v1.inputDigest);
              assert.strictEqual(v2.verdictDigest, v1.verdictDigest);
              const s1 = C.evaluateEnvBindingSeamWithSources({
                input: dupInput,
                sources: [
                  ...baseValidSources(),
                  { path: "src/worker.ts", content: "export const alt = 1;\n" },
                ],
              });
              const s2 = C.evaluateEnvBindingSeamWithSources({
                input: permuted,
                sources: [
                  { path: "src/worker.ts", content: "export const alt = 1;\n" },
                  ...[...baseValidSources()].reverse(),
                ],
              });
              assert.deepStrictEqual(s2, s1);
              assert.strictEqual(s2.verdictDigest, s1.verdictDigest);
              assert.strictEqual(s2.sourcesDigest, s1.sourcesDigest);
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
        assert.isFunction(C.evaluateEnvBindingSeam);
        assert.isFunction(C.evaluateEnvBindingSeamJson);
        assert.isFunction(C.evaluateEnvBindingSeamWithSources);
        assert.isFunction(C.decodeEnvBindingInput);
        assert.isFunction(C.decodeEnvBindingInputJson);
        assert.isFunction(C.isTruthyDefaultExpression);
        assert.isFunction(C.refuseEnvBindingSeam);
        assert.isFunction(C.envBindingSourcePaths);
      })
  );
};
