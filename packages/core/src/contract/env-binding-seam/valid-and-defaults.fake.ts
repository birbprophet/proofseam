import { assert, it } from "@effect/vitest";
import { checkTape, exhaustive } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Str from "effect/String";

import {
  baseValidInput,
  envBindingOps,
  SAFE_DEFAULT_EXPRS,
  TRUTHY_DEFAULT_EXPRS,
} from "./fixtures.fake.ts";

const { hasCode, shuffleWith } = envBindingOps;

export const registerValidMatrices = (): void => {
  it.effect(
    "accepts arbitrary valid 4-layer matrices and preserves order-invariant digests and totals",
    () =>
      Effect.gen(function* () {
        const verdict = yield* checkTape({
          seed: 0x0554_0001,
          runs: 120,
          gen: (t) => {
            const envCount = t.int(1, 5);
            const secretCount = t.int(0, 4);
            const optionalCount = t.int(0, envCount + secretCount);
            const wrapperCount = t.int(1, 3);
            const entries: Array<{
              readonly name: string;
              readonly kind: C.EnvBindingKind;
              readonly optional: boolean;
              readonly requiredDefaultOff: boolean;
              readonly expr: string;
              readonly mode: "passthrough" | "allowlist";
            }> = [];
            for (let i = 0; i < envCount; i += 1) {
              const name = `ENV_VAR_${String(i)}`;
              entries.push({
                name,
                kind: "env",
                optional: i < optionalCount,
                requiredDefaultOff: t.int(0, 1) === 1,
                expr: Str.replaceAll(
                  "FLAG",
                  name
                )(t.pick(SAFE_DEFAULT_EXPRS) ?? "false"),
                mode: t.int(0, 1) === 0 ? "passthrough" : "allowlist",
              });
            }
            for (let i = 0; i < secretCount; i += 1) {
              const name = `SECRET_VAR_${String(i)}`;
              entries.push({
                name,
                kind: "secret",
                optional: envCount + i < optionalCount,
                requiredDefaultOff: t.int(0, 1) === 1,
                expr: Str.replaceAll(
                  "FLAG",
                  name
                )(t.pick(SAFE_DEFAULT_EXPRS) ?? "false"),
                mode: t.int(0, 1) === 0 ? "passthrough" : "allowlist",
              });
            }
            const wrapperModes = Array.from({ length: wrapperCount }, () =>
              t.int(0, 1) === 0
                ? ("passthrough" as const)
                : ("allowlist" as const)
            );
            const scrubFlags = Array.from(
              { length: wrapperCount },
              () => t.int(0, 1) === 1
            );
            const allowlistOnly = t.int(0, 1) === 1;
            const permSeed = t.int(1, 10_000);
            return {
              entries,
              wrapperModes,
              scrubFlags,
              allowlistOnly,
              permSeed,
            };
          },
          prop: ({
            entries,
            wrapperModes,
            scrubFlags,
            allowlistOnly,
            permSeed,
          }) =>
            Effect.sync(() => {
              const runtimeBindings: Array<C.WorkerRuntimeBinding> = Arr.map(
                entries,
                (e): C.WorkerRuntimeBinding => {
                  if (e.optional || e.requiredDefaultOff) {
                    return {
                      name: e.name,
                      kind: e.kind,
                      necessity: e.optional ? "optional" : "required",
                      defaultOffWhenUnset: true,
                      unsetBehavior: "default-off",
                      defaultExpression: e.expr,
                    };
                  }
                  return {
                    name: e.name,
                    kind: e.kind,
                    necessity: "required",
                    unsetBehavior: "fail-closed",
                  };
                }
              );
              const stackBindings: Array<C.StackIacBinding> = Arr.map(
                entries,
                (e) => ({
                  name: e.name,
                  kind: e.kind,
                  source: e.kind === "secret" ? "secret-ref" : "var-ref",
                })
              );
              const deployWrappers: Array<C.DeployWrapperScript> = Arr.map(
                wrapperModes,
                (mode, idx) => ({
                  wrapperId: `wrap-${String(idx)}`,
                  mode,
                  scrubsEnv: scrubFlags[idx] ?? false,
                  ...(mode === "allowlist"
                    ? { allowlist: Arr.map(entries, (e) => e.name) }
                    : {}),
                  bindings:
                    mode === "allowlist" && allowlistOnly
                      ? []
                      : Arr.map(entries, (e) => ({
                          name: e.name,
                          action: idx % 2 === 0 ? "forward" : "pass",
                          kind: e.kind,
                        })),
                })
              );
              const secretGrants: Array<C.SecretGrantEntry> = Arr.map(
                Arr.filter(entries, (e) => e.kind === "secret"),
                (e) => ({ name: e.name, status: "granted" })
              );
              const input: C.EnvBindingInput = {
                schemaVersion: C.ENV_BINDING_SCHEMA_VERSION,
                seamId: `seam-${String(permSeed)}`,
                runtimeBindings,
                stackBindings,
                deployWrappers,
                secretGrants,
              };
              let cursor = permSeed;
              const pickIdx = (max: number) => {
                cursor = (cursor * 1664525 + 1013904223) >>> 0;
                return cursor % (max + 1);
              };
              const permuted: C.EnvBindingInput = {
                ...input,
                runtimeBindings: shuffleWith(runtimeBindings, pickIdx),
                stackBindings: shuffleWith(stackBindings, pickIdx),
                deployWrappers: Arr.map(
                  shuffleWith(deployWrappers, pickIdx),
                  (w) => ({
                    ...w,
                    ...(w.allowlist === undefined
                      ? {}
                      : { allowlist: shuffleWith(w.allowlist, pickIdx) }),
                    bindings: shuffleWith(w.bindings, pickIdx),
                  })
                ),
                secretGrants: shuffleWith(secretGrants, pickIdx),
              };
              const v1 = C.evaluateEnvBindingSeam(input);
              const v2 = C.evaluateEnvBindingSeam(permuted);
              assert.isTrue(v1.accepted, JSON.stringify(v1.violations));
              assert.strictEqual(v1.violations.length, 0);
              assert.deepStrictEqual(v2, v1);
              assert.strictEqual(
                C.computeEnvBindingInputDigest(input),
                C.computeEnvBindingInputDigest(permuted)
              );
              assert.strictEqual(v1.totals.runtimeBindings, entries.length);
              assert.strictEqual(v1.totals.stackBindings, entries.length);
              assert.strictEqual(v1.totals.deployWrappers, wrapperModes.length);
              assert.strictEqual(v1.totals.secretGrants, secretGrants.length);
              assert.strictEqual(v1.totals.checkedBindings, entries.length);
              assert.strictEqual(v1.totals.defaultOffChecked, entries.length);
              assert.strictEqual(v1.totals.defaultOffSatisfied, entries.length);
              const jsonRound = C.evaluateEnvBindingSeamJson(
                C.canonicalJson(input)
              );
              assert.deepStrictEqual(jsonRound, v1);
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      }),
    30_000
  );
};

export const registerDefaultExpressions = (): void => {
  it.effect(
    "classifies truthy default-on expressions and safe default-off expressions exhaustively",
    () =>
      Effect.gen(function* () {
        const truthy = yield* exhaustive({
          axes: { expr: TRUTHY_DEFAULT_EXPRS },
          prop: ({ expr }) =>
            Effect.sync(() => {
              assert.isTrue(C.isTruthyDefaultExpression(expr), expr);
            }),
        });
        assert.strictEqual(truthy._tag, "Passed", JSON.stringify(truthy));
        const safe = yield* exhaustive({
          axes: { expr: SAFE_DEFAULT_EXPRS },
          prop: ({ expr }) =>
            Effect.sync(() => {
              assert.isFalse(C.isTruthyDefaultExpression(expr), expr);
            }),
        });
        assert.strictEqual(safe._tag, "Passed", JSON.stringify(safe));
        const base = baseValidInput();
        const [rt0, rt1, rt2, rt3] = base.runtimeBindings;
        assert(
          rt0 && rt1 && rt2 && rt3,
          "Default-expression checks require four runtime bindings in baseValidInput"
        );
        const mismatched = yield* exhaustive({
          axes: {
            expr: [
              'env.OTHER === "true"',
              'process.env.OTHER === "true"',
              '(env.OTHER ?? "false") === "true"',
              '(process.env.OTHER || "0") === "1"',
              "env.OTHER ?? false",
              'env.OTHER || ""',
              'env.enable_hedging === "true"',
            ] as const,
          },
          prop: ({ expr }) =>
            Effect.sync(() => {
              const res = C.evaluateEnvBindingSeam({
                ...base,
                runtimeBindings: [
                  rt0,
                  { ...rt1, defaultExpression: expr },
                  rt2,
                  rt3,
                ],
              });
              assert.isFalse(res.accepted, expr);
              assert.isTrue(hasCode(res, "truthy-default-expression"), expr);
            }),
        });
        assert.strictEqual(
          mismatched._tag,
          "Passed",
          JSON.stringify(mismatched)
        );
        const bareFalsy = yield* exhaustive({
          axes: { expr: ["false", "0", '""', "''"] as const },
          prop: ({ expr }) =>
            Effect.sync(() => {
              const res = C.evaluateEnvBindingSeam({
                ...base,
                runtimeBindings: [
                  rt0,
                  { ...rt1, defaultExpression: expr },
                  rt2,
                  rt3,
                ],
              });
              assert.isTrue(res.accepted, expr);
            }),
        });
        assert.strictEqual(bareFalsy._tag, "Passed", JSON.stringify(bareFalsy));
      })
  );
};
