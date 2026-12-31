import { assert, it } from "@effect/vitest";
import { checkTape, exhaustive } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";
import * as Str from "effect/String";

const SAFE_DEFAULT_EXPRS = [
  'env.FLAG === "true"',
  'env.FLAG === "1"',
  "env.FLAG === true",
  'process.env.FLAG === "true"',
  '(env.FLAG ?? "false") === "true"',
  '(env.FLAG ?? "0") === "1"',
  '(env.FLAG || "false") === "true"',
  '(env.FLAG ?? "") === "true"',
  "(env.FLAG ?? false) === true",
  "env.FLAG ?? false",
  'env.FLAG ?? ""',
  "env.FLAG ?? 0",
  "env.FLAG || false",
  'env.FLAG || ""',
  "false",
  "0",
  '""',
  "''",
] as const;

const TRUTHY_DEFAULT_EXPRS = [
  "true",
  '"true"',
  "'true'",
  "1",
  '"1"',
  "'1'",
  '"on"',
  '"yes"',
  '"enabled"',
  '"allow"',
  '"all"',
  '"false"',
  '"0"',
  'Boolean(env.FLAG ?? "false")',
  'Boolean(env.FLAG || "false")',
  'Boolean(env.FLAG ?? "0")',
  "Boolean(env.FLAG)",
  'env.FLAG ?? "false"',
  'env.FLAG ?? "0"',
  "env.FLAG ?? true",
  'env.FLAG ?? "true"',
  "env.FLAG ?? '1'",
  "env.FLAG || true",
  'env.FLAG || "1"',
  'env.FLAG || "yes"',
  'env.FLAG !== "false"',
  "env.FLAG != '0'",
  "env.FLAG !== false",
  'env.FLAG == "true"',
  'env.FLAG === "false"',
  "env.FLAG === undefined || env.FLAG",
  "env.FLAG === undefined ? true : false",
  "isEnabled(env.FLAG)",
  'env.FLAG === "true" || true',
  "   ",
] as const;

const shuffleWith = <T>(
  items: ReadonlyArray<T>,
  pickIndex: (max: number) => number
): ReadonlyArray<T> => {
  const out = [...items];
  for (let i = out.length - 1; i > 0; i -= 1) {
    const j = pickIndex(i);
    const a = out[i];
    const b = out[j];
    if (a !== undefined && b !== undefined) {
      out[i] = b;
      out[j] = a;
    }
  }
  return out;
};

const baseValidInput = (): C.EnvBindingInput => ({
  schemaVersion: C.ENV_BINDING_SCHEMA_VERSION,
  seamId: "worker-env-seam",
  runtimeBindings: [
    {
      name: "API_ORIGIN",
      kind: "env",
      necessity: "required",
      unsetBehavior: "fail-closed",
      symbol: "API_ORIGIN",
      sourcePath: "src/worker.ts",
    },
    {
      name: "ENABLE_HEDGING",
      kind: "env",
      necessity: "optional",
      defaultOffWhenUnset: true,
      unsetBehavior: "default-off",
      defaultExpression: 'env.ENABLE_HEDGING === "true"',
      symbol: "ENABLE_HEDGING",
      sourcePath: "src/worker.ts",
    },
    {
      name: "SIGNING_KEY",
      kind: "secret",
      necessity: "required",
      unsetBehavior: "fail-closed",
      symbol: "SIGNING_KEY",
      sourcePath: "src/worker.ts",
    },
    {
      name: "SHADOW_SECRET",
      kind: "secret",
      necessity: "optional",
      defaultOffRequired: true,
      defaultOffWhenUnset: true,
      unsetBehavior: "default-off",
      defaultExpression: 'env.SHADOW_SECRET ?? ""',
      symbol: "SHADOW_SECRET",
      sourcePath: "src/worker.ts",
    },
  ],
  stackBindings: [
    {
      name: "API_ORIGIN",
      kind: "env",
      source: "var-ref",
      sourcePath: "alchemy.run.ts",
      symbol: "API_ORIGIN",
    },
    {
      name: "ENABLE_HEDGING",
      kind: "env",
      source: "passthrough",
      passthrough: true,
      sourcePath: "alchemy.run.ts",
      symbol: "ENABLE_HEDGING",
    },
    {
      name: "SIGNING_KEY",
      kind: "secret",
      source: "secret-ref",
      sourcePath: "alchemy.run.ts",
      symbol: "SIGNING_KEY",
    },
    {
      name: "SHADOW_SECRET",
      kind: "secret",
      source: "secret-ref",
      sourcePath: "alchemy.run.ts",
      symbol: "SHADOW_SECRET",
    },
  ],
  deployWrappers: [
    {
      wrapperId: "deploy-passthrough",
      mode: "passthrough",
      scrubsEnv: false,
      sourcePath: "scripts/deploy.sh",
      bindings: [
        { name: "API_ORIGIN", action: "forward", kind: "env" },
        { name: "ENABLE_HEDGING", action: "pass", kind: "env" },
        { name: "SIGNING_KEY", action: "forward", kind: "secret" },
        { name: "SHADOW_SECRET", action: "forward", kind: "secret" },
      ],
    },
    {
      wrapperId: "deploy-allowlist",
      mode: "allowlist",
      scrubsEnv: true,
      allowlist: [
        "API_ORIGIN",
        "ENABLE_HEDGING",
        "SIGNING_KEY",
        "SHADOW_SECRET",
      ],
      sourcePath: "scripts/deploy-strict.sh",
      bindings: [
        { name: "API_ORIGIN", action: "forward", kind: "env" },
        { name: "ENABLE_HEDGING", action: "forward", kind: "env" },
        { name: "SIGNING_KEY", action: "forward", kind: "secret" },
        { name: "SHADOW_SECRET", action: "forward", kind: "secret" },
      ],
    },
  ],
  secretGrants: [
    {
      name: "SIGNING_KEY",
      status: "granted",
      scope: "worker:prod",
      sourcePath: "policy/secrets.ts",
      symbol: "SIGNING_KEY",
    },
    {
      name: "SHADOW_SECRET",
      status: "granted",
      scope: "worker:prod",
      sourcePath: "policy/secrets.ts",
      symbol: "SHADOW_SECRET",
    },
  ],
});

const baseValidSources = (): ReadonlyArray<C.EnvBindingSource> => [
  {
    path: "src/worker.ts",
    content:
      "export const read = (env: any) => [env.API_ORIGIN, env.ENABLE_HEDGING, env.SIGNING_KEY, env.SHADOW_SECRET];\n",
  },
  {
    path: "alchemy.run.ts",
    content:
      "export const bindings = { API_ORIGIN, ENABLE_HEDGING, SIGNING_KEY, SHADOW_SECRET };\n",
  },
  {
    path: "scripts/deploy.sh",
    content: "#!/usr/bin/env bash\n# unset API_ORIGIN\nexport API_ORIGIN\n",
  },
  {
    path: "scripts/deploy-strict.sh",
    content: "#!/usr/bin/env bash\nexec wrangler deploy\n",
  },
  {
    path: "policy/secrets.ts",
    content: "export const GRANTS = [SIGNING_KEY, SHADOW_SECRET];\n",
  },
];

const hasCode = (
  verdict: C.EnvBindingVerdict,
  code: C.EnvBindingViolationCode
): boolean => Arr.some(verdict.violations, (v) => v.code === code);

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
          return { entries, wrapperModes, scrubFlags, allowlistOnly, permSeed };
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

const FAULT_CASES = [
  "emptyRuntime",
  "emptyStack",
  "emptyWrappers",
  "invalidNameWhitespace",
  "invalidNameDash",
  "invalidNameProto",
  "duplicateRuntime",
  "duplicateStack",
  "duplicateSecretGrant",
  "duplicateWrapper",
  "duplicateWrapperBinding",
  "duplicateAllowlist",
  "caseCollisionCrossLayer",
  "caseCollisionSameLayer",
  "missingInRuntimeFromStack",
  "missingInRuntimeFromWrapper",
  "missingInStackFromRuntime",
  "stackSourceUnset",
  "missingInPassthroughWrapper",
  "wrapperOmitAction",
  "wrapperUnsetNames",
  "wrapperDenylist",
  "wrapperStripAction",
  "wrapperUnsetAction",
  "wrapperAllowlistOmission",
  "wrapperScrubsEnvWithoutForward",
  "kindMismatchStack",
  "kindMismatchWrapper",
  "missingSecretGrant",
  "secretGrantDenied",
  "orphanSecretGrant",
  "nonSecretGrantedAsSecret",
  "defaultOffMissingFlag",
  "defaultOffMissingBehavior",
  "defaultOffMissingExpr",
  "defaultOffRequiredMissing",
  "requiredMissingUnsetBehavior",
  "defaultOffFalse",
  "defaultOnBehavior",
  "optionalFailClosed",
  "ambiguousBehavior",
  "unsetBehaviorValue",
  "truthyDefaultExpr",
  "booleanFalseFallbackExpr",
  "mismatchedBindingDefaultExpr",
] as const;

type FaultCase = (typeof FAULT_CASES)[number];

const EXPECTED_FAULT_CODE: Readonly<
  Record<FaultCase, C.EnvBindingViolationCode>
> = {
  emptyRuntime: "empty-runtime-bindings",
  emptyStack: "empty-stack-bindings",
  emptyWrappers: "empty-deploy-wrappers",
  invalidNameWhitespace: "invalid-binding-name",
  invalidNameDash: "invalid-binding-name",
  invalidNameProto: "invalid-binding-name",
  duplicateRuntime: "duplicate-binding",
  duplicateStack: "duplicate-binding",
  duplicateSecretGrant: "duplicate-binding",
  duplicateWrapper: "duplicate-wrapper",
  duplicateWrapperBinding: "duplicate-binding",
  duplicateAllowlist: "duplicate-binding",
  caseCollisionCrossLayer: "case-collision",
  caseCollisionSameLayer: "case-collision",
  missingInRuntimeFromStack: "missing-in-worker-runtime",
  missingInRuntimeFromWrapper: "missing-in-worker-runtime",
  missingInStackFromRuntime: "missing-in-stack-iac",
  stackSourceUnset: "missing-in-stack-iac",
  missingInPassthroughWrapper: "missing-in-deploy-wrapper",
  wrapperOmitAction: "missing-in-deploy-wrapper",
  wrapperUnsetNames: "wrapper-silent-strip",
  wrapperDenylist: "wrapper-silent-strip",
  wrapperStripAction: "wrapper-silent-strip",
  wrapperUnsetAction: "wrapper-silent-strip",
  wrapperAllowlistOmission: "wrapper-silent-strip",
  wrapperScrubsEnvWithoutForward: "wrapper-silent-strip",
  kindMismatchStack: "kind-mismatch",
  kindMismatchWrapper: "kind-mismatch",
  missingSecretGrant: "missing-secret-grant",
  secretGrantDenied: "secret-grant-denied",
  orphanSecretGrant: "orphan-secret-grant",
  nonSecretGrantedAsSecret: "non-secret-granted-as-secret",
  defaultOffMissingFlag: "default-off-missing",
  defaultOffMissingBehavior: "default-off-missing",
  defaultOffMissingExpr: "default-off-missing",
  defaultOffRequiredMissing: "default-off-missing",
  requiredMissingUnsetBehavior: "default-off-missing",
  defaultOffFalse: "default-off-violated",
  defaultOnBehavior: "default-off-violated",
  optionalFailClosed: "default-off-violated",
  ambiguousBehavior: "ambiguous-unset-behavior",
  unsetBehaviorValue: "ambiguous-unset-behavior",
  truthyDefaultExpr: "truthy-default-expression",
  booleanFalseFallbackExpr: "truthy-default-expression",
  mismatchedBindingDefaultExpr: "truthy-default-expression",
};

const mutateFault = (
  base: C.EnvBindingInput,
  fault: FaultCase
): C.EnvBindingInput => {
  const [rt0, rt1, rt2, rt3] = base.runtimeBindings;
  const [st0, st1, st2, st3] = base.stackBindings;
  const [w0, w1] = base.deployWrappers;
  const [g0, g1] = base.secretGrants;
  if (
    !rt0 ||
    !rt1 ||
    !rt2 ||
    !rt3 ||
    !st0 ||
    !st1 ||
    !st2 ||
    !st3 ||
    !w0 ||
    !w1 ||
    !g0 ||
    !g1
  )
    return base;
  switch (fault) {
    case "emptyRuntime":
      return { ...base, runtimeBindings: [] };
    case "emptyStack":
      return { ...base, stackBindings: [] };
    case "emptyWrappers":
      return { ...base, deployWrappers: [] };
    case "invalidNameWhitespace":
      return {
        ...base,
        runtimeBindings: [{ ...rt0, name: " API_ORIGIN " }, rt1, rt2, rt3],
      };
    case "invalidNameDash":
      return {
        ...base,
        runtimeBindings: [{ ...rt0, name: "API-ORIGIN" }, rt1, rt2, rt3],
      };
    case "invalidNameProto":
      return {
        ...base,
        runtimeBindings: [{ ...rt0, name: "__proto__" }, rt1, rt2, rt3],
      };
    case "duplicateRuntime":
      return { ...base, runtimeBindings: [rt0, rt0, rt1, rt2, rt3] };
    case "duplicateStack":
      return { ...base, stackBindings: [st0, st0, st1, st2, st3] };
    case "duplicateSecretGrant":
      return { ...base, secretGrants: [g0, g0, g1] };
    case "duplicateWrapper":
      return {
        ...base,
        deployWrappers: [w0, { ...w1, wrapperId: w0.wrapperId }],
      };
    case "duplicateWrapperBinding": {
      const firstBinding = w0.bindings[0];
      if (!firstBinding) return base;
      return {
        ...base,
        deployWrappers: [
          { ...w0, bindings: [firstBinding, ...w0.bindings] },
          w1,
        ],
      };
    }
    case "duplicateAllowlist":
      return {
        ...base,
        deployWrappers: [
          w0,
          { ...w1, allowlist: ["API_ORIGIN", ...(w1.allowlist ?? [])] },
        ],
      };
    case "caseCollisionCrossLayer":
      return {
        ...base,
        stackBindings: [{ ...st0, name: "api_origin" }, st1, st2, st3],
      };
    case "caseCollisionSameLayer":
      return {
        ...base,
        runtimeBindings: [rt0, { ...rt0, name: "api_origin" }, rt1, rt2, rt3],
      };
    case "missingInRuntimeFromStack":
      return { ...base, runtimeBindings: [rt1, rt2, rt3] };
    case "missingInRuntimeFromWrapper":
      return {
        ...base,
        deployWrappers: [
          {
            ...w0,
            bindings: [
              ...w0.bindings,
              { name: "GHOST_FLAG", action: "forward" },
            ],
          },
          w1,
        ],
      };
    case "missingInStackFromRuntime":
      return { ...base, stackBindings: [st1, st2, st3] };
    case "stackSourceUnset":
      return {
        ...base,
        stackBindings: [{ ...st0, source: "unset" }, st1, st2, st3],
      };
    case "missingInPassthroughWrapper":
      return {
        ...base,
        deployWrappers: [{ ...w0, bindings: w0.bindings.slice(1) }, w1],
      };
    case "wrapperOmitAction":
      return {
        ...base,
        deployWrappers: [
          {
            ...w0,
            bindings: [
              { name: "API_ORIGIN", action: "omit", kind: "env" },
              ...w0.bindings.slice(1),
            ],
          },
          w1,
        ],
      };
    case "wrapperUnsetNames":
      return {
        ...base,
        deployWrappers: [{ ...w0, unsetNames: ["ENABLE_HEDGING"] }, w1],
      };
    case "wrapperDenylist":
      return {
        ...base,
        deployWrappers: [{ ...w0, denylist: ["API_ORIGIN"] }, w1],
      };
    case "wrapperStripAction":
      return {
        ...base,
        deployWrappers: [
          {
            ...w0,
            bindings: [
              { name: "API_ORIGIN", action: "strip", kind: "env" },
              ...w0.bindings.slice(1),
            ],
          },
          w1,
        ],
      };
    case "wrapperUnsetAction":
      return {
        ...base,
        deployWrappers: [
          {
            ...w0,
            bindings: [
              { name: "API_ORIGIN", action: "unset", kind: "env" },
              ...w0.bindings.slice(1),
            ],
          },
          w1,
        ],
      };
    case "wrapperAllowlistOmission":
      return {
        ...base,
        deployWrappers: [
          w0,
          { ...w1, allowlist: ["API_ORIGIN", "SIGNING_KEY", "SHADOW_SECRET"] },
        ],
      };
    case "wrapperScrubsEnvWithoutForward":
      return {
        ...base,
        deployWrappers: [
          {
            ...w0,
            scrubsEnv: true,
            bindings: w0.bindings.slice(1),
          },
          w1,
        ],
      };
    case "kindMismatchStack":
      return {
        ...base,
        stackBindings: [{ ...st0, kind: "secret" }, st1, st2, st3],
      };
    case "kindMismatchWrapper":
      return {
        ...base,
        deployWrappers: [
          {
            ...w0,
            bindings: [
              { name: "API_ORIGIN", action: "forward", kind: "secret" },
              ...w0.bindings.slice(1),
            ],
          },
          w1,
        ],
      };
    case "missingSecretGrant":
      return { ...base, secretGrants: [g0] };
    case "secretGrantDenied":
      return { ...base, secretGrants: [g0, { ...g1, status: "denied" }] };
    case "orphanSecretGrant":
      return {
        ...base,
        secretGrants: [g0, g1, { name: "UNUSED_SECRET", status: "granted" }],
      };
    case "nonSecretGrantedAsSecret":
      return {
        ...base,
        secretGrants: [g0, g1, { name: "API_ORIGIN", status: "granted" }],
      };
    case "defaultOffMissingFlag":
      return {
        ...base,
        runtimeBindings: [
          rt0,
          {
            name: rt1.name,
            kind: rt1.kind,
            necessity: "optional",
            unsetBehavior: "default-off",
            defaultExpression: 'env.ENABLE_HEDGING === "true"',
          },
          rt2,
          rt3,
        ],
      };
    case "defaultOffMissingBehavior":
      return {
        ...base,
        runtimeBindings: [
          rt0,
          {
            name: rt1.name,
            kind: rt1.kind,
            necessity: "optional",
            defaultOffWhenUnset: true,
            defaultExpression: 'env.ENABLE_HEDGING === "true"',
          },
          rt2,
          rt3,
        ],
      };
    case "defaultOffMissingExpr":
      return {
        ...base,
        runtimeBindings: [
          rt0,
          {
            name: rt1.name,
            kind: rt1.kind,
            necessity: "optional",
            defaultOffWhenUnset: true,
            unsetBehavior: "default-off",
          },
          rt2,
          rt3,
        ],
      };
    case "defaultOffRequiredMissing":
      return {
        ...base,
        runtimeBindings: [{ ...rt0, defaultOffRequired: true }, rt1, rt2, rt3],
      };
    case "requiredMissingUnsetBehavior":
      return {
        ...base,
        runtimeBindings: [
          {
            name: rt0.name,
            kind: rt0.kind,
            necessity: "required",
          },
          rt1,
          rt2,
          rt3,
        ],
      };
    case "defaultOffFalse":
      return {
        ...base,
        runtimeBindings: [
          rt0,
          { ...rt1, defaultOffWhenUnset: false },
          rt2,
          rt3,
        ],
      };
    case "defaultOnBehavior":
      return {
        ...base,
        runtimeBindings: [
          rt0,
          { ...rt1, unsetBehavior: "default-on" },
          rt2,
          rt3,
        ],
      };
    case "optionalFailClosed":
      return {
        ...base,
        runtimeBindings: [
          rt0,
          { ...rt1, unsetBehavior: "fail-closed" },
          rt2,
          rt3,
        ],
      };
    case "ambiguousBehavior":
      return {
        ...base,
        runtimeBindings: [
          rt0,
          { ...rt1, unsetBehavior: "ambiguous" },
          rt2,
          rt3,
        ],
      };
    case "unsetBehaviorValue":
      return {
        ...base,
        runtimeBindings: [rt0, { ...rt1, unsetBehavior: "unset" }, rt2, rt3],
      };
    case "truthyDefaultExpr":
      return {
        ...base,
        runtimeBindings: [
          rt0,
          { ...rt1, defaultExpression: 'env.ENABLE_HEDGING !== "false"' },
          rt2,
          rt3,
        ],
      };
    case "booleanFalseFallbackExpr":
      return {
        ...base,
        runtimeBindings: [
          rt0,
          {
            ...rt1,
            defaultExpression: 'Boolean(env.ENABLE_HEDGING ?? "false")',
          },
          rt2,
          rt3,
        ],
      };
    case "mismatchedBindingDefaultExpr":
      return {
        ...base,
        runtimeBindings: [
          rt0,
          {
            ...rt1,
            defaultExpression: 'env.API_ORIGIN === "true"',
          },
          rt2,
          rt3,
        ],
      };
  }
};

it.effect(
  "exhaustively detects every single-layer omission, silent strip, kind drift, grant drift, and default-off fault",
  () =>
    Effect.gen(function* () {
      const clean = C.evaluateEnvBindingSeam(baseValidInput());
      assert.isTrue(clean.accepted, JSON.stringify(clean.violations));
      const verdict = yield* exhaustive({
        axes: { fault: FAULT_CASES },
        prop: ({ fault }) =>
          Effect.sync(() => {
            const mutated = mutateFault(baseValidInput(), fault);
            const res = C.evaluateEnvBindingSeam(mutated);
            assert.isFalse(res.accepted, fault);
            assert.strictEqual(
              res.accepted,
              res.violations.length === 0,
              fault
            );
            assert.isTrue(
              hasCode(res, EXPECTED_FAULT_CODE[fault]),
              `${fault}: expected ${EXPECTED_FAULT_CODE[fault]}, got ${JSON.stringify(res.violations)}`
            );
            if (fault === "missingInRuntimeFromWrapper") {
              assert.isTrue(hasCode(res, "missing-in-stack-iac"), fault);
            }
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    })
);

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
      assert.strictEqual(mismatched._tag, "Passed", JSON.stringify(mismatched));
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

const SOURCE_FAULTS = [
  "valid",
  "missingSource",
  "conflictingSource",
  "oversizedSource",
  "malformedUtf16Source",
  "nulSource",
  "missingSymbol",
  "commentOnlyLine",
  "commentOnlyBlock",
  "stringOnlySymbol",
  "templateOnlySymbol",
  "substringOnlySymbol",
  "shellUnset",
  "shellUnsetFlag",
  "shellUnsetFuncFlag",
  "shellUnsetMixedFlags",
  "shellUnsetDynamicBeforeDash",
  "shellUnsetFuncAfterDoubleDashDynamic",
  "shellUnsetDoubleDash",
  "shellUnsetQuoted",
  "shellUnsetSingleQuoted",
  "shellUnsetContinuation",
  "shellUnsetSplitWord",
  "shellUnsetDynamic",
  "shellUnsetAfterPrefix",
  "shellUnsetAfterSep",
  "shellUnsetAfterIf",
  "shellUnsetAfterThen",
  "shellUnsetAfterElif",
  "shellUnsetAfterElse",
  "shellUnsetAfterWhile",
  "shellUnsetAfterDo",
  "shellUnsetAfterUntil",
  "shellUnsetAfterBang",
  "shellUnsetAfterTime",
  "shellUnsetAfterTimeFlag",
  "shellUnsetAfterThenPrefix",
  "shellExecClearEnv",
  "shellExecClearEnvBundled",
  "shellExecClearEnvWithArg",
  "shellExecClearEnvArgvFlag",
  "shellExecArgvNamedC",
  "shellExecArgvCompactC",
  "shellExecClearEnvWithEnvResupply",
  "shellExecClearEnvWithEnvPartial",
  "shellEnvUnset",
  "shellEnvUnsetEquals",
  "shellEnvUnsetLong",
  "shellEnvUnsetCompact",
  "shellEnvUnsetDynamic",
  "shellEnvIgnore",
  "shellEnvIgnoreLong",
  "shellEnvIgnoreDash",
  "shellEnvIgnorePartialResupply",
  "shellEnvIgnoreFullResupply",
  "shellEnvIgnoreQuotedFullResupply",
  "shellEnvIgnoreSingleQuotedResupply",
  "shellEnvIgnoreQuotedPartialResupply",
  "shellEnvSplitString",
  "shellEvalUnset",
  "shellCmdSubstUnset",
  "shellCommentedUnset",
  "shellEchoUnset",
  "shellPrintfUnset",
  "missingWrapperSource",
] as const;

it.effect(
  "verifies source files, active guard symbols, and shell unset directives fail-closed",
  () =>
    Effect.gen(function* () {
      const paths = C.envBindingSourcePaths(baseValidInput());
      assert.deepStrictEqual(paths, [
        "alchemy.run.ts",
        "policy/secrets.ts",
        "scripts/deploy-strict.sh",
        "scripts/deploy.sh",
        "src/worker.ts",
      ]);
      const verdict = yield* exhaustive({
        axes: { fault: SOURCE_FAULTS },
        prop: ({ fault }) =>
          Effect.sync(() => {
            const input = baseValidInput();
            let sources: Array<C.EnvBindingSource> = [...baseValidSources()];
            const replace = (file: string, content: string | null) => {
              sources = Arr.map(sources, (s) =>
                s.path === file ? { path: file, content } : s
              );
            };
            switch (fault) {
              case "valid":
                break;
              case "missingSource":
                replace("src/worker.ts", null);
                break;
              case "conflictingSource":
                sources.push({
                  path: "src/worker.ts",
                  content: "export const other = 1;\n",
                });
                break;
              case "oversizedSource":
                replace(
                  "src/worker.ts",
                  Str.repeat(C.MAX_ENV_BINDING_SOURCE_CHARS + 1)("a")
                );
                break;
              case "malformedUtf16Source":
                replace("src/worker.ts", "export const API_ORIGIN = '\ud800';");
                break;
              case "nulSource":
                replace("src/worker.ts", "export const API_ORIGIN = 1;\0");
                break;
              case "missingSymbol":
                replace(
                  "src/worker.ts",
                  "export const x = [ENABLE_HEDGING, SIGNING_KEY, SHADOW_SECRET];"
                );
                break;
              case "commentOnlyLine":
                replace(
                  "src/worker.ts",
                  "// API_ORIGIN\nexport const x = [ENABLE_HEDGING, SIGNING_KEY, SHADOW_SECRET];"
                );
                break;
              case "commentOnlyBlock":
                replace(
                  "src/worker.ts",
                  "/* API_ORIGIN */\nexport const x = [ENABLE_HEDGING, SIGNING_KEY, SHADOW_SECRET];"
                );
                break;
              case "stringOnlySymbol":
                replace(
                  "src/worker.ts",
                  'export const x = ["API_ORIGIN", ENABLE_HEDGING, SIGNING_KEY, SHADOW_SECRET];'
                );
                break;
              case "templateOnlySymbol":
                replace(
                  "src/worker.ts",
                  "export const x = [`API_ORIGIN`, ENABLE_HEDGING, SIGNING_KEY, SHADOW_SECRET];"
                );
                break;
              case "substringOnlySymbol":
                replace(
                  "src/worker.ts",
                  "export const x = [API_ORIGIN_V2, ENABLE_HEDGING, SIGNING_KEY, SHADOW_SECRET];"
                );
                break;
              case "shellUnset":
                replace(
                  "scripts/deploy.sh",
                  "#!/usr/bin/env bash\nunset ENABLE_HEDGING\n"
                );
                break;
              case "shellUnsetFlag":
                replace(
                  "scripts/deploy.sh",
                  "#!/usr/bin/env bash\nunset -v SIGNING_KEY\n"
                );
                break;
              case "shellUnsetFuncFlag":
                replace(
                  "scripts/deploy.sh",
                  "#!/usr/bin/env bash\nunset -f API_ORIGIN\n"
                );
                break;
              case "shellUnsetMixedFlags":
                replace(
                  "scripts/deploy.sh",
                  "#!/usr/bin/env bash\nunset -fv API_ORIGIN\n"
                );
                break;
              case "shellUnsetDynamicBeforeDash":
                replace(
                  "scripts/deploy.sh",
                  '#!/usr/bin/env bash\nunset -f "$TARGET" API_ORIGIN\n'
                );
                break;
              case "shellUnsetFuncAfterDoubleDashDynamic":
                replace(
                  "scripts/deploy.sh",
                  '#!/usr/bin/env bash\nunset -f -- "$TARGET"\n'
                );
                break;
              case "shellUnsetDoubleDash":
                replace(
                  "scripts/deploy.sh",
                  "#!/usr/bin/env bash\nunset -- ENABLE_HEDGING\n"
                );
                break;
              case "shellUnsetQuoted":
                replace(
                  "scripts/deploy.sh",
                  '#!/usr/bin/env bash\nunset "ENABLE_HEDGING"\n'
                );
                break;
              case "shellUnsetSingleQuoted":
                replace(
                  "scripts/deploy.sh",
                  "#!/usr/bin/env bash\nunset 'API_ORIGIN'\n"
                );
                break;
              case "shellUnsetContinuation":
                replace(
                  "scripts/deploy.sh",
                  "#!/usr/bin/env bash\nunset \\\n  ENABLE_HEDGING\n"
                );
                break;
              case "shellUnsetSplitWord":
                replace(
                  "scripts/deploy.sh",
                  "#!/usr/bin/env bash\nunset ENABLE_\\\nHEDGING\n"
                );
                break;
              case "shellUnsetDynamic":
                replace(
                  "scripts/deploy.sh",
                  '#!/usr/bin/env bash\nunset "${TARGET}"\n'
                );
                break;
              case "shellUnsetAfterPrefix":
                replace(
                  "scripts/deploy.sh",
                  "#!/usr/bin/env bash\nFOO=bar unset ENABLE_HEDGING\n"
                );
                break;
              case "shellUnsetAfterSep":
                replace(
                  "scripts/deploy.sh",
                  "#!/usr/bin/env bash\necho ok && unset ENABLE_HEDGING\n"
                );
                break;
              case "shellUnsetAfterIf":
                replace(
                  "scripts/deploy.sh",
                  "#!/usr/bin/env bash\nif unset ENABLE_HEDGING; then echo ok; fi\n"
                );
                break;
              case "shellUnsetAfterThen":
                replace(
                  "scripts/deploy.sh",
                  "#!/usr/bin/env bash\nif true; then unset ENABLE_HEDGING; fi\n"
                );
                break;
              case "shellUnsetAfterElif":
                replace(
                  "scripts/deploy.sh",
                  "#!/usr/bin/env bash\nif false; then echo a; elif unset ENABLE_HEDGING; then echo b; fi\n"
                );
                break;
              case "shellUnsetAfterElse":
                replace(
                  "scripts/deploy.sh",
                  "#!/usr/bin/env bash\nif false; then echo a; else unset ENABLE_HEDGING; fi\n"
                );
                break;
              case "shellUnsetAfterWhile":
                replace(
                  "scripts/deploy.sh",
                  "#!/usr/bin/env bash\nwhile unset ENABLE_HEDGING; do echo ok; done\n"
                );
                break;
              case "shellUnsetAfterDo":
                replace(
                  "scripts/deploy.sh",
                  "#!/usr/bin/env bash\nwhile true; do unset ENABLE_HEDGING; done\n"
                );
                break;
              case "shellUnsetAfterUntil":
                replace(
                  "scripts/deploy.sh",
                  "#!/usr/bin/env bash\nuntil unset ENABLE_HEDGING; do echo ok; done\n"
                );
                break;
              case "shellUnsetAfterBang":
                replace(
                  "scripts/deploy.sh",
                  "#!/usr/bin/env bash\n! unset ENABLE_HEDGING\n"
                );
                break;
              case "shellUnsetAfterTime":
                replace(
                  "scripts/deploy.sh",
                  "#!/usr/bin/env bash\ntime unset ENABLE_HEDGING\n"
                );
                break;
              case "shellUnsetAfterTimeFlag":
                replace(
                  "scripts/deploy.sh",
                  "#!/usr/bin/env bash\ntime -p unset ENABLE_HEDGING\n"
                );
                break;
              case "shellUnsetAfterThenPrefix":
                replace(
                  "scripts/deploy.sh",
                  "#!/usr/bin/env bash\nif true; then FOO=1 unset ENABLE_HEDGING; fi\n"
                );
                break;
              case "shellExecClearEnv":
                replace(
                  "scripts/deploy.sh",
                  "#!/usr/bin/env bash\nexec -c deploy\n"
                );
                break;
              case "shellExecClearEnvBundled":
                replace(
                  "scripts/deploy.sh",
                  "#!/usr/bin/env bash\nexec -cl deploy\n"
                );
                break;
              case "shellExecClearEnvWithArg":
                replace(
                  "scripts/deploy.sh",
                  "#!/usr/bin/env bash\nexec -c -a custom deploy\n"
                );
                break;
              case "shellExecClearEnvArgvFlag":
                replace(
                  "scripts/deploy.sh",
                  "#!/usr/bin/env bash\nexec -ca custom deploy\n"
                );
                break;
              case "shellExecArgvNamedC":
                replace(
                  "scripts/deploy.sh",
                  "#!/usr/bin/env bash\nexec -a c deploy\n"
                );
                break;
              case "shellExecArgvCompactC":
                replace(
                  "scripts/deploy.sh",
                  "#!/usr/bin/env bash\nexec -ac deploy\n"
                );
                break;
              case "shellExecClearEnvWithEnvResupply":
                replace(
                  "scripts/deploy.sh",
                  '#!/usr/bin/env bash\nexec -c env "API_ORIGIN=$API_ORIGIN" "ENABLE_HEDGING=$ENABLE_HEDGING" "SIGNING_KEY=$SIGNING_KEY" "SHADOW_SECRET=$SHADOW_SECRET" deploy\n'
                );
                break;
              case "shellExecClearEnvWithEnvPartial":
                replace(
                  "scripts/deploy.sh",
                  '#!/usr/bin/env bash\nexec -c env API_ORIGIN="$API_ORIGIN" deploy\n'
                );
                break;
              case "shellEnvUnset":
                replace(
                  "scripts/deploy.sh",
                  "#!/usr/bin/env bash\nenv -u API_ORIGIN deploy\n"
                );
                break;
              case "shellEnvUnsetEquals":
                replace(
                  "scripts/deploy.sh",
                  "#!/usr/bin/env bash\nenv --unset=API_ORIGIN deploy\n"
                );
                break;
              case "shellEnvUnsetLong":
                replace(
                  "scripts/deploy.sh",
                  "#!/usr/bin/env bash\nenv --unset API_ORIGIN deploy\n"
                );
                break;
              case "shellEnvUnsetCompact":
                replace(
                  "scripts/deploy.sh",
                  "#!/usr/bin/env bash\nenv -uAPI_ORIGIN deploy\n"
                );
                break;
              case "shellEnvUnsetDynamic":
                replace(
                  "scripts/deploy.sh",
                  '#!/usr/bin/env bash\nenv -u "$TARGET" deploy\n'
                );
                break;
              case "shellEnvIgnore":
                replace(
                  "scripts/deploy.sh",
                  "#!/usr/bin/env bash\nenv -i deploy\n"
                );
                break;
              case "shellEnvIgnoreLong":
                replace(
                  "scripts/deploy.sh",
                  "#!/usr/bin/env bash\nenv --ignore-environment deploy\n"
                );
                break;
              case "shellEnvIgnoreDash":
                replace(
                  "scripts/deploy.sh",
                  "#!/usr/bin/env bash\nenv - deploy\n"
                );
                break;
              case "shellEnvIgnorePartialResupply":
                replace(
                  "scripts/deploy.sh",
                  '#!/usr/bin/env bash\nenv -i API_ORIGIN="$API_ORIGIN" deploy\n'
                );
                break;
              case "shellEnvIgnoreFullResupply":
                replace(
                  "scripts/deploy.sh",
                  '#!/usr/bin/env bash\nenv -i API_ORIGIN="$API_ORIGIN" ENABLE_HEDGING="$ENABLE_HEDGING" SIGNING_KEY="$SIGNING_KEY" SHADOW_SECRET="$SHADOW_SECRET" deploy\n'
                );
                break;
              case "shellEnvIgnoreQuotedFullResupply":
                replace(
                  "scripts/deploy.sh",
                  '#!/usr/bin/env bash\nenv -i "API_ORIGIN=$API_ORIGIN" "ENABLE_HEDGING=$ENABLE_HEDGING" "SIGNING_KEY=$SIGNING_KEY" "SHADOW_SECRET=$SHADOW_SECRET" deploy\n'
                );
                break;
              case "shellEnvIgnoreSingleQuotedResupply":
                replace(
                  "scripts/deploy.sh",
                  "#!/usr/bin/env bash\nenv -i 'API_ORIGIN=1' 'ENABLE_HEDGING=1' 'SIGNING_KEY=1' 'SHADOW_SECRET=1' deploy\n"
                );
                break;
              case "shellEnvIgnoreQuotedPartialResupply":
                replace(
                  "scripts/deploy.sh",
                  '#!/usr/bin/env bash\nenv -i "API_ORIGIN=$API_ORIGIN" deploy\n'
                );
                break;
              case "shellEnvSplitString":
                replace(
                  "scripts/deploy.sh",
                  '#!/usr/bin/env bash\nenv -S "deploy"\n'
                );
                break;
              case "shellEvalUnset":
                replace(
                  "scripts/deploy.sh",
                  '#!/usr/bin/env bash\neval "unset API_ORIGIN"\n'
                );
                break;
              case "shellCmdSubstUnset":
                replace(
                  "scripts/deploy.sh",
                  '#!/usr/bin/env bash\nout="$(unset ENABLE_HEDGING)"\n'
                );
                break;
              case "shellCommentedUnset":
                replace(
                  "scripts/deploy.sh",
                  "#!/usr/bin/env bash\n# unset ENABLE_HEDGING\necho ok\n"
                );
                break;
              case "shellEchoUnset":
                replace(
                  "scripts/deploy.sh",
                  "#!/usr/bin/env bash\necho unset ENABLE_HEDGING\n"
                );
                break;
              case "shellPrintfUnset":
                replace(
                  "scripts/deploy.sh",
                  '#!/usr/bin/env bash\nprintf "unset %s" ENABLE_HEDGING\n'
                );
                break;
              case "missingWrapperSource":
                replace("scripts/deploy.sh", null);
                break;
            }
            const res = C.evaluateEnvBindingSeamWithSources({
              input,
              sources,
            });
            assert.isNotNull(res.sourcesDigest, fault);
            if (
              fault === "valid" ||
              fault === "shellUnsetFuncFlag" ||
              fault === "shellUnsetFuncAfterDoubleDashDynamic" ||
              fault === "shellExecArgvNamedC" ||
              fault === "shellExecArgvCompactC" ||
              fault === "shellExecClearEnvWithEnvResupply" ||
              fault === "shellCommentedUnset" ||
              fault === "shellEchoUnset" ||
              fault === "shellPrintfUnset" ||
              fault === "shellEnvIgnoreFullResupply" ||
              fault === "shellEnvIgnoreQuotedFullResupply" ||
              fault === "shellEnvIgnoreSingleQuotedResupply"
            ) {
              assert.isTrue(
                res.accepted,
                `${fault}: ${JSON.stringify(res.violations)}`
              );
              return;
            }
            assert.isFalse(res.accepted, fault);
            if (
              fault === "shellUnset" ||
              fault === "shellUnsetFlag" ||
              fault === "shellUnsetMixedFlags" ||
              fault === "shellUnsetDynamicBeforeDash" ||
              fault === "shellUnsetDoubleDash" ||
              fault === "shellUnsetQuoted" ||
              fault === "shellUnsetSingleQuoted" ||
              fault === "shellUnsetContinuation" ||
              fault === "shellUnsetSplitWord" ||
              fault === "shellUnsetDynamic" ||
              fault === "shellUnsetAfterPrefix" ||
              fault === "shellUnsetAfterSep" ||
              fault === "shellUnsetAfterIf" ||
              fault === "shellUnsetAfterThen" ||
              fault === "shellUnsetAfterElif" ||
              fault === "shellUnsetAfterElse" ||
              fault === "shellUnsetAfterWhile" ||
              fault === "shellUnsetAfterDo" ||
              fault === "shellUnsetAfterUntil" ||
              fault === "shellUnsetAfterBang" ||
              fault === "shellUnsetAfterTime" ||
              fault === "shellUnsetAfterTimeFlag" ||
              fault === "shellUnsetAfterThenPrefix" ||
              fault === "shellExecClearEnv" ||
              fault === "shellExecClearEnvBundled" ||
              fault === "shellExecClearEnvWithArg" ||
              fault === "shellExecClearEnvArgvFlag" ||
              fault === "shellExecClearEnvWithEnvPartial" ||
              fault === "shellEnvUnset" ||
              fault === "shellEnvUnsetEquals" ||
              fault === "shellEnvUnsetLong" ||
              fault === "shellEnvUnsetCompact" ||
              fault === "shellEnvUnsetDynamic" ||
              fault === "shellEnvIgnore" ||
              fault === "shellEnvIgnoreLong" ||
              fault === "shellEnvIgnoreDash" ||
              fault === "shellEnvIgnorePartialResupply" ||
              fault === "shellEnvIgnoreQuotedPartialResupply" ||
              fault === "shellEnvSplitString" ||
              fault === "shellEvalUnset" ||
              fault === "shellCmdSubstUnset"
            ) {
              assert.isTrue(hasCode(res, "wrapper-silent-strip"), fault);
              if (
                fault === "shellEnvIgnorePartialResupply" ||
                fault === "shellEnvIgnoreQuotedPartialResupply" ||
                fault === "shellExecClearEnvWithEnvPartial"
              ) {
                const stripped = Arr.map(
                  Arr.filter(
                    res.violations,
                    (v) => v.code === "wrapper-silent-strip"
                  ),
                  (v) => v.binding
                );
                assert.notInclude(stripped, "API_ORIGIN");
                assert.include(stripped, "ENABLE_HEDGING");
                assert.include(stripped, "SIGNING_KEY");
                assert.include(stripped, "SHADOW_SECRET");
              }
              if (
                fault === "shellExecClearEnv" ||
                fault === "shellExecClearEnvBundled" ||
                fault === "shellExecClearEnvWithArg" ||
                fault === "shellExecClearEnvArgvFlag"
              ) {
                const stripped = Arr.map(
                  Arr.filter(
                    res.violations,
                    (v) => v.code === "wrapper-silent-strip"
                  ),
                  (v) => v.binding
                );
                assert.include(stripped, "API_ORIGIN");
                assert.include(stripped, "ENABLE_HEDGING");
                assert.include(stripped, "SIGNING_KEY");
                assert.include(stripped, "SHADOW_SECRET");
              }
            } else if (
              fault === "missingSource" ||
              fault === "conflictingSource" ||
              fault === "oversizedSource" ||
              fault === "malformedUtf16Source" ||
              fault === "nulSource" ||
              fault === "missingWrapperSource"
            ) {
              assert.isTrue(hasCode(res, "unresolved-source"), fault);
            } else {
              assert.isTrue(hasCode(res, "unwired-symbol"), fault);
            }
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      assert.strictEqual(
        C.computeEnvBindingSourcesDigest(baseValidSources()),
        C.computeEnvBindingSourcesDigest([...baseValidSources()].reverse())
      );
    })
);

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
