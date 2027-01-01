import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";

export const SAFE_DEFAULT_EXPRS = [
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

export const TRUTHY_DEFAULT_EXPRS = [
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

export const baseValidInput = (): C.EnvBindingInput => ({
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

export const baseValidSources = (): ReadonlyArray<C.EnvBindingSource> => [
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

export const envBindingOps = { hasCode, shuffleWith };
