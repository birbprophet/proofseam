import { assert } from "@effect/vitest";
import * as Arr from "effect/Array";
import * as Order from "effect/Order";
import * as Str from "effect/String";

import {
  ALL_SHARDS,
  buildSelectOutput,
  CORE_SHARD_COUNT,
  type FormalSuite,
  type SelectPlan,
} from "../select-shards.ts";
import {
  BAD_GLOB_PATHS,
  replaySuite,
  SUITES,
  UNSAFE_PATHS,
} from "./fixtures.fake.ts";

export const SCOPED_FORMAL_FILES = [
  "apps/web/src/deploy-checks.ts",
  "packages/ops/src/kcheck-realize.mbt.test.ts",
  "packages/ops/src/tcb-manifest-guard/tcb.manifest.json",
  "packages/ops/src/tcb-manifest-guard/check.ts",
  "packages/ops/src/eager-import-guard/check.ts",
  "packages/ops/src/contract-mirror-guard/check.ts",
  "packages/ops/src/driver-catch-guard/scan.ts",
  "packages/ops/src/kcheck-optimize-gate/realize.ts",
  "packages/core/src/realize/index.ts",
  "packages/core/src/witness/repro.ts",
  "packages/core/src/witness/witness-staging.mbt.test.ts",
  "packages/core/src/verifier/sandbox.ts",
  "rust/proofseam-kcheck-core/src/expr.rs",
  "packages/core/src/realize/sdf-equiv.mbt.test.ts",
  "docs/overview.md",
] as const;

export const FULL_FORMAL_ONLY_FILES = [
  "formal/seam-run.spock",
  "formal/notes.json",
  "docs/custom.spock",
  "docs/custom.spec.json",
] as const;

export const FULL_FORMAL_FALLBACK_FILES = [
  "specs.json",
  ".github/workflows/ready.yml",
  "package.json",
  "apps/web/package.json",
  "apps/web/vite.config.ts",
  "toolchain.manifest.json",
  "bun.lock",
  "lean/lakefile.toml",
  "rust/Cargo.toml",
  "tsconfig.json",
  "docs/guide*.md",
  "scripts/unknown.ts",
  ".semguard/rules/core-domain-boundaries.dl",
  "packages/core/src/contract/trajectory.ts",
] as const;

export const FULL_FORMAL_FILES = [
  ...FULL_FORMAL_ONLY_FILES,
  ...FULL_FORMAL_FALLBACK_FILES,
] as const;

export const SAFE_EXTRA_FILES = [
  "lean/proofseam.lean",
  "rust/other/helper.rs",
  "packages/cli/src/cli.ts",
  "apps/web/src/client.ts",
  "docs/overview.md",
] as const;

export const PLAN_FAIL_PATHS: ReadonlyArray<unknown> = [
  ...UNSAFE_PATHS,
  ...BAD_GLOB_PATHS,
];

const unionShards = (
  a: ReadonlyArray<string>,
  b: ReadonlyArray<string>
): ReadonlyArray<string> => {
  const s = new Set([...a, ...b]);
  return Arr.filter(ALL_SHARDS, (id) => s.has(id));
};

const outputOf = (
  plan: SelectPlan,
  changed: ReadonlyArray<string> = [],
  suites: ReadonlyArray<FormalSuite> = SUITES
) => buildSelectOutput({ ...plan, suites, changed });

const IDLE = { formal: false, lean: false, core_mbt: false, dogfood: false };

const assertHostedChecks = (
  out: ReturnType<typeof buildSelectOutput>,
  ids: ReadonlyArray<string>,
  label: string,
  dogfoodModules?: ReadonlyArray<string>
): void => {
  const lean = Arr.contains(ids, "lean");
  const coreMbt = Arr.contains(ids, "core-mbt");
  const dogfoodEntries =
    dogfoodModules === undefined
      ? [
          {
            ...IDLE,
            id: "dogfood-1" as const,
            dogfood: true,
            dogfood_extras: true,
          },
        ]
      : Arr.map(
          dogfoodModules.length > 0 ? [Arr.join(dogfoodModules, ",")] : [],
          (joined) => ({
            ...IDLE,
            id: "dogfood-1" as const,
            dogfood: true,
            dogfood_modules: joined,
            dogfood_extras: false,
          })
        );
  assert.deepStrictEqual(
    Arr.filter(out.matrix, (entry) => !entry.formal),
    [
      ...(lean ? [{ ...IDLE, id: "lean" as const, lean: true }] : []),
      ...(coreMbt
        ? [
            ...Arr.makeBy(CORE_SHARD_COUNT, (idx) => ({
              ...IDLE,
              id: `core-${idx + 1}` as const,
              core_mbt: true,
              core_shard: `${idx + 1}/${CORE_SHARD_COUNT}`,
            })),
            ...dogfoodEntries,
          ]
        : []),
    ],
    label
  );
  for (const entry of out.matrix)
    if (entry.formal)
      assert.isFalse(entry.lean || entry.core_mbt || entry.dogfood, label);
  assert.strictEqual(
    new Set(Arr.map(out.matrix, (entry) => entry.id)).size,
    out.matrix.length,
    label
  );
  assert.include(out.payload, `matrix=${JSON.stringify(out.matrix)}\n`, label);
};

export const assertFormalShards = (input: {
  readonly out: ReturnType<typeof buildSelectOutput>;
  readonly scoped: boolean;
  readonly total: number;
  readonly label: string;
}): void => {
  const { out, scoped, total, label } = input;
  const entries = Arr.filter(out.matrix, (entry) => entry.formal);
  assert.isAbove(entries.length, 0, label);
  assert.deepStrictEqual(
    Arr.map(entries, (entry) => entry.id),
    Arr.makeBy(entries.length, (index) => `formal-${index + 1}` as const),
    label
  );
  const slots = Arr.flatMap(entries, (entry) => {
    assert.strictEqual(entry.formal_scoped, scoped, label);
    assert.strictEqual(entry.formal_total, total, label);
    assert.match(
      entry.formal_slots ?? "",
      /^[1-9][0-9]*( [1-9][0-9]*)*$/u,
      label
    );
    return Arr.map(Str.split(" ")(entry.formal_slots ?? ""), Number);
  });
  assert.deepStrictEqual(
    Arr.sort(slots, Order.Number),
    Arr.range(1, total),
    label
  );
};

const assertScopedFormalShards = (
  out: ReturnType<typeof buildSelectOutput>,
  changed: ReadonlyArray<string>,
  label: string
): void => {
  const affected = Arr.filter(SUITES, ({ inputs, path: suite }) =>
    Arr.some(
      changed,
      (file) =>
        inputs.has(file) ||
        (suite === replaySuite &&
          (Str.startsWith("rust/proofseam-kcheck-core/")(file) ||
            Str.startsWith("rust/.cargo/")(file)))
    )
  );
  assertFormalShards({
    out,
    scoped: affected.length > 0,
    total: affected.length > 0 ? affected.length : SUITES.length,
    label,
  });
};

const assertFullFormalShards = (
  out: ReturnType<typeof buildSelectOutput>,
  label: string
): void => {
  assertFormalShards({ out, scoped: false, total: SUITES.length, label });
};

export const selectShardOps = {
  assertFullFormalShards,
  assertHostedChecks,
  assertScopedFormalShards,
  outputOf,
  unionShards,
};
