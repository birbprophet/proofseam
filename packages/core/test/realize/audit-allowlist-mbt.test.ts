import { assert, it } from "@effect/vitest";
import { exhaustive } from "@milkenjoyer/formal/mbt";
import {
  AllowedNoStdDep,
  decodeProofseamConfig,
} from "@proofseam/core/contract";
import {
  auditRustCrate,
  type CrateAllowlist,
  mergeCrateAllowlists,
  parseAllowedDepFlag,
} from "@proofseam/core/realize";
import { runCli } from "@proofseam/core/realize/cli";
import * as Arbitrary from "effect/Arbitrary";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Order from "effect/Order";
import * as Result from "effect/Result";
import * as Schema from "effect/Schema";

import { HEADER, packageToml, withFixture } from "./crate-fixture.ts";

const LIBM = { name: "libm", exactVersion: "=0.2.16" };
const FULL: CrateAllowlist = {
  allowedNoStdDeps: [LIBM],
  allowedFeatures: ["bar", "default"],
  allowedCrateTypes: ["cdylib"],
};
type Shape = {
  readonly lib: string;
  readonly deps: string;
  readonly shared: string;
};
const SHAPE: Shape = {
  lib: '["rlib", "cdylib"]',
  deps: 'libm = "=0.2.16"\nb = { path = "../b", features = ["bar"] }',
  shared: 'b = { path = "b" }',
};
const files = (shape: Shape) => ({
  "Cargo.toml": `[workspace]\nmembers = ["a", "b"]\nresolver = "3"\n[workspace.dependencies]\n${shape.shared}\n`,
  "a/Cargo.toml": packageToml({
    name: "a",
    rest: `[lib]\ncrate-type = ${shape.lib}\n[dependencies]\n${shape.deps}\n[features]\ndefault = []\n`,
  }),
  "a/src/lib.rs": `${HEADER}pub fn f(raw: u32) -> u32 { let r = (&raw, 1u32); *r.0 }\n`,
  "b/Cargo.toml": packageToml({ name: "b", rest: "[features]\nbar = []\n" }),
  "b/src/lib.rs": `${HEADER}pub fn g(x: u32) -> u32 { x }\n`,
});
const flag = [false, true] as const;

const firstRefusal = (i: {
  readonly dep: boolean;
  readonly own: boolean;
  readonly path: boolean;
  readonly type: boolean;
}) => {
  if (!i.own) return ["CRATE_FEATURE_REJECTED", "default"];
  if (!i.type) return ["CRATE_INVALID_CARGO_TOML", undefined];
  if (!i.dep) return ["CRATE_DEPENDENCY_REJECTED", "libm"];
  return i.path ? undefined : ["CRATE_FEATURE_REJECTED", "b/bar"];
};

it.effect(
  "refuses each unlisted dependency, feature, and crate type and records what was allowed",
  () =>
    Effect.gen(function* () {
      const digests = new Map<string, string>();
      const verdict = yield* exhaustive({
        axes: {
          dep: flag,
          own: flag,
          path: flag,
          type: flag,
          via: ["flags", "config", "both"] as const,
        },
        prop: (c) => {
          const allowlist: CrateAllowlist = {
            allowedNoStdDeps: c.dep ? [LIBM] : [],
            allowedFeatures: [
              ...(c.path ? ["bar"] : []),
              ...(c.own ? ["default"] : []),
            ],
            allowedCrateTypes: c.type ? ["cdylib"] : [],
          };
          const flags = [
            ...(c.dep ? ["--allow-dep", "libm@=0.2.16"] : []),
            ...Arr.flatMap(allowlist.allowedFeatures, (f) => [
              "--allow-feature",
              f,
            ]),
            ...(c.type ? ["--allow-crate-type", "cdylib"] : []),
          ];
          const config = JSON.stringify({
            version: 1,
            mode: "gate",
            realize: {
              crates: [
                {
                  path: "a",
                  trimWorkspace: true,
                  ...(c.via === "flags" ? {} : allowlist),
                },
              ],
            },
          });
          return withFixture({
            files: { ...files(SHAPE), "proofseam.json": config },
            use: (cwd) =>
              Effect.gen(function* () {
                const result = yield* runCli([
                  "audit",
                  "--cwd",
                  cwd,
                  ...(c.via === "config" ? [] : flags),
                ]);
                const report = result.audit?.crates[0];
                assert.deepStrictEqual(report?.options.allowlist, allowlist);
                const key = JSON.stringify(allowlist);
                const digest = report?.allowlistDigest ?? "";
                assert.strictEqual(digests.get(key) ?? digest, digest);
                digests.set(key, digest);
                assert.include(result.output, digest);
                const refusal = firstRefusal(c);
                assert.strictEqual(result.exitCode, refusal ? 2 : 0);
                assert.strictEqual(
                  report?.verdict,
                  refusal ? "rejected" : "pass"
                );
                const hit = Arr.findFirst(
                  report?.diagnostics ?? [],
                  (d) => d.severity === "error"
                );
                assert.deepStrictEqual(
                  hit._tag === "Some"
                    ? [hit.value.code, hit.value.symbol]
                    : undefined,
                  refusal
                );
              }),
          });
        },
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      assert.strictEqual(new Set(digests.values()).size, 16);
    }),
  60_000
);

const SHAPES: ReadonlyArray<
  Partial<Shape> & { readonly pass: boolean; readonly drop?: string }
> = [
  { pass: true },
  { lib: '["lib"]', pass: true },
  { lib: '["lib", "cdylib"]', pass: true },
  { lib: '["cdylib"]', pass: false },
  { lib: "[]", pass: false },
  { lib: '["rlib", "dylib"]', pass: false },
  { lib: '["rlib", "cdylib", "staticlib"]', pass: false },
  { lib: '["rlib", "proc-macro"]', pass: false },
  { lib: '["bin"]', pass: false },
  { deps: 'libm = "=0.2.15"', pass: false },
  { deps: 'libm = "0.2.16"', pass: false },
  {
    deps: 'libm = { version = "=0.2.16", features = ["bar"] }',
    pass: false,
  },
  { deps: 'b = { path = "../b", features = ["baz"] }', pass: false },
  { deps: 'b = { path = "../b", features = ["Bar"] }', pass: false },
  { deps: 'b = { path = "../b", features = "bar" }', pass: false },
  { deps: 'b = { path = "../b", features = [] }', pass: true },
  { deps: 'b = { workspace = true, features = ["bar"] }', pass: true },
  { deps: 'b = { workspace = true, features = ["baz"] }', pass: false },
  {
    deps: "b = { workspace = true }",
    shared: 'b = { path = "b", features = ["bar"] }',
    pass: true,
  },
  {
    deps: "b = { workspace = true }",
    shared: 'b = { path = "b", features = ["baz"] }',
    pass: false,
  },
  {
    deps: 'libm = { workspace = true, features = ["bar"] }',
    shared: 'libm = "=0.2.16"',
    pass: false,
  },
];

it.effect(
  "keeps malformed, undeclared, and unsupported manifest shapes refused under a full allowlist",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: { shape: SHAPES },
        prop: ({ shape: { pass, ...shape } }) =>
          withFixture({
            files: files({ ...SHAPE, ...shape }),
            use: (cwd) =>
              Effect.gen(function* () {
                const report = yield* auditRustCrate({
                  cwd,
                  crateDir: "a",
                  trimWorkspace: true,
                  allowlist: {
                    ...FULL,
                    allowedFeatures: ["bar", "baz", "default"],
                  },
                });
                assert.strictEqual(
                  report.verdict,
                  pass ? "pass" : "rejected",
                  JSON.stringify([shape, report.issues])
                );
              }),
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  60_000
);

const REFUSED_ENTRIES = [
  { allowedNoStdDeps: [{ name: "libm", exactVersion: "0.2.16" }] },
  { allowedNoStdDeps: [{ name: "Libm", exactVersion: "=0.2.16" }] },
  { allowedNoStdDeps: ["libm"] },
  { allowedFeatures: ["dep:x"] },
  { allowedFeatures: "bar" },
  { allowedCrateTypes: ["dylib"] },
  { allowedCrateTypes: ["staticlib"] },
  { allowedCrateTypes: ["bin"] },
];
const REFUSED_FLAGS = [
  ["--allow-dep", "libm"],
  ["--allow-dep", "libm@0.2.16"],
  ["--allow-dep", "libm@=0.2"],
  ["--allow-dep", "libm@=0.2.16@=0.2.16"],
  ["--allow-dep", "libm@=0.2.15"],
  ["--allow-feature", "dep:x"],
  ["--allow-crate-type", "dylib"],
] as const;

it.effect(
  "refuses malformed or conflicting allowlist input before auditing",
  () =>
    Effect.gen(function* () {
      const configs = yield* exhaustive({
        axes: { entry: REFUSED_ENTRIES },
        prop: ({ entry }) =>
          Effect.sync(() => {
            const text = JSON.stringify({
              version: 1,
              realize: { crates: [{ path: "a", ...entry }] },
            });
            assert.isTrue(Result.isFailure(decodeProofseamConfig(text)), text);
          }),
      });
      assert.strictEqual(configs._tag, "Passed", JSON.stringify(configs));
      const config = JSON.stringify({
        version: 1,
        realize: { crates: [{ path: "a", ...FULL }] },
      });
      const flags = yield* exhaustive({
        axes: { args: REFUSED_FLAGS },
        prop: ({ args }) =>
          withFixture({
            files: { ...files(SHAPE), "proofseam.json": config },
            use: (cwd) =>
              Effect.gen(function* () {
                const error = yield* Effect.flip(
                  runCli(["audit", "--cwd", cwd, ...args])
                );
                assert.strictEqual(error.code, "usage", error.message);
              }),
          }),
      });
      assert.strictEqual(flags._tag, "Passed", JSON.stringify(flags));
    }),
  60_000
);

const pins = Arbitrary.array(
  Arbitrary.schema(
    Schema.Struct({
      name: Schema.Literals(["libm", "bitflags", "fixed"]),
      patch: Schema.Literals([0, 1]),
    })
  ),
  { maxLength: 5 }
);

it.prop(
  "merges allowlists as an order-free union that never picks between two pins",
  [pins, pins],
  ([left, right]) => {
    const list = (xs: typeof left) => ({
      allowedNoStdDeps: Arr.map(xs, (x) =>
        Schema.decodeSync(AllowedNoStdDep)({
          name: x.name,
          exactVersion: `=1.0.${String(x.patch)}`,
        })
      ),
    });
    const rows = Arr.dedupe(
      Arr.map([...left, ...right], (x) => `${x.name}@=1.0.${String(x.patch)}`)
    );
    const clash =
      new Set(Arr.map([...left, ...right], (x) => x.name)).size !== rows.length;
    const expected = clash
      ? "conflict"
      : Result.getOrElse(
          Result.all(
            Arr.map(Arr.sort(rows, Order.String), parseAllowedDepFlag)
          ),
          () => "unparsed"
        );
    for (const lists of [
      [list(left), list(right)],
      [list(right), list(left)],
    ])
      assert.deepStrictEqual(
        Result.match(mergeCrateAllowlists(lists), {
          onFailure: () => "conflict" as const,
          onSuccess: (merged) => [...merged.allowedNoStdDeps],
        }),
        expected
      );
  },
  30_000
);
