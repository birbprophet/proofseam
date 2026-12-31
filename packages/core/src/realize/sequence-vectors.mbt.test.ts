import { assert, it } from "@effect/vitest";
import {
  computeCrateSpecHash,
  MAX_KERNEL_SEQUENCE_LENGTH,
  MAX_RUST_SEQUENCE_LENGTH,
  prepareRustSyntax,
  renderAeneasLeanType,
  renderRustLiteral,
  renderRustType,
  type RustType,
  validateRustFunctionSignature,
  validateRustValue,
} from "@proofseam/core/realize";
import * as Arbitrary from "effect/Arbitrary";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";
import * as Schema from "effect/Schema";

import { exhaustive } from "../exhaustive.fake.ts";
import { withFixture } from "./crate-fixture.fake.ts";
import { prepareCrateRealization } from "./rust-crate-prepare.ts";
import { SEQUENCE_FILES, sequenceRequest } from "./sequence-fixture.fake.ts";

await Effect.runPromise(prepareRustSyntax());

type Case = {
  readonly type: RustType;
  readonly rustType: string;
  readonly leanType: string;
  readonly of: (n: number) => readonly [json: Schema.Json, rust: string];
};

const U8: Case = {
  type: { kind: "scalar", scalar: "u8" },
  rustType: "u8",
  leanType: "Aeneas.Std.U8",
  of: (n) => [String(n), `${String(n)}u8`],
};

const ELEMENTS: ReadonlyArray<Case> = [
  U8,
  {
    type: { kind: "tuple", elements: [U8.type, U8.type] },
    rustType: "(u8, u8)",
    leanType: "(Aeneas.Std.U8 × Aeneas.Std.U8)",
    of: (n) => [[String(n), "1"], `(${String(n)}u8, 1u8)`],
  },
  {
    type: { kind: "option", inner: U8.type },
    rustType: "Option<u8>",
    leanType: "(Option Aeneas.Std.U8)",
    of: (n) => [{ some: String(n) }, `Option::Some(${String(n)}u8)`],
  },
  {
    type: { kind: "array", element: U8.type, length: 2 },
    rustType: "[u8; 2]",
    leanType: "(Aeneas.Std.Array Aeneas.Std.U8 (Aeneas.Std.Usize.ofNat 2))",
    of: (n) => [["0", String(n)], `[0u8, ${String(n)}u8]`],
  },
];

const byte = Arbitrary.schema(
  Schema.Int.check(Schema.isBetween({ minimum: 0, maximum: 255 }))
);

const bytes = Arbitrary.array(byte, { maxLength: 6 });

const slice: RustType = { kind: "slice", element: U8.type };

const LEAVES = ["scalar", "slice", "array"] as const;

const WRAPPERS = [
  "whole",
  "slice",
  "array",
  "option",
  "tuple",
  "ok",
  "err",
] as const;

const LENGTHS = [
  -1,
  0,
  1.5,
  MAX_RUST_SEQUENCE_LENGTH,
  MAX_RUST_SEQUENCE_LENGTH + 1,
] as const;

const wrap = (
  wrapper: (typeof WRAPPERS)[number],
  inner: RustType,
  length: number
): RustType => {
  if (wrapper === "slice") return { kind: "slice", element: inner };
  if (wrapper === "array") return { kind: "array", element: inner, length };
  if (wrapper === "option") return { kind: "option", inner };
  if (wrapper === "tuple") return { kind: "tuple", elements: [U8.type, inner] };
  if (wrapper === "ok") return { kind: "result", ok: inner, err: U8.type };
  if (wrapper === "err") return { kind: "result", ok: U8.type, err: inner };
  return inner;
};

const BASE = {
  crateSourceHash: "c",
  leanBundleHash: "l",
  extractionDigest: "e",
  signatures: [],
  vectors: [],
  aeneasModuleName: "M",
  allowedAxioms: [],
  coveragePolicy: "strict",
};

const LIBM = { name: "libm", exactVersion: "=0.2.16" };

const FIXED = { name: "fixed", exactVersion: "=1.0.0" };

it.effect(
  "admits slices only as whole parameters and bounds every sequence length",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: {
          leaf: LEAVES,
          wrapper: WRAPPERS,
          length: LENGTHS,
          place: ["param", "result"] as const,
        },
        prop: ({ leaf, wrapper, length, place }) =>
          Effect.sync(() => {
            const inner =
              leaf === "scalar" ? U8.type : wrap(leaf, U8.type, length);
            const type = wrap(wrapper, inner, length);
            const nested = wrapper !== "whole" && leaf === "slice";
            const outer = type.kind === "slice";
            const bounded =
              Number.isInteger(length) &&
              length >= 0 &&
              length <= MAX_RUST_SEQUENCE_LENGTH;
            const sized = leaf === "array" || wrapper === "array";
            const signature = {
              rustPath: "f",
              leanName: "specF",
              params: [
                { name: "xs", type: place === "param" ? type : U8.type },
              ],
              returnType: place === "result" ? type : U8.type,
            };
            assert.strictEqual(
              Result.isSuccess(validateRustFunctionSignature(signature)),
              !nested && !(outer && place === "result") && (bounded || !sized),
              JSON.stringify(signature)
            );
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      const long = (extra: number) =>
        validateRustValue({
          type: slice,
          value: Arr.makeBy(MAX_RUST_SEQUENCE_LENGTH + extra, () => "0"),
        });
      assert.isTrue(Result.isSuccess(long(0)));
      assert.isTrue(Result.isFailure(long(1)));
    }),
  30_000
);

it.effect(
  "stages a linkable crate and binds every allowlist into the spec hash",
  () =>
    Effect.gen(function* () {
      const flag = [false, true] as const;
      const seen = new Set<string>();
      const verdict = yield* exhaustive({
        axes: { deps: flag, features: flag, types: flag },
        prop: (c) =>
          Effect.sync(() => {
            const policy = (flip: boolean) => {
              const order = <X>(xs: ReadonlyArray<X>) =>
                flip ? Arr.reverse(xs) : xs;
              return {
                allowedNoStdDeps: c.deps ? order([LIBM, FIXED]) : [],
                allowedFeatures: c.features ? order(["bar", "default"]) : [],
                allowedCrateTypes: c.types ? (["cdylib"] as const) : [],
              };
            };
            const hash = computeCrateSpecHash({
              ...BASE,
              policy: policy(true),
            });
            assert.strictEqual(
              hash,
              computeCrateSpecHash({ ...BASE, policy: policy(false) })
            );
            assert.strictEqual(
              hash === computeCrateSpecHash(BASE),
              !(c.deps || c.features || c.types)
            );
            seen.add(hash);
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      assert.strictEqual(seen.size, 8);
      yield* withFixture({
        files: SEQUENCE_FILES,
        use: (workspaceRoot) =>
          Effect.sync(() => {
            const request = sequenceRequest({
              last: "3",
              policy: "required",
              sliceLength: 2,
            });
            const prepared = prepareCrateRealization({
              workspaceRoot,
              request,
            });
            assert.strictEqual(prepared._tag, "Ok", JSON.stringify(prepared));
            if (prepared._tag !== "Ok") return;
            const staged = prepared.data.stagedText("Cargo.toml");
            assert.notInclude(staged, "cdylib");
            assert.include(staged, "rlib");
            assert.include(staged, "default = []");
            assert.deepStrictEqual(
              Arr.map(prepared.data.validatedVectors, (v) => v.renderedArgs),
              [
                ["9u32"],
                ["[1u32, 2u32, 3u32]"],
                ["&[]"],
                ["&[0u32, 1u32]"],
                ["[1u32, 2u32, 3u32]"],
              ]
            );
            const strict = prepareCrateRealization({
              workspaceRoot,
              request: {
                ...request,
                crateManifest: {
                  ...request.crateManifest,
                  allowedCrateTypes: [],
                },
              },
            });
            assert.strictEqual(strict._tag, "Rejected");
          }),
      });
    }),
  30_000
);

it.effect(
  "bounds kernel-checked sequences and names the limit it refuses",
  () =>
    withFixture({
      files: SEQUENCE_FILES,
      use: (workspaceRoot) =>
        Effect.gen(function* () {
          const verdict = yield* exhaustive({
            axes: {
              policy: ["required", "kernel"] as const,
              sliceLength: [
                0,
                MAX_KERNEL_SEQUENCE_LENGTH,
                MAX_KERNEL_SEQUENCE_LENGTH + 1,
                MAX_RUST_SEQUENCE_LENGTH,
              ],
            },
            prop: ({ policy, sliceLength }) =>
              Effect.sync(() => {
                const prepared = prepareCrateRealization({
                  workspaceRoot,
                  request: sequenceRequest({ last: "3", policy, sliceLength }),
                });
                const refused =
                  policy === "kernel" &&
                  sliceLength > MAX_KERNEL_SEQUENCE_LENGTH;
                assert.strictEqual(
                  prepared._tag === "Ok" ? "" : prepared.reason,
                  refused
                    ? "len-n: vectorPolicy kernel supports at most 64 elements per sequence"
                    : ""
                );
              }),
          });
          assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
        }),
    }),
  30_000
);

const checkSequence = (values: ReadonlyArray<number>) => {
  for (const element of ELEMENTS) {
    const items = Arr.map(values, element.of);
    const json = Arr.map(items, ([x]) => x);
    const body = `[${Arr.join(
      Arr.map(items, ([, x]) => x),
      ", "
    )}]`;
    const length = values.length;
    const array: RustType = { kind: "array", element: element.type, length };
    const slice: RustType = { kind: "slice", element: element.type };
    assert.strictEqual(
      renderRustType(array),
      `[${element.rustType}; ${String(length)}]`
    );
    assert.strictEqual(renderRustType(slice), `&[${element.rustType}]`);
    assert.strictEqual(
      renderAeneasLeanType(array),
      `Aeneas.Std.Array ${element.leanType} (Aeneas.Std.Usize.ofNat ${String(length)})`
    );
    assert.strictEqual(
      renderAeneasLeanType(slice),
      `Aeneas.Std.Slice ${element.leanType}`
    );
    for (const [type, rust] of [
      [array, body],
      [slice, `&${body}`],
    ] as const) {
      const ok = { type, value: json };
      assert.deepStrictEqual(validateRustValue(ok), Result.succeed(json));
      assert.deepStrictEqual(renderRustLiteral(ok), Result.succeed(rust));
      for (const value of [[...json, "256"], { 0: json }, "x", null])
        assert.isTrue(
          Result.isFailure(validateRustValue({ type, value })),
          JSON.stringify([type, value])
        );
    }
    const [extra] = element.of(1);
    const longer = { type: array, value: [...json, extra] };
    assert.isTrue(Result.isFailure(validateRustValue(longer)));
    if (json.length > 0)
      assert.isTrue(
        Result.isFailure(
          validateRustValue({ type: array, value: json.slice(1) })
        )
      );
  }
};

it.prop(
  "encodes arrays and slices as exact Rust literals and refuses any other length",
  [bytes],
  ([values]) => checkSequence(values),
  30_000
);

it.effect(
  "checks Rust sequence literals and lengths across boundary bytes",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: { length: Arr.range(0, 6), byte: [0, 1, 255] },
        prop: ({ length, byte }) =>
          Effect.sync(() =>
            checkSequence(Arr.makeBy(length, () => byte).slice(0, length))
          ),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  30_000
);
