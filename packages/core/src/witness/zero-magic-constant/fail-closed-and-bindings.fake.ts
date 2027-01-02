import { assert } from "@effect/vitest";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import { makeBaselineManifest } from "../../contract/text.ts";
import * as C from "../../contract/zero-magic-constant.ts";
import { exhaustive } from "../../exhaustive.fake.ts";
import * as W from "../zero-magic-constant.ts";
import { assertValidVerdict, RS_FILE } from "../zero-magic-harness.fake.ts";
import {
  codesOf,
  it,
  prepareRust,
  TIMEOUT,
  TS_FILE,
  zmcOps,
} from "./shared.fake.ts";

const { checkExpectations, defaultPolicy, expecting, runGate } = zmcOps;

export const registerFailClosedAndBindingTests = () => {
  it.effect(
    "fails closed on unparseable files, unsupported targets, empty math scope, and restricted trivial policies",
    () =>
      Effect.gen(function* () {
        yield* prepareRust;
        const unparseable: ReadonlyArray<readonly [string, string]> = [
          ["src/math/broken.ts", "export const fee = (a: bigint => a * ;"],
          ["src/math/broken.js", "export function f( { return 1; }"],
          ["src/math/dup.ts", "export const ok = 1;\nexport const ok = 1;\n"],
          ["src/math/octal.ts", "export const x = 0_1;\n"],
          ["programs/vault/math/broken.rs", "pub fn f(a: u64 -> u64 { a + }"],
        ];
        const vParse = yield* exhaustive({
          axes: { item: unparseable },
          prop: ({ item }) =>
            Effect.sync(() => {
              const [file, source] = item;
              const verdict = runGate([{ path: file, source }]);
              assertValidVerdict(verdict);
              assert.isFalse(verdict.accepted, file);
              assert.deepStrictEqual(
                codesOf(verdict),
                ["unparseable-source"],
                file
              );
              assert.isDefined(verdict.violations[0]?.span, file);
            }),
        });
        assert.strictEqual(vParse._tag, "Passed", JSON.stringify(vParse));

        const unsupported: ReadonlyArray<C.ZeroMagicConstantSource> = [
          { path: "src/math/fee.py", source: "fee = amount * 30\n" },
          { path: "src/math/fee.sol", source: "contract F { uint x = 30; }\n" },
          { path: "src/math/fee.go", source: "package math\n" },
          { path: "src/math/README", source: "plain text\n" },
          {
            path: "src/math/mismatch.ts",
            source: "pub fn f(x: u64) -> u64 { x }\n",
            language: "rust",
          },
          {
            path: "programs/vault/math/mismatch.rs",
            source: "export const x = 1;\n",
            language: "typescript",
          },
        ];
        const vUnsup = yield* exhaustive({
          axes: { entry: unsupported },
          prop: ({ entry }) =>
            Effect.sync(() => {
              const verdict = runGate([entry]);
              assertValidVerdict(verdict);
              assert.isFalse(verdict.accepted, entry.path);
              assert.deepStrictEqual(
                codesOf(verdict),
                ["unsupported-target"],
                entry.path
              );
            }),
        });
        assert.strictEqual(vUnsup._tag, "Passed", JSON.stringify(vUnsup));

        const emptyDefault = runGate([
          { path: "src/other/file.ts", source: "export const x = 1;\n" },
        ]);
        assertValidVerdict(emptyDefault);
        assert.isFalse(emptyDefault.accepted);
        assert.deepStrictEqual(codesOf(emptyDefault), ["empty-math-scope"]);

        const globs = [
          "src/math/**",
          "src/risk/*.ts",
          "programs/**/math/*.rs",
        ] as const;
        const vScope = yield* exhaustive({
          axes: {
            math: [false, true] as const,
            risk: [false, true] as const,
            rust: [false, true] as const,
          },
          prop: ({ math, risk, rust }) =>
            Effect.sync(() => {
              const present = [math, risk, rust];
              const files = [
                { path: "src/math/a.ts", source: "export const a = 1;\n" },
                { path: "src/risk/b.ts", source: "export const b = 1;\n" },
                { path: RS_FILE, source: "pub fn f(x: u64) -> u64 { x }\n" },
              ];
              const res = runGate(
                [
                  ...Arr.filter(files, (_, i) => present[i] === true),
                  { path: "src/ui/c.ts", source: "export const c = 9;\n" },
                ],
                defaultPolicy([...globs])
              );
              assertValidVerdict(res);
              const idle = Arr.filter(globs, (_, i) => present[i] !== true);
              assert.strictEqual(res.accepted, idle.length === 0);
              assert.strictEqual(res.violations.length, idle.length);
              for (const glob of idle)
                assert.isTrue(
                  Arr.some(
                    res.violations,
                    (v) =>
                      v.code === "empty-math-scope" &&
                      Str.endsWith(`: ${glob}`)(v.message)
                  ),
                  glob
                );
            }),
        });
        assert.strictEqual(vScope._tag, "Passed", JSON.stringify(vScope));

        const vRemoved = yield* exhaustive({
          axes: {
            policy: [
              { requireNonEmptyMatches: false },
              { governedConfigModules: ["./config"] },
              { governedConfigModules: ["../config"] },
            ],
          },
          prop: ({ policy }) =>
            Effect.sync(() => {
              const res = W.evaluateZeroMagicConstantGateJson(
                JSON.stringify({
                  schemaVersion: C.ZERO_MAGIC_CONSTANT_SCHEMA_VERSION,
                  policy: { mathPaths: ["src/math/**"], ...policy },
                  files: [],
                })
              );
              assertValidVerdict(res);
              assert.deepStrictEqual(codesOf(res), ["invalid-input"]);
            }),
        });
        assert.strictEqual(vRemoved._tag, "Passed", JSON.stringify(vRemoved));

        const narrowPolicy = defaultPolicy(["src/math/**"], {
          allowedTrivialIdentities: ["0", "1"],
        });
        const vNarrow = runGate(
          [
            {
              path: "src/math/narrow.ts",
              source:
                "export const half = (x: number) => x / 2;\nexport const neg = (x: number) => x * -1;\n",
            },
          ],
          narrowPolicy
        );
        assertValidVerdict(vNarrow);
        assert.isFalse(vNarrow.accepted);
        assert.strictEqual(vNarrow.violations.length, 2);

        const { collectDiagnostics } = yield* Effect.promise(
          () => import("../dx.ts")
        );
        const diagsWithMath = collectDiagnostics({
          filename: "src/math/fee.ts",
          source: "export const fee = (a: bigint) => (a * 30n) / 10_000n;\n",
          mathPaths: ["src/math/**"],
        });
        assert.isAbove(diagsWithMath.length, 0);
        assert.isTrue(
          Arr.every(diagsWithMath, (d) => d.code === "PROOFSEAM_MAGIC_CONSTANT")
        );

        const refusalSources = [
          ["src/math/fee.sol", "contract F {}"],
          ["src/math/fee.ts", "export const f = (a => ;"],
        ] as const;
        const vRefusal = yield* exhaustive({
          axes: { entry: refusalSources },
          prop: ({ entry }) =>
            Effect.sync(() => {
              const [filename, source] = entry;
              const found = collectDiagnostics({
                filename,
                source,
                mathPaths: ["src/math/**"],
              });
              const codes = Arr.map(found, (d) => d.code);
              assert.include(codes, "PROOFSEAM_ANALYZER_REFUSAL");
              assert.notInclude(codes, "PROOFSEAM_MAGIC_CONSTANT");
              assert.isTrue(
                Result.isFailure(
                  makeBaselineManifest([
                    { file: filename, codes: ["PROOFSEAM_ANALYZER_REFUSAL"] },
                  ])
                )
              );
            }),
        });
        assert.strictEqual(vRefusal._tag, "Passed", JSON.stringify(vRefusal));

        const diagsWithoutMath = collectDiagnostics({
          filename: "src/math/fee.ts",
          source: "export const fee = (a: bigint) => (a * 30n) / 10_000n;\n",
        });
        assert.strictEqual(diagsWithoutMath.length, 0);
      }),
    TIMEOUT
  );

  it.effect(
    "inspects defaults and computed keys in every binding pattern position",
    () =>
      checkExpectations([
        ...Arr.map(
          [
            "export function fee({ rate = 999 }, amount) { return amount * rate; }",
            "export const f = ([rate = 999], a) => a * rate;",
            "export const f = ({ a: { b = 999 } }, x) => x * b;",
            "export const f = ({ a = 999 } = {}, x) => x * a;",
            "export const f = ({ [key(999)]: v }, a) => a * v;",
            "const { [`x${999}`]: v } = o;",
            "const { a: { b = 999 } } = o;",
            "const [...[rate = 999]] = o;",
            "try { g(); } catch ({ rate = 999 }) { g(rate); }",
            "for (const { rate = 999 } of xs) g(rate);",
            "for (const [rate = 999] in xs) g(rate);",
            "for (let { rate = 999 } = o; ; ) g(rate);",
            "let r; for ({ r = 999 } of xs) g(r);",
            "let r; ({ r = 999 } = o);",
            "class A { constructor(private rate = 999) {} }",
            "class A { m({ rate = 999 }) { return rate; } }",
            "class A { [key(999)] = 1; }",
            "class A extends mixin(999) {}",
            "const A = class { [key(999)]() {} };",
            "switch (x) { case 1: { const { r = 999 } = o; g(r); } }",
          ],
          expecting(TS_FILE, "hardcoded-magic-constant")
        ),
        ...Arr.map(
          [
            "export const f = ({ rate = 1 }, a) => a * rate;",
            "export const f = ({ [key(1)]: v }, a) => a * v;",
            "for (const { rate = 0 } of xs) g(rate);",
            "try { g(); } catch ({ rate = 2 }) { g(rate); }",
            "class A { constructor(private rate = 1) {} }",
          ],
          expecting(TS_FILE, "accepted")
        ),
      ]),
    TIMEOUT
  );

  it.effect(
    "inspects const generic arguments in every Rust type position and refuses unsupported ones",
    () =>
      checkExpectations([
        ...Arr.map(
          [
            "fn f(a: u64) -> u64 { scale::<10000>(a) }",
            "fn f(a: u64) -> u64 { a.scale::<10000>() }",
            "fn f(a: u64) -> u64 { S::<10000>::g(a) }",
            "fn f(a: u64) -> u64 { <S<10000>>::g(a) }",
            "fn f(a: u64) -> u64 { <S<10000> as T>::g(a) }",
            "struct S;\nimpl S { const V: u64 = 1; }\nfn f(a: u64) -> u64 { a * S::<10000>::V }",
            "fn f(a: u64) -> S { S::<10000> { a } }",
            "fn f(a: usize) -> usize { a * size_of::<[u8; 10000]>() }",
            "fn f(a: S<10000>) -> u64 { a.x }",
            "fn f(a: u64) -> S<10000> { g(a) }",
            "fn f<const N: u64 = 10000>(a: u64) -> u64 { a }",
            "fn f(a: u64) where S: T<10000> {}",
            "fn f(a: u64) { let x: S<10000> = g(a); }",
            "fn f(a: u64) { let g = |x: S<10000>| x; }",
            "fn f(a: u64) { let x = a as W<10000>; }",
            "struct Q<const N: u64 = 10000> { x: u64 }",
            "struct Q { x: S<10000> }",
            "struct Q(S<10000>);",
            "enum E { A(S<10000>) }",
            "type A = S<10000>;",
            "impl S<10000> {}",
            "impl T<10000> for S {}",
            "trait T: S<10000> {}",
            "trait T { fn f(a: S<10000>); }",
            "trait T { type X: S<10000>; }",
            "fn f(a: u64) -> u64 { let Some(x) = y else { return a * 10000 }; x }",
          ],
          expecting(RS_FILE, "hardcoded-magic-constant")
        ),
        ...Arr.map(
          [
            "fn f(a: u64) -> u64 { scale::<{ 100 * 100 }>(a) }",
            "fn f(a: u64) -> u64 { scale::<0x10>(a) }",
            "fn f(a: u64) -> u64 { scale::<m!(3)>(a) }",
            "fn f(a: u64) -> u64 { scale::<'x'>(a) }",
            "const FEE: u64 = 2 + 1;\nfn f(a: u64) -> u64 { a }",
          ],
          expecting(RS_FILE, "obfuscated-constant-expression")
        ),
        ...Arr.map(
          [
            "mod c { pub const FEE: u64 = g(); }\nfn f(a: u64) -> u64 { scale::<c::FEE>(a) }",
          ],
          expecting(RS_FILE, "aliased-magic-constant")
        ),
        ...Arr.map(
          ["fn f(a: u64) -> u64 { scale::<-5>(a) }"],
          expecting(RS_FILE, "unparseable-source")
        ),
        ...Arr.map(
          [
            "fn f(a: u64) -> u64 { scale::<2>(a) }",
            "fn f(a: u64) -> u64 { scale::<true, u64, _>(a) }",
            "fn f<const N: usize>(a: u64) -> u64 { g::<N>(a) + g::<{ N }>(a) }",
            "fn f(k: [u8; 32], v: Vec<S<1>>, w: Vec<[u8; 32]>) -> Option<u64> { g(k, v, w) }",
          ],
          expecting(RS_FILE, "accepted")
        ),
      ]),
    TIMEOUT
  );
};
