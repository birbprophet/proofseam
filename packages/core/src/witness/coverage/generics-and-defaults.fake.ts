import { assert } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as A from "effect/Array";
import * as Effect from "effect/Effect";
import * as R from "effect/Result";
import * as Str from "effect/String";

import {
  evaluateCoverage,
  extractRustExports,
  extractTsExports,
} from "../coverage.ts";

export const testGenericImplsAndDefaultExports = () =>
  Effect.gen(function* () {
    const verdict = yield* checkTape({
      seed: 0x565_0003,
      runs: 24,
      gen: (t) => ({
        tyA: t.pick(["u8", "u16", "u32", "usize"] as const) ?? "u8",
        tyB: t.pick(["u8", "u16", "u32", "usize"] as const) ?? "u16",
        pad: t.int(0, 2),
      }),
      prop: ({ tyA, tyB, pad }) =>
        Effect.sync(() => {
          const ws = Str.repeat(pad)(" ");
          const other = tyA === tyB ? "i64" : tyB;
          const src = A.join(
            [
              `impl Foo<${ws}${tyA}${ws}> { pub fn method() {} }`,
              `impl Foo<${other}> { pub fn method() {} }`,
              `impl Foo<{${ws}1${ws}+${ws}1${ws}}> { pub fn lost() {} }`,
              "impl Foo { pub fn plain() {} }",
            ],
            "\n"
          );
          const res = extractRustExports({
            file: "rust/src/generics.rs",
            source: src,
          });
          assert(R.isSuccess(res), R.isFailure(res) ? res.failure : "");
          const syms = new Set(A.map(res.success, (e) => e.symbol));
          assert.isTrue(syms.has(`Foo<${tyA}>::method`), src);
          assert.isTrue(syms.has(`Foo<${other}>::method`), src);
          assert.isTrue(syms.has("Foo<{1+1}>::lost"), src);
          assert.isTrue(syms.has("Foo::plain"), src);
          assert.isFalse(syms.has("Foo::method"), src);
        }),
    });
    assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));

    const traitAndConstSrc = A.join(
      [
        "pub struct Foo<T>(T);",
        "impl Foo<u8> { pub fn method() {} }",
        "impl Foo<u16> { pub fn method() {} }",
        "impl Foo<{1 + 1}> { pub fn lost() {} }",
        "impl Foo<{ 1 > 0 }> { pub fn gt_const() {} }",
        "impl Foo<{ if 1 < 2 { 3 } else { 4 } }> { pub fn nested_braces() {} }",
        "impl Foo<[u8; { 1 + 1 }]> { pub fn arr_const() {} }",
        "impl Foo<fn(u8) -> u16> { pub fn fn_ptr() {} }",
        "impl Foo<Bar<u8>> { pub fn nested_generic() {} }",
        "impl<T> Foo<T> where [(); { 1 + 1 }]: Sized { pub fn where_const() {} }",
        "impl TraitA for Foo<u8> { #[wasm_bindgen] pub fn hook() {} }",
        "impl TraitB for Foo<u8> { #[wasm_bindgen] pub fn hook() {} }",
        "pub(crate) mod hidden {",
        "    impl super::Foo<u8> { pub fn hidden_lost() {} }",
        "    impl crate::Foo<u16> { pub fn via_crate() {} }",
        "    impl super::Foo<u32> { pub(crate) fn crate_only() {} }",
        "    #[cfg(test)]",
        "    impl super::Foo<u64> { pub fn test_only_impl() {} }",
        "    pub fn internal() {}",
        "}",
        "mod priv_outer {",
        "    impl crate::Foo<i8> { pub fn from_priv_mod() {} }",
        "    pub fn priv_fn() {}",
        "}",
        "pub mod outer {",
        "    pub struct Bar;",
        "    impl self::Bar { pub fn via_self() {} }",
        "    pub(crate) mod inner {",
        "        impl super::Bar { pub fn via_super_nested() {} }",
        "    }",
        "}",
        "#[cfg(test)]",
        "mod tests {",
        "    impl super::Foo<i32> { pub fn in_cfg_test_mod() {} }",
        "}",
      ],
      "\n"
    );
    const rustR3 = extractRustExports({
      file: "rust/src/r3.rs",
      source: traitAndConstSrc,
    });
    assert(R.isSuccess(rustR3), R.isFailure(rustR3) ? rustR3.failure : "");
    const r3Syms = new Set(A.map(rustR3.success, (e) => e.symbol));
    for (const expected of [
      "Foo",
      "Foo<u8>::method",
      "Foo<u16>::method",
      "Foo<{1+1}>::lost",
      "Foo<{1>0}>::gt_const",
      "Foo<{if 1<2{3}else{4}}>::nested_braces",
      "Foo<[u8;{1+1}]>::arr_const",
      "Foo<fn(u8)->u16>::fn_ptr",
      "Foo<Bar<u8>>::nested_generic",
      "Foo<T>::where_const",
      "<Foo<u8> as TraitA>::hook",
      "<Foo<u8> as TraitB>::hook",
      "Foo<u8>::hidden_lost",
      "Foo<u16>::via_crate",
      "Foo<i8>::from_priv_mod",
      "outer::Bar::via_self",
      "outer::Bar::via_super_nested",
    ]) {
      assert.isTrue(r3Syms.has(expected), `missing ${expected}`);
    }
    for (const forbidden of [
      "Foo::method",
      "Foo<u32>::crate_only",
      "Foo<u64>::test_only_impl",
      "Foo<i32>::in_cfg_test_mod",
      "hidden::internal",
      "internal",
      "priv_outer::priv_fn",
      "priv_fn",
      "hidden::Foo<u8>::hidden_lost",
    ]) {
      assert.isFalse(r3Syms.has(forbidden), `unexpected ${forbidden}`);
    }

    const genCov = evaluateCoverage({
      config: {
        boundaries: {
          api: {
            include: ["rust/src/r3.rs"],
            seamMatch: "symbol-only",
          },
        },
      },
      configPath: "proofseam.json",
      specsPath: null,
      seamManifestPath: null,
      files: new Map([
        [
          "rust/src/r3.rs",
          "impl Foo<u8> { pub fn method() {} }\nimpl Foo<u16> { pub fn method() {} }\npub struct Foo;\npub(crate) mod hidden { impl super::Foo { pub fn lost() {} } pub fn internal() {} }\n",
        ],
      ]),
      seams: [
        {
          id: "s1",
          kind: "explicit",
          file: "rust/src/r3.rs",
          symbol: "Foo<u8>::method",
        },
        {
          id: "s2",
          kind: "explicit",
          file: "rust/src/r3.rs",
          symbol: "Foo",
        },
      ],
    });
    assert.isFalse(genCov.ok);
    assert.deepStrictEqual(
      A.map(genCov.blindSpots, (b) => b.symbol),
      ["Foo<u16>::method", "Foo::lost"]
    );

    const defaultTypeCases = [
      {
        file: "src/default-iface.ts",
        source: "interface Hidden { id: string }\nexport default Hidden;\n",
        symbol: "Hidden",
        kind: "ts_type",
        runtimeCount: 0,
      },
      {
        file: "src/default-type.ts",
        source: "type AliasHidden = string;\nexport default AliasHidden;\n",
        symbol: "AliasHidden",
        kind: "ts_type",
        runtimeCount: 0,
      },
      {
        file: "src/default-dual.ts",
        source:
          "interface Dual { id: string }\nconst Dual = 1;\nexport default Dual;\n",
        symbol: "Dual",
        kind: "ts_default",
        runtimeCount: 1,
      },
      {
        file: "src/default-declare.ts",
        source: "declare const Amb: number;\nexport default Amb;\n",
        symbol: "Amb",
        kind: "ts_type",
        runtimeCount: 0,
      },
      {
        file: "src/default-val.ts",
        source: "const Val = 42;\nexport default Val;\n",
        symbol: "Val",
        kind: "ts_default",
        runtimeCount: 1,
      },
    ] as const;
    for (const tc of defaultTypeCases) {
      const res = extractTsExports({ file: tc.file, source: tc.source });
      assert.isTrue(R.isSuccess(res), R.isFailure(res) ? res.failure : tc.file);
      if (R.isFailure(res)) continue;
      assert.strictEqual(res.success.length, 1, tc.file);
      assert.strictEqual(res.success[0]?.symbol, tc.symbol, tc.file);
      assert.strictEqual(res.success[0]?.kind, tc.kind, tc.file);
      const rep = evaluateCoverage({
        config: {
          boundaries: {
            runtime: {
              include: [tc.file],
              allowEmptySymbols: true,
            },
          },
        },
        configPath: "proofseam.json",
        specsPath: null,
        seamManifestPath: null,
        files: new Map([[tc.file, tc.source]]),
        seams: [],
      });
      assert.strictEqual(
        rep.groups[0]?.totalBoundaries,
        tc.runtimeCount,
        tc.file
      );
    }
  });
