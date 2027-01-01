import { assert, it } from "@effect/vitest";
import { exhaustive } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as Effect from "effect/Effect";
import * as Str from "effect/String";

import { RS_POOL, TS_POOL } from "./fixtures.fake.ts";

export const registerTsRsMutations = (): void => {
  it.effect(
    "applies mutateFnBody, flipGuard, replaceNumericLiteral, and findReplace across TS formatting refactors",
    () =>
      Effect.gen(function* () {
        const verdict = yield* exhaustive({
          axes: {
            style: ["compact", "expanded", "commented"],
          } as const,
          prop: ({ style }) =>
            Effect.sync(() => {
              let src =
                "export function guard(a: number, b: number) {\n  const s = '10';\n  const k = 100;\n  if (a < b) {\n    return 10;\n  }\n  return 0;\n}";
              if (style === "compact")
                src =
                  "export function guard(a:number,b:number){const s='10';const k=100;if(a<b){return 10;}return 0;}";
              else if (style === "expanded")
                src =
                  "export function guard(\n  a: number,\n  b: number,\n) {\n  const s = '10';\n  const k = 100;\n  if (a < b) {\n    return 10;\n  }\n  return 0;\n}";
              const fnBody = C.applyTargetedMutation({
                source: src,
                entry: {
                  id: "m-body",
                  file: "src/guard.ts",
                  kind: "mutateFnBody",
                  symbol: "guard",
                  body: "return 99;",
                },
              });
              assert.isTrue(fnBody.applied, fnBody.errorMessage);
              assert.include(fnBody.mutatedSource ?? "", "return 99;");
              assert.notInclude(fnBody.mutatedSource ?? "", "return 10;");

              const flipped = C.applyTargetedMutation({
                source: src,
                entry: {
                  id: "m-flip",
                  file: "src/guard.ts",
                  kind: "flipGuard",
                  symbol: "guard",
                },
              });
              assert.isTrue(flipped.applied, flipped.errorMessage);
              assert.include(flipped.mutatedSource ?? "", ">=");
              assert.notInclude(flipped.mutatedSource ?? "", "a < b");

              const lit = C.applyTargetedMutation({
                source: src,
                entry: {
                  id: "m-lit",
                  file: "src/guard.ts",
                  kind: "replaceNumericLiteral",
                  symbol: "guard",
                  from: 10,
                  to: 11,
                },
              });
              assert.isTrue(lit.applied, lit.errorMessage);
              assert.include(lit.mutatedSource ?? "", "'10'");
              assert.include(lit.mutatedSource ?? "", "100");
              assert.include(lit.mutatedSource ?? "", "return 11;");
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));

        const arrow = C.applyTargetedMutation({
          source: TS_POOL,
          entry: {
            id: "m-arrow",
            file: "src/pool.ts",
            kind: "mutateFnBody",
            symbol: "feeBps",
            body: "0",
          },
        });
        assert.isTrue(arrow.applied, arrow.errorMessage);
        assert.include(arrow.mutatedSource ?? "", "=> 0;");

        const method = C.applyTargetedMutation({
          source: TS_POOL,
          entry: {
            id: "m-method",
            file: "src/pool.ts",
            kind: "flipGuard",
            symbol: "Vault.allow",
          },
        });
        assert.isTrue(method.applied, method.errorMessage);
        assert.include(method.mutatedSource ?? "", "balance > limit");

        const legacy = C.applyTargetedMutation({
          source: TS_POOL,
          entry: {
            id: "m-legacy",
            file: "src/pool.ts",
            find: "amount < cap",
            replace: "amount <= cap",
          },
        });
        assert.isTrue(legacy.applied, legacy.errorMessage);
        assert.include(legacy.mutatedSource ?? "", "amount <= cap");

        const negFlip = C.applyTargetedMutation({
          source:
            "export function active(open: boolean) { if (open) return 1; return 0; }",
          entry: {
            id: "m-neg",
            file: "src/active.ts",
            kind: "flipGuard",
            symbol: "active",
          },
        });
        assert.isTrue(negFlip.applied, negFlip.errorMessage);
        assert.include(negFlip.mutatedSource ?? "", "if (!(open))");

        const unwrapNeg = C.applyTargetedMutation({
          source:
            "export function active(open: boolean) { if (!open) return 1; return 0; }",
          entry: {
            id: "m-unwrap",
            file: "src/active.ts",
            kind: "flipGuard",
            symbol: "active",
          },
        });
        assert.isTrue(unwrapNeg.applied, unwrapNeg.errorMessage);
        assert.include(unwrapNeg.mutatedSource ?? "", "if (open)");

        const bigintSafe = C.applyTargetedMutation({
          source:
            "export function calc(x: bigint) { const y = 10; return x + 10n + y; }",
          entry: {
            id: "m-bigint",
            file: "src/calc.ts",
            kind: "replaceNumericLiteral",
            symbol: "calc",
            from: "10n",
            to: "20n",
          },
        });
        assert.isTrue(bigintSafe.applied, bigintSafe.errorMessage);
        assert.include(bigintSafe.mutatedSource ?? "", "const y = 10;");
        assert.include(bigintSafe.mutatedSource ?? "", "x + 20n + y");

        const intMissesBigint = C.applyTargetedMutation({
          source: "export function calc(x: bigint) { return x + 10n; }",
          entry: {
            id: "m-int-vs-bigint",
            file: "src/calc.ts",
            kind: "replaceNumericLiteral",
            symbol: "calc",
            from: 10,
            to: 20,
          },
        });
        assert.isFalse(intMissesBigint.applied);
        assert.strictEqual(intMissesBigint.errorCode, "target-missing");

        const negLit = C.applyTargetedMutation({
          source: "export function sub(a: number) { return a - 5; }",
          entry: {
            id: "m-neg-lit",
            file: "src/sub.ts",
            kind: "replaceNumericLiteral",
            symbol: "sub",
            from: 5,
            to: -2,
          },
        });
        assert.isTrue(negLit.applied, negLit.errorMessage);
        assert.include(negLit.mutatedSource ?? "", "a - (-2)");
      }),
    30_000
  );

  it.effect(
    "supports comment/string-aware Rust mutations and preserves suffixes",
    () =>
      Effect.sync(() => {
        const rsBody = C.applyTargetedMutation({
          source: RS_POOL,
          entry: {
            id: "rs-body",
            file: "src/pool.rs",
            kind: "mutateFnBody",
            symbol: "check_cap",
            body: "false",
          },
        });
        assert.isTrue(rsBody.applied, rsBody.errorMessage);
        assert.include(rsBody.mutatedSource ?? "", "{ false }");

        const rsFlip0 = C.applyTargetedMutation({
          source: RS_POOL,
          entry: {
            id: "rs-flip-0",
            file: "src/pool.rs",
            kind: "flipGuard",
            symbol: "check_cap",
            occurrence: 0,
          },
        });
        assert.isTrue(rsFlip0.applied, rsFlip0.errorMessage);
        assert.include(rsFlip0.mutatedSource ?? "", "amount >= limit");
        assert.include(rsFlip0.mutatedSource ?? "", '"10 < 20"');
        assert.include(rsFlip0.mutatedSource ?? "", 'r#"10 <= 100"#');
        assert.include(rsFlip0.mutatedSource ?? "", "Vec::<u64>::new()");

        const rsFlip1 = C.applyTargetedMutation({
          source: RS_POOL,
          entry: {
            id: "rs-flip-1",
            file: "src/pool.rs",
            kind: "flipGuard",
            symbol: "check_cap",
            occurrence: 1,
          },
        });
        assert.isTrue(rsFlip1.applied, rsFlip1.errorMessage);
        assert.include(
          rsFlip1.mutatedSource ?? "",
          "amount < limit || _v.is_empty()"
        );

        const rsLit = C.applyTargetedMutation({
          source: RS_POOL,
          entry: {
            id: "rs-lit",
            file: "src/pool.rs",
            kind: "replaceNumericLiteral",
            symbol: "check_cap",
            from: 10,
            to: 12,
          },
        });
        assert.isTrue(rsLit.applied, rsLit.errorMessage);
        assert.include(rsLit.mutatedSource ?? "", "let _big = 100u64;");
        assert.include(rsLit.mutatedSource ?? "", "let _base = 12u64;");
        assert.include(rsLit.mutatedSource ?? "", '"10 < 20"');

        const rsImpl = C.applyTargetedMutation({
          source: RS_POOL,
          entry: {
            id: "rs-impl",
            file: "src/pool.rs",
            kind: "flipGuard",
            symbol: "Pool::ready",
          },
        });
        assert.isTrue(rsImpl.applied, rsImpl.errorMessage);
        assert.include(rsImpl.mutatedSource ?? "", "if !(open)");

        const rsDup = C.applyTargetedMutation({
          source: "fn f() -> u64 { 1 } fn f() -> u64 { 2 }",
          entry: {
            id: "rs-dup",
            file: "src/dup.rs",
            kind: "mutateFnBody",
            symbol: "f",
            body: "0",
          },
        });
        assert.isFalse(rsDup.applied);
        assert.strictEqual(rsDup.errorCode, "target-ambiguous");

        const rsNoopLit = C.applyTargetedMutation({
          source: RS_POOL,
          entry: {
            id: "rs-noop-lit",
            file: "src/pool.rs",
            kind: "replaceNumericLiteral",
            symbol: "check_cap",
            from: 10,
            to: "1_0",
          },
        });
        assert.isFalse(rsNoopLit.applied);
        assert.strictEqual(rsNoopLit.errorCode, "noop-mutation");

        const rsNonFn = C.applyTargetedMutation({
          source: RS_POOL,
          entry: {
            id: "rs-nonfn",
            file: "src/pool.rs",
            kind: "mutateFnBody",
            symbol: "CAP",
            body: "0",
          },
        });
        assert.isFalse(rsNonFn.applied);
        assert.strictEqual(rsNonFn.errorCode, "target-not-function");
      })
  );

  it.effect(
    "fails closed on missing, ambiguous, non-function, out-of-range, noop, and syntax-breaking targets",
    () =>
      Effect.sync(() => {
        const missing = C.applyTargetedMutation({
          source: TS_POOL,
          entry: {
            id: "err-missing",
            file: "src/pool.ts",
            kind: "mutateFnBody",
            symbol: "doesNotExist",
            body: "return 0;",
          },
        });
        assert.isFalse(missing.applied);
        assert.strictEqual(missing.errorCode, "target-missing");

        const nonFn = C.applyTargetedMutation({
          source: TS_POOL,
          entry: {
            id: "err-nonfn",
            file: "src/pool.ts",
            kind: "mutateFnBody",
            symbol: "CAP",
            body: "return 0;",
          },
        });
        assert.isFalse(nonFn.applied);
        assert.strictEqual(nonFn.errorCode, "target-not-function");

        const dupSym = C.applyTargetedMutation({
          source: "class A { f() { return 1; } } class B { f() { return 2; } }",
          entry: {
            id: "err-dup-sym",
            file: "src/dup.ts",
            kind: "mutateFnBody",
            symbol: "f",
            body: "return 0;",
          },
        });
        assert.isFalse(dupSym.applied);
        assert.strictEqual(dupSym.errorCode, "target-ambiguous");

        const oversizedSrc = C.applyTargetedMutation({
          source: Str.repeat(C.MAX_TARGETED_MUTATION_SOURCE_CHARS + 1)(" "),
          entry: {
            id: "err-big",
            file: "src/big.ts",
            kind: "mutateFnBody",
            symbol: "f",
            body: "return 0;",
          },
        });
        assert.isFalse(oversizedSrc.applied);
        assert.strictEqual(oversizedSrc.errorCode, "oversized-input");

        const ambGuard = C.applyTargetedMutation({
          source: TS_POOL,
          entry: {
            id: "err-amb-guard",
            file: "src/pool.ts",
            kind: "flipGuard",
            symbol: "checkCap",
          },
        });
        assert.isFalse(ambGuard.applied);
        assert.strictEqual(ambGuard.errorCode, "target-ambiguous");

        const oob = C.applyTargetedMutation({
          source: TS_POOL,
          entry: {
            id: "err-oob",
            file: "src/pool.ts",
            kind: "flipGuard",
            symbol: "checkCap",
            occurrence: 4,
          },
        });
        assert.isFalse(oob.applied);
        assert.strictEqual(oob.errorCode, "occurrence-out-of-range");
        assert.include(oob.errorMessage ?? "", "found ");

        const noopLit = C.applyTargetedMutation({
          source: TS_POOL,
          entry: {
            id: "err-noop-lit",
            file: "src/pool.ts",
            kind: "replaceNumericLiteral",
            symbol: "checkCap",
            from: 10,
            to: "1_0",
          },
        });
        assert.isFalse(noopLit.applied);
        assert.strictEqual(noopLit.errorCode, "noop-mutation");

        const badBody = C.applyTargetedMutation({
          source: TS_POOL,
          entry: {
            id: "err-bad-body",
            file: "src/pool.ts",
            kind: "mutateFnBody",
            symbol: "feeBps",
            body: "(((",
          },
        });
        assert.isFalse(badBody.applied);
        assert.strictEqual(badBody.errorCode, "mutation-parse-error");

        const recoverableBadBody = C.applyTargetedMutation({
          source: TS_POOL,
          entry: {
            id: "err-rec-body",
            file: "src/pool.ts",
            kind: "mutateFnBody",
            symbol: "checkCap",
            body: "export const bad = 1; return false;",
          },
        });
        assert.isFalse(recoverableBadBody.applied);
        assert.strictEqual(
          recoverableBadBody.errorCode,
          "mutation-parse-error"
        );

        const badFind = C.applyTargetedMutation({
          source: "const a = 1; const b = 1;",
          entry: {
            id: "err-amb-find",
            file: "src/a.ts",
            find: "1",
            replace: "2",
          },
        });
        assert.isFalse(badFind.applied);
        assert.strictEqual(badFind.errorCode, "target-ambiguous");
      })
  );
};
