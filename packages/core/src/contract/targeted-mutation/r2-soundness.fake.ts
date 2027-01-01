import { assert, it } from "@effect/vitest";
import * as C from "@proofseam/core/contract";
import * as Effect from "effect/Effect";

import { codesOf } from "./fixtures.fake.ts";
import { assertR2ScopingAndDeterminism } from "./r2-soundness-part2.fake.ts";

export const registerR2Soundness = (): void => {
  it.effect(
    "enforces R2 soundness regressions across crash attribution, scoping, precedence, radices, roles, Rust syntax, and permutation invariance",
    () =>
      Effect.sync(() => {
        const typeErrKill = C.evaluateKillAttribution({
          id: "r1-type-err",
          expectedInvariantId: "INV_1",
          observation: {
            id: "r1-type-err",
            exitCode: 1,
            output: "TypeError: invariantId=INV_1",
          },
        });
        assert.isFalse(typeErrKill.killed);
        assert.strictEqual(typeErrKill.status, "WRONG_KILL");

        const syntaxBracket = C.evaluateKillAttribution({
          id: "r1-syntax",
          expectedInvariantId: "INV_1",
          observation: {
            id: "r1-syntax",
            exitCode: 1,
            output: "SyntaxError: [invariant:INV_1]",
          },
        });
        assert.isFalse(syntaxBracket.killed);
        assert.strictEqual(syntaxBracket.status, "WRONG_KILL");

        const tsExpected = C.evaluateKillAttribution({
          id: "r1-ts-exp",
          expectedInvariantId: "INV_1",
          observation: {
            id: "r1-ts-exp",
            exitCode: 1,
            output: "error TS2322: expectedInvariantId: 'INV_1'",
          },
        });
        assert.isFalse(tsExpected.killed);
        assert.strictEqual(tsExpected.status, "WRONG_KILL");

        const rustCompile = C.evaluateKillAttribution({
          id: "r1-rs-compile",
          expectedInvariantId: "INV_1",
          observation: {
            id: "r1-rs-compile",
            exitCode: 1,
            output: "error[E0308]: invariantId=INV_1",
          },
        });
        assert.isFalse(rustCompile.killed);
        assert.strictEqual(rustCompile.status, "WRONG_KILL");

        const expectedKeyBoundary = C.evaluateKillAttribution({
          id: "r1-boundary",
          expectedInvariantId: "INV_1",
          observation: {
            id: "r1-boundary",
            exitCode: 1,
            output: "expectedInvariantId=INV_1 invariantId=INV_2",
          },
        });
        assert.isFalse(expectedKeyBoundary.killed);
        assert.strictEqual(expectedKeyBoundary.status, "MASKED_KILL");
        assert.sameMembers(
          [...expectedKeyBoundary.observedInvariantIds],
          ["INV_2"]
        );

        const setupOverCompile = C.evaluateKillAttribution({
          id: "r1-setup",
          expectedInvariantId: "INV_1",
          expectCompileError: true,
          observation: {
            id: "r1-setup",
            exitCode: 1,
            setupError: true,
            compileError: true,
            output: "error TS2322: invariantId=INV_1",
          },
        });
        assert.isFalse(setupOverCompile.killed);
        assert.strictEqual(setupOverCompile.status, "COMPILE_OR_SETUP_ERROR");

        const sharedSyntax = C.evaluateTargetedMutation({
          schemaVersion: C.TARGETED_MUTATION_SCHEMA_VERSION,
          sources: [
            {
              path: "src/s.ts",
              content:
                "export function f(x: number) { if (x < 10) return 1; return 0; }",
            },
          ],
          mutants: [
            {
              id: "m1",
              file: "src/s.ts",
              kind: "flipGuard",
              symbol: "f",
              expectCompileError: true,
              expectedInvariantId: "INV_1",
            },
            {
              id: "m2",
              file: "src/s.ts",
              kind: "replaceNumericLiteral",
              symbol: "f",
              from: 10,
              to: 11,
              expectCompileError: true,
              expectedInvariantId: "INV_2",
            },
          ],
          observations: [
            {
              id: "m1",
              exitCode: 1,
              compileError: true,
              output: "SyntaxError: invariantId=INV_1 invariantId=INV_2",
            },
            {
              id: "m2",
              exitCode: 1,
              compileError: true,
              output: "SyntaxError: invariantId=INV_1 invariantId=INV_2",
            },
          ],
        });
        assert.isFalse(sharedSyntax.accepted);
        assert.strictEqual(sharedSyntax.totals.killed, 0);
        assert.include(codesOf(sharedSyntax), "generic-shared-crash");

        const unrunVerdict = C.evaluateTargetedMutation({
          schemaVersion: C.TARGETED_MUTATION_SCHEMA_VERSION,
          sources: [
            {
              path: "src/u.ts",
              content: "export const f = () => 1;",
            },
          ],
          mutants: [
            {
              id: "m-unrun",
              file: "src/u.ts",
              kind: "mutateFnBody",
              symbol: "f",
              body: "0",
            },
          ],
          observations: [],
        });
        assert.isFalse(unrunVerdict.accepted);
        assert.strictEqual(unrunVerdict.totals.unrun, 1);
        assert.include(codesOf(unrunVerdict), "mutant-unrun");

        const dupSrcA = C.evaluateTargetedMutation({
          schemaVersion: C.TARGETED_MUTATION_SCHEMA_VERSION,
          sources: [
            { path: "src/dup.ts", content: "export const f = () => 1;" },
            { path: "src/dup.ts", content: "" },
          ],
          mutants: [
            {
              id: "m-dup-src",
              file: "src/dup.ts",
              kind: "mutateFnBody",
              symbol: "f",
              body: "0",
            },
          ],
          observations: [{ id: "m-dup-src", exitCode: 1, output: "failed" }],
        });
        const dupSrcB = C.evaluateTargetedMutation({
          schemaVersion: C.TARGETED_MUTATION_SCHEMA_VERSION,
          sources: [
            { path: "src/dup.ts", content: "" },
            { path: "src/dup.ts", content: "export const f = () => 1;" },
          ],
          mutants: [
            {
              id: "m-dup-src",
              file: "src/dup.ts",
              kind: "mutateFnBody",
              symbol: "f",
              body: "0",
            },
          ],
          observations: [{ id: "m-dup-src", exitCode: 1, output: "failed" }],
        });
        assert.isFalse(dupSrcA.accepted);
        assert.include(codesOf(dupSrcA), "duplicate-source-path");
        assert.deepStrictEqual(dupSrcA.violations, dupSrcB.violations);
        assert.strictEqual(dupSrcA.verdictDigest, dupSrcB.verdictDigest);

        const arrowInject = C.applyTargetedMutation({
          source: "export const f = () => 1;",
          entry: {
            id: "m-arrow-inj",
            file: "src/a.ts",
            kind: "mutateFnBody",
            symbol: "f",
            body: "0; const g=2",
          },
        });
        assert.isFalse(arrowInject.applied);
        assert.strictEqual(arrowInject.errorCode, "mutation-parse-error");

        const blockBreakout = C.applyTargetedMutation({
          source: "export function f() { return 1; }",
          entry: {
            id: "m-blk-break",
            file: "src/a.ts",
            kind: "mutateFnBody",
            symbol: "f",
            body: "return 0; } const g = 2; {",
          },
        });
        assert.isFalse(blockBreakout.applied);
        assert.strictEqual(blockBreakout.errorCode, "mutation-parse-error");

        const nestedJs = C.applyTargetedMutation({
          source:
            "export function f(a: number, b: number) { return () => a < b; }",
          entry: {
            id: "m-nested-js",
            file: "src/n.ts",
            kind: "flipGuard",
            symbol: "f",
          },
        });
        assert.isFalse(nestedJs.applied);
        assert.strictEqual(nestedJs.errorCode, "target-missing");

        const nestedRsClosure = C.applyTargetedMutation({
          source: "fn f() { let _x = || 2; }",
          entry: {
            id: "m-nested-rs",
            file: "src/n.rs",
            kind: "replaceNumericLiteral",
            symbol: "f",
            from: 2,
            to: 3,
          },
        });
        assert.isFalse(nestedRsClosure.applied);
        assert.strictEqual(nestedRsClosure.errorCode, "target-missing");

        const macroRs = C.applyTargetedMutation({
          source: "macro_rules! m { () => { fn f() {} } }",
          entry: {
            id: "m-macro-rs",
            file: "src/m.rs",
            kind: "mutateFnBody",
            symbol: "f",
            body: "()",
          },
        });
        assert.isFalse(macroRs.applied);
        assert.strictEqual(macroRs.errorCode, "target-missing");

        const computedMethod = C.applyTargetedMutation({
          source:
            'const key = "g"; class A { [key](a: number, b: number) { return a < b; } }',
          entry: {
            id: "m-computed",
            file: "src/c.ts",
            kind: "flipGuard",
            symbol: "A.key",
          },
        });
        assert.isFalse(computedMethod.applied);
        assert.strictEqual(computedMethod.errorCode, "target-missing");

        assertR2ScopingAndDeterminism();
      })
  );
};
