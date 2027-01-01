import { assert, it } from "@effect/vitest";
import * as C from "@proofseam/core/contract";
import * as Effect from "effect/Effect";
import * as Str from "effect/String";

import { diffTrace } from "../../realize/trace-diff.ts";
import { codesOf } from "./fixtures.fake.ts";

export const registerR3Regressions = (): void => {
  it.effect(
    "enforces R3 Astra R2 regressions across metadata exclusion, crashes, scopes, Rust precedence/grammar, shared-crash digest, trace arrays, and async/generator probes",
    () =>
      Effect.sync(() => {
        const p11Nested = C.parseStructuredKillOutput(
          '{"expected":{"invariantId":"INV_1"},"actual":{"invariantId":"INV_2"}}'
        );
        assert.sameMembers([...p11Nested.invariantIds], ["INV_2"]);

        const p11Bracket = C.parseStructuredKillOutput(
          '{"expected":"[invariant:INV_1]","invariantId":"INV_2"}'
        );
        assert.sameMembers([...p11Bracket.invariantIds], ["INV_2"]);

        const p11Jsonl = C.parseStructuredKillOutput(
          'header\n{"expected":"[invariant:INV_1]","invariantId":"INV_2"}\n'
        );
        assert.sameMembers([...p11Jsonl.invariantIds], ["INV_2"]);

        for (const [id, output] of [
          ["r3-agg", "AggregateError: invariantId=INV_1"],
          ["r3-fatal", "fatal error: invariantId=INV_1"],
          [
            "r3-delim",
            "error: mismatched closing delimiter\n  | invariantId=INV_1",
          ],
          ["r3-mod", "ERR_MODULE_NOT_FOUND invariantId=INV_1"],
          ["r3-panic", "Panic: invariantId=INV_1"],
        ] as const) {
          const res = C.evaluateKillAttribution({
            id,
            expectedInvariantId: "INV_1",
            observation: { id, exitCode: 1, output },
          });
          assert.isFalse(res.killed, `${id} should not be killed`);
          assert.strictEqual(res.status, "WRONG_KILL");
        }
        const delimParsed = C.parseStructuredKillOutput(
          "error: mismatched closing delimiter\n  | invariantId=INV_1"
        );
        assert.isTrue(delimParsed.genericCrash);
        assert.sameMembers([...delimParsed.invariantIds], []);

        const p13Ref = [{ tick: 0, state: { x: 1 } }];
        const p13Port = [
          {
            tick: 0,
            state: {
              x: {
                expected: { invariantId: "INV_1" },
                actual: { invariantId: "INV_2" },
              },
            },
          },
        ];
        const p13OptsBase = {
          seamId: "pool",
          reference: { entrypoint: "ref", digest: C.sha256Digest("ref") },
          port: { entrypoint: "port", digest: C.sha256Digest("port") },
        };
        const p13Wrong = diffTrace(p13Ref, p13Ref, {
          ...p13OptsBase,
          negativeControl: {
            reference: p13Ref,
            port: p13Port,
            expectedInvariantId: "INV_1",
          },
        });
        assert.strictEqual(p13Wrong.verdict, "VACUOUS_CHECK");

        const p13Right = diffTrace(p13Ref, p13Ref, {
          ...p13OptsBase,
          negativeControl: {
            reference: p13Ref,
            port: p13Port,
            expectedInvariantId: "INV_2",
          },
        });
        assert.strictEqual(p13Right.verdict, "equivalent");

        const p14Flip = C.applyTargetedMutation({
          source: "const f=()=>()=>a<b",
          entry: {
            id: "r3-p14-flip",
            file: "src/a.ts",
            kind: "flipGuard",
            symbol: "f",
          },
        });
        assert.isFalse(p14Flip.applied);
        assert.strictEqual(p14Flip.errorCode, "target-missing");

        const p14Lit = C.applyTargetedMutation({
          source: "const f=()=>()=>2",
          entry: {
            id: "r3-p14-lit",
            file: "src/a.ts",
            kind: "replaceNumericLiteral",
            symbol: "f",
            from: 2,
            to: 3,
          },
        });
        assert.isFalse(p14Lit.applied);
        assert.strictEqual(p14Lit.errorCode, "target-missing");

        for (const [id, source, entry] of [
          [
            "r3-p15-assert",
            "fn f(){assert!(a < b);}",
            {
              id: "r3-p15-assert",
              file: "src/m.rs",
              kind: "flipGuard" as const,
              symbol: "f",
            },
          ],
          [
            "r3-p15-println",
            'fn f(){println!("{}",2);}',
            {
              id: "r3-p15-println",
              file: "src/m.rs",
              kind: "replaceNumericLiteral" as const,
              symbol: "f",
              from: 2,
              to: 3,
            },
          ],
          [
            "r3-p15-mod",
            "fn f(){mod n {const X:i32=2;}}",
            {
              id: "r3-p15-mod",
              file: "src/m.rs",
              kind: "replaceNumericLiteral" as const,
              symbol: "f",
              from: 2,
              to: 3,
            },
          ],
          [
            "r3-p15-impl",
            "fn f(){impl A {const X:i32=2;}}",
            {
              id: "r3-p15-impl",
              file: "src/m.rs",
              kind: "replaceNumericLiteral" as const,
              symbol: "f",
              from: 2,
              to: 3,
            },
          ],
        ] as const) {
          const r = C.applyTargetedMutation({ source, entry });
          assert.isFalse(r.applied, `${id} should not mutate`);
          assert.strictEqual(r.errorCode, "target-missing");
        }

        const p16Occ0 = C.applyTargetedMutation({
          source: "fn f(){if a && b && c {}}",
          entry: {
            id: "r3-p16-0",
            file: "src/p.rs",
            kind: "flipGuard",
            symbol: "f",
            occurrence: 0,
          },
        });
        assert.isTrue(p16Occ0.applied, p16Occ0.errorMessage);
        assert.strictEqual(
          p16Occ0.mutatedSource,
          "fn f(){if (a || b) && c {}}"
        );

        const p16Occ1 = C.applyTargetedMutation({
          source: "fn f(){if a && b && c {}}",
          entry: {
            id: "r3-p16-1",
            file: "src/p.rs",
            kind: "flipGuard",
            symbol: "f",
            occurrence: 1,
          },
        });
        assert.isTrue(p16Occ1.applied, p16Occ1.errorMessage);
        assert.strictEqual(p16Occ1.mutatedSource, "fn f(){if a && b || c {}}");

        for (const badBody of [
          "1 2",
          "let x = 1",
          "if {}",
          "while {}",
          "match {}",
          "x y",
          "true false",
        ]) {
          const r = C.applyTargetedMutation({
            source: "fn f(){}",
            entry: {
              id: "r3-p17-bad",
              file: "src/b.rs",
              kind: "mutateFnBody",
              symbol: "f",
              body: badBody,
            },
          });
          assert.isFalse(r.applied, `expected reject for: ${badBody}`);
          assert.strictEqual(r.errorCode, "mutation-parse-error");
        }

        for (const goodBody of [
          "return 0;",
          "0",
          "true",
          "false",
          "let x = 1; x",
          "vec![]",
          "[1, 2]",
          "if a { 1 } else { 2 }",
        ]) {
          const r = C.applyTargetedMutation({
            source: "fn f(){}",
            entry: {
              id: "r3-p17-good",
              file: "src/b.rs",
              kind: "mutateFnBody",
              symbol: "f",
              body: goodBody,
            },
          });
          assert.isTrue(
            r.applied,
            `expected accept for: ${goodBody}: ${r.errorMessage ?? ""}`
          );
        }

        const p21Same = C.evaluateTargetedMutation({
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
              expectedInvariantId: "INV_1",
            },
            {
              id: "m2",
              file: "src/s.ts",
              kind: "replaceNumericLiteral",
              symbol: "f",
              from: 10,
              to: 11,
              expectedInvariantId: "INV_2",
            },
          ],
          observations: [
            {
              id: "m1",
              exitCode: 1,
              output: "invariantId=INV_1 invariantId=INV_2",
            },
            {
              id: "m2",
              exitCode: 1,
              output: "invariantId=INV_1 invariantId=INV_2",
            },
          ],
        });
        assert.isFalse(p21Same.accepted);
        assert.include(codesOf(p21Same), "generic-shared-crash");

        const prefix200 = Str.repeat(200)("x");
        const p21Distinct = C.evaluateTargetedMutation({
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
              expectedInvariantId: "INV_1",
            },
            {
              id: "m2",
              file: "src/s.ts",
              kind: "replaceNumericLiteral",
              symbol: "f",
              from: 10,
              to: 11,
              expectedInvariantId: "INV_2",
            },
          ],
          observations: [
            {
              id: "m1",
              exitCode: 1,
              output: `${prefix200}\ninvariantId=INV_1`,
            },
            {
              id: "m2",
              exitCode: 1,
              output: `${prefix200}\ninvariantId=INV_2`,
            },
          ],
        });
        assert.isTrue(p21Distinct.accepted);
        assert.notInclude(codesOf(p21Distinct), "generic-shared-crash");

        const p22Ref = [{ tick: 0, state: { a: null } }];
        const p22Port = [{ tick: 0, state: { a: [{ invariantId: "INV_1" }] } }];
        const p22Res = diffTrace(p22Ref, p22Ref, {
          ...p13OptsBase,
          negativeControl: {
            reference: p22Ref,
            port: p22Port,
            expectedInvariantId: "INV_1",
          },
        });
        assert.strictEqual(p22Res.verdict, "equivalent");

        const p22MissingRes = diffTrace(
          [{ tick: 0, state: {} }],
          [{ tick: 0, state: {} }],
          {
            ...p13OptsBase,
            negativeControl: {
              reference: [{ tick: 0, state: {} }],
              port: p22Port,
              expectedInvariantId: "INV_1",
            },
          }
        );
        assert.strictEqual(p22MissingRes.verdict, "equivalent");

        const p23Async = C.applyTargetedMutation({
          source: "async function f(){}",
          entry: {
            id: "r3-p23-async",
            file: "src/a.ts",
            kind: "mutateFnBody",
            symbol: "f",
            body: "return await g();",
          },
        });
        assert.isTrue(p23Async.applied, p23Async.errorMessage);
        assert.include(p23Async.mutatedSource ?? "", "return await g();");

        const p23Gen = C.applyTargetedMutation({
          source: "function* f(){}",
          entry: {
            id: "r3-p23-gen",
            file: "src/g.ts",
            kind: "mutateFnBody",
            symbol: "f",
            body: "yield 2;",
          },
        });
        assert.isTrue(p23Gen.applied, p23Gen.errorMessage);
        assert.include(p23Gen.mutatedSource ?? "", "yield 2;");
      })
  );
};
