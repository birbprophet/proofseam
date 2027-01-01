import { assert } from "@effect/vitest";
import * as C from "@proofseam/core/contract";

import { codesOf } from "./fixtures.fake.ts";

export const assertR2ScopingAndDeterminism = (): void => {
  const jsPrec = C.applyTargetedMutation({
    source:
      "export function f(a: boolean, b: boolean, c: boolean) { return a && b && c; }",
    entry: {
      id: "m-prec",
      file: "src/p.ts",
      kind: "flipGuard",
      symbol: "f",
      occurrence: 0,
    },
  });
  assert.isTrue(jsPrec.applied, jsPrec.errorMessage);
  assert.include(jsPrec.mutatedSource ?? "", "(a || b) && c");

  const rsNeg = C.applyTargetedMutation({
    source: "fn f(a: bool, b: bool) { if !a && b {} }",
    entry: {
      id: "m-rs-neg",
      file: "src/p.rs",
      kind: "flipGuard",
      symbol: "f",
      mode: "negate",
    },
  });
  assert.isTrue(rsNeg.applied, rsNeg.errorMessage);
  assert.include(rsNeg.mutatedSource ?? "", "if !(!a && b)");

  const rsBadBody = C.applyTargetedMutation({
    source: "fn f() {}",
    entry: {
      id: "m-rs-badbody",
      file: "src/b.rs",
      kind: "mutateFnBody",
      symbol: "f",
      body: "let = ;",
    },
  });
  assert.isFalse(rsBadBody.applied);
  assert.strictEqual(rsBadBody.errorCode, "mutation-parse-error");

  const rsIfLet = C.applyTargetedMutation({
    source: "fn f(v: Option<u8>) { if let Some(x) = v {} }",
    entry: {
      id: "m-rs-iflet",
      file: "src/b.rs",
      kind: "flipGuard",
      symbol: "f",
    },
  });
  assert.isFalse(rsIfLet.applied);
  assert.strictEqual(rsIfLet.errorCode, "target-missing");

  const jsHexMiss = C.applyTargetedMutation({
    source: "export function f() { return 0x1f32; }",
    entry: {
      id: "m-js-hex-miss",
      file: "src/h.ts",
      kind: "replaceNumericLiteral",
      symbol: "f",
      from: 1,
      to: 2,
    },
  });
  assert.isFalse(jsHexMiss.applied);
  assert.strictEqual(jsHexMiss.errorCode, "target-missing");

  const jsHexHit = C.applyTargetedMutation({
    source: "export function f() { return 0x1f32; }",
    entry: {
      id: "m-js-hex-hit",
      file: "src/h.ts",
      kind: "replaceNumericLiteral",
      symbol: "f",
      from: 7986,
      to: 1,
    },
  });
  assert.isTrue(jsHexHit.applied, jsHexHit.errorMessage);
  assert.include(jsHexHit.mutatedSource ?? "", "return 1;");

  const rsHexHit = C.applyTargetedMutation({
    source: "fn f() -> u32 { 0xf32 }",
    entry: {
      id: "m-rs-hex-hit",
      file: "src/h.rs",
      kind: "replaceNumericLiteral",
      symbol: "f",
      from: 3890,
      to: 1,
    },
  });
  assert.isTrue(rsHexHit.applied, rsHexHit.errorMessage);
  assert.include(rsHexHit.mutatedSource ?? "", "{ 1 }");

  const jsMethodKey = C.applyTargetedMutation({
    source:
      "export function f() { const o = { 2() { return 1; } }; return o; }",
    entry: {
      id: "m-js-mkey",
      file: "src/k.ts",
      kind: "replaceNumericLiteral",
      symbol: "f",
      from: 2,
      to: 3,
    },
  });
  assert.isFalse(jsMethodKey.applied);
  assert.strictEqual(jsMethodKey.errorCode, "target-missing");

  const rsTuple = C.applyTargetedMutation({
    source: "fn f(t: (u8, u8, u8)) -> u8 { t.2 }",
    entry: {
      id: "m-rs-tuple",
      file: "src/t.rs",
      kind: "replaceNumericLiteral",
      symbol: "f",
      from: 2,
      to: 1,
    },
  });
  assert.isFalse(rsTuple.applied);
  assert.strictEqual(rsTuple.errorCode, "target-missing");

  const rsMatchNeg = C.applyTargetedMutation({
    source: "fn f(y: u8) -> i32 { match y { _ => -2 } }",
    entry: {
      id: "m-rs-match-neg",
      file: "src/t.rs",
      kind: "replaceNumericLiteral",
      symbol: "f",
      from: 2,
      to: 5,
    },
  });
  assert.isFalse(rsMatchNeg.applied);
  assert.strictEqual(rsMatchNeg.errorCode, "target-missing");

  const rsMatchNegHit = C.applyTargetedMutation({
    source: "fn f(y: u8) -> i32 { match y { _ => -2 } }",
    entry: {
      id: "m-rs-match-neg-hit",
      file: "src/t.rs",
      kind: "replaceNumericLiteral",
      symbol: "f",
      from: -2,
      to: -5,
    },
  });
  assert.isTrue(rsMatchNegHit.applied, rsMatchNegHit.errorMessage);
  assert.include(rsMatchNegHit.mutatedSource ?? "", "_ => -5");

  const rsSuffixMismatch = C.applyTargetedMutation({
    source: "fn f() -> u32 { 2u32 }",
    entry: {
      id: "m-rs-suffix",
      file: "src/t.rs",
      kind: "replaceNumericLiteral",
      symbol: "f",
      from: "2i64",
      to: "3i64",
    },
  });
  assert.isFalse(rsSuffixMismatch.applied);
  assert.strictEqual(rsSuffixMismatch.errorCode, "target-missing");

  const protoArr1 = C.evaluateTargetedMutationJson(
    '{"schemaVersion":"targeted-mutation/1","mutants":[{"__proto__":{}},{"constructor":{}}]}'
  );
  const protoArr2 = C.evaluateTargetedMutationJson(
    '{"schemaVersion":"targeted-mutation/1","mutants":[{"constructor":{}},{"__proto__":{}}]}'
  );
  assert.isFalse(protoArr1.accepted);
  assert.strictEqual(protoArr1.verdictDigest, protoArr2.verdictDigest);
  assert.include(protoArr1.violations[0]?.message ?? "", "__proto__");
  assert.include(protoArr1.violations[0]?.message ?? "", "constructor");

  const excess1 = C.evaluateTargetedMutationJson(
    '{"schemaVersion":"targeted-mutation/1","mutants":[],"z":1,"a":2}'
  );
  const excess2 = C.evaluateTargetedMutationJson(
    '{"schemaVersion":"targeted-mutation/1","mutants":[],"a":2,"z":1}'
  );
  assert.isFalse(excess1.accepted);
  assert.deepStrictEqual(excess1.violations, excess2.violations);
  assert.strictEqual(excess1.verdictDigest, excess2.verdictDigest);

  const dupMut1 = C.evaluateTargetedMutation({
    schemaVersion: C.TARGETED_MUTATION_SCHEMA_VERSION,
    sources: [
      { path: "src/a.ts", content: "export const f = () => 1;" },
      { path: "src/b.ts", content: "export const g = () => 2;" },
    ],
    mutants: [
      {
        id: "dup",
        file: "src/a.ts",
        kind: "mutateFnBody",
        symbol: "f",
        body: "0",
      },
      {
        id: "dup",
        file: "src/b.ts",
        kind: "mutateFnBody",
        symbol: "g",
        body: "0",
      },
    ],
    observations: [{ id: "dup", exitCode: 1, output: "failed" }],
  });
  const dupMut2 = C.evaluateTargetedMutation({
    schemaVersion: C.TARGETED_MUTATION_SCHEMA_VERSION,
    sources: [
      { path: "src/a.ts", content: "export const f = () => 1;" },
      { path: "src/b.ts", content: "export const g = () => 2;" },
    ],
    mutants: [
      {
        id: "dup",
        file: "src/b.ts",
        kind: "mutateFnBody",
        symbol: "g",
        body: "0",
      },
      {
        id: "dup",
        file: "src/a.ts",
        kind: "mutateFnBody",
        symbol: "f",
        body: "0",
      },
    ],
    observations: [{ id: "dup", exitCode: 1, output: "failed" }],
  });
  assert.isFalse(dupMut1.accepted);
  assert.include(codesOf(dupMut1), "duplicate-id");
  assert.deepStrictEqual(dupMut1.violations, dupMut2.violations);
  assert.strictEqual(dupMut1.verdictDigest, dupMut2.verdictDigest);

  const dupObs1 = C.evaluateTargetedMutation({
    schemaVersion: C.TARGETED_MUTATION_SCHEMA_VERSION,
    sources: [{ path: "src/a.ts", content: "export const f = () => 1;" }],
    mutants: [
      {
        id: "m1",
        file: "src/a.ts",
        kind: "mutateFnBody",
        symbol: "f",
        body: "0",
      },
    ],
    observations: [
      { id: "m1", exitCode: 0, output: "ok" },
      { id: "m1", exitCode: 1, output: "failed" },
    ],
  });
  const dupObs2 = C.evaluateTargetedMutation({
    schemaVersion: C.TARGETED_MUTATION_SCHEMA_VERSION,
    sources: [{ path: "src/a.ts", content: "export const f = () => 1;" }],
    mutants: [
      {
        id: "m1",
        file: "src/a.ts",
        kind: "mutateFnBody",
        symbol: "f",
        body: "0",
      },
    ],
    observations: [
      { id: "m1", exitCode: 1, output: "failed" },
      { id: "m1", exitCode: 0, output: "ok" },
    ],
  });
  assert.isFalse(dupObs1.accepted);
  assert.include(codesOf(dupObs1), "duplicate-observation");
  assert.deepStrictEqual(dupObs1.violations, dupObs2.violations);
  assert.strictEqual(dupObs1.verdictDigest, dupObs2.verdictDigest);

  const rsNestedGen = C.applyTargetedMutation({
    source: "fn f() -> Vec<Vec<u8>> { vec![] }",
    entry: {
      id: "m-rs-nested-gen",
      file: "src/g.rs",
      kind: "mutateFnBody",
      symbol: "f",
      body: "Vec::new()",
    },
  });
  assert.isTrue(rsNestedGen.applied, rsNestedGen.errorMessage);
  assert.include(rsNestedGen.mutatedSource ?? "", "{ Vec::new() }");

  const rsArrayRet = C.applyTargetedMutation({
    source: "fn f() -> [u8; 2] { [1, 2] }",
    entry: {
      id: "m-rs-arr-ret",
      file: "src/g.rs",
      kind: "mutateFnBody",
      symbol: "f",
      body: "[3, 4]",
    },
  });
  assert.isTrue(rsArrayRet.applied, rsArrayRet.errorMessage);
  assert.include(rsArrayRet.mutatedSource ?? "", "{ [3, 4] }");

  const rsTurbofish = C.applyTargetedMutation({
    source: "fn f(a: u8, b: u8) { let _t = foo::<Vec<u8>>(); if a < b {} }",
    entry: {
      id: "m-rs-turbo",
      file: "src/g.rs",
      kind: "flipGuard",
      symbol: "f",
    },
  });
  assert.isTrue(rsTurbofish.applied, rsTurbofish.errorMessage);
  assert.include(rsTurbofish.mutatedSource ?? "", "foo::<Vec<u8>>()");
  assert.include(rsTurbofish.mutatedSource ?? "", "if a >= b");
};
