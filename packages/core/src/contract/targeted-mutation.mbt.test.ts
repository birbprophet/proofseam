import { assert, describe, it } from "@effect/vitest";
import { checkTape, exhaustive } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { withControl } from "../realize/trace-negative-control.ts";

const codesOf = (v: C.TargetedMutationVerdict) =>
  Arr.dedupe(Arr.map(v.violations, (f) => f.code));

const TS_POOL = `
export const CAP = 100;
export function checkCap(amount: number, cap: number): boolean {
  const label = "10";
  const big = 100;
  const note = amount + 10;
  if (amount < cap) {
    return label.length > 0 && big >= note;
  }
  return false;
}
export const feeBps = (x: number): number => x * 10;
export class Vault {
  public allow(balance: number, limit: number): boolean {
    return balance <= limit;
  }
}
`;

const RS_POOL = `
pub const CAP: u64 = 100;
pub fn check_cap(amount: u64, limit: u64) -> bool {
    let _msg = "10 < 20";
    let _raw = r#"10 <= 100"#;
    let _big = 100u64;
    let _base = 10u64;
    let _v: Vec<u64> = Vec::<u64>::new();
    if amount < limit && _v.is_empty() {
        return true;
    }
    false
}
pub struct Pool;
impl Pool {
    pub fn ready(open: bool) -> bool {
        if open {
            return true;
        }
        false
    }
}
`;

describe("targeted-mutation MBT", () => {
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

  it.effect(
    "enforces distinct-kill attribution with exact matching, MASKED_KILL, WRONG_KILL, and generic-shared-crash",
    () =>
      Effect.sync(() => {
        const parsed = C.parseStructuredKillOutput(
          '{"invariantId":"INV_1","errorCode":"ERR_CAP"}\n[invariant:INV_2] errorCode=ERR_FLOOR\n'
        );
        assert.sameMembers([...parsed.invariantIds], ["INV_1", "INV_2"]);
        assert.sameMembers([...parsed.errorCodes], ["ERR_CAP", "ERR_FLOOR"]);
        assert.isFalse(parsed.genericCrash);

        const killed = C.evaluateKillAttribution({
          id: "m1",
          expectedInvariantId: "INV_1",
          expectedErrorCode: "ERR_CAP",
          observation: {
            id: "m1",
            exitCode: 1,
            output: '{"invariantId":"INV_1","errorCode":"ERR_CAP"}',
          },
        });
        assert.strictEqual(killed.status, "KILLED");
        assert.isTrue(killed.killed);

        const prefixTrap = C.evaluateKillAttribution({
          id: "m1",
          expectedInvariantId: "INV_1",
          observation: {
            id: "m1",
            exitCode: 1,
            output: "invariantId=INV_10",
          },
        });
        assert.strictEqual(prefixTrap.status, "MASKED_KILL");
        assert.isFalse(prefixTrap.killed);

        const survived = C.evaluateKillAttribution({
          id: "m1",
          expectedInvariantId: "INV_1",
          observation: {
            id: "m1",
            exitCode: 0,
            output: "invariantId=INV_1",
          },
        });
        assert.strictEqual(survived.status, "SURVIVED");
        assert.isFalse(survived.killed);

        const wrongCrash = C.evaluateKillAttribution({
          id: "m1",
          expectedInvariantId: "INV_1",
          observation: {
            id: "m1",
            exitCode: 1,
            output: "SyntaxError: Unexpected token }",
          },
        });
        assert.strictEqual(wrongCrash.status, "WRONG_KILL");
        assert.isFalse(wrongCrash.killed);

        const compileErr = C.evaluateKillAttribution({
          id: "m1",
          expectedInvariantId: "INV_1",
          observation: {
            id: "m1",
            exitCode: 1,
            compileError: true,
            output: "invariantId=INV_1",
          },
        });
        assert.strictEqual(compileErr.status, "COMPILE_OR_SETUP_ERROR");
        assert.isFalse(compileErr.killed);

        const timedOut = C.evaluateKillAttribution({
          id: "m1",
          expectedInvariantId: "INV_1",
          observation: {
            id: "m1",
            exitCode: 137,
            timedOut: true,
            output: "invariantId=INV_1",
          },
        });
        assert.strictEqual(timedOut.status, "TIMED_OUT");
        assert.isFalse(timedOut.killed);

        const legacyKill = C.evaluateKillAttribution({
          id: "m-legacy",
          observation: { id: "m-legacy", exitCode: 1, output: "failed" },
        });
        assert.strictEqual(legacyKill.status, "KILLED");
        assert.isTrue(legacyKill.killed);

        const sharedCrashVerdict = C.evaluateTargetedMutation({
          schemaVersion: C.TARGETED_MUTATION_SCHEMA_VERSION,
          sources: [
            {
              path: "src/a.ts",
              content:
                "export function f(x: number) { if (x < 10) return 1; return 0; }",
            },
          ],
          mutants: [
            {
              id: "m-a",
              file: "src/a.ts",
              kind: "flipGuard",
              symbol: "f",
              expectedInvariantId: "INV_A",
            },
            {
              id: "m-b",
              file: "src/a.ts",
              kind: "replaceNumericLiteral",
              symbol: "f",
              from: 10,
              to: 20,
              expectedInvariantId: "INV_B",
            },
          ],
          observations: [
            {
              id: "m-a",
              exitCode: 1,
              output: "ReferenceError: boom is not defined",
            },
            {
              id: "m-b",
              exitCode: 1,
              output: "ReferenceError: boom is not defined",
            },
          ],
        });
        assert.isFalse(sharedCrashVerdict.accepted);
        assert.include(codesOf(sharedCrashVerdict), "wrong-kill");
        assert.include(codesOf(sharedCrashVerdict), "generic-shared-crash");
        assert.strictEqual(sharedCrashVerdict.totals.killed, 0);
        assert.strictEqual(sharedCrashVerdict.totals.wrongKills, 2);
      })
  );

  it.effect(
    "preserves order invariance, rejects prototype pollution, excess keys, duplicate IDs, and malformed attribution",
    () =>
      Effect.gen(function* () {
        const baseMutants: ReadonlyArray<C.TargetedMutationEntry> = [
          {
            id: "m-alpha",
            file: "src/pool.ts",
            kind: "replaceNumericLiteral",
            symbol: "checkCap",
            from: 10,
            to: 11,
            expectedInvariantId: "INV_NUM",
          },
          {
            id: "m-beta",
            file: "src/pool.ts",
            kind: "flipGuard",
            symbol: "Vault.allow",
            expectedErrorCode: "ERR_ALLOW",
          },
        ];
        const baseObs: ReadonlyArray<C.MutationKillObservation> = [
          { id: "m-alpha", exitCode: 1, output: "invariantId=INV_NUM" },
          { id: "m-beta", exitCode: 1, output: "errorCode=ERR_ALLOW" },
        ];
        const baseInput: C.TargetedMutationInput = {
          schemaVersion: C.TARGETED_MUTATION_SCHEMA_VERSION,
          sources: [{ path: "src/pool.ts", content: TS_POOL }],
          mutants: baseMutants,
          observations: baseObs,
        };
        const baseVerdict = C.evaluateTargetedMutation(baseInput);
        assert.isTrue(
          baseVerdict.accepted,
          JSON.stringify(baseVerdict.violations)
        );
        assert.strictEqual(baseVerdict.totals.killed, 2);

        const tapeVerdict = yield* checkTape({
          seed: 0x0561_0001,
          runs: 30,
          gen: (t) => ({
            revMutants: t.int(0, 1) === 1,
            revObs: t.int(0, 1) === 1,
          }),
          prop: ({ revMutants, revObs }) =>
            Effect.sync(() => {
              const perm = C.evaluateTargetedMutation({
                ...baseInput,
                mutants: revMutants ? Arr.reverse(baseMutants) : baseMutants,
                observations: revObs ? Arr.reverse(baseObs) : baseObs,
              });
              assert.deepStrictEqual(perm, baseVerdict);
              assert.strictEqual(perm.verdictDigest, baseVerdict.verdictDigest);
            }),
        });
        assert.strictEqual(
          tapeVerdict._tag,
          "Passed",
          JSON.stringify(tapeVerdict)
        );

        const p1 = C.evaluateTargetedMutationJson(
          '{"prototype":{},"constructor":{},"__proto__":{},"schemaVersion":"targeted-mutation/1","mutants":[]}'
        );
        const p2 = C.evaluateTargetedMutationJson(
          '{"__proto__":{},"prototype":{},"constructor":{},"schemaVersion":"targeted-mutation/1","mutants":[]}'
        );
        assert.isFalse(p1.accepted);
        assert.sameMembers([...codesOf(p1)], ["prototype-pollution"]);
        assert.strictEqual(p1.verdictDigest, p2.verdictDigest);
        assert.include(p1.violations[0]?.message ?? "", "__proto__");

        const excess = C.evaluateTargetedMutationJson(
          JSON.stringify({ ...baseInput, extraField: true })
        );
        assert.isFalse(excess.accepted);
        assert.sameMembers([...codesOf(excess)], ["invalid-input"]);

        const blankInv = C.evaluateTargetedMutationJson(
          JSON.stringify({
            schemaVersion: C.TARGETED_MUTATION_SCHEMA_VERSION,
            sources: [{ path: "src/pool.ts", content: TS_POOL }],
            mutants: [
              {
                id: "m-bad-inv",
                file: "src/pool.ts",
                kind: "mutateFnBody",
                symbol: "feeBps",
                body: "0",
                expectedInvariantId: "   ",
              },
            ],
          })
        );
        assert.isFalse(blankInv.accepted);
        assert.sameMembers([...codesOf(blankInv)], ["invalid-input"]);

        const first = Arr.getUnsafe(baseMutants, 0);
        const dupIds = C.evaluateTargetedMutation({
          ...baseInput,
          mutants: [first, first],
        });
        assert.isFalse(dupIds.accepted);
        assert.include(codesOf(dupIds), "duplicate-id");

        const empty = C.evaluateTargetedMutation({
          schemaVersion: C.TARGETED_MUTATION_SCHEMA_VERSION,
          mutants: [],
        });
        assert.isFalse(empty.accepted);
        assert.include(codesOf(empty), "empty-mutants");
      }),
    30_000
  );

  it.effect(
    "wires optional expectedInvariantId and expectedErrorCode into PlantedFault and trace negative controls",
    () =>
      Effect.sync(() => {
        const baseSpec: C.FaultStrengthSpecsManifest = {
          mbt: {
            "test/a.mbt.test.ts": {
              covers: ["src/a.ts"],
              breaks: [
                {
                  file: "src/a.ts",
                  find: "amount <= cap",
                  replace: "amount < cap",
                  expectedInvariantId: "INV_CAP",
                },
              ],
            },
          },
        };
        const weakenedSpec: C.FaultStrengthSpecsManifest = {
          mbt: {
            "test/a.mbt.test.ts": {
              covers: ["src/a.ts"],
              breaks: [
                {
                  file: "src/a.ts",
                  find: "amount <= cap",
                  replace: "amount < cap",
                },
              ],
            },
          },
        };
        const diff = C.evaluateFaultStrengthDiff({
          schemaVersion: C.FAULT_STRENGTH_DIFF_SCHEMA_VERSION,
          baseSpecs: baseSpec,
          headSpecs: weakenedSpec,
        });
        assert.isFalse(diff.accepted);
        assert.include(
          Arr.map(diff.findings, (f) => f.code),
          "fault-weakened"
        );

        const badFault = S.decodeResult(C.PlantedFault)({
          file: "src/a.ts",
          find: "a < b",
          replace: "a >= b",
          expectedInvariantId: "bad id with spaces",
        });
        assert.isTrue(Result.isFailure(badFault));

        const mkReceipt = (
          verdict: "equivalent" | "diverged",
          message: string
        ): C.TraceDiffReceipt =>
          C.sealTraceDiffReceipt({
            schemaVersion: C.TRACE_DIFF_SCHEMA_VERSION,
            seamId: "pool",
            referenceEntrypoint: "ref",
            referenceDigest: C.sha256Digest("ref"),
            portEntrypoint: "port",
            portDigest: C.sha256Digest("port"),
            ticksChecked: 1,
            expectedMinTicks: 1,
            verdict,
            firstDivergence:
              verdict === "diverged"
                ? {
                    tick: 0,
                    phase: "state",
                    fieldPath: "balance",
                    minimalPrefixLength: 1,
                    message,
                  }
                : null,
            minimalPrefix: [],
            tolerance: { mode: "exact" },
          });

        const baseOpts = {
          seamId: "pool",
          reference: { entrypoint: "ref", digest: C.sha256Digest("ref") },
          port: { entrypoint: "port", digest: C.sha256Digest("port") },
        };
        const primary = {
          receipt: mkReceipt("equivalent", "ok"),
          vector: null,
        };
        let diffCalls = 0;
        const diffStub = (
          _r: ReadonlyArray<unknown>,
          p: ReadonlyArray<unknown>
        ) => {
          diffCalls += 1;
          return {
            receipt: mkReceipt(
              "diverged",
              typeof p[0] === "string" ? p[0] : ""
            ),
            vector: null,
          };
        };

        const legacyOk = withControl(
          primary,
          { ...baseOpts, negativeControl: { portSteps: ["anything"] } },
          [],
          diffStub
        );
        assert.strictEqual(legacyOk.receipt.verdict, "equivalent");

        const matched = withControl(
          primary,
          {
            ...baseOpts,
            negativeControl: {
              portSteps: ["invariantId=INV_POOL errorCode=ERR_SOLVENT"],
              expectedInvariantId: "INV_POOL",
              expectedErrorCode: "ERR_SOLVENT",
            },
          },
          [],
          diffStub
        );
        assert.strictEqual(matched.receipt.verdict, "equivalent");

        const masked = withControl(
          primary,
          {
            ...baseOpts,
            negativeControl: {
              portSteps: ["invariantId=INV_OTHER errorCode=ERR_SOLVENT"],
              expectedInvariantId: "INV_POOL",
              expectedErrorCode: "ERR_SOLVENT",
            },
          },
          [],
          diffStub
        );
        assert.strictEqual(masked.receipt.verdict, "VACUOUS_CHECK");

        diffCalls = 0;
        const badAttr = withControl(
          primary,
          {
            ...baseOpts,
            negativeControl: {
              portSteps: ["invariantId=INV_POOL"],
              expectedInvariantId: "   ",
            },
          },
          [],
          diffStub
        );
        assert.strictEqual(badAttr.receipt.verdict, "VACUOUS_CHECK");
        assert.strictEqual(diffCalls, 0);

        const strCheck = Str.trim("ok");
        assert.strictEqual(strCheck, "ok");
      })
  );
});
