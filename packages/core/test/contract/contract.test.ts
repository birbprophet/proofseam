import { Buffer } from "node:buffer";
import { createHash } from "node:crypto";

import { assert, describe, it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as Arbitrary from "effect/Arbitrary";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

const intIn = (min: number, max: number) =>
  Arbitrary.schema(S.Int.check(S.isBetween({ minimum: min, maximum: max })));

const flipFirstHex = (tag: string): string => {
  const prefix = "hmac-sha256:";
  const body = Str.slice(prefix.length)(tag);
  const first = body[0] === "0" ? "1" : "0";
  return `${prefix}${first}${Str.slice(1)(body)}`;
};

const legacyDigest = (
  r: C.VerificationReceipt,
  p: C.ReceiptProvenance
): string =>
  `sha256:${createHash("sha256")
    .update(
      JSON.stringify([
        "proofseam:verification-receipt/1",
        r.moduleName,
        r.specHash,
        r.backend,
        r.toolchain,
        r.tcbLoc,
        r.deBruijnBudgetLoc,
        r.theoremCount,
        Arr.map(r.claims, (c) => [c.name, c.status, c.evidence]),
        [
          "provenance",
          p.gitSha,
          p.gitDirty,
          p.cliFlags,
          p.unitDigest,
          p.toolBinaryDigests.lean === undefined
            ? []
            : [["lean", p.toolBinaryDigests.lean]],
        ],
      ])
    )
    .digest("hex")}`;

const failureOf = <A, E>(r: Result.Result<A, E>): E | undefined =>
  Result.isFailure(r) ? r.failure : undefined;

const signBoth = (
  receipt: C.VerificationReceipt,
  secret: string | Uint8Array
) => {
  const direct = C.signReceiptHmac(receipt, secret);
  assert.deepStrictEqual(C.signReceiptHmac(secret)(receipt), direct);
  return direct;
};

const verifyBoth = (receipt: unknown, secret: string | Uint8Array) => {
  const direct = C.verifyReceiptHmac(receipt, secret);
  assert.deepStrictEqual(C.verifyReceiptHmac(secret)(receipt), direct);
  return direct;
};

describe("@proofseam/core/contract CEGIS trajectory/1 MBT", () => {
  it.prop(
    "enforces SeamIrModule, decimals, --compare, CEGIS, and trajectory/1",
    [intIn(2, 20), intIn(1, 20), intIn(0, 10)],
    ([initial, total, killed]) => {
      const clampedKilled = Math.min(killed, total);
      const vac = {
        candidateId: S.decodeSync(C.CandidateId)(`c${String(initial)}`),
        preAndPostSat: true,
        preAndNotPostSat: true,
        mutantsTotal: total,
        mutantsKilled: clampedKilled,
      };
      assert.isTrue(S.is(C.VacuityReport)(vac));
      assert.isFalse(
        S.is(C.VacuityReport)({ ...vac, mutantsKilled: total + 1 })
      );
      const tr = JSON.stringify({
        schemaVersion: "trajectory/1",
        trajectoryId: `t${String(initial)}`,
        runId: "r1",
        moduleName: "A",
        promptHash: "h",
        initialCandidates: initial,
        rounds: [
          {
            round: 1,
            probeId: "p1",
            chosenOutcomeJson: "0",
            candidatesBefore: initial,
            candidatesAfter: 1,
            compilerDiagnostics: [],
          },
        ],
        outcome: "sealed",
        sealedSpecHash: "s1",
        vacuousFiltered: 0,
        tcbLoc: 640,
        recordedAtIso: "2026-12-10T05:00:00Z",
      });
      const decodeTr = (raw: string) =>
        Result.isSuccess(
          S.decodeResult(S.fromJsonString(C.CegisTrajectoryRecord))(raw)
        );
      assert.isTrue(decodeTr(tr));
      assert.isFalse(
        decodeTr(
          Str.replace("2026-12-10T05:00:00Z", "2026-02-30T00:00:00Z")(tr)
        )
      );
      assert.isFalse(decodeTr(Str.replace('"s1"', "null")(tr)));
      assert.isFalse(
        decodeTr(Str.replace('"candidatesAfter":1', '"candidatesAfter":2')(tr))
      );
    }
  );
});

describe("VerificationReceipt provenance and HMAC MBT", () => {
  it.effect(
    "binds vcSetDigest and solverVersion, fails closed on HMAC verification, and preserves legacy digests",
    () =>
      Effect.gen(function* () {
        const verdict = yield* checkTape({
          seed: 0x484d_4143,
          runs: 120,
          gen: (t) => {
            const n = t.int(1, 50_000);
            const m = t.int(50_001, 100_000);
            const gitSha = Str.slice(7)(C.sha256Digest(`git-${String(n)}`));
            const unitDigest = C.sha256Digest(`unit-${String(n)}`);
            const leanDigest = C.sha256Digest(`lean-${String(n)}`);
            const vcSetDigest = C.sha256Digest(`vc-${String(n)}`);
            const otherVcSetDigest = C.sha256Digest(`vc-${String(m)}`);
            const solverVersion = `solver-${String(n)}.0`;
            const otherSolverVersion = `solver-${String(m)}.0`;
            const secret = `ext-secret-${String(n)}`;
            const otherSecret = `ext-secret-${String(m)}`;
            const legacyProv: C.ReceiptProvenance = {
              gitSha,
              gitDirty: t.int(0, 1) === 1,
              cliFlags: ["--verify", `--run=${String(n)}`],
              unitDigest,
              toolBinaryDigests: t.int(0, 1) === 0 ? {} : { lean: leanDigest },
            };
            const fullProv: C.ReceiptProvenance = {
              ...legacyProv,
              vcSetDigest,
              solverVersion,
            };
            const base: C.VerificationReceipt = {
              moduleName: `Mod${String(n)}`,
              specHash: C.sha256Digest(`spec-${String(n)}`),
              backend: t.int(0, 1) === 0 ? "lean4" : "independent-kernel",
              toolchain: `tc-${String(n)}`,
              tcbLoc: t.int(1, 500),
              deBruijnBudgetLoc: 2_200,
              theoremCount: 1,
              claims: [
                {
                  name: `thm_${String(n)}`,
                  status: "proven",
                  evidence: `ev-${String(n)}`,
                },
              ],
              provenance: legacyProv,
            };
            return {
              base,
              legacyProv,
              fullProv,
              vcSetDigest,
              otherVcSetDigest,
              solverVersion,
              otherSolverVersion,
              secret,
              otherSecret,
            };
          },
          prop: ({
            base,
            legacyProv,
            fullProv,
            vcSetDigest,
            otherVcSetDigest,
            solverVersion,
            otherSolverVersion,
            secret,
            otherSecret,
          }) =>
            Effect.sync(() => {
              assert.isTrue(S.is(C.VerificationReceipt)(base));
              assert.strictEqual(
                C.receiptDigest(base),
                legacyDigest(base, legacyProv)
              );

              const full: C.VerificationReceipt = {
                ...base,
                provenance: fullProv,
              };
              const digestFull = C.receiptDigest(full);
              assert.isTrue(S.is(C.VerificationReceipt)(full));
              assert.notStrictEqual(digestFull, C.receiptDigest(base));
              assert.notStrictEqual(
                C.receiptDigest({
                  ...base,
                  provenance: { ...fullProv, vcSetDigest: otherVcSetDigest },
                }),
                digestFull
              );
              assert.notStrictEqual(
                C.receiptDigest({
                  ...base,
                  provenance: {
                    ...fullProv,
                    solverVersion: otherSolverVersion,
                  },
                }),
                digestFull
              );
              assert.notStrictEqual(
                C.receiptDigest({
                  ...base,
                  provenance: { ...legacyProv, vcSetDigest },
                }),
                C.receiptDigest({
                  ...base,
                  provenance: { ...legacyProv, solverVersion: vcSetDigest },
                })
              );
              assert.notStrictEqual(
                C.receiptDigest({
                  ...base,
                  provenance: { ...legacyProv, vcSetDigest },
                }),
                C.receiptDigest(base)
              );
              assert.notStrictEqual(
                C.receiptDigest({
                  ...base,
                  provenance: { ...legacyProv, solverVersion },
                }),
                C.receiptDigest(base)
              );
              assert.isFalse(
                S.is(C.ReceiptProvenance)({
                  ...legacyProv,
                  vcSetDigest: "not-a-digest",
                })
              );
              assert.isFalse(
                S.is(C.ReceiptProvenance)({
                  ...legacyProv,
                  solverVersion: "",
                })
              );

              const signedRes = signBoth(full, secret);
              assert.isTrue(Result.isSuccess(signedRes));
              if (Result.isFailure(signedRes)) return;
              const signed = signedRes.success;
              assert.isDefined(signed.hmacSha256);
              assert.isTrue(S.is(C.HmacSha256Tag)(signed.hmacSha256));
              assert.strictEqual(C.receiptDigest(signed), digestFull);

              const resigned = signBoth(signed, secret);
              assert.isTrue(Result.isSuccess(resigned));
              if (Result.isSuccess(resigned))
                assert.strictEqual(
                  resigned.success.hmacSha256,
                  signed.hmacSha256
                );

              assert.isTrue(Result.isSuccess(verifyBoth(signed, secret)));
              assert.isTrue(
                Result.isSuccess(
                  verifyBoth(signed, Buffer.from(secret, "utf8"))
                )
              );
              assert.strictEqual(
                failureOf(verifyBoth(full, secret)),
                "missing-hmac"
              );
              assert.strictEqual(
                failureOf(verifyBoth(signed, otherSecret)),
                "hmac-mismatch"
              );
              assert.strictEqual(
                failureOf(
                  verifyBoth(
                    {
                      ...signed,
                      hmacSha256: flipFirstHex(signed.hmacSha256 ?? ""),
                    },
                    secret
                  )
                ),
                "hmac-mismatch"
              );
              assert.strictEqual(
                failureOf(
                  verifyBoth(
                    {
                      ...signed,
                      provenance: {
                        ...fullProv,
                        vcSetDigest: otherVcSetDigest,
                      },
                    },
                    secret
                  )
                ),
                "hmac-mismatch"
              );
              assert.strictEqual(
                failureOf(
                  verifyBoth(
                    {
                      ...signed,
                      provenance: {
                        ...fullProv,
                        solverVersion: otherSolverVersion,
                      },
                    },
                    secret
                  )
                ),
                "hmac-mismatch"
              );
              for (const altered of [
                { ...signed, specHash: otherVcSetDigest },
                { ...signed, tcbLoc: signed.tcbLoc + 1 },
                {
                  ...signed,
                  claims: Arr.map(signed.claims, (c) => ({
                    ...c,
                    status: "assumed",
                  })),
                },
              ])
                assert.strictEqual(
                  failureOf(verifyBoth(altered, secret)),
                  "hmac-mismatch"
                );
              for (const key of [
                "",
                "   ",
                "\0",
                `${secret}\ud800`,
                new Uint8Array(0),
                new Uint8Array(32),
              ]) {
                assert.strictEqual(
                  failureOf(signBoth(full, key)),
                  "empty-hmac-key"
                );
                assert.strictEqual(
                  failureOf(verifyBoth(signed, key)),
                  "empty-hmac-key"
                );
              }
              assert.strictEqual(
                failureOf(verifyBoth({ ...signed, extra: 1 }, secret)),
                "invalid-receipt"
              );
              assert.strictEqual(
                failureOf(
                  verifyBoth({ ...signed, hmacSha256: vcSetDigest }, secret)
                ),
                "invalid-receipt"
              );
            }),
        });
        assert.strictEqual(verdict._tag, "Passed");
      })
  );
});
