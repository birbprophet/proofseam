import { Buffer } from "node:buffer";
import { createHmac } from "node:crypto";

import { assert, describe, it } from "@effect/vitest";
import { checkTape, exhaustive } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import { referenceDigest } from "./receipt-reference.fake.ts";

const PREFIX = "hmac-sha256:";
const HEX_LENGTH = 64;
const SECRET = "receipt-hmac-secret";

const referenceTag = (receipt: C.VerificationReceipt, secret: string) =>
  `${PREFIX}${createHmac("sha256", secret).update(referenceDigest(receipt)).digest("hex")}`;

const flipAt = (tag: string, index: number) => {
  const at = PREFIX.length + index;
  const next = tag[at] === "0" ? "1" : "0";
  return `${Str.slice(0, at)(tag)}${next}${Str.slice(at + 1)(tag)}`;
};

const receiptOf = (id: string, size: number): C.VerificationReceipt => ({
  moduleName: `Mod${id}`,
  specHash: C.sha256Digest(`spec-${id}`),
  backend: "lean4",
  toolchain: `tc-${id}`,
  tcbLoc: 10,
  deBruijnBudgetLoc: 2_200,
  theoremCount: size,
  claims: Arr.makeBy(size, (i) => ({
    name: `t${String(i)}`,
    status: "proven" as const,
    evidence: `evidence-${id}`,
  })),
  mode: "strict",
});

const PARENTS = {
  valid: (r) => ({ ...r, hmacSha256: referenceTag(r, SECRET) }),
  missing: (r) => r,
  foreignKey: (r) => ({ ...r, hmacSha256: referenceTag(r, `${SECRET}-x`) }),
  tampered: (r) => ({
    ...r,
    tcbLoc: r.tcbLoc + 1,
    hmacSha256: referenceTag(r, SECRET),
  }),
  truncated: (r) => ({
    ...r,
    hmacSha256: Str.slice(0, -2)(referenceTag(r, SECRET)),
  }),
  extended: (r) => ({ ...r, hmacSha256: `${referenceTag(r, SECRET)}zz` }),
} as const satisfies Record<
  string,
  (r: C.VerificationReceipt) => C.VerificationReceipt
>;

const REFUSALS = {
  valid: undefined,
  missing: "missing-hmac",
  foreignKey: "hmac-mismatch",
  tampered: "hmac-mismatch",
  truncated: "invalid-receipt",
  extended: "invalid-receipt",
} as const satisfies Record<
  keyof typeof PARENTS,
  C.ReceiptHmacError | undefined
>;

const PATCHES = {
  identity: {},
  provenance: {
    provenance: {
      gitSha: Str.repeat("a", 40),
      gitDirty: false,
      cliFlags: ["verify"],
      unitDigest: C.sha256Digest("unit"),
      toolBinaryDigests: {},
    },
  },
  backend: { backend: "independent-kernel", tcbLoc: 42 },
  invalid: { theoremCount: -1 },
} as const satisfies Record<string, C.DeriveReceiptInput["patch"]>;

const failureOf = <A, E>(r: Result.Result<A, E>): E | undefined =>
  Result.isFailure(r) ? r.failure : undefined;

describe("VerificationReceipt HMAC hardening MBT", () => {
  it.effect(
    "derived receipts carry a fresh tag or none, never a stale one",
    () =>
      Effect.gen(function* () {
        const verdict = yield* exhaustive({
          axes: {
            parent: [
              "valid",
              "missing",
              "foreignKey",
              "tampered",
              "truncated",
              "extended",
            ],
            patch: ["identity", "provenance", "backend", "invalid"],
            key: ["none", "active", "blank"],
            smuggled: [false, true],
            size: [1, 3],
          },
          prop: ({ parent: kind, patch: patchKind, key, smuggled, size }) =>
            Effect.sync(() => {
              const parent = PARENTS[kind](receiptOf(kind, size));
              const { hmacSha256: _, ...payload } = parent;
              const change: C.DeriveReceiptInput["patch"] = PATCHES[patchKind];
              const stale = {
                ...change,
                hmacSha256: referenceTag(payload, SECRET),
              };
              const patch = smuggled ? stale : change;
              if (key === "blank") {
                for (const secret of ["", "  ", new Uint8Array(32)])
                  assert.strictEqual(
                    failureOf(C.deriveReceipt({ parent, patch, secret })),
                    "empty-hmac-key"
                  );
                return;
              }
              const derived = C.deriveReceipt(
                key === "active"
                  ? { parent, patch, secret: SECRET }
                  : { parent, patch }
              );
              const refusal =
                (key === "active" ? REFUSALS[kind] : undefined) ??
                (patchKind === "invalid" ? "invalid-receipt" : undefined);
              if (refusal !== undefined) {
                assert.strictEqual(failureOf(derived), refusal);
                return;
              }
              const expected: C.VerificationReceipt = { ...payload, ...change };
              if (key === "none") {
                assert.deepStrictEqual(derived, Result.succeed(expected));
                assert.strictEqual(
                  failureOf(
                    Result.flatMap(derived, C.verifyReceiptHmac(SECRET))
                  ),
                  "missing-hmac"
                );
                return;
              }
              const hmacSha256 = referenceTag(expected, SECRET);
              assert.deepStrictEqual(
                derived,
                Result.succeed({ ...expected, hmacSha256 })
              );
              assert.isTrue(
                Result.isSuccess(
                  Result.flatMap(derived, C.verifyReceiptHmac(SECRET))
                )
              );
              assert.strictEqual(
                hmacSha256 === parent.hmacSha256,
                patchKind === "identity"
              );
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
        assert.strictEqual(verdict.runs, 288);
      }),
    30_000
  );

  it.effect(
    "tag comparison covers every nibble and refuses every wrong length",
    () =>
      Effect.gen(function* () {
        let completed = 0;
        const verdict = yield* checkTape({
          seed: 0x5441_4753,
          runs: 60,
          gen: (t) => ({
            id: String(t.int(1, 50_000)),
            size: t.int(1, 5),
            junk:
              t.pick(["0", "00", "zz", " ", "\n", Str.repeat("f", 64)]) ?? "0",
          }),
          prop: ({ id, size, junk }) =>
            Effect.sync(() => {
              const receipt = receiptOf(id, size);
              const secret = `${SECRET}-${id}`;
              const tag = referenceTag(receipt, secret);
              const verify = (hmacSha256: string) =>
                C.verifyReceiptHmac({ ...receipt, hmacSha256 }, secret);
              assert.deepStrictEqual(
                C.signReceiptHmac(receipt, secret),
                Result.succeed({ ...receipt, hmacSha256: tag })
              );
              assert.isTrue(Result.isSuccess(verify(tag)));
              for (const index of Arr.range(0, HEX_LENGTH - 1)) {
                assert.strictEqual(
                  failureOf(verify(flipAt(tag, index))),
                  "hmac-mismatch"
                );
                assert.strictEqual(
                  failureOf(verify(Str.slice(0, PREFIX.length + index)(tag))),
                  "invalid-receipt"
                );
              }
              const body = Str.slice(PREFIX.length)(tag);
              for (const malformed of [
                `${tag}${junk}`,
                `${junk}${tag}`,
                body,
                `sha256:${body}`,
                `${PREFIX}${Str.repeat("g", HEX_LENGTH)}`,
                `${PREFIX}${Str.repeat("A", HEX_LENGTH)}`,
              ])
                assert.strictEqual(
                  failureOf(verify(malformed)),
                  "invalid-receipt"
                );
              for (const key of [secret, Buffer.from(secret, "utf8")])
                assert.isTrue(C.isUsableHmacKey(key));
              for (const key of ["", " ", "\0", "\ud800", new Uint8Array(8)])
                assert.isFalse(C.isUsableHmacKey(key));
              completed += 1;
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
        assert.strictEqual(completed, 60);
      }),
    30_000
  );
});
