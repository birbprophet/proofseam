import { assert, describe, it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Order from "effect/Order";

import { checkTapeRuns } from "../tape-replay.fake.ts";
import { BUDGET_AND_INJECTION_FAULTS } from "./solana-tx-envelope/faults-budget-and-injection.fake.ts";
import { CORE_FAULTS } from "./solana-tx-envelope/faults-core.fake.ts";
import {
  codesOf,
  evaluateChecked,
  genValidInput,
  type Input,
  MALFORMED_JSON,
} from "./solana-tx-envelope/fixtures.fake.ts";

const FAULTS = [...CORE_FAULTS, ...BUDGET_AND_INJECTION_FAULTS];

describe("Solana Transaction Envelope & Wallet-Injection Allowlist MBT", () => {
  it.effect(
    "accepts valid allowlisted envelopes with pinned signers, headroom, and readonly Lighthouse suffix",
    () =>
      Effect.gen(function* () {
        const verdict = yield* checkTape({
          seed: 0x0286_3001,
          runs: 40,
          gen: genValidInput,
          prop: (input) =>
            Effect.sync(() => {
              const v1 = evaluateChecked(input);
              assert.isTrue(v1.accepted, JSON.stringify(v1.findings));
              assert.strictEqual(
                v1.checkedInstructions,
                input.envelope.instructions.length
              );
              const expectedFee =
                (BigInt(v1.effectiveComputeUnitLimit ?? 0) *
                  BigInt(v1.effectiveComputeUnitPriceMicroLamports ?? "0") +
                  999_999n) /
                1_000_000n;
              assert.strictEqual(
                v1.effectivePriorityFeeLamports,
                expectedFee.toString()
              );
              const permuted: Input = {
                ...input,
                policy: {
                  ...input.policy,
                  signerRoles: [...input.policy.signerRoles].reverse(),
                  protectedAccounts: [
                    ...input.policy.protectedAccounts,
                  ].reverse(),
                  allowedPrograms: [...input.policy.allowedPrograms].reverse(),
                  walletInjectionAllowlist: [
                    ...input.policy.walletInjectionAllowlist,
                  ].reverse(),
                },
                envelope: {
                  ...input.envelope,
                  signers: [...input.envelope.signers].reverse(),
                  ...(input.envelope.claimedSignerRoles === undefined
                    ? {}
                    : {
                        claimedSignerRoles: [
                          ...input.envelope.claimedSignerRoles,
                        ].reverse(),
                      }),
                },
              };
              const v2 = evaluateChecked(permuted);
              assert.deepStrictEqual(v1, v2);
              const cbInAllowed: Input = {
                ...input,
                policy: {
                  ...input.policy,
                  walletInjectionAllowlist: Arr.filter(
                    input.policy.walletInjectionAllowlist,
                    (r) => r.programId !== C.DEFAULT_COMPUTE_BUDGET_PROGRAM_ID
                  ),
                  allowedPrograms: [
                    ...input.policy.allowedPrograms,
                    {
                      programId: C.DEFAULT_COMPUTE_BUDGET_PROGRAM_ID,
                      allowedDiscriminators: ["02", "03"],
                      maxInstructions: 2,
                      maxAccounts: 0,
                    },
                  ],
                },
              };
              const v3 = evaluateChecked(cbInAllowed);
              assert.isTrue(v3.accepted, JSON.stringify(v3.findings));
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      }),
    { timeout: 30_000 }
  );

  it.effect(
    "fails closed with exact witnesses across program, payer, signer, compute-budget, and wallet-injection faults",
    () =>
      checkTapeRuns({
        seed: 0x0286_3002,
        runs: FAULTS.length * 2,
        concurrency: 1,
        gen: (t, run) => ({
          input: genValidInput(t),
          fault: Arr.getUnsafe(FAULTS, run % FAULTS.length),
        }),
        prop: ({ input, fault }) =>
          Effect.sync(() => {
            const v = evaluateChecked(fault.mutate(input));
            assert.isFalse(
              v.accepted,
              `fault ${fault.name} was unexpectedly accepted`
            );
            assert.deepStrictEqual(
              codesOf(v),
              Arr.sort([...fault.expectedCodes], Order.String),
              `fault ${fault.name}: ${JSON.stringify(v.findings)}`
            );
            for (const f of v.findings) {
              assert.isAbove(f.programId.length, 0);
              assert.isAbove(f.account.length, 0);
              assert.isAbove(f.message.length, 0);
            }
          }),
      }),
    { timeout: 30_000 }
  );

  it.effect(
    "refuses malformed, duplicate-key, excess-property, and invalid Base58 JSON envelopes",
    () =>
      checkTapeRuns({
        seed: 0x0286_3003,
        runs: MALFORMED_JSON.length * 2,
        concurrency: 1,
        gen: (t, run) => ({
          input: genValidInput(t),
          corrupt: Arr.getUnsafe(MALFORMED_JSON, run % MALFORMED_JSON.length),
        }),
        prop: ({ input, corrupt }) =>
          Effect.sync(() => {
            const v = C.evaluateSolanaTxEnvelopeJson(
              corrupt(JSON.stringify(input))
            );
            assert.isFalse(v.accepted);
            assert.deepStrictEqual(codesOf(v), ["invalid-input"]);
          }),
      }),
    { timeout: 30_000 }
  );
});
