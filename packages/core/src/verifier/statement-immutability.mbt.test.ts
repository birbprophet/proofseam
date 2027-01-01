import { assert, it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import type * as V from "@proofseam/core/verifier";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";

import { ACCEPT_SCENARIO_HANDLERS } from "./statement-immutability/accept-scenarios.fake.ts";
import { CLAIM_CONSISTENCY_HANDLERS } from "./statement-immutability/claim-consistency-scenarios.fake.ts";
import {
  EXPECTED_FAILURE_CODE,
  makeScenarioContext,
  type Scenario,
  type ScenarioContext,
  SCENARIOS,
} from "./statement-immutability/fixtures.fake.ts";
import { RECEIPT_AND_PIN_HANDLERS } from "./statement-immutability/receipt-and-pin-scenarios.fake.ts";
import { STATEMENT_AND_STATUS_HANDLERS } from "./statement-immutability/statement-and-status-scenarios.fake.ts";

const SCENARIO_HANDLERS: Readonly<
  Record<Scenario, (ctx: ScenarioContext) => V.StatementImmutabilityVerdict>
> = {
  ...ACCEPT_SCENARIO_HANDLERS,
  ...STATEMENT_AND_STATUS_HANDLERS,
  ...RECEIPT_AND_PIN_HANDLERS,
  ...CLAIM_CONSISTENCY_HANDLERS,
};

const runScenario = (
  scenario: Scenario,
  id: number
): V.StatementImmutabilityVerdict =>
  SCENARIO_HANDLERS[scenario](makeScenarioContext(id));

it.effect(
  "statement-immutability diff gate enforces theorem preservation, axiom monotonicity, and pinned digests fail-closed",
  () =>
    Effect.gen(function* () {
      const seen = new Set<Scenario>();
      const verdict = yield* checkTape({
        seed: 0x1337_5747,
        runs: 1000,
        gen: (t) => ({
          scenario: t.pick(SCENARIOS) ?? "identical",
          id: t.int(1, 50),
        }),
        prop: ({ scenario, id }) =>
          Effect.sync(() => {
            seen.add(scenario);
            const res = runScenario(scenario, id);
            const expectedCode = EXPECTED_FAILURE_CODE[scenario];
            if (expectedCode === undefined) {
              assert.isTrue(
                res.accepted,
                `Expected ${scenario} to pass, got: ${JSON.stringify(res.violations)}`
              );
              assert.strictEqual(res.violations.length, 0);
              if (scenario === "fewerNonStandardAxioms") {
                assert.isAtLeast(res.strengthenedTheorems.length, 1);
              }
              if (
                scenario === "additiveVerifiedTheorem" ||
                scenario === "additiveVerifiedTheoremWithStatements" ||
                scenario === "additiveVerifiedTheoremWithStatementText" ||
                scenario === "additiveVerifiedModule"
              ) {
                assert.isAtLeast(res.addedTheorems.length, 1);
              }
              return;
            }
            assert.isFalse(
              res.accepted,
              `Expected ${scenario} to fail with ${expectedCode}`
            );
            assert.isTrue(
              Arr.some(res.violations, (v) => v.code === expectedCode),
              `Expected violation ${expectedCode} for ${scenario}, got ${JSON.stringify(res.violations)}`
            );
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      assert.sameMembers([...seen], [...SCENARIOS]);
    }),
  30_000
);
