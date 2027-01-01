import { assert, it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import { format } from "effect/Formatter";
import * as Order from "effect/Order";
import * as Result from "effect/Result";
import * as S from "effect/Schema";

import { checkTapeRuns } from "../../tape-replay.fake.ts";
import { ADVERSARIAL_CORE_CASES } from "./adversarial-core.fake.ts";
import { ADVERSARIAL_DUST_SPONSOR_CASES } from "./adversarial-dust-sponsor.fake.ts";
import {
  BASE_MIDNIGHT_MS,
  basePolicy,
  codesOf,
  evaluateChecked,
  genValidScenario,
  makeFreshBase,
  toRawState,
  UTC_DAY_MS,
  type AdversarialCase,
  type Input,
  type SimState,
} from "./fixtures.fake.ts";
import { genPoolScenario, POOL_ACCEPTED } from "./pool-helpers.fake.ts";
import { POOL_REJECTED } from "./pool-rejected.fake.ts";

const ADVERSARIAL_CASES: ReadonlyArray<AdversarialCase> = [
  ...ADVERSARIAL_CORE_CASES,
  ...ADVERSARIAL_DUST_SPONSOR_CASES,
];

export const registerWindowAndCoreTests = (): void => {
  it.effect(
    "accepts valid randomized transitions with bigint minor units and unsolicited vault donations",
    () =>
      Effect.gen(function* () {
        const verdict = yield* checkTape({
          seed: 0x0286_2001,
          runs: 40,
          gen: genValidScenario,
          prop: (input) =>
            Effect.sync(() => {
              const v1 = evaluateChecked(input);
              assert.isTrue(v1.accepted, JSON.stringify(v1.findings));
              assert.strictEqual(v1.evaluatedOps, input.transitions.length);
              const v2 = evaluateChecked(input);
              assert.strictEqual(v1.verdictDigest, v2.verdictDigest);
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", format(verdict));
      }),
    30_000
  );

  it.effect(
    "enforces exact half-open rolling-window boundary (W-1 fails, W expires cleanly)",
    () =>
      Effect.gen(function* () {
        const verdict = yield* checkTape({
          seed: 0x0286_2002,
          runs: 30,
          gen: (t) => ({
            t0: BASE_MIDNIGHT_MS + t.int(0, UTC_DAY_MS - 1),
            leg: BigInt(t.int(550_000, 750_000)),
          }),
          prop: ({ t0, leg }) =>
            Effect.sync(() => {
              const { state, raw } = makeFreshBase();
              const s1: SimState = {
                ...state,
                vault: state.vault - leg,
                trackedVault: state.trackedVault - leg,
                owed: state.owed - leg,
              };
              const s2: SimState = {
                ...s1,
                vault: s1.vault - leg,
                trackedVault: s1.trackedVault - leg,
                owed: s1.owed - leg,
              };
              const policy = basePolicy({
                perWalletSlotOutflowCap: "900000",
                globalSlotOutflowCap: "1000000",
                perWalletRollingOutflowCap: "1000000",
                globalRollingOutflowCap: "2000000",
                perWalletUtcDayOutflowCap: "1000000",
                globalUtcDayOutflowCap: "2000000",
              });
              const inside = evaluateChecked({
                schemaVersion: C.CONSERVATION_OUTFLOW_SCHEMA_VERSION,
                initialState: raw,
                policy,
                transitions: [
                  {
                    kind: "claim",
                    slot: 10,
                    timestampMs: t0,
                    actor: "BoundaryWallet",
                    outflow: leg.toString(),
                    after: toRawState(s1),
                  },
                  {
                    kind: "claim",
                    slot: 20,
                    timestampMs: t0 + UTC_DAY_MS - 1,
                    actor: "BoundaryWallet",
                    outflow: leg.toString(),
                    after: toRawState(s2),
                  },
                ],
              });
              assert.isFalse(inside.accepted);
              assert.isTrue(
                codesOf(inside).includes("per-wallet-rolling-outflow-exceeded")
              );
              const expired = evaluateChecked({
                schemaVersion: C.CONSERVATION_OUTFLOW_SCHEMA_VERSION,
                initialState: raw,
                policy,
                transitions: [
                  {
                    kind: "claim",
                    slot: 10,
                    timestampMs: t0,
                    actor: "BoundaryWallet",
                    outflow: leg.toString(),
                    after: toRawState(s1),
                  },
                  {
                    kind: "claim",
                    slot: 20,
                    timestampMs: t0 + UTC_DAY_MS,
                    actor: "BoundaryWallet",
                    outflow: leg.toString(),
                    after: toRawState(s2),
                  },
                ],
              });
              assert.isTrue(expired.accepted, JSON.stringify(expired.findings));
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", format(verdict));
      }),
    30_000
  );

  it.effect(
    "refuses rolling windows shorter than 24 hours that would weaken the 24h outflow cap",
    () =>
      Effect.gen(function* () {
        const verdict = yield* checkTape({
          seed: 0x0286_2005,
          runs: 24,
          gen: (t) => {
            const mode = t.int(0, 3);
            let shortWindowMs = t.int(1, UTC_DAY_MS - 1);
            if (mode === 0) shortWindowMs = 1;
            else if (mode === 1) shortWindowMs = UTC_DAY_MS - 1;
            else if (mode === 2) shortWindowMs = 1_000;
            return {
              shortWindowMs,
              leg: BigInt(t.int(600_000, 750_000)),
            };
          },
          prop: ({ shortWindowMs, leg }) =>
            Effect.sync(() => {
              const { state, raw } = makeFreshBase();
              const s1: SimState = {
                ...state,
                vault: state.vault - leg,
                trackedVault: state.trackedVault - leg,
                owed: state.owed - leg,
              };
              const s2: SimState = {
                ...s1,
                vault: s1.vault - leg,
                trackedVault: s1.trackedVault - leg,
                owed: s1.owed - leg,
              };
              const shortInput: Input = {
                schemaVersion: C.CONSERVATION_OUTFLOW_SCHEMA_VERSION,
                initialState: raw,
                policy: basePolicy({
                  rollingWindowMs: shortWindowMs,
                  perWalletSlotOutflowCap: "900000",
                  globalSlotOutflowCap: "1000000",
                  perWalletRollingOutflowCap: "1000000",
                  globalRollingOutflowCap: "2000000",
                  perWalletUtcDayOutflowCap: "2000000",
                  globalUtcDayOutflowCap: "2000000",
                }),
                transitions: [
                  {
                    kind: "claim",
                    slot: 900,
                    timestampMs: BASE_MIDNIGHT_MS + 10_000,
                    actor: "WindowShrinkAttacker",
                    outflow: leg.toString(),
                    after: toRawState(s1),
                  },
                  {
                    kind: "claim",
                    slot: 901,
                    timestampMs: BASE_MIDNIGHT_MS + 11_000,
                    actor: "WindowShrinkAttacker",
                    outflow: leg.toString(),
                    after: toRawState(s2),
                  },
                ],
              };
              assert.isTrue(
                Result.isFailure(
                  S.decodeResult(C.OutflowCapPolicy)(shortInput.policy)
                )
              );
              const vDirect = C.evaluateConservationOutflow(shortInput);
              assert.isFalse(vDirect.accepted);
              assert.deepStrictEqual(codesOf(vDirect), ["invalid-input"]);
              assert.isTrue(
                Result.isSuccess(
                  S.decodeResult(C.ConservationOutflowVerdict)(vDirect)
                )
              );
              const vJson = C.evaluateConservationOutflowJson(
                JSON.stringify(shortInput)
              );
              assert.isFalse(vJson.accepted);
              assert.deepStrictEqual(codesOf(vJson), ["invalid-input"]);
              const pinned24h = evaluateChecked({
                ...shortInput,
                policy: {
                  ...shortInput.policy,
                  rollingWindowMs: UTC_DAY_MS,
                },
              });
              assert.isFalse(pinned24h.accepted);
              assert.isTrue(
                codesOf(pinned24h).includes(
                  "per-wallet-rolling-outflow-exceeded"
                )
              );
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", format(verdict));
      }),
    30_000
  );

  it.effect(
    "catches every adversarial solvency, dominance, donation-lock, dust, overflow, and cap violation",
    () =>
      checkTapeRuns({
        seed: 0x0286_2003,
        runs: ADVERSARIAL_CASES.length * 2,
        concurrency: 1,
        gen: (t, run) => {
          const c = Arr.getUnsafe(
            ADVERSARIAL_CASES,
            run % ADVERSARIAL_CASES.length
          );
          return { name: c.name, input: c.build(t), expected: c.expectedCodes };
        },
        prop: ({ name, input, expected }) =>
          Effect.sync(() => {
            const v = evaluateChecked(input);
            assert.isFalse(v.accepted, `case ${name} unexpectedly accepted`);
            assert.deepStrictEqual(
              codesOf(v),
              Arr.sort([...expected], Order.String),
              `case ${name}: ${JSON.stringify(v.findings)}`
            );
          }),
      }),
    30_000
  );

  it.effect(
    "accepts LP pool traces that follow the exact mint, exit, haircut, pause, and era model",
    () =>
      Effect.gen(function* () {
        const verdict = yield* checkTape({
          seed: 0x0303_2001,
          runs: 40,
          gen: genPoolScenario,
          prop: (input) =>
            Effect.sync(() => {
              const v = evaluateChecked(input);
              assert.isTrue(v.accepted, JSON.stringify(v.findings));
              const bumped = evaluateChecked({
                ...input,
                transitions: [],
                initialState: { ...input.initialState, era: 9 },
              });
              const initial = evaluateChecked({ ...input, transitions: [] });
              assert.notStrictEqual(
                bumped.verdictDigest,
                initial.verdictDigest
              );
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", format(verdict));
      }),
    30_000
  );

  it.effect(
    "catches every adversarial LP bucket, share, era, pause, curve, and offered-bid violation",
    () =>
      checkTapeRuns({
        seed: 0x0303_2002,
        runs: POOL_ACCEPTED.length + POOL_REJECTED.length,
        concurrency: 1,
        gen: (_t, run) =>
          Arr.getUnsafe(
            [
              ...Arr.map(
                POOL_ACCEPTED,
                ([name, input]) => [name, input, []] as const
              ),
              ...POOL_REJECTED,
            ],
            run
          ),
        prop: ([name, input, expected]) =>
          Effect.sync(() => {
            const v = evaluateChecked(input);
            assert.deepStrictEqual(
              Arr.sort(
                Arr.dedupe(
                  Arr.map(v.findings, (f) => `${f.account}:${f.code}`)
                ),
                Order.String
              ),
              Arr.sort([...expected], Order.String),
              `case ${name}: ${JSON.stringify(v.findings)}`
            );
          }),
      }),
    30_000
  );
};
