import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Str from "effect/String";

import { BASE_PRICING, SOUND_INPUT } from "./fixtures.fake.ts";

export const BAD_SCHEDULE_CASES = {
  unknownId: {
    schedule: {
      id: "s-unknown",
      events: [{ action: "admit" as const, identity: "mallory" }],
    },
    code: "unknown-schedule-identity" as const,
  },
  admitWithOk: {
    schedule: {
      id: "s-admit-ok",
      events: [{ action: "admit" as const, identity: "alice", ok: false }],
    },
    code: "malformed-schedule-event" as const,
  },
  settleWithoutOk: {
    schedule: {
      id: "s-settle-no-ok",
      events: [{ action: "settle" as const, identity: "alice" }],
    },
    code: "malformed-schedule-event" as const,
  },
  settleWithoutInFlight: {
    schedule: {
      id: "s-settle-empty",
      events: [{ action: "settle" as const, identity: "alice", ok: false }],
    },
    code: "malformed-schedule-event" as const,
  },
  rolloverWithIdentity: {
    schedule: {
      id: "s-rollover-id",
      events: [{ action: "rollover" as const, identity: "alice" }],
    },
    code: "malformed-schedule-event" as const,
  },
  rolloverPastEpochs: {
    schedule: {
      id: "s-rollover-over",
      events: [{ action: "rollover" as const }],
    },
    code: "malformed-schedule-event" as const,
  },
  retryWithoutPriorSpend: {
    schedule: {
      id: "s-retry-no-spend",
      events: [{ action: "retry" as const, identity: "alice" }],
    },
    code: "malformed-schedule-event" as const,
  },
  retryZeroCap: {
    schedule: {
      id: "s-retry-zero-cap",
      events: [
        { action: "retry" as const, identity: "alice" },
        { action: "settle" as const, identity: "alice", ok: false },
      ],
    },
    code: "malformed-schedule-event" as const,
  },
  retryZeroCapAfterSpend: {
    schedule: {
      id: "s-retry-zero-cap-after-spend",
      events: [
        { action: "admit" as const, identity: "alice" },
        { action: "settle" as const, identity: "alice", ok: false },
        { action: "retry" as const, identity: "alice" },
      ],
    },
    code: "malformed-schedule-event" as const,
  },
  retryExceedsCapAfterSpend: {
    schedule: {
      id: "s-retry-over-cap",
      events: [
        { action: "admit" as const, identity: "alice" },
        { action: "settle" as const, identity: "alice", ok: false },
        { action: "retry" as const, identity: "alice" },
        { action: "settle" as const, identity: "alice", ok: false },
        { action: "retry" as const, identity: "alice" },
      ],
    },
    code: "malformed-schedule-event" as const,
  },
  breachingSchedule: {
    schedule: {
      id: "s-breach",
      events: [
        { action: "admit" as const, identity: "alice" },
        { action: "settle" as const, identity: "alice", ok: false },
        { action: "admit" as const, identity: "alice" },
        { action: "settle" as const, identity: "alice", ok: false },
      ],
    },
    code: "schedule-invariant-violation" as const,
  },
} satisfies Readonly<
  Record<
    string,
    {
      readonly schedule: C.RevertCostFaultSchedule;
      readonly code: C.AdversarialRevertCostViolationCode;
    }
  >
>;

export const MALFORMED_RAWS: ReadonlyArray<string> = [
  "{",
  JSON.stringify({ ...SOUND_INPUT, extra: true }),
  `{"seamId":"dup",${Str.slice(1)(JSON.stringify(SOUND_INPUT))}`,
  JSON.stringify({
    ...SOUND_INPUT,
    pricing: { ...BASE_PRICING, workerRevertCost: "-1" },
  }),
  JSON.stringify({
    ...SOUND_INPUT,
    pricing: { ...BASE_PRICING, workerRevertCost: "01" },
  }),
  JSON.stringify({
    ...SOUND_INPUT,
    pricing: { ...BASE_PRICING, workerRevertCost: "1.5" },
  }),
  JSON.stringify({
    ...SOUND_INPUT,
    pricing: {
      ...BASE_PRICING,
      workerRevertCost: String(1n << 128n),
    },
  }),
  JSON.stringify({
    ...SOUND_INPUT,
    pricing: {
      ...BASE_PRICING,
      workerRevertCost: `1${Str.repeat(40)("0")}`,
    },
  }),
  JSON.stringify({
    ...SOUND_INPUT,
    identities: Arr.makeBy(
      C.MAX_REVERT_COST_RAW_IDENTITIES + 1,
      (i) => `raw_id_${String(i)}`
    ),
  }),
  JSON.stringify({
    ...SOUND_INPUT,
    schedules: Arr.makeBy(C.MAX_REVERT_COST_RAW_SCHEDULES + 1, (i) => ({
      id: `raw_s_${String(i)}`,
      events: [{ action: "admit", identity: "alice" }],
    })),
  }),
  JSON.stringify({
    ...SOUND_INPUT,
    schedules: [
      {
        id: "raw-too-many-events",
        events: Arr.makeBy(C.MAX_REVERT_COST_SCHEDULE_EVENTS + 1, () => ({
          action: "admit",
          identity: "alice",
        })),
      },
    ],
  }),
  JSON.stringify({
    ...SOUND_INPUT,
    sources: Arr.makeBy(C.MAX_REVERT_COST_SOURCE_SPECS + 1, (i) => ({
      path: `src/f_${String(i)}.rs`,
      target: "rust",
      symbol: "guard",
      role: "settle-revert",
    })),
  }),
  JSON.stringify({
    ...SOUND_INPUT,
    sources: [
      {
        path: "../escape.rs",
        target: "rust",
        symbol: "guard",
        role: "settle-revert",
      },
    ],
  }),
  JSON.stringify({
    ...SOUND_INPUT,
    sources: [
      {
        path: "src/worker.rs",
        target: "rust",
        symbol: Str.repeat(C.MAX_REVERT_COST_SYMBOL_LENGTH + 1)("x"),
        role: "settle-revert",
      },
    ],
  }),
  JSON.stringify({
    ...SOUND_INPUT,
    sources: [
      {
        path: `src/${Str.repeat(C.MAX_REVERT_COST_SOURCE_PATH_LENGTH - 6)("p")}.rs`,
        target: "rust",
        symbol: "guard",
        role: "settle-revert",
      },
    ],
  }),
  JSON.stringify({
    ...SOUND_INPUT,
    limits: { maxStates: C.MAX_REVERT_COST_STATES + 1 },
  }),
];
