import type * as Effect from "effect/Effect";
import * as S from "effect/Schema";

import { Sha256Digest as H, WellFormedString as NE } from "../text.ts";

export const ADVERSARIAL_SEAM_SCHEMA_VERSION = "adversarial-seam/1" as const;

const { Struct: St, Array: A, Literal: L, Literals: Lit, optionalKey: Opt } = S;

export const Nat = S.Int.check(S.isGreaterThanOrEqualTo(0));
export const Pos = S.Int.check(S.isGreaterThanOrEqualTo(1));

export const SeamMode = Lit(["active", "paused", "halted"]);
export type SeamMode = typeof SeamMode.Type;

export const Grant = St({ client: NE, externalId: NE, pool: NE, amount: Pos });
export type Grant = typeof Grant.Type;
export const Event = St({
  eventId: NE,
  stream: NE,
  nonce: Nat,
  subject: NE,
  version: Nat,
});
export type Event = typeof Event.Type;

export const SeamRequest = S.TaggedUnion({
  spend: Grant.fields,
  deliver: { ...Event.fields, issuedAtMs: Nat },
  govern: { proposalId: NE, epoch: Pos, mode: SeamMode },
});
export type SeamRequest = typeof SeamRequest.Type;

export const SeamFault = Lit([
  "crash",
  "concurrency",
  "duplicate",
  "replay",
  "reorder",
  "clock-skew",
  "id-collision",
  "stale-epoch",
]);
export type SeamFault = typeof SeamFault.Type;

export const SeamObservation = St({
  pools: A(St({ pool: NE, spent: Nat })),
  grants: A(Grant),
  events: A(Event),
  subjects: A(St({ subject: NE, version: Nat })),
  governance: St({ epoch: Nat, mode: SeamMode, proposalId: S.NullOr(NE) }),
});
export type SeamObservation = typeof SeamObservation.Type;

export const Durable = S.Record(S.String, S.Json);
export type SeamDurable = typeof Durable.Type;

export const SeamOutcome = Lit(["accepted", "duplicate", "refused"]);
export type SeamOutcome = typeof SeamOutcome.Type;

export const SeamStep = S.TaggedUnion({
  advance: { durable: Durable, local: S.Json, transaction: Opt(S.Boolean) },
  wait: {},
  done: { durable: Durable, outcome: SeamOutcome, transaction: Opt(S.Boolean) },
});
export type SeamStep = typeof SeamStep.Type;

export interface SeamStepInput {
  readonly durable: SeamDurable;
  readonly local: S.Json;
  readonly request: SeamRequest;
  readonly nowMs: number;
}

export const SeamSnapshot = St({
  durable: Durable,
  transaction: Opt(S.Boolean),
});
export type SeamSnapshot = typeof SeamSnapshot.Type;

export interface AdversarialSeam<E = never, R = never> {
  readonly initial: SeamDurable;
  readonly step: (input: SeamStepInput) => Effect.Effect<SeamStep, E, R>;
  readonly recover: (
    durable: SeamDurable
  ) => Effect.Effect<ReadonlyArray<SeamSnapshot>, E, R>;
  readonly observe: (
    durable: SeamDurable
  ) => Effect.Effect<SeamObservation, E, R>;
}

export const AdversarialSeamViolationCode = Lit([
  "invalid-input",
  "adapter-failure",
  "nondeterministic-adapter",
  "undeclared-transaction",
  "invalid-observation",
  "recovery-not-idempotent",
  "torn-state",
  "lost-write",
  "phantom-write",
  "phantom-duplicate",
  "double-spend",
  "over-allocation",
  "spend-while-halted",
  "event-replayed",
  "expired-delivery",
  "expired-nonce",
  "stale-event-overwrite",
  "stale-version-accepted",
  "duplicate-acceptance",
  "unrealizable-witness",
  "stale-epoch-accepted",
  "epoch-conflict",
  "epoch-regression",
  "unjustified-refusal",
  "deadlock",
  "step-budget-exceeded",
  "state-budget-exceeded",
  "vacuous-fault",
  "vacuous-request",
]);
export type AdversarialSeamViolationCode =
  typeof AdversarialSeamViolationCode.Type;

export const SeamWitnessStep = St({
  action: Lit(["start", "step", "crash", "crash-before-reply"]),
  attempt: S.NullOr(Nat),
  nowMs: S.NullOr(S.Int),
});
export type SeamWitnessStep = typeof SeamWitnessStep.Type;

export const AdversarialSeamFinding = St({
  code: AdversarialSeamViolationCode,
  target: NE,
  expected: NE,
  actual: NE,
  witness: A(SeamWitnessStep),
});
export type AdversarialSeamFinding = typeof AdversarialSeamFinding.Type;

export const Exercised = S.Record(SeamFault, Nat);

export const AdversarialSeamVerdict = St({
  schemaVersion: L(ADVERSARIAL_SEAM_SCHEMA_VERSION),
  seamId: NE,
  accepted: S.Boolean,
  states: Nat,
  transactions: Nat,
  exercised: Exercised,
  violations: A(AdversarialSeamFinding),
  verdictDigest: H,
}).check(
  S.makeFilter((v) =>
    v.accepted === (v.violations.length === 0)
      ? undefined
      : "accepted iff zero violations"
  )
);
export type AdversarialSeamVerdict = typeof AdversarialSeamVerdict.Type;

export interface Attempt {
  readonly phase: "pending" | "running" | "done";
  readonly local: S.Json;
  readonly nowMs: number;
  readonly steps: number;
  readonly wrote: boolean;
  readonly lost: ReadonlyArray<Breach> | null;
  readonly epochFloor: number;
  readonly nonceFloor: number;
  readonly versionFloor: number;
  readonly lifts: ReadonlyArray<number> | null;
  readonly mustAccept: boolean;
  readonly outcome: SeamOutcome | null;
}

export interface Node {
  readonly durable: SeamDurable;
  readonly attempts: ReadonlyArray<Attempt>;
  readonly crashes: number;
  readonly depth: number;
  readonly checked: SeamObservation;
  readonly parent: Node | null;
  readonly via: SeamWitnessStep | null;
}

export interface Move {
  readonly from: Node;
  readonly index: number;
  readonly action: "start" | "step";
  readonly skew: number;
}

export interface Breach {
  readonly code: AdversarialSeamViolationCode;
  readonly target: string;
  readonly expected: string;
  readonly actual: string;
}

const breach = (
  code: AdversarialSeamViolationCode,
  target: string,
  expected: string,
  actual: string
): Breach => ({ code, target, expected, actual });

export const schemaOps = { breach };

export const PENDING: Attempt = {
  phase: "pending",
  local: null,
  nowMs: 0,
  steps: 0,
  wrote: false,
  lost: null,
  epochFloor: 0,
  nonceFloor: -1,
  versionFloor: -1,
  lifts: null,
  mustAccept: false,
  outcome: null,
};

export const decodeStep = S.decodeUnknownResult(SeamStep);
export const decodeSnapshots = S.decodeUnknownResult(A(SeamSnapshot));
export const decodeObservation = S.decodeUnknownResult(SeamObservation);

export const noneExercised = (): Record<SeamFault, number> => ({
  crash: 0,
  concurrency: 0,
  duplicate: 0,
  replay: 0,
  reorder: 0,
  "clock-skew": 0,
  "id-collision": 0,
  "stale-epoch": 0,
});

export interface ScenarioRequests {
  readonly requests: ReadonlyArray<{
    readonly atMs: number;
    readonly request: SeamRequest;
  }>;
}

export const AdversarialSeamScenarioBase = St({
  schemaVersion: L(ADVERSARIAL_SEAM_SCHEMA_VERSION),
  seamId: NE,
  faults: S.NonEmptyArray(SeamFault),
  pools: A(St({ pool: NE, cap: Nat })),
  requests: S.NonEmptyArray(St({ atMs: Nat, request: SeamRequest })).check(
    S.isMaxLength(8)
  ),
  ttlMs: Pos,
  nonceWindow: Pos,
  clockSkewsMs: S.NonEmptyArray(S.Int).check(S.isMaxLength(4)),
  maxCrashes: Nat.check(S.isLessThanOrEqualTo(2)),
  maxStepsPerAttempt: Pos,
  maxStates: Pos.check(S.isLessThanOrEqualTo(1_000_000)),
});

export interface BuildVerdictInput {
  readonly seamId: string;
  readonly states: number;
  readonly transactions: number;
  readonly exercised: Readonly<Record<SeamFault, number>>;
  readonly violations: ReadonlyArray<AdversarialSeamFinding>;
}
