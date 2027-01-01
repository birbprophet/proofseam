import type * as Effect from "effect/Effect";
import * as S from "effect/Schema";

import { WellFormedString as NE } from "./text.ts";

export const RECONCILIATION_CONVERGENCE_SCHEMA_VERSION =
  "reconciliation-convergence/1" as const;

const { Struct: St, Array: A, Literals: Lit } = S;
const Nat = S.Int.check(S.isGreaterThanOrEqualTo(0));
const Pos = S.Int.check(S.isGreaterThanOrEqualTo(1));

export const ReconciliationState = St({
  state: NE,
  external: S.NullOr(NE),
});
export type ReconciliationState = typeof ReconciliationState.Type;

export const ReconciliationItem = St({ key: NE, atMs: Nat, state: NE });
export type ReconciliationItem = typeof ReconciliationItem.Type;

export const ReconciliationRecord = St({ key: NE, state: NE });
export type ReconciliationRecord = typeof ReconciliationRecord.Type;

export const ReconciliationWrite = S.TaggedUnion({
  create: { key: NE, state: NE },
  set: { key: NE, state: S.NullOr(NE) },
});
export type ReconciliationWrite = typeof ReconciliationWrite.Type;

export class ReconciliationAckLost extends S.TaggedError<
  ReconciliationAckLost,
  { readonly brand: unique symbol }
>()("ReconciliationAckLost", { op: Pos }) {}

export interface ReconciliationTickInput {
  readonly cache: S.Json;
  readonly truth: ReadonlyArray<ReconciliationItem>;
  readonly external: ReadonlyArray<ReconciliationRecord>;
  readonly nowMs: number;
  readonly write: (
    write: ReconciliationWrite
  ) => Effect.Effect<void, ReconciliationAckLost>;
  readonly save: (cache: S.Json) => Effect.Effect<void, ReconciliationAckLost>;
}

export interface ReconciliationSeam<E = never, R = never> {
  readonly empty: S.Json;
  readonly tick: (input: ReconciliationTickInput) => Effect.Effect<void, E, R>;
}

export const ReconciliationFault = St({
  op: Pos,
  kind: Lit(["lost-ack", "lost-request", "crash"]),
});
export type ReconciliationFault = typeof ReconciliationFault.Type;

export const ReconciliationWitnessStep = S.TaggedUnion({
  flip: { key: NE, state: NE },
  wait: { nowMs: Nat },
  tick: {
    cache: Lit(["saved", "empty"]),
    fault: S.NullOr(ReconciliationFault),
  },
});
export type ReconciliationWitnessStep = typeof ReconciliationWitnessStep.Type;

export const ReconciliationViolationCode = Lit([
  "invalid-input",
  "adapter-failure",
  "nondeterministic-adapter",
  "desired-divergence",
  "cold-start-divergence",
  "lost-ack-divergence",
  "missed-flip",
  "state-budget-exceeded",
]);
export type ReconciliationViolationCode =
  typeof ReconciliationViolationCode.Type;

export const ReconciliationFinding = St({
  code: ReconciliationViolationCode,
  target: NE,
  expected: NE,
  actual: NE,
  probeAgeMs: S.NullOr(Nat),
  initialState: S.NullOr(NE),
  witness: A(ReconciliationWitnessStep),
});
export type ReconciliationFinding = typeof ReconciliationFinding.Type;
