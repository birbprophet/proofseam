import {
  EventMatcher,
  KeyedIsolation,
  LatchedProperty,
  SafeDotPath,
  StatePredicate,
} from "@proofseam/core/witness/stateful-drift";
import * as S from "effect/Schema";

export const STRICT = { onExcessProperty: "error" } as const;

export const decKeyed = S.decodeUnknownResult(KeyedIsolation);
export const decLatched = S.decodeUnknownResult(LatchedProperty);
export const decPath = S.decodeUnknownResult(SafeDotPath);
export const decPred = S.decodeUnknownResult(StatePredicate);
export const decMatcher = S.decodeUnknownResult(EventMatcher);

export type BallEntry = {
  readonly x: number;
  readonly scored: boolean;
};

const buildNested = (
  nested: boolean,
  balls: Readonly<Record<string, S.Json>>
): S.Json => (nested ? { world: { balls } } : balls);

export const protoMap = (
  protoKey: "__proto__" | "constructor" | "prototype"
): S.Json => {
  const obj = { ballA: { x: 1 }, ballB: { x: 2 } };
  Object.defineProperty(obj, protoKey, {
    value: { polluted: true },
    enumerable: true,
    configurable: true,
    writable: true,
  });
  return obj;
};

export const statefulDriftOps = { buildNested };
