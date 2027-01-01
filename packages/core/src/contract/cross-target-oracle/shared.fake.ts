import { assert } from "@effect/vitest";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Result from "effect/Result";
import * as S from "effect/Schema";

import type { Tape } from "../../tape-replay.fake.ts";

export const codesOf = (v: C.CrossTargetOracleVerdict) =>
  Arr.dedupe(Arr.map(v.violations, (f) => f.code));

export const assertValidVerdict = (v: C.CrossTargetOracleVerdict) => {
  assert.isTrue(
    Result.isSuccess(S.decodeResult(C.CrossTargetOracleVerdict)(v))
  );
  assert.strictEqual(v.accepted, v.violations.length === 0);
  if (v.accepted) assert.isNull(v.firstMismatch);
  assert.match(v.verdictDigest, /^sha256:[0-9a-f]{64}$/u);
};

const permute = <T>(t: Tape, xs: ReadonlyArray<T>): ReadonlyArray<T> => {
  const out = [...xs];
  for (let i = out.length - 1; i > 0; i -= 1) {
    const j = t.int(0, i);
    const a = out[i];
    const b = out[j];
    if (a !== undefined && b !== undefined) {
      out[i] = b;
      out[j] = a;
    }
  }
  return out;
};

const pair = (a: unknown, b: unknown, tolerance?: unknown) =>
  C.evaluateCrossTargetOracle({
    schemaVersion: C.CROSS_TARGET_ORACLE_SCHEMA_VERSION,
    seamId: "ieee754/edge",
    declaredTargets: ["native-rust", "wasm"],
    ...(tolerance === undefined ? {} : { tolerance }),
    traces: [
      {
        target: "native-rust",
        status: "ok",
        steps: [{ tick: 0, state: { v: a }, events: [] }],
      },
      {
        target: "wasm",
        status: "ok",
        steps: [{ tick: 0, state: { v: b }, events: [] }],
      },
    ],
  });

export const simulateBouncing = (o: {
  readonly steps: number;
  readonly entityCount: number;
  readonly limit: number;
  readonly negLimitBugEntity?: number;
}): ReadonlyArray<C.CrossTargetStep> => {
  const xs = Arr.makeBy(o.entityCount, (i) =>
    i % 2 === 0 ? -o.limit + i : o.limit - i
  );
  const vs: Array<number> = Arr.makeBy(o.entityCount, (i) =>
    i % 2 === 0 ? -1 : 1
  );
  const out: Array<C.CrossTargetStep> = [];
  for (let tick = 0; tick < o.steps; tick += 1) {
    const entities: Array<{ readonly id: number; readonly x: number }> = [];
    const events: Array<{ readonly kind: string; readonly entity: number }> =
      [];
    for (let i = 0; i < o.entityCount; i += 1) {
      let nextX = (xs[i] ?? 0) + (vs[i] ?? 1);
      if (nextX > o.limit) {
        nextX = o.limit;
        vs[i] = -(vs[i] ?? 1);
        events.push({ kind: "hit-pos-limit", entity: i });
      } else if (nextX < -o.limit) {
        nextX = o.negLimitBugEntity === i ? -o.limit + 0.25 : -o.limit;
        vs[i] = -(vs[i] ?? -1);
        events.push({ kind: "hit-neg-limit", entity: i });
      }
      xs[i] = nextX;
      entities.push({ id: i, x: nextX });
    }
    out.push({ tick, state: { entities }, events });
  }
  return out;
};

export const oracleTestOps = {
  pair,
  permute,
};
