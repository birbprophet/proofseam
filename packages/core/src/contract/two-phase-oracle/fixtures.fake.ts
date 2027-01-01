import { assert } from "@effect/vitest";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

export const phase1Codes = (v: C.CrossTargetDigestScanVerdict) =>
  Arr.dedupe(Arr.map(v.violations, (w) => w.code));

export const phase2Codes = (v: C.CrossTargetTickDrilldownVerdict) =>
  Arr.dedupe(Arr.map(v.violations, (w) => w.code));

export const twoPhaseCodes = (v: C.CrossTargetTwoPhaseVerdict) =>
  Arr.dedupe(Arr.map(v.violations, (w) => w.code));

export const assertValidPhase1 = (v: C.CrossTargetDigestScanVerdict) => {
  assert.isTrue(
    Result.isSuccess(S.decodeResult(C.CrossTargetDigestScanVerdict)(v))
  );
  assert.strictEqual(
    v.accepted,
    v.violations.length === 0 && v.firstDivergingTick === null
  );
  assert.match(v.verdictDigest, /^sha256:[0-9a-f]{64}$/u);
};

export const assertValidPhase2 = (v: C.CrossTargetTickDrilldownVerdict) => {
  assert.isTrue(
    Result.isSuccess(S.decodeResult(C.CrossTargetTickDrilldownVerdict)(v))
  );
  assert.strictEqual(v.accepted, v.violations.length === 0);
  assert.match(v.verdictDigest, /^sha256:[0-9a-f]{64}$/u);
};

export const assertValidTwoPhase = (v: C.CrossTargetTwoPhaseVerdict) => {
  assert.isTrue(
    Result.isSuccess(S.decodeResult(C.CrossTargetTwoPhaseVerdict)(v))
  );
  assert.strictEqual(v.accepted, v.violations.length === 0);
  assert.match(v.verdictDigest, /^sha256:[0-9a-f]{64}$/u);
};

const syntheticDigest = (tag: number, seed: number, tick: number): string => {
  const hi = Str.padStart(
    16,
    "0"
  )(((BigInt(tag) << 32n) ^ BigInt(seed)).toString(16));
  const lo = Str.padStart(
    16,
    "0"
  )(((BigInt(tick) * 2654435761n) & 0xffffffffffffffffn).toString(16));
  return `sha256:${hi}${lo}${hi}${lo}`;
};

const makeDigestTrace = (
  tickCount: number,
  seed: number,
  divergeTick?: number,
  saltTag = 1
): ReadonlyArray<C.TickDigestEntry> =>
  Arr.makeBy(tickCount, (tick) => ({
    tick,
    digest: syntheticDigest(
      divergeTick !== undefined && tick >= divergeTick ? saltTag + 10 : 1,
      seed,
      tick
    ),
  }));

export const twoPhaseOps = { makeDigestTrace, syntheticDigest };
