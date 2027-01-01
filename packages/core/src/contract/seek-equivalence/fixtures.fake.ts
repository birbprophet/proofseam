import { assert } from "@effect/vitest";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Result from "effect/Result";
import * as S from "effect/Schema";

export const codesOf = (v: C.SeekEquivalenceVerdict) =>
  Arr.dedupe(Arr.map(v.violations, (f) => f.code));

export const assertValidVerdict = (v: C.SeekEquivalenceVerdict) => {
  assert.isTrue(Result.isSuccess(S.decodeResult(C.SeekEquivalenceVerdict)(v)));
  assert.strictEqual(v.accepted, v.violations.length === 0);
  if (v.accepted) assert.isNull(v.failureWitness);
  assert.match(v.verdictDigest, /^sha256:[0-9a-f]{64}$/u);
};

export const makeTimelineEngine = (o: {
  readonly triggerTick: number;
  readonly bugForgetLastEmittedTick?: boolean;
  readonly bugStaleCacheOnZero?: boolean;
  readonly bugNonDeterministicSeed?: () => number;
}): C.SeekableEngine => {
  let tick = 0;
  let pos = 0;
  let lastEmittedTick = -1;
  let staleOffset = 0;
  const jitter = o.bugNonDeterministicSeed ? o.bugNonDeterministicSeed() : 0;

  const computeAt = (t: number) => {
    const nextPos = t * 3 + jitter + staleOffset;
    const emitted: Array<{ readonly kind: string; readonly tick: number }> = [];
    if (t >= o.triggerTick && lastEmittedTick < o.triggerTick) {
      emitted.push({ kind: "milestone", tick: o.triggerTick });
      lastEmittedTick = t;
    }
    return { nextPos, emitted };
  };

  let lastEvents: ReadonlyArray<unknown> = [];

  const advanceTo = (target: number): C.SeekObservation => {
    const savedLastEmitted = lastEmittedTick;
    const savedStale = staleOffset;
    tick = 0;
    pos = 0;
    lastEmittedTick = o.bugForgetLastEmittedTick ? savedLastEmitted : -1;
    staleOffset = o.bugStaleCacheOnZero && target === 0 ? savedStale + 1 : 0;
    lastEvents = [];
    if (target === 0) {
      const r = computeAt(0);
      pos = r.nextPos;
      lastEvents = r.emitted;
      return { tick: 0, state: { pos, tick: 0 }, events: lastEvents };
    }
    for (let t = 1; t <= target; t += 1) {
      tick = t;
      const r = computeAt(t);
      pos = r.nextPos;
      lastEvents = r.emitted;
    }
    return { tick, state: { pos, tick }, events: lastEvents };
  };

  return {
    observe: () => {
      const r =
        tick === 0 ? computeAt(0) : { nextPos: pos, emitted: lastEvents };
      pos = r.nextPos;
      lastEvents = r.emitted;
      return { tick, state: { pos, tick }, events: lastEvents };
    },
    step: () => {
      tick += 1;
      const r = computeAt(tick);
      pos = r.nextPos;
      lastEvents = r.emitted;
      return { tick, state: { pos, tick }, events: lastEvents };
    },
    seek: (targetTick: number) => advanceTo(targetTick),
  };
};

export const makeFaultableEngine = (opts: {
  readonly triggerTick: number;
  readonly swallowFault?: boolean;
  readonly throwArbitraryFault?: boolean;
  readonly untypedFaultRejection?: boolean;
  readonly wrongFaultId?: boolean;
  readonly leakStateAfterFault?: boolean;
  readonly leakTinyStateBias?: number;
  readonly leakEventAfterFault?: boolean;
  readonly leakTinyEventBias?: number;
  readonly omitHandler?: boolean;
}): C.SeekableEngine => {
  let tick = 0;
  let pos = 0;
  let lastEmittedTick = -1;
  let leakedBias = 0;
  let leakedGhostEvent = false;
  let leakedEventBias = 0;

  const computeAt = (t: number) => {
    const nextPos = t * 3 + leakedBias;
    const emitted: Array<{
      readonly kind: string;
      readonly tick: number;
      readonly delta?: number;
    }> = [];
    if (t >= opts.triggerTick && lastEmittedTick < opts.triggerTick) {
      emitted.push({
        kind: "milestone",
        tick: opts.triggerTick,
        delta: 1 + leakedEventBias,
      });
      lastEmittedTick = t;
    }
    if (leakedGhostEvent) {
      emitted.push({ kind: "stale-fault-residue", tick: t });
    }
    return { nextPos, emitted };
  };

  let lastEvents: ReadonlyArray<unknown> = [];

  const makeObs = (): C.SeekObservation => ({
    tick,
    state: {
      pos: C.encodeIeee754F64(pos, leakedBias === 0 ? "clean" : "contaminated"),
      tick,
    },
    events: lastEvents,
  });

  const advanceTo = (target: number): C.SeekObservation => {
    tick = 0;
    pos = 0;
    lastEmittedTick = -1;
    lastEvents = [];
    if (target === 0) {
      const r = computeAt(0);
      pos = r.nextPos;
      lastEvents = r.emitted;
      return makeObs();
    }
    for (let t = 1; t <= target; t += 1) {
      tick = t;
      const r = computeAt(t);
      pos = r.nextPos;
      lastEvents = r.emitted;
    }
    return makeObs();
  };

  const base: C.SeekableEngine = {
    observe: () => {
      const r =
        tick === 0 ? computeAt(0) : { nextPos: pos, emitted: lastEvents };
      pos = r.nextPos;
      lastEvents = r.emitted;
      return makeObs();
    },
    step: () => {
      tick += 1;
      const r = computeAt(tick);
      pos = r.nextPos;
      lastEvents = r.emitted;
      return makeObs();
    },
    seek: (targetTick: number) => advanceTo(targetTick),
  };

  if (opts.omitHandler) return base;
  return {
    ...base,
    attemptFailedLoad: (faultId: string) => {
      if (opts.leakStateAfterFault) leakedBias = 0.5;
      if (opts.leakTinyStateBias !== undefined)
        leakedBias = opts.leakTinyStateBias;
      if (opts.leakEventAfterFault) leakedGhostEvent = true;
      if (opts.leakTinyEventBias !== undefined)
        leakedEventBias = opts.leakTinyEventBias;
      if (opts.throwArbitraryFault) {
        throw new TypeError("unexpected null deref during load");
      }
      if (opts.swallowFault) return Result.succeed(undefined);
      if (opts.untypedFaultRejection) {
        return Result.fail({
          _tag: "load-rejected",
          faultId,
          reason: "   ",
        });
      }
      if (opts.wrongFaultId) {
        return Result.fail({
          _tag: "load-rejected",
          faultId: "different-fault-id",
          reason: "wrong attribution",
        });
      }
      return Result.fail({
        _tag: "load-rejected",
        faultId,
        reason: "corrupt-snapshot-header",
        code: "E_CORRUPT_HEADER",
      });
    },
  };
};
