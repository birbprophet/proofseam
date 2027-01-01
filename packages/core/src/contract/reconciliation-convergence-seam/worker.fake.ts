import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Rec from "effect/Record";
import type * as S from "effect/Schema";

import type * as C from "../reconciliation-convergence-seam.ts";
import {
  type Failure,
  forgedWrite,
  type Kind,
  WorkerDown,
} from "./shared.fake.ts";

type CacheMode = "none" | "cursor" | "known" | "latched" | "settledAt";
const isPlainRecord = (v: unknown): v is Readonly<Record<string, unknown>> =>
  typeof v === "object" && v !== null && !Arr.isArray(v);
const readCursor = (v: unknown): number => {
  if (typeof v !== "number" || !Number.isInteger(v))
    throw new Error("invalid cursor");
  return v;
};
const readKnown = (v: unknown): Record<string, string | null> => {
  if (!isPlainRecord(v)) throw new Error("invalid known");
  const out: Record<string, string | null> = {};
  for (const k in v) {
    if (!Rec.has(v, k)) continue;
    const val = v[k];
    if (val !== null && typeof val !== "string")
      throw new Error("invalid known");
    out[k] = val;
  }
  return out;
};
const readLatched = (v: unknown): Set<string> => {
  if (!Arr.isArray(v)) throw new Error("invalid latched");
  const out = new Set<string>();
  for (let i = 0; i < v.length; i += 1) {
    const val = v[i];
    if (typeof val !== "string") throw new Error("invalid latched");
    out.add(val);
  }
  return out;
};
const readSettledAt = (v: unknown): Record<string, number> => {
  if (!isPlainRecord(v)) throw new Error("invalid settledAt");
  const out: Record<string, number> = {};
  for (const k in v) {
    if (!Rec.has(v, k)) continue;
    const val = v[k];
    if (typeof val !== "number" || !Number.isInteger(val))
      throw new Error("invalid settledAt");
    out[k] = val;
  }
  return out;
};
const cacheModeOf = (kind: Kind): CacheMode => {
  if (kind === "cursor") return "cursor";
  if (kind === "settledLatch") return "settledAt";
  if (
    kind === "cacheLatch" ||
    kind === "trustsPending" ||
    kind === "handledOnce"
  )
    return "latched";
  if (
    kind === "mutatesSaved" ||
    kind === "windowCached" ||
    kind === "createsBlind" ||
    kind === "assumesDone" ||
    kind === "staleCache" ||
    kind === "diffsCache" ||
    kind === "savesFirst" ||
    kind === "ignoresLostAck"
  )
    return "known";
  return "none";
};
const emptyCacheFor = (mode: CacheMode): S.Json => {
  if (mode === "cursor") return -1;
  if (mode === "latched") return [];
  if (mode === "known" || mode === "settledAt") return {};
  return null;
};

const worker = (
  kind: Kind,
  scenario: C.ReconciliationScenario,
  skips: (ageMs: number) => boolean = () => false
): C.ReconciliationSeam<Failure> => {
  const remembered = new Set<string>();
  let leaked: C.ReconciliationTickInput["write"] | undefined;
  const goals = new Map<string, string | null>();
  for (const s of scenario.states) goals.set(s.state, s.external);
  const goalOf = (state: string): string | null => goals.get(state) ?? null;
  const mode = cacheModeOf(kind);
  const isBlind = (ageMs: number, atMs: number, cursor: number): boolean => {
    if (kind === "window" || kind === "windowCached") return ageMs >= 1;
    if (kind === "almostHorizon") return ageMs >= scenario.horizonMs - 1;
    if (kind === "hole") return ageMs === 1;
    return kind === "cursor" ? atMs <= cursor : skips(ageMs);
  };
  const isCacheDriven =
    kind === "diffsCache" ||
    kind === "savesFirst" ||
    kind === "ignoresLostAck" ||
    kind === "createsBlind";
  const isLatching = kind === "cacheLatch" || kind === "trustsPending";
  const tick = Effect.fnUntraced(function* (
    input: C.ReconciliationTickInput
  ): Effect.fn.Return<void, Failure> {
    if (kind === "throws") return yield* Effect.die("worker bug");
    if (kind === "fails") return yield* WorkerDown.make({});
    const cursor = mode === "cursor" ? readCursor(input.cache) : -1;
    const prevKnown = mode === "known" ? readKnown(input.cache) : null;
    let known: Record<string, string | null> | null = prevKnown;
    if (
      prevKnown !== null &&
      (kind === "assumesDone" || kind === "createsBlind")
    )
      known = { ...prevKnown };
    const latched = mode === "latched" ? readLatched(input.cache) : null;
    const settledAt = mode === "settledAt" ? readSettledAt(input.cache) : null;
    const { external, nowMs, save } = input;
    leaked ??= input.write;
    const write = kind === "leaksPort" ? leaked : input.write;
    const put = (request: C.ReconciliationWrite) => {
      if (kind === "retries" || kind === "doublesOnRetry")
        return Effect.catch(write(request), () => write(request));
      if (kind === "ignoresLostAck" || kind === "assumesDone")
        return Effect.catch(write(request), () => Effect.void);
      if (kind === "malformedRetry")
        return Effect.catch(write(request), () =>
          write(forgedWrite({ _tag: "set", key: "" }))
        );
      return write(request);
    };
    const snapshot = (): S.Json => {
      if (mode === "cursor") return nowMs;
      if (mode === "known" && known !== null) return { ...known };
      if (mode === "latched" && latched !== null) return [...latched];
      if (mode === "settledAt" && settledAt !== null) return { ...settledAt };
      return null;
    };
    const plan: Array<C.ReconciliationWrite> = [];
    for (let i = 0; i < input.truth.length; i += 1) {
      const item = input.truth[i];
      if (item === undefined) continue;
      const { key, atMs, state } = item;
      let matchCount = 0;
      let singleState: string | null = null;
      let hasClosed = false;
      for (let j = 0; j < external.length; j += 1) {
        const r = external[j];
        if (r !== undefined && r.key === key) {
          matchCount += 1;
          singleState = r.state;
          if (r.state === "closed") hasClosed = true;
        }
      }
      const goal =
        kind === "staleCache" && known !== null && key in known
          ? (known[key] ?? null)
          : goalOf(state);
      const isSettled =
        goal === null
          ? matchCount === 0
          : matchCount === 1 && singleState === goal;
      const wasKnown = known !== null && key in known;
      const isRemembered = known !== null && (known[key] ?? null) === goal;
      if (isBlind(nowMs - atMs, atMs, cursor)) continue;
      if (isLatching && latched !== null && latched.has(key)) continue;
      const visit = `${key} ${state}`;
      if (kind === "handledOnce" && latched !== null && latched.has(visit))
        continue;
      if (kind === "handledOnce" && latched !== null) latched.add(visit);
      if (
        kind === "settledLatch" &&
        settledAt !== null &&
        nowMs - (settledAt[key] ?? nowMs) >= 1
      )
        continue;
      if (settledAt !== null) settledAt[key] ??= nowMs;
      if (kind === "cacheLatch" && state === "filled" && latched !== null)
        latched.add(key);
      if (kind === "externalLatch" && hasClosed) continue;
      if (kind === "neverRemoves" && goal === null) continue;
      if (kind === "hidden") {
        if (remembered.has(visit)) continue;
        remembered.add(visit);
      }
      if (known !== null) known[key] = goal;
      if (
        kind === "assumesDone" &&
        wasKnown &&
        prevKnown !== null &&
        prevKnown[key] === goal
      )
        continue;
      if (isCacheDriven ? isRemembered : isSettled && kind !== "rewrites")
        continue;
      const isCreated =
        goal !== null &&
        (kind === "createsBlind"
          ? !wasKnown || (prevKnown !== null && prevKnown[key] === null)
          : (kind === "creates" || kind === "doublesOnRetry") &&
            matchCount === 0);
      plan.push(
        isCreated
          ? { _tag: "create" as const, key, state: goal }
          : { _tag: "set" as const, key, state: goal }
      );
    }
    if (kind === "zombie")
      yield* write({ _tag: "set", key: "zombie", state: "open" });
    if (kind === "malformedWrite")
      yield* write(forgedWrite({ _tag: "set", key: "probe", state: 7 }));
    if (kind === "excessWrite")
      yield* write(
        forgedWrite({ _tag: "set", key: "probe", state: "open", note: "x" })
      );
    if (kind === "malformedCache") yield* save(Number.NaN);
    if (kind === "savesFirst") yield* save(snapshot());
    if (kind === "trustsPending") {
      if (latched !== null) for (const { key } of plan) latched.add(key);
      return yield* Effect.catch(
        Effect.gen(function* () {
          yield* save(snapshot());
          for (const req of plan) yield* put(req);
          latched?.clear();
          yield* save(snapshot());
        }),
        () => {
          latched?.clear();
          return save(snapshot());
        }
      );
    }
    if (kind === "overspends")
      for (let n = 1; n <= 9; n += 1) yield* save(null);
    for (const req of plan) yield* put(req);
    if (kind === "mutatesInput") {
      Reflect.set(input.truth, "length", 0);
      Reflect.set(input.external, "0", { key: "ghost", state: "open" });
    }
    if (mode !== "none" && kind !== "savesFirst") {
      const saved = snapshot();
      yield* save(saved);
      if (kind === "mutatesSaved") Reflect.set(Object(saved), "known", 3);
    }
  });
  return { empty: emptyCacheFor(mode), tick };
};

export const reconcileWorkerOps = {
  worker,
};
