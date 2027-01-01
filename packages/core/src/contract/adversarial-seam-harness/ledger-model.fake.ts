import * as Arr from "effect/Array";
import * as Rec from "effect/Record";
import * as S from "effect/Schema";

import type * as C from "../adversarial-seam-harness.ts";

export type LedgerGrant = {
  readonly client: string;
  readonly externalId: string;
  readonly pool: string;
  readonly amount: number;
};

export type LedgerEvent = {
  readonly eventId: string;
  readonly stream: string;
  readonly nonce: number;
  readonly subject: string;
  readonly version: number;
};

export interface Ledger {
  readonly journal: Readonly<Record<string, S.Json>> | null;
  readonly boots: number;
  readonly spent: Readonly<Record<string, number>>;
  readonly grants: ReadonlyArray<LedgerGrant>;
  readonly events: ReadonlyArray<LedgerEvent>;
  readonly subjects: Readonly<Record<string, number>>;
  readonly gov: {
    readonly epoch: number;
    readonly mode: C.SeamMode;
    readonly proposalId: string | null;
    readonly atMs: number;
  };
}

export class LedgerDown extends S.TaggedError<
  LedgerDown,
  { readonly brand: unique symbol }
>()("LedgerDown", { reason: S.String }) {}

export interface Plan {
  readonly writes: ReadonlyArray<readonly [string, S.Json]>;
  readonly undo?: Readonly<Record<string, S.Json>>;
}

export const FAULTS = [
  "none",
  "acceptsStale",
  "checksLast",
  "acceptsTwice",
  "resumedBulk",
  "trustsPendingResume",
  "trustsStaleResume",
  "withdrawsResume",
  "earlyResume",
  "lazyRecovery",
  "inventsOnRecover",
  "lateRead",
  "undoesOnRetry",
  "secondCrash",
  "mutatesLater",
  "noJournal",
  "noLock",
  "staleCheck",
  "ignoreCap",
  "ignoreIdentity",
  "globalExternalId",
  "conflictingPayload",
  "ignoreTtl",
  "ttlInclusive",
  "ignoreNonce",
  "narrowNonceWindow",
  "wideNonceWindow",
  "flickersActive",
  "flickersNewer",
  "overwriteSubject",
  "ignoreEpoch",
  "equalEpoch",
  "clockOrdered",
  "ignoreHalt",
  "refuseAll",
  "strandedLock",
  "neverDone",
  "countsForever",
  "silentTransaction",
  "forgetsOnRecover",
  "replaysOnRecover",
  "bulkRecover",
  "reportsLost",
  "appliesRefused",
  "hiddenState",
  "mutatesInput",
  "mutatesRequest",
  "throws",
  "notCloneable",
  "malformedStep",
  "wrongObservation",
] as const;

export type Fault = (typeof FAULTS)[number];

export const INITIAL = {
  journal: null,
  boots: 0,
  spent: { sponsor: 0 },
  grants: [],
  events: [],
  subjects: {},
  gov: { epoch: 0, mode: "active", proposalId: null, atMs: 0 },
} as const;

export const OPEN_GOV = {
  epoch: 0,
  mode: "active",
  proposalId: null,
  atMs: 0,
} as const;

type Decision =
  | { readonly outcome: "duplicate" | "refused" }
  | { readonly writes: ReadonlyArray<readonly [string, S.Json]> };

const REFUSED: Decision = { outcome: "refused" };
const DUPLICATE: Decision = { outcome: "duplicate" };

const isPlainRecord = (v: unknown): v is Readonly<Record<string, unknown>> =>
  typeof v === "object" && v !== null && !Arr.isArray(v);

const isJsonRecord = (v: unknown): v is Readonly<Record<string, S.Json>> =>
  isPlainRecord(v);

const isIntMap = (v: unknown): v is Readonly<Record<string, number>> => {
  if (!isPlainRecord(v)) return false;
  for (const k in v) {
    if (!Rec.has(v, k)) continue;
    const n = v[k];
    if (typeof n !== "number" || !Number.isInteger(n)) return false;
  }
  return true;
};

const isGrants = (v: unknown): v is ReadonlyArray<LedgerGrant> => {
  if (!Arr.isArray(v)) return false;
  for (let i = 0; i < v.length; i += 1) {
    const g = v[i];
    if (
      !isPlainRecord(g) ||
      typeof g["client"] !== "string" ||
      typeof g["externalId"] !== "string" ||
      typeof g["pool"] !== "string" ||
      typeof g["amount"] !== "number" ||
      !Number.isInteger(g["amount"])
    )
      return false;
  }
  return true;
};

const isEvents = (v: unknown): v is ReadonlyArray<LedgerEvent> => {
  if (!Arr.isArray(v)) return false;
  for (let i = 0; i < v.length; i += 1) {
    const e = v[i];
    if (
      !isPlainRecord(e) ||
      typeof e["eventId"] !== "string" ||
      typeof e["stream"] !== "string" ||
      typeof e["nonce"] !== "number" ||
      !Number.isInteger(e["nonce"]) ||
      typeof e["subject"] !== "string" ||
      typeof e["version"] !== "number" ||
      !Number.isInteger(e["version"])
    )
      return false;
  }
  return true;
};

const isSeamMode = (v: unknown): v is C.SeamMode =>
  v === "active" || v === "paused" || v === "halted";

const parseLedger = (durable: C.SeamDurable): Ledger => {
  const { journal, boots, spent, grants, events, subjects, gov } = durable;
  if (journal !== null && !isJsonRecord(journal))
    throw new Error("invalid journal");
  if (typeof boots !== "number" || !Number.isInteger(boots))
    throw new Error("invalid boots");
  if (!isPlainRecord(gov)) throw new Error("invalid gov");
  const { epoch, mode, proposalId, atMs } = gov;
  if (
    typeof epoch !== "number" ||
    !Number.isInteger(epoch) ||
    !isSeamMode(mode) ||
    (proposalId !== null && typeof proposalId !== "string") ||
    typeof atMs !== "number" ||
    !Number.isInteger(atMs)
  )
    throw new Error("invalid gov fields");
  if (
    !isIntMap(spent) ||
    !isGrants(grants) ||
    !isEvents(events) ||
    !isIntMap(subjects)
  )
    throw new Error("invalid ledger collections");
  return {
    journal,
    boots,
    spent,
    grants,
    events,
    subjects,
    gov: { epoch, mode, proposalId, atMs },
  };
};

const decodedLedgers = new WeakMap<C.SeamDurable, Ledger>();

const readLedger = (durable: C.SeamDurable): Ledger => {
  if (!Object.isFrozen(durable)) return parseLedger(durable);
  const cached = decodedLedgers.get(durable);
  if (cached !== undefined) return cached;
  const ledger = parseLedger(durable);
  decodedLedgers.set(durable, ledger);
  return ledger;
};

const isPlan = (v: unknown): v is Plan =>
  isPlainRecord(v) && Arr.isArray(v["writes"]);

const applyWrites = (
  durable: C.SeamDurable,
  writes: ReadonlyArray<readonly [string, S.Json]>
): C.SeamDurable => {
  const next = { ...durable };
  for (let i = 0; i < writes.length; i += 1) {
    const entry = writes[i];
    if (entry !== undefined) next[entry[0]] = entry[1];
  }
  return next;
};

const writesRecord = (
  writes: ReadonlyArray<readonly [string, S.Json]>
): Record<string, S.Json> => {
  const out: Record<string, S.Json> = {};
  for (let i = 0; i < writes.length; i += 1) {
    const entry = writes[i];
    if (entry !== undefined) out[entry[0]] = entry[1];
  }
  return out;
};

const decide = (
  fault: Fault,
  scenario: C.AdversarialSeamScenario,
  db: Ledger,
  { request: r, nowMs }: C.SeamStepInput
): Decision => {
  if (fault === "refuseAll") return REFUSED;
  const unchecked = fault === "checksLast";
  if (r._tag === "govern") {
    const newer =
      fault === "clockOrdered"
        ? nowMs >= db.gov.atMs
        : r.epoch > db.gov.epoch ||
          (fault === "equalEpoch" && r.epoch === db.gov.epoch) ||
          unchecked ||
          fault === "ignoreEpoch";
    if (!newer) return REFUSED;
    const { epoch, mode, proposalId } = r;
    return { writes: [["gov", { epoch, mode, proposalId, atMs: nowMs }]] };
  }
  if (r._tag === "spend") {
    let twin: LedgerGrant | undefined;
    for (let i = 0; i < db.grants.length; i += 1) {
      const g = db.grants[i];
      if (
        g !== undefined &&
        g.externalId === r.externalId &&
        (g.client === r.client || fault === "globalExternalId")
      ) {
        twin = g;
        break;
      }
    }
    if (twin !== undefined && fault === "undoesOnRetry")
      return {
        writes: [
          ["spent", { ...db.spent, [r.pool]: 0 }],
          ["grants", []],
        ],
      };
    if (twin !== undefined && fault !== "ignoreIdentity")
      return twin.amount === r.amount || fault === "conflictingPayload"
        ? DUPLICATE
        : REFUSED;
    if (db.gov.mode !== "active" && fault !== "ignoreHalt" && !unchecked)
      return REFUSED;
    let poolCap: number | undefined;
    for (let i = 0; i < scenario.pools.length; i += 1) {
      const p = scenario.pools[i];
      if (p !== undefined && p.pool === r.pool) {
        poolCap = p.cap;
        break;
      }
    }
    const spent = (db.spent[r.pool] ?? 0) + r.amount;
    if (poolCap === undefined) return REFUSED;
    if (spent > poolCap && fault !== "ignoreCap" && fault !== "appliesRefused")
      return REFUSED;
    const { client, externalId, pool, amount } = r;
    return {
      writes: [
        ["spent", { ...db.spent, [pool]: spent }],
        ["grants", [...db.grants, { client, externalId, pool, amount }]],
      ],
    };
  }
  const age = nowMs - r.issuedAtMs;
  const fresh =
    age >= 0 &&
    (fault === "ttlInclusive" ? age <= scenario.ttlMs : age < scenario.ttlMs);
  if (!fresh && fault !== "ignoreTtl" && !unchecked) return REFUSED;
  let newest = -1;
  let dupNonce = false;
  for (let i = 0; i < db.events.length; i += 1) {
    const e = db.events[i];
    if (e === undefined) continue;
    if (e.nonce > newest) newest = e.nonce;
    if (e.nonce === r.nonce) dupNonce = true;
  }
  let width = scenario.nonceWindow;
  if (fault === "narrowNonceWindow") width = 1;
  if (fault === "wideNonceWindow" || unchecked) width = 100;
  if (r.nonce <= newest - width && fault !== "ignoreNonce") return REFUSED;
  if (dupNonce && fault !== "ignoreNonce") return DUPLICATE;
  const { eventId, stream, nonce, subject, version } = r;
  const current = db.subjects[subject] ?? -1;
  if (
    version <= current &&
    fault !== "acceptsStale" &&
    fault !== "overwriteSubject" &&
    fault !== "ignoreNonce" &&
    !unchecked
  )
    return REFUSED;
  return {
    writes: [
      ["events", [...db.events, { eventId, stream, nonce, subject, version }]],
      [
        "subjects",
        {
          ...db.subjects,
          [subject]:
            fault === "overwriteSubject" ? version : Math.max(current, version),
        },
      ],
    ],
  };
};

export const ledgerModelOps = {
  applyWrites,
  decide,
  isPlan,
  readLedger,
  writesRecord,
};
