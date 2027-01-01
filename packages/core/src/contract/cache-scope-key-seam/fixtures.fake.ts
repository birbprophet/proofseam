import { assert } from "@effect/vitest";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as S from "effect/Schema";

export const VALID_DIMENSIONS: ReadonlyArray<C.CacheScopeDimension> = [
  { name: "network", role: "scope" },
  { name: "program", role: "scope" },
  { name: "pool", role: "entity" },
  { name: "severity", role: "severity" },
  { name: "sign", role: "sign" },
];

export const VALID_SCOPES: ReadonlyArray<C.CacheScopeProfile> = [
  {
    id: "quote-cache-scope",
    requiredDimensions: ["network", "program", "pool"],
  },
  {
    id: "alert-dedup-scope",
    requiredDimensions: ["network", "program"],
  },
];

export const VALID_QUOTE_CACHE: C.CacheScopeEntry = {
  id: "quote-cache",
  kind: "cache-key",
  scopeId: "quote-cache-scope",
  encoding: "delimiter",
  delimiter: ":",
  template: "quote:${network}:${program}:${pool}",
  components: [
    { name: "network", dimension: "network", binding: "dynamic" },
    { name: "program", dimension: "program", binding: "dynamic" },
    { name: "pool", dimension: "pool", binding: "dynamic" },
  ],
};

export const VALID_ALERT_DEDUP: C.CacheScopeEntry = {
  id: "balance-alert",
  kind: "dedup-fingerprint",
  scopeId: "alert-dedup-scope",
  encoding: "delimiter",
  delimiter: "|",
  template: "alert|${network}|${program}|${severity}|${sign}",
  components: [
    { name: "network", dimension: "network", binding: "dynamic" },
    { name: "program", dimension: "program", binding: "dynamic" },
    { name: "severity", dimension: "severity", binding: "dynamic" },
    { name: "sign", dimension: "sign", binding: "dynamic" },
  ],
  stateTransitions: [
    { state: "surplus_state", severity: "surplus", sign: "positive" },
    { state: "deficit_state", severity: "deficit", sign: "negative" },
    { state: "warn_drift", severity: "warn", sign: "negative" },
    { state: "critical_breach", severity: "critical", sign: "negative" },
  ],
};

export const VALID_INPUT: C.CacheScopeKeyInput = {
  schemaVersion: C.CACHE_SCOPE_KEY_SCHEMA_VERSION,
  seamId: "multi-scope-worker",
  dimensions: VALID_DIMENSIONS,
  scopes: VALID_SCOPES,
  entries: [VALID_QUOTE_CACHE, VALID_ALERT_DEDUP],
};

export const codesOf = (v: C.CacheScopeKeyVerdict): ReadonlyArray<string> =>
  Arr.map(v.violations, (f) => f.code);

export const assertValidVerdict = (v: C.CacheScopeKeyVerdict): void => {
  assert.isTrue(S.is(C.CacheScopeKeyVerdict)(v), JSON.stringify(v));
  assert.strictEqual(v.accepted, v.violations.length === 0);
};
