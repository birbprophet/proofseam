import { Buffer } from "node:buffer";

import * as Arr from "effect/Array";
import * as Num from "effect/Number";
import * as Order from "effect/Order";
import * as Rec from "effect/Record";
import type * as S from "effect/Schema";
import * as Str from "effect/String";

import { canonicalJson } from "../receipt.ts";
import { DEFAULT_STRICT_JSON_MAX_DEPTH } from "../strict-json.ts";

export const CONTRACT_LOCK_SCHEMA_VERSION = "contract-lock/1" as const;
export const MAX_CONTRACT_LOCK_MANIFEST_BYTES = 1_048_576;
export const MAX_GOVERNANCE_FILE_BYTES = 1_048_576;
export const MAX_GOVERNANCE_FILES = 256;

export const MAX_JSON_DEPTH = DEFAULT_STRICT_JSON_MAX_DEPTH;

export const FORBIDDEN_OBJECT_KEYS = new Set([
  "__proto__",
  "constructor",
  "prototype",
]);

const graphLimitError = (
  value: unknown,
  label = "ContractLockManifest",
  maxDepth = MAX_JSON_DEPTH
): string | undefined => {
  if (typeof value !== "object" || value === null) return undefined;
  const active = new Set<object>();
  const heights = new Map<object, number>();
  type Node = {
    readonly value: object;
    maxChildHeight: number;
  };
  type Frame =
    | {
        readonly kind: "enter";
        readonly value: unknown;
        readonly depth: number;
        readonly parent: Node | undefined;
      }
    | {
        readonly kind: "exit";
        readonly node: Node;
        readonly parent: Node | undefined;
      };
  const stack: Array<Frame> = [
    { kind: "enter", value, depth: 0, parent: undefined },
  ];
  while (stack.length > 0) {
    const frame = stack.pop();
    if (frame === undefined) break;
    if (frame.kind === "exit") {
      active.delete(frame.node.value);
      heights.set(frame.node.value, frame.node.maxChildHeight);
      if (frame.parent !== undefined) {
        const candidate = frame.node.maxChildHeight + 1;
        if (candidate > frame.parent.maxChildHeight)
          frame.parent.maxChildHeight = candidate;
      }
      continue;
    }
    const { value: current, depth, parent } = frame;
    if (typeof current !== "object" || current === null) continue;
    if (depth > maxDepth)
      return `${label} exceeds maximum nesting depth of ${String(maxDepth)}`;
    if (active.has(current)) return `${label} contains circular reference`;
    const knownHeight = heights.get(current);
    if (knownHeight !== undefined) {
      if (depth + knownHeight > maxDepth)
        return `${label} exceeds maximum nesting depth of ${String(maxDepth)}`;
      if (parent !== undefined) {
        const candidate = knownHeight + 1;
        if (candidate > parent.maxChildHeight)
          parent.maxChildHeight = candidate;
      }
      continue;
    }
    if (Object.getOwnPropertySymbols(current).length > 0)
      return `${label} contains unsupported symbol property`;
    active.add(current);
    const node: Node = { value: current, maxChildHeight: 0 };
    stack.push({ kind: "exit", node, parent });
    for (const key of Object.getOwnPropertyNames(current)) {
      const desc = Object.getOwnPropertyDescriptor(current, key);
      if (
        desc !== undefined &&
        typeof desc.value === "object" &&
        desc.value !== null
      ) {
        stack.push({
          kind: "enter",
          value: desc.value,
          depth: depth + 1,
          parent: node,
        });
      }
    }
  }
  return undefined;
};

export const isUnknownObj = (
  v: unknown
): v is Readonly<Record<string, S.Json>> =>
  typeof v === "object" && v !== null && !Arr.isArray(v);

const walkForbiddenKey = (
  value: unknown,
  initialSkipJobMapKeys: boolean,
  isForbidden: (key: string) => boolean
): boolean => {
  if (typeof value !== "object" || value === null) return false;
  const active = new Set<object>();
  const visitedNormal = new Set<object>();
  const visitedSkipJob = new Set<object>();
  type Frame =
    | {
        readonly kind: "enter";
        readonly val: unknown;
        readonly depth: number;
        readonly skipJobMapKeys: boolean;
      }
    | { readonly kind: "exit"; readonly val: object };
  const stack: Array<Frame> = [
    {
      kind: "enter",
      val: value,
      depth: 0,
      skipJobMapKeys: initialSkipJobMapKeys,
    },
  ];
  while (stack.length > 0) {
    const frame = stack.pop();
    if (frame === undefined) break;
    if (frame.kind === "exit") {
      active.delete(frame.val);
      continue;
    }
    const { val, depth, skipJobMapKeys } = frame;
    if (typeof val !== "object" || val === null) continue;
    if (depth > MAX_JSON_DEPTH || active.has(val)) return true;
    const visited = skipJobMapKeys ? visitedSkipJob : visitedNormal;
    if (visited.has(val)) continue;
    visited.add(val);
    active.add(val);
    stack.push({ kind: "exit", val });
    const isArr = Arr.isArray(val);
    for (const key of Object.getOwnPropertyNames(val)) {
      if (isForbidden(key)) return true;
      const desc = Object.getOwnPropertyDescriptor(val, key);
      if (desc === undefined) continue;
      if (
        !isArr &&
        skipJobMapKeys &&
        key === "jobMaxPermissions" &&
        isUnknownObj(desc.value)
      ) {
        const jobMap = desc.value;
        if (depth + 1 > MAX_JSON_DEPTH || active.has(jobMap)) return true;
        active.add(jobMap);
        stack.push({ kind: "exit", val: jobMap });
        for (const jobKey of Object.getOwnPropertyNames(jobMap)) {
          const jobDesc = Object.getOwnPropertyDescriptor(jobMap, jobKey);
          if (
            jobDesc !== undefined &&
            typeof jobDesc.value === "object" &&
            jobDesc.value !== null
          ) {
            stack.push({
              kind: "enter",
              val: jobDesc.value,
              depth: depth + 2,
              skipJobMapKeys: false,
            });
          }
        }
        continue;
      }
      if (typeof desc.value === "object" && desc.value !== null) {
        stack.push({
          kind: "enter",
          val: desc.value,
          depth: depth + 1,
          skipJobMapKeys: isArr ? skipJobMapKeys : false,
        });
      }
    }
  }
  return false;
};

const checkForbiddenManifestKey = (
  manifest: unknown,
  hasForbidden: (value: unknown, skipJob?: boolean) => boolean
): boolean => {
  if (typeof manifest !== "object" || manifest === null) return false;
  if (Arr.isArray(manifest)) return hasForbidden(manifest);
  const govDesc = Object.getOwnPropertyDescriptor(manifest, "governanceFiles");
  const isLegacy = govDesc === undefined || govDesc.value === undefined;
  if (!isLegacy) return hasForbidden(manifest);
  for (const key of Object.getOwnPropertyNames(manifest)) {
    const desc = Object.getOwnPropertyDescriptor(manifest, key);
    if (desc === undefined) continue;
    if (key === "workflows") {
      if (hasForbidden(desc.value, true)) return true;
      continue;
    }
    const probe = Object.defineProperty({}, key, {
      value: desc.value,
      enumerable: true,
      configurable: true,
      writable: true,
    });
    if (hasForbidden(probe)) return true;
  }
  return false;
};

const checkForbiddenGateInputKey = (
  input: unknown,
  hasForbidden: (value: unknown, skipJob?: boolean) => boolean,
  hasForbiddenManifest: (manifest: unknown) => boolean
): boolean => {
  if (typeof input !== "object" || input === null || Arr.isArray(input))
    return hasForbidden(input);
  for (const key of Object.getOwnPropertyNames(input)) {
    const desc = Object.getOwnPropertyDescriptor(input, key);
    if (desc === undefined) continue;
    if (key === "manifest" || key === "baseManifest") {
      if (hasForbiddenManifest(desc.value)) return true;
      continue;
    }
    const probe = Object.defineProperty({}, key, {
      value: desc.value,
      enumerable: true,
      configurable: true,
      writable: true,
    });
    if (hasForbidden(probe)) return true;
  }
  return false;
};

const manifestSizeExceeded = (
  value: unknown,
  maxBytes = MAX_CONTRACT_LOCK_MANIFEST_BYTES
): boolean => {
  let used = 0;
  const active = new Set<object>();
  const add = (n: number): boolean => {
    used += n;
    return used > maxBytes;
  };
  type Frame =
    | { readonly kind: "enter"; readonly v: unknown; readonly depth: number }
    | { readonly kind: "raw"; readonly bytes: number }
    | { readonly kind: "key"; readonly key: string; readonly comma: boolean }
    | { readonly kind: "exit"; readonly v: object };
  const stack: Array<Frame> = [{ kind: "enter", v: value, depth: 0 }];
  while (stack.length > 0) {
    const frame = stack.pop();
    if (frame === undefined) break;
    if (frame.kind === "exit") {
      active.delete(frame.v);
      continue;
    }
    if (frame.kind === "raw") {
      if (add(frame.bytes)) return true;
      continue;
    }
    if (frame.kind === "key") {
      if (frame.comma && add(1)) return true;
      if (frame.key.length + 3 > maxBytes - used) return true;
      if (add(Buffer.byteLength(canonicalJson(frame.key), "utf8") + 1))
        return true;
      continue;
    }
    const { v, depth } = frame;
    if (v === null || typeof v === "boolean") {
      if (add(v === false ? 5 : 4)) return true;
      continue;
    }
    if (typeof v === "number") {
      if (add(Number.isFinite(v) ? String(v).length : 9)) return true;
      continue;
    }
    if (typeof v === "string") {
      if (v.length + 2 > maxBytes - used) return true;
      if (add(Buffer.byteLength(canonicalJson(v), "utf8"))) return true;
      continue;
    }
    if (typeof v !== "object") {
      if (add(9)) return true;
      continue;
    }
    if (depth > MAX_JSON_DEPTH || active.has(v)) return true;
    active.add(v);
    stack.push({ kind: "exit", v });
    if (Arr.isArray(v)) {
      if (add(2)) return true;
      if (v.length > maxBytes - used) return true;
      for (let i = v.length - 1; i >= 0; i -= 1) {
        const item = v[i];
        if (item !== undefined) {
          stack.push({ kind: "enter", v: item, depth: depth + 1 });
        } else {
          stack.push({ kind: "raw", bytes: 9 });
        }
        if (i > 0) stack.push({ kind: "raw", bytes: 1 });
      }
      continue;
    }
    if (add(2)) return true;
    const keys = isUnknownObj(v) ? Rec.keys(v) : [];
    const entries: Array<{ readonly key: string; readonly value: unknown }> =
      [];
    for (const key of keys) {
      const desc = Object.getOwnPropertyDescriptor(v, key);
      if (desc === undefined || desc.value === undefined) continue;
      entries.push({ key, value: desc.value });
    }
    for (let i = entries.length - 1; i >= 0; i -= 1) {
      const entry = entries[i];
      if (entry === undefined) continue;
      stack.push({ kind: "enter", v: entry.value, depth: depth + 1 });
      stack.push({ kind: "key", key: entry.key, comma: i > 0 });
    }
  }
  return false;
};

export const canonicalizeKeys = (value: unknown): unknown => {
  if (typeof value !== "object" || value === null) return value;
  const active = new Set<object>();
  type Frame =
    | {
        readonly kind: "enter";
        readonly source: unknown;
        readonly depth: number;
        readonly assign: (val: unknown) => void;
      }
    | { readonly kind: "exit"; readonly source: object };
  let rootResult: unknown = value;
  const stack: Array<Frame> = [
    {
      kind: "enter",
      source: value,
      depth: 0,
      assign: (val) => {
        rootResult = val;
      },
    },
  ];
  while (stack.length > 0) {
    const frame = stack.pop();
    if (frame === undefined) break;
    if (frame.kind === "exit") {
      active.delete(frame.source);
      continue;
    }
    const { source, depth, assign } = frame;
    if (typeof source !== "object" || source === null) {
      assign(source);
      continue;
    }
    if (depth > MAX_JSON_DEPTH || active.has(source)) {
      assign(source);
      continue;
    }
    if (Arr.isArray(source)) {
      const out: Array<unknown> = Array.from({ length: source.length });
      assign(out);
      active.add(source);
      stack.push({ kind: "exit", source });
      for (let i = source.length - 1; i >= 0; i -= 1) {
        const idx = i;
        stack.push({
          kind: "enter",
          source: source[idx],
          depth: depth + 1,
          assign: (val) => {
            out[idx] = val;
          },
        });
      }
      continue;
    }
    if (!isUnknownObj(source)) {
      assign(source);
      continue;
    }
    const out: Record<string, S.Json> = {};
    assign(out);
    active.add(source);
    stack.push({ kind: "exit", source });
    const keys = Arr.sort(Rec.keys(source), Order.String);
    for (let i = keys.length - 1; i >= 0; i -= 1) {
      const key = keys[i];
      if (key === undefined) continue;
      const desc = Object.getOwnPropertyDescriptor(source, key);
      if (desc === undefined) continue;
      stack.push({
        kind: "enter",
        source: desc.value,
        depth: depth + 1,
        assign: (val) => {
          Object.defineProperty(out, key, {
            value: val,
            enumerable: true,
            writable: true,
            configurable: true,
          });
        },
      });
    }
  }
  return rootResult;
};

export const manifestTooLargeMessage = (
  label = "ContractLockManifest"
): string =>
  `${label} exceeds maximum size of ${String(MAX_CONTRACT_LOCK_MANIFEST_BYTES)} bytes`;

export const confinedPath = (p: string): boolean =>
  !Str.startsWith("/")(p) &&
  !Str.includes("\\")(p) &&
  !Str.includes("\0")(p) &&
  !/^[A-Za-z]:/u.test(p) &&
  !Arr.contains(Str.split("/")(p), "..");

export const hasControlChar = (p: string): boolean => {
  for (let i = 0; i < p.length; i += 1) {
    const code = Str.charCodeAt(i)(p);
    if (
      code._tag === "Some" &&
      (code.value <= 0x1f ||
        Num.between(code.value, { minimum: 0x7f, maximum: 0x9f }))
    )
      return true;
  }
  return false;
};

export const isJsonObj = (v: unknown): v is S.JsonObject =>
  typeof v === "object" && v !== null && !Arr.isArray(v);

export const objKeys = (v: S.JsonObject): ReadonlyArray<string> =>
  Arr.map(Rec.toEntries(v), ([k]) => k);

const hasOwn = (v: S.JsonObject, key: string): boolean =>
  Arr.contains(objKeys(v), key);

export const jsonText = (v: S.Json | undefined): string =>
  v === undefined ? "undefined" : canonicalJson(v);

const matchGlob = (pattern: string, text: string): boolean => {
  if (!Str.includes("*")(pattern)) return Str.includes(pattern)(text);
  let pIdx = 0;
  let tIdx = 0;
  let starIdx = -1;
  let matchIdx = 0;
  while (tIdx < text.length) {
    if (pIdx < pattern.length && pattern[pIdx] === text[tIdx]) {
      pIdx += 1;
      tIdx += 1;
    } else if (pIdx < pattern.length && pattern[pIdx] === "*") {
      starIdx = pIdx;
      matchIdx = tIdx;
      pIdx += 1;
    } else if (starIdx !== -1) {
      pIdx = starIdx + 1;
      matchIdx += 1;
      tIdx = matchIdx;
    } else {
      return false;
    }
  }
  while (pIdx < pattern.length && pattern[pIdx] === "*") pIdx += 1;
  return pIdx === pattern.length;
};

const PINNED_ACTION_RE =
  /^[A-Za-z0-9_.-]+\/[A-Za-z0-9_.-]+(?:\/[A-Za-z0-9_./-]+)?@[0-9a-f]{40}$/u;
const PINNED_DOCKER_RE = /^docker:\/\/[^\s@]+@sha256:[0-9a-f]{64}$/u;

const isPinnedUsesRef = (
  uses: string,
  allowedLocalActions: boolean
): boolean => {
  const trimmed = Str.trim(uses);
  if (trimmed === "" || Str.includes("${{")(trimmed)) return false;
  if (Str.startsWith("./")(trimmed)) {
    return (
      allowedLocalActions &&
      !Str.includes("..")(trimmed) &&
      !Str.includes("\\")(trimmed)
    );
  }
  if (Str.startsWith("docker://")(trimmed)) {
    return PINNED_DOCKER_RE.test(trimmed);
  }
  return PINNED_ACTION_RE.test(trimmed);
};

export const graphOps = {
  checkForbiddenGateInputKey,
  checkForbiddenManifestKey,
  graphLimitError,
  hasOwn,
  isPinnedUsesRef,
  manifestSizeExceeded,
  matchGlob,
  walkForbiddenKey,
};
