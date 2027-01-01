import * as Arr from "effect/Array";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import type * as S from "effect/Schema";
import * as Str from "effect/String";

import { isExactFieldKey, isPlainRecord } from "./seam-value.ts";

const MAX_VALUE_DEPTH = 64;
export const FORBIDDEN_POLICY_KEYS = new Set([
  "__proto__",
  "constructor",
  "prototype",
]);
const FIELD_WHITESPACE_RE = /\s/u;

export const isValidPolicyFieldName = (v: unknown): v is string =>
  isExactFieldKey(v) &&
  typeof v === "string" &&
  !FIELD_WHITESPACE_RE.test(v) &&
  !FORBIDDEN_POLICY_KEYS.has(v);

const safeWellFormed = (raw: string, fallback: string): string =>
  raw.length > 0 && raw.isWellFormed() && !Str.includes("\0")(raw)
    ? raw
    : fallback;

export const safeErrorText = (err: unknown): string => {
  try {
    if (err instanceof Error)
      return safeWellFormed(
        err.message === "" ? err.name : `${err.name}: ${err.message}`,
        "evaluator threw an error"
      );
    if (typeof err === "string")
      return safeWellFormed(err, "evaluator threw a non-well-formed string");
    return safeWellFormed(String(err), "evaluator threw a non-error value");
  } catch {
    return "evaluator threw an unprintable value";
  }
};

export const safeKeyLabel = (key: string | symbol): string =>
  typeof key === "symbol"
    ? safeWellFormed(String(key), "<symbol>")
    : safeWellFormed(key, "<invalid-key>");

const readOwnDataProp = (
  obj: Readonly<Record<string, unknown>>,
  key: string
):
  | { readonly ok: true; readonly present: false }
  | { readonly ok: true; readonly present: true; readonly value: unknown }
  | { readonly ok: false; readonly reason: string } => {
  let desc: PropertyDescriptor | undefined;
  try {
    desc = Object.getOwnPropertyDescriptor(obj, key);
  } catch {
    return {
      ok: false,
      reason: `failed to inspect property ${safeKeyLabel(key)}`,
    };
  }
  if (desc === undefined) return { ok: true, present: false };
  if (desc.get !== undefined || desc.set !== undefined)
    return {
      ok: false,
      reason: `property ${safeKeyLabel(key)} must not be an accessor`,
    };
  return { ok: true, present: true, value: desc.value };
};

const validateAndCloneJson = (
  value: unknown,
  depth: number,
  seen: WeakSet<object>,
  rejectForbiddenKeys: boolean
): Result.Result<S.Json, string> => {
  if (depth > MAX_VALUE_DEPTH)
    return Result.fail("value exceeds maximum depth");
  if (value === null || typeof value === "boolean")
    return Result.succeed(value);
  if (typeof value === "number") {
    if (!Number.isFinite(value)) return Result.fail("number must be finite");
    if (Object.is(value, -0))
      return Result.fail("negative zero is not allowed");
    return Result.succeed(value);
  }
  if (typeof value === "string") {
    if (!value.isWellFormed())
      return Result.fail("string must be well-formed UTF-16");
    return Result.succeed(value);
  }
  if (typeof value !== "object")
    return Result.fail(`unsupported value type ${typeof value}`);
  if (seen.has(value)) return Result.fail("cyclic value is not allowed");
  seen.add(value);
  if (Arr.isArray(value)) {
    const proto: unknown = Object.getPrototypeOf(value);
    if (proto !== Array.prototype) {
      seen.delete(value);
      return Result.fail("array must use standard Array prototype");
    }
    const ownKeys = Reflect.ownKeys(value);
    for (const k of ownKeys) {
      if (k === "length") continue;
      if (typeof k === "symbol") {
        seen.delete(value);
        return Result.fail("array must not contain symbol properties");
      }
      const desc = Object.getOwnPropertyDescriptor(value, k);
      if (
        desc === undefined ||
        !desc.enumerable ||
        desc.get !== undefined ||
        desc.set !== undefined
      ) {
        seen.delete(value);
        return Result.fail(
          "array must not contain shadow or accessor properties"
        );
      }
    }
    const out: Array<S.Json> = [];
    for (let i = 0; i < value.length; i += 1) {
      const desc = Object.getOwnPropertyDescriptor(value, String(i));
      if (desc === undefined) {
        seen.delete(value);
        return Result.fail("sparse array is not allowed");
      }
      const elem = validateAndCloneJson(
        desc.value,
        depth + 1,
        seen,
        rejectForbiddenKeys
      );
      if (Result.isFailure(elem)) {
        seen.delete(value);
        return elem;
      }
      out.push(elem.success);
    }
    seen.delete(value);
    return Result.succeed(out);
  }
  if (!isPlainRecord(value)) {
    seen.delete(value);
    return Result.fail("object must be a plain record");
  }
  const ownKeys = Reflect.ownKeys(value);
  const out: Record<string, S.Json> = {};
  for (const key of ownKeys) {
    if (typeof key === "symbol") {
      seen.delete(value);
      return Result.fail("object must not contain symbol properties");
    }
    if (!key.isWellFormed()) {
      seen.delete(value);
      return Result.fail("object key must be well-formed UTF-16");
    }
    if (
      key === "__proto__" ||
      (rejectForbiddenKeys && FORBIDDEN_POLICY_KEYS.has(key))
    ) {
      seen.delete(value);
      return Result.fail(`forbidden object key ${safeKeyLabel(key)}`);
    }
    const desc = Object.getOwnPropertyDescriptor(value, key);
    if (
      desc === undefined ||
      !desc.enumerable ||
      desc.get !== undefined ||
      desc.set !== undefined
    ) {
      seen.delete(value);
      return Result.fail(
        "object must not contain shadow or accessor properties"
      );
    }
    const cloned = validateAndCloneJson(
      desc.value,
      depth + 1,
      seen,
      rejectForbiddenKeys
    );
    if (Result.isFailure(cloned)) {
      seen.delete(value);
      return cloned;
    }
    Object.defineProperty(out, key, {
      value: cloned.success,
      enumerable: true,
      writable: true,
      configurable: true,
    });
  }
  seen.delete(value);
  return Result.succeed(out);
};

const isJsonArrayValue = (value: S.Json): value is S.JsonArray =>
  Arr.isArray(value);

export const isCallableEvaluator = (
  fn: unknown
): fn is (...args: ReadonlyArray<unknown>) => unknown =>
  typeof fn === "function";

const jsonObjectKeys = (obj: S.JsonObject): ReadonlyArray<string> =>
  Rec.keys<string, S.Json | undefined>(obj);

export const cloneJsonFresh = (value: S.Json): S.Json => {
  if (value === null || typeof value !== "object") return value;
  if (isJsonArrayValue(value)) {
    const out: Array<S.Json> = [];
    for (const item of value) out.push(cloneJsonFresh(item));
    return out;
  }
  const out: Record<string, S.Json> = {};
  for (const key of jsonObjectKeys(value)) {
    const child = value[key];
    if (child !== undefined)
      Object.defineProperty(out, key, {
        value: cloneJsonFresh(child),
        enumerable: true,
        writable: true,
        configurable: true,
      });
  }
  return out;
};

export const clonePolicyRecord = (
  policy: Readonly<Record<string, S.Json>>
): Record<string, S.Json> => {
  const out: Record<string, S.Json> = {};
  for (const key of Rec.keys(policy)) {
    const child = policy[key];
    if (child !== undefined)
      Object.defineProperty(out, key, {
        value: cloneJsonFresh(child),
        enumerable: true,
        writable: true,
        configurable: true,
      });
  }
  return out;
};

const sameJsonSnapshot = (
  expected: S.Json,
  actual: unknown,
  seen: WeakSet<object>
): boolean => {
  try {
    if (expected === null || typeof expected !== "object")
      return Object.is(expected, actual);
    if (typeof actual !== "object" || actual === null) return false;
    if (seen.has(actual)) return false;
    seen.add(actual);
    if (isJsonArrayValue(expected)) {
      if (!Arr.isArray(actual)) return false;
      if (Object.getPrototypeOf(actual) !== Array.prototype) return false;
      const lenDesc = Object.getOwnPropertyDescriptor(actual, "length");
      if (
        lenDesc === undefined ||
        lenDesc.value !== expected.length ||
        !lenDesc.writable ||
        lenDesc.enumerable ||
        lenDesc.configurable
      )
        return false;
      const ownKeys = Reflect.ownKeys(actual);
      if (ownKeys.length !== expected.length + 1) return false;
      for (let i = 0; i < expected.length; i += 1) {
        const desc = Object.getOwnPropertyDescriptor(actual, String(i));
        if (
          desc === undefined ||
          !desc.enumerable ||
          !desc.writable ||
          !desc.configurable ||
          desc.get !== undefined ||
          desc.set !== undefined
        )
          return false;
        const expElem = expected[i];
        if (
          expElem === undefined ||
          !sameJsonSnapshot(expElem, desc.value, seen)
        )
          return false;
      }
      seen.delete(actual);
      return true;
    }
    if (Arr.isArray(actual)) return false;
    if (Object.getPrototypeOf(actual) !== Object.prototype) return false;
    const expectedKeys = jsonObjectKeys(expected);
    const actualKeys = Reflect.ownKeys(actual);
    if (actualKeys.length !== expectedKeys.length) return false;
    for (const key of expectedKeys) {
      const desc = Object.getOwnPropertyDescriptor(actual, key);
      if (
        desc === undefined ||
        !desc.enumerable ||
        !desc.writable ||
        !desc.configurable ||
        desc.get !== undefined ||
        desc.set !== undefined
      )
        return false;
      const expVal = expected[key];
      if (expVal === undefined || !sameJsonSnapshot(expVal, desc.value, seen))
        return false;
    }
    seen.delete(actual);
    return true;
  } catch {
    return false;
  }
};

export const policySensitivityJsonOps = {
  safeWellFormed,
  readOwnDataProp,
  validateAndCloneJson,
  sameJsonSnapshot,
  describeMutatedTarget: (
    policyMutated: boolean,
    inputMutated: boolean
  ): string => {
    if (policyMutated && inputMutated) return "policy and input";
    return policyMutated ? "policy" : "input";
  },
};
