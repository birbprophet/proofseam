import * as Arr from "effect/Array";
import * as Rec from "effect/Record";
import * as R from "effect/Result";

import {
  jsonOps,
  type PathSegment,
} from "../../config-parity-seam/json-extract.ts";
import { FORBIDDEN_KEYS } from "../../config-parity-seam/schema.ts";
import type { SeamRec } from "../../seam-value.ts";
import { sortStrings } from "../schema.ts";
import type { WireFieldSpec } from "./rust-wire.ts";

const isRec = (v: unknown): v is SeamRec =>
  typeof v === "object" && v !== null && !Arr.isArray(v);

const parseSelector = (
  selector: string
): R.Result<ReadonlyArray<PathSegment>, string> =>
  R.mapError(
    jsonOps.parseJsonPathSelector(selector, (key, ch, segs, i) => {
      if (ch === ".") {
        if (FORBIDDEN_KEYS.has(key))
          return R.fail({
            code: "invalid-selector" as const,
            message: `Forbidden key in selector: ${key}`,
          });
        segs.push({ kind: "key", key });
        return R.succeed({ nextI: i + key.length, bracket: false });
      }
      if (ch === "[") return R.succeed({ nextI: i, bracket: true });
      return R.succeed({ nextI: i, bracket: false });
    }),
    (e) => e.message
  );

const traverseValue = (
  root: unknown,
  selector: string
): R.Result<unknown, string> => {
  const segsRes = parseSelector(selector);
  if (R.isFailure(segsRes)) return R.fail(segsRes.failure);
  let cur: unknown = root;
  for (const seg of segsRes.success) {
    if (seg.kind === "key") {
      if (!isRec(cur) || !Rec.has(cur, seg.key))
        return R.fail(`Selector key not found: ${selector}`);
      cur = cur[seg.key];
    } else {
      if (!Arr.isArray(cur) || seg.index < 0 || seg.index >= cur.length)
        return R.fail(`Selector index out of bounds: ${selector}`);
      cur = cur[seg.index];
    }
  }
  return R.succeed(cur);
};

const normalizeSchemaType = (node: unknown): string => {
  if (!isRec(node)) return "unknown";
  const t = node["type"];
  if (t === "integer" || t === "number" || t === "boolean" || t === "string")
    return t;
  if (t === "array") {
    const items = normalizeSchemaType(node["items"]);
    return `array<${items}>`;
  }
  return typeof t === "string" ? t : "unknown";
};

const extractStructuredWireSchema = (
  doc: unknown,
  selector: string
): R.Result<ReadonlyArray<WireFieldSpec>, string> => {
  const target = traverseValue(doc, selector);
  if (R.isFailure(target)) return R.fail(target.failure);
  if (!isRec(target.success))
    return R.fail(`Wire schema at '${selector}' must be an object`);
  const obj = target.success;
  const props = obj["properties"];
  if (!isRec(props))
    return R.fail(`Wire schema at '${selector}' missing 'properties' object`);
  const reqSet = new Set<string>();
  const rawReq = obj["required"];
  if (Arr.isArray(rawReq)) {
    for (const item of rawReq) if (typeof item === "string") reqSet.add(item);
  }
  const fields: Array<WireFieldSpec> = [];
  for (const key of sortStrings(Rec.keys(props))) {
    const propSpec = props[key];
    fields.push({
      name: key,
      wireType: normalizeSchemaType(propSpec),
      optional: !reqSet.has(key),
    });
  }
  if (fields.length === 0)
    return R.fail(`Wire schema at '${selector}' declares no properties`);
  return R.succeed(fields);
};

export const structuredWireOps = {
  extractStructuredWireSchema,
} as const;
