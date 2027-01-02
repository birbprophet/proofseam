import * as Arr from "effect/Array";
import * as S from "effect/Schema";

import { canonicalJson } from "../receipt.ts";
import { type Sha256Digest as H, kit } from "../text.ts";
import { evalOps as Ev } from "./eval-helpers.ts";
import * as Sch from "./schema.ts";
import { canonOps } from "./value-canon.ts";

const { FORBIDDEN_KEYS, MAX_FORBIDDEN_KEY_SCAN_NODES } = Sch;

export const ConfigParityVerdict = Sch.ConfigParityVerdictBase.check(
  S.makeFilter((v) =>
    v.accepted === (v.violations.length === 0)
      ? undefined
      : "accepted iff zero violations"
  )
);
export type ConfigParityVerdict = typeof ConfigParityVerdict.Type;

const findForbiddenKeys = (root: unknown) =>
  Ev.walkForForbiddenKeys(
    root,
    MAX_FORBIDDEN_KEY_SCAN_NODES,
    FORBIDDEN_KEYS.size,
    (key, found) => {
      if (FORBIDDEN_KEYS.has(key)) found.add(key);
    }
  );

const SCHEMA_IDENT_PART = /^[A-Za-z_][A-Za-z0-9_]*$/u;
const formatSchemaPath = (path: ReadonlyArray<PropertyKey>): string =>
  Arr.join(
    Arr.map(path, (seg, idx) => {
      if (typeof seg === "number") return "[*]";
      const key = String(seg);
      if (typeof seg === "string" && SCHEMA_IDENT_PART.test(key))
        return idx === 0 ? key : `.${key}`;
      return `[${canonicalJson(key)}]`;
    }),
    ""
  );

export const decodeConfigParityInput = (raw: unknown) =>
  canonOps.decodeConfigParityInputWith(
    raw,
    findForbiddenKeys,
    formatSchemaPath
  );

export const canonicalSymbol = (sym: Sch.ConfigParitySymbol) => ({
  symbolId: sym.symbolId,
  ...(sym.wireEnum === undefined ? {} : { wireEnum: sym.wireEnum }),
  ...(sym.expected === undefined
    ? {}
    : {
        expected: Ev.canonicalParityValue(sym.expected, sym.ordered === true),
      }),
  ...(sym.ordered === undefined ? {} : { ordered: sym.ordered }),
  bindings: kit.sortBy(sym.bindings, Ev.canonicalBindingSortKey),
});

export const computeConfigParityInputDigest = (
  input: Sch.ConfigParityInput
): H => canonOps.computeConfigParityInputDigestWith(input, canonicalSymbol);
