import { parse } from "@babel/parser";
import * as Arr from "effect/Array";
import * as Order from "effect/Order";
import * as Rec from "effect/Record";
import * as R from "effect/Result";
import * as Str from "effect/String";

import { evaluateConfigParitySeamWithSources } from "../config-parity-seam.ts";
import {
  jsonOps,
  type PathSegment,
} from "../config-parity-seam/json-extract.ts";
import { FORBIDDEN_KEYS } from "../config-parity-seam/schema.ts";
import { canonicalJson } from "../receipt.ts";
import type { SeamRec } from "../seam-value.ts";
import { parseStrictJson } from "../strict-json.ts";
import { parseWorkflowYaml } from "../workflow-yaml.ts";
import {
  type ArchSeamFinding,
  type CrossLangBindingDecl,
  type CrossLangSchemaSeamDecl,
  sortStrings,
} from "./schema.ts";

interface WireFieldSpec {
  readonly name: string;
  readonly wireType: string;
  readonly optional: boolean;
}

const TS_PARSE_OPTS = {
  sourceType: "module" as const,
  plugins: ["typescript" as const, "jsx" as const],
  errorRecovery: false,
};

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

const normalizeRustType = (
  raw: string
): { readonly wireType: string; readonly optional: boolean } => {
  const trimmed = Str.replace(/\s+/gu, "")(raw);
  const optMatch = /^Option<(.+)>$/u.exec(trimmed);
  if (optMatch?.[1] !== undefined) {
    const inner = normalizeRustType(optMatch[1]);
    return { wireType: inner.wireType, optional: true };
  }
  const vecMatch = /^Vec<(.+)>$/u.exec(trimmed);
  if (vecMatch?.[1] !== undefined) {
    const inner = normalizeRustType(vecMatch[1]);
    return { wireType: `array<${inner.wireType}>`, optional: false };
  }
  if (
    /^(?:u8|u16|u32|u64|u128|usize|i8|i16|i32|i64|i128|isize)$/u.test(trimmed)
  )
    return { wireType: "integer", optional: false };
  if (/^(?:f32|f64)$/u.test(trimmed))
    return { wireType: "number", optional: false };
  if (trimmed === "bool") return { wireType: "boolean", optional: false };
  if (trimmed === "String" || trimmed === "&str" || trimmed === "&'staticstr")
    return { wireType: "string", optional: false };
  return { wireType: trimmed, optional: false };
};

const normalizeTsTypeNode = (
  node: unknown
): { readonly wireType: string; readonly optional: boolean } => {
  if (!isRec(node)) return { wireType: "unknown", optional: false };
  const t = node["type"];
  if (t === "TSStringKeyword") return { wireType: "string", optional: false };
  if (t === "TSBooleanKeyword") return { wireType: "boolean", optional: false };
  if (t === "TSBigIntKeyword") return { wireType: "integer", optional: false };
  if (t === "TSNumberKeyword") return { wireType: "number", optional: false };
  if (t === "TSArrayType") {
    const elem = normalizeTsTypeNode(node["elementType"]);
    return { wireType: `array<${elem.wireType}>`, optional: false };
  }
  if (
    t === "TSTypeReference" &&
    isRec(node["typeName"]) &&
    node["typeName"]["type"] === "Identifier" &&
    typeof node["typeName"]["name"] === "string"
  ) {
    const name = node["typeName"]["name"];
    const rawTypeArgs = isRec(node["typeArguments"])
      ? node["typeArguments"]
      : node["typeParameters"];
    const params =
      isRec(rawTypeArgs) && Arr.isArray(rawTypeArgs["params"])
        ? rawTypeArgs["params"]
        : [];
    if ((name === "Array" || name === "ReadonlyArray") && params.length === 1) {
      const inner = normalizeTsTypeNode(params[0]);
      return { wireType: `array<${inner.wireType}>`, optional: false };
    }
    return { wireType: name, optional: false };
  }
  if (t === "TSUnionType" && Arr.isArray(node["types"])) {
    const nonNull = Arr.filter(
      node["types"],
      (m) =>
        !(
          isRec(m) &&
          (m["type"] === "TSUndefinedKeyword" || m["type"] === "TSNullKeyword")
        )
    );
    const hadNullish = nonNull.length < node["types"].length;
    if (nonNull.length === 1) {
      const inner = normalizeTsTypeNode(nonNull[0]);
      return {
        wireType: inner.wireType,
        optional: hadNullish || inner.optional,
      };
    }
  }
  return { wireType: "unknown", optional: false };
};

const stripRustComments = (source: string): R.Result<string, string> => {
  let out = "";
  let i = 0;
  const len = source.length;
  while (i < len) {
    const ch = source[i] ?? "";
    if (ch === "/" && source[i + 1] === "/") {
      i += 2;
      while (i < len && source[i] !== "\n") i += 1;
      out += "\n";
      continue;
    }
    if (ch === "/" && source[i + 1] === "*") {
      i += 2;
      let depth = 1;
      while (i + 1 < len && depth > 0) {
        if (source[i] === "/" && source[i + 1] === "*") {
          depth += 1;
          i += 2;
        } else if (source[i] === "*" && source[i + 1] === "/") {
          depth -= 1;
          i += 2;
        } else {
          i += 1;
        }
      }
      if (depth !== 0) return R.fail("Unterminated Rust block comment");
      out += " ";
      continue;
    }
    out += ch;
    i += 1;
  }
  return R.succeed(out);
};

const extractRustWireSchema = (
  source: string,
  symbol: string
): R.Result<ReadonlyArray<WireFieldSpec>, string> => {
  const cleanRes = stripRustComments(source);
  if (R.isFailure(cleanRes)) return R.fail(cleanRes.failure);
  const clean = cleanRes.success;
  const structRe = new RegExp(
    `(?:^|[\\s;])(?:pub(?:\\([^)]*\\))?\\s+)?struct\\s+${symbol}\\s*\\{`,
    "gu"
  );
  const matches = [...clean.matchAll(structRe)];
  if (matches.length === 0) return R.fail(`Rust struct '${symbol}' not found`);
  if (matches.length > 1) return R.fail(`Ambiguous Rust struct '${symbol}'`);
  const hit = matches[0];
  if (hit === undefined) return R.fail(`Rust struct '${symbol}' not found`);
  const openIdx = hit.index + hit[0].length - 1;
  let depth = 0;
  let closeIdx = -1;
  for (let i = openIdx; i < clean.length; i += 1) {
    if (clean[i] === "{") depth += 1;
    else if (clean[i] === "}") {
      depth -= 1;
      if (depth === 0) {
        closeIdx = i;
        break;
      }
    }
  }
  if (closeIdx < 0) return R.fail(`Unterminated Rust struct '${symbol}'`);
  const body = Str.slice(openIdx + 1, closeIdx)(clean);
  if (/#\[\s*cfg(?:_attr)?\s*\(/u.test(body))
    return R.fail(
      `Rust struct '${symbol}' uses conditional compilation #[cfg]`
    );
  const fields: Array<WireFieldSpec> = [];
  const rawParts: Array<string> = [];
  let cur = "";
  let angle = 0;
  let paren = 0;
  let bracket = 0;
  for (let i = 0; i < body.length; i += 1) {
    const ch = body[i] ?? "";
    if (ch === "<") angle += 1;
    else if (ch === ">" && angle > 0) angle -= 1;
    else if (ch === "(") paren += 1;
    else if (ch === ")" && paren > 0) paren -= 1;
    else if (ch === "[") bracket += 1;
    else if (ch === "]" && bracket > 0) bracket -= 1;
    if (ch === "," && angle === 0 && paren === 0 && bracket === 0) {
      if (Str.trim(cur) !== "") rawParts.push(Str.trim(cur));
      cur = "";
    } else {
      cur += ch;
    }
  }
  if (Str.trim(cur) !== "") rawParts.push(Str.trim(cur));
  for (const part of rawParts) {
    const renameMatch =
      /#\[\s*serde\([^)]*rename\s*=\s*"([^"]+)"[^)]*\)\s*\]/u.exec(part);
    const stripped = Str.trim(Str.replace(/#\[[^\]]*\]/gu, "")(part));
    const fieldMatch =
      /^(?:pub(?:\([^)]*\))?\s+)?([A-Za-z_][A-Za-z0-9_]*)\s*:\s*(.+)$/su.exec(
        stripped
      );
    const rawName = fieldMatch?.[1];
    const rawType = fieldMatch?.[2];
    if (rawName === undefined || rawType === undefined)
      return R.fail(
        `Unparseable Rust struct field in '${symbol}': ${stripped}`
      );
    const fieldName = renameMatch?.[1] ?? rawName;
    const norm = normalizeRustType(rawType);
    fields.push({
      name: fieldName,
      wireType: norm.wireType,
      optional: norm.optional,
    });
  }
  if (fields.length === 0)
    return R.fail(`Rust struct '${symbol}' declares no fields`);
  return R.succeed(fields);
};

const extractPropertyKeyName = (key: unknown): string | undefined => {
  if (!isRec(key)) return undefined;
  if (key["type"] === "Identifier" && typeof key["name"] === "string")
    return key["name"];
  if (key["type"] === "StringLiteral" && typeof key["value"] === "string")
    return key["value"];
  return undefined;
};

const hasTypeArgs = (node: SeamRec): boolean =>
  (node["typeArguments"] !== undefined && node["typeArguments"] !== null) ||
  (node["typeParameters"] !== undefined && node["typeParameters"] !== null);

const extractTsWireSchema = (
  source: string,
  symbol: string
): R.Result<ReadonlyArray<WireFieldSpec>, string> => {
  const parsed = R.try({
    try: () => parse(source, TS_PARSE_OPTS),
    catch: (e) => (e instanceof Error ? e.message : String(e)),
  });
  if (R.isFailure(parsed)) return R.fail(parsed.failure);

  const declsByName = new Map<string, Array<SeamRec>>();
  const programBody: ReadonlyArray<unknown> = parsed.success.program.body;
  for (const stmt of programBody) {
    if (!isRec(stmt)) continue;
    const decl: unknown =
      stmt["type"] === "ExportNamedDeclaration" ? stmt["declaration"] : stmt;
    if (!isRec(decl)) continue;
    if (
      (decl["type"] === "TSInterfaceDeclaration" ||
        decl["type"] === "TSTypeAliasDeclaration") &&
      isRec(decl["id"]) &&
      typeof decl["id"]["name"] === "string"
    ) {
      const declName = decl["id"]["name"];
      const existing = declsByName.get(declName);
      if (existing === undefined) declsByName.set(declName, [decl]);
      else existing.push(decl);
    }
  }

  const readMembers = (
    members: ReadonlyArray<unknown>,
    ownerName: string
  ): R.Result<ReadonlyMap<string, WireFieldSpec>, string> => {
    const out = new Map<string, WireFieldSpec>();
    for (const m of members) {
      if (!isRec(m))
        return R.fail(`Invalid member in TS wire schema '${ownerName}'`);
      if (m["type"] !== "TSPropertySignature")
        return R.fail(
          `Unsupported member '${typeof m["type"] === "string" ? m["type"] : "unknown"}' in TS wire schema '${ownerName}'`
        );
      if (m["computed"] === true)
        return R.fail(
          `Computed property forbidden in TS wire schema '${ownerName}'`
        );
      const name = extractPropertyKeyName(m["key"]);
      if (name === undefined)
        return R.fail(`Invalid property key in TS wire schema '${ownerName}'`);
      if (out.has(name))
        return R.fail(
          `Duplicate property '${name}' in TS wire schema '${ownerName}'`
        );
      const typeAnn = isRec(m["typeAnnotation"])
        ? m["typeAnnotation"]["typeAnnotation"]
        : undefined;
      const norm = normalizeTsTypeNode(typeAnn);
      out.set(name, {
        name,
        wireType: norm.wireType,
        optional: m["optional"] === true || norm.optional,
      });
    }
    return R.succeed(out);
  };

  const mergeFieldsStrict = (
    target: Map<string, WireFieldSpec>,
    incoming: ReadonlyMap<string, WireFieldSpec>,
    ownerName: string
  ): R.Result<void, string> => {
    for (const [fieldName, fieldSpec] of incoming) {
      const prev = target.get(fieldName);
      if (
        prev !== undefined &&
        (prev.wireType !== fieldSpec.wireType ||
          prev.optional !== fieldSpec.optional)
      ) {
        return R.fail(
          `Conflicting inherited field '${fieldName}' in TS wire schema '${ownerName}'`
        );
      }
      target.set(fieldName, fieldSpec);
    }
    return R.void;
  };

  const resolveTypeNode = (
    typeNode: unknown,
    ownerName: string,
    visiting: ReadonlySet<string>
  ): R.Result<ReadonlyMap<string, WireFieldSpec>, string> => {
    if (!isRec(typeNode))
      return R.fail(`Unsupported TS wire schema declaration '${ownerName}'`);
    if (
      typeNode["type"] === "TSTypeLiteral" &&
      Arr.isArray(typeNode["members"])
    ) {
      return readMembers(typeNode["members"], ownerName);
    }
    if (typeNode["type"] === "TSTypeReference") {
      if (
        hasTypeArgs(typeNode) ||
        !isRec(typeNode["typeName"]) ||
        typeNode["typeName"]["type"] !== "Identifier" ||
        typeof typeNode["typeName"]["name"] !== "string"
      ) {
        return R.fail(
          `Unsupported type reference in TS wire schema '${ownerName}'`
        );
      }
      return resolveSymbol(typeNode["typeName"]["name"], visiting, ownerName);
    }
    if (
      typeNode["type"] === "TSIntersectionType" &&
      Arr.isArray(typeNode["types"])
    ) {
      const merged = new Map<string, WireFieldSpec>();
      for (const branch of typeNode["types"]) {
        const part = resolveTypeNode(branch, ownerName, visiting);
        if (R.isFailure(part)) return part;
        const mergeErr = mergeFieldsStrict(merged, part.success, ownerName);
        if (R.isFailure(mergeErr)) return R.fail(mergeErr.failure);
      }
      return R.succeed(merged);
    }
    return R.fail(
      `Unsupported type expression '${typeof typeNode["type"] === "string" ? typeNode["type"] : "unknown"}' in TS wire schema '${ownerName}'`
    );
  };

  const resolveSymbol = (
    name: string,
    visiting: ReadonlySet<string>,
    inheritedBy?: string
  ): R.Result<ReadonlyMap<string, WireFieldSpec>, string> => {
    if (visiting.has(name)) {
      return R.fail(`Cyclic TS wire schema inheritance involving '${name}'`);
    }
    const list = declsByName.get(name);
    if (list === undefined || list.length === 0) {
      return R.fail(
        inheritedBy === undefined
          ? `TS wire schema '${name}' not found`
          : `Unresolved base '${name}' extended by TS wire schema '${inheritedBy}'`
      );
    }
    if (list.length > 1) {
      return R.fail(`Ambiguous TS wire schema '${name}'`);
    }
    const decl = list[0];
    if (decl === undefined) return R.fail(`TS wire schema '${name}' not found`);
    if (hasTypeArgs(decl)) {
      return R.fail(`Generic TS wire schema '${name}' is unsupported`);
    }
    const nextVisiting = new Set(visiting);
    nextVisiting.add(name);

    if (decl["type"] === "TSInterfaceDeclaration") {
      const merged = new Map<string, WireFieldSpec>();
      const rawExtends = decl["extends"];
      if (rawExtends !== undefined && rawExtends !== null) {
        if (!Arr.isArray(rawExtends)) {
          return R.fail(
            `Unsupported extends clause in TS wire schema '${name}'`
          );
        }
        for (const ext of rawExtends) {
          if (
            !isRec(ext) ||
            hasTypeArgs(ext) ||
            !isRec(ext["expression"]) ||
            ext["expression"]["type"] !== "Identifier" ||
            typeof ext["expression"]["name"] !== "string"
          ) {
            return R.fail(
              `Unsupported extends clause in TS wire schema '${name}'`
            );
          }
          const parentRes = resolveSymbol(
            ext["expression"]["name"],
            nextVisiting,
            name
          );
          if (R.isFailure(parentRes)) return parentRes;
          const mergeErr = mergeFieldsStrict(merged, parentRes.success, name);
          if (R.isFailure(mergeErr)) return R.fail(mergeErr.failure);
        }
      }
      if (!isRec(decl["body"]) || !Arr.isArray(decl["body"]["body"])) {
        return R.fail(`Invalid interface body in TS wire schema '${name}'`);
      }
      const ownRes = readMembers(decl["body"]["body"], name);
      if (R.isFailure(ownRes)) return ownRes;
      for (const [fieldName, fieldSpec] of ownRes.success) {
        merged.set(fieldName, fieldSpec);
      }
      return R.succeed(merged);
    }

    return resolveTypeNode(decl["typeAnnotation"], name, nextVisiting);
  };

  const resolved = resolveSymbol(symbol, new Set());
  if (R.isFailure(resolved)) return R.fail(resolved.failure);
  const fields = [...resolved.success.values()];
  if (fields.length === 0)
    return R.fail(`TS wire schema '${symbol}' declares no fields`);
  return R.succeed(fields);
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

const compatibleWireTypes = (a: string, b: string): boolean => {
  if (a === b) return true;
  if (
    (a === "integer" && b === "number") ||
    (a === "number" && b === "integer")
  )
    return true;
  const arrA = /^array<(.+)>$/u.exec(a)?.[1];
  const arrB = /^array<(.+)>$/u.exec(b)?.[1];
  if (arrA !== undefined && arrB !== undefined)
    return compatibleWireTypes(arrA, arrB);
  return false;
};

const bindingLabel = (b: CrossLangBindingDecl): string =>
  `${b.lang}:${b.path}#${b.symbol ?? b.selector ?? ""}`;

const evaluateWireSchemaSeam = (input: {
  readonly decl: CrossLangSchemaSeamDecl;
  readonly sourceMap: ReadonlyMap<string, string | null>;
}): ReadonlyArray<ArchSeamFinding> => {
  const { decl, sourceMap } = input;
  const findings: Array<ArchSeamFinding> = [];
  const push = (
    code: ArchSeamFinding["code"],
    message: string,
    target?: string
  ) =>
    findings.push({
      code,
      seamKind: "cross-lang-schema",
      seamName: decl.name,
      ...(target === undefined ? {} : { target }),
      message,
    });

  const extracted: Array<{
    readonly binding: CrossLangBindingDecl;
    readonly fields: ReadonlyMap<string, WireFieldSpec>;
  }> = [];

  for (const b of decl.bindings) {
    const src = sourceMap.get(b.path);
    if (src === undefined || src === null) {
      push("missing-source", `Missing source file: ${b.path}`, b.path);
      continue;
    }
    let res: R.Result<ReadonlyArray<WireFieldSpec>, string>;
    if (b.lang === "rust") {
      res = extractRustWireSchema(src, b.symbol ?? "");
    } else if (b.lang === "ts") {
      res = extractTsWireSchema(src, b.symbol ?? "");
    } else if (b.lang === "json") {
      const parsed = parseStrictJson(src);
      res = R.isFailure(parsed)
        ? R.fail(parsed.failure.message)
        : extractStructuredWireSchema(parsed.success, b.selector ?? "");
    } else {
      const parsed = parseWorkflowYaml(src);
      res = R.isFailure(parsed)
        ? R.fail(parsed.failure.message)
        : extractStructuredWireSchema(parsed.success, b.selector ?? "");
    }
    if (R.isFailure(res)) {
      push(
        "cross-lang-extraction-error",
        `${bindingLabel(b)}: ${res.failure}`,
        b.path
      );
      continue;
    }
    const map = new Map<string, WireFieldSpec>();
    for (const f of res.success) map.set(f.name, f);
    extracted.push({ binding: b, fields: map });
  }

  const ref = extracted[0];
  if (ref === undefined) return findings;
  for (let i = 1; i < extracted.length; i += 1) {
    const peer = extracted[i];
    if (peer === undefined) continue;
    const allFields = sortStrings([
      ...new Set([...ref.fields.keys(), ...peer.fields.keys()]),
    ]);
    for (const fieldName of allFields) {
      const rf = ref.fields.get(fieldName);
      const pf = peer.fields.get(fieldName);
      if (rf === undefined) {
        push(
          "cross-lang-schema-field-mismatch",
          `Extra field '${fieldName}' in ${bindingLabel(peer.binding)} missing from ${bindingLabel(ref.binding)}`,
          peer.binding.path
        );
      } else if (pf === undefined) {
        push(
          "cross-lang-schema-field-mismatch",
          `Missing field '${fieldName}' in ${bindingLabel(peer.binding)} expected by ${bindingLabel(ref.binding)}`,
          peer.binding.path
        );
      } else {
        if (rf.optional !== pf.optional) {
          push(
            "cross-lang-schema-field-mismatch",
            `Optionality mismatch on field '${fieldName}' between ${bindingLabel(ref.binding)} (optional=${String(rf.optional)}) and ${bindingLabel(peer.binding)} (optional=${String(pf.optional)})`,
            peer.binding.path
          );
        }
        if (!compatibleWireTypes(rf.wireType, pf.wireType)) {
          push(
            "cross-lang-type-mismatch",
            `Type mismatch on field '${fieldName}': ${bindingLabel(ref.binding)} has '${rf.wireType}' vs ${bindingLabel(peer.binding)} '${pf.wireType}'`,
            peer.binding.path
          );
        }
      }
    }
  }
  return findings;
};

export const evaluateCrossLangSchemaSeam = (input: {
  readonly decl: CrossLangSchemaSeamDecl;
  readonly sourceMap: ReadonlyMap<string, string | null>;
}): ReadonlyArray<ArchSeamFinding> => {
  const { decl, sourceMap } = input;
  const findings: Array<ArchSeamFinding> = [];
  const push = (
    code: ArchSeamFinding["code"],
    message: string,
    target?: string
  ) =>
    findings.push({
      code,
      seamKind: "cross-lang-schema",
      seamName: decl.name,
      ...(target === undefined ? {} : { target }),
      message,
    });

  const seenBindings = new Set<string>();
  for (const b of decl.bindings) {
    const key = bindingLabel(b);
    if (seenBindings.has(key)) {
      push(
        "cross-lang-duplicate-binding",
        `Duplicate cross-lang binding: ${key}`,
        b.path
      );
    }
    seenBindings.add(key);
  }
  if (findings.length > 0) return findings;

  if (decl.kind === "wire-schema") {
    return evaluateWireSchemaSeam(input);
  }

  const paritySources = new Map<string, string | null>();
  const parityBindings: Array<{
    readonly extractor:
      | "rust:const"
      | "rust:enum"
      | "ts:export"
      | "json:jsonpath";
    readonly sourcePath: string;
    readonly selector: string;
  }> = [];

  for (let i = 0; i < decl.bindings.length; i += 1) {
    const b = decl.bindings[i];
    if (b === undefined) continue;
    const raw = sourceMap.get(b.path);
    if (raw === undefined || raw === null) {
      push("missing-source", `Missing source file: ${b.path}`, b.path);
      continue;
    }
    if (b.lang === "yaml") {
      const yamlParsed = parseWorkflowYaml(raw);
      if (R.isFailure(yamlParsed)) {
        push(
          "cross-lang-extraction-error",
          `Invalid YAML in ${b.path}: ${yamlParsed.failure.message}`,
          b.path
        );
        continue;
      }
      const syntheticPath = `${b.path}.yaml-as-json-${String(i)}`;
      paritySources.set(syntheticPath, canonicalJson(yamlParsed.success));
      parityBindings.push({
        extractor: "json:jsonpath",
        sourcePath: syntheticPath,
        selector: b.selector ?? "",
      });
    } else if (b.lang === "json") {
      paritySources.set(b.path, raw);
      parityBindings.push({
        extractor: "json:jsonpath",
        sourcePath: b.path,
        selector: b.selector ?? "",
      });
    } else if (b.lang === "ts") {
      paritySources.set(b.path, raw);
      parityBindings.push({
        extractor: "ts:export",
        sourcePath: b.path,
        selector: b.symbol ?? "",
      });
    } else {
      paritySources.set(b.path, raw);
      parityBindings.push({
        extractor: decl.kind === "enum" ? "rust:enum" : "rust:const",
        sourcePath: b.path,
        selector: b.symbol ?? "",
      });
    }
  }

  if (findings.length > 0) return findings;

  const parityVerdict = evaluateConfigParitySeamWithSources({
    input: {
      schemaVersion: "config-parity-seam/1",
      seamId: decl.name,
      parityTable: [
        {
          symbolId: decl.name,
          ...(decl.ordered === undefined ? {} : { ordered: decl.ordered }),
          ...(decl.wire_enum === true ? { wireEnum: true as const } : {}),
          bindings: parityBindings,
        },
      ],
    },
    sources: Arr.map(
      Arr.sort(
        [...paritySources.entries()],
        Order.mapInput(
          Order.String,
          ([p]: readonly [string, string | null]) => p
        )
      ),
      ([path, content]) => ({ path, content })
    ),
  });

  if (parityVerdict.accepted) return [];
  for (const v of parityVerdict.violations) {
    let code: ArchSeamFinding["code"] = "cross-lang-extraction-error";
    if (v.code === "value-mismatch") code = "cross-lang-value-mismatch";
    else if (v.code === "type-mismatch") code = "cross-lang-type-mismatch";
    push(code, v.message, v.sourcePath);
  }
  return findings;
};
