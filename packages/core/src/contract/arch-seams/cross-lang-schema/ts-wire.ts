import { parse } from "@babel/parser";
import * as Arr from "effect/Array";
import * as R from "effect/Result";

import type { SeamRec } from "../../seam-value.ts";
import type { WireFieldSpec } from "./rust-wire.ts";

const TS_PARSE_OPTS = {
  sourceType: "module" as const,
  plugins: ["typescript" as const, "jsx" as const],
  errorRecovery: false,
};

const isRec = (v: unknown): v is SeamRec =>
  typeof v === "object" && v !== null && !Arr.isArray(v);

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

export const tsWireOps = {
  extractTsWireSchema,
} as const;
