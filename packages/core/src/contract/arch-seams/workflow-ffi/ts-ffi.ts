import { parse } from "@babel/parser";
import * as Arr from "effect/Array";
import * as R from "effect/Result";

import type { SeamRec } from "../../seam-value.ts";
import type { FfiType } from "../schema.ts";
import type { ExtractedFfiSignature } from "./rust-ffi-tokens.ts";

const TS_PARSE_OPTS = {
  sourceType: "module" as const,
  plugins: ["typescript" as const, "jsx" as const],
  errorRecovery: false,
};

const isRec = (v: unknown): v is SeamRec =>
  typeof v === "object" && v !== null && !Arr.isArray(v);

const mapTsFfiTypeNode = (node: unknown): string => {
  if (!isRec(node)) return "unknown";
  const t = node["type"];
  if (t === "TSVoidKeyword") return "void";
  if (t === "TSBooleanKeyword") return "bool";
  if (t === "TSBigIntKeyword") return "bigint";
  if (t === "TSNumberKeyword") return "number";
  if (t === "TSStringKeyword") return "utf8";
  if (
    t === "TSTypeReference" &&
    isRec(node["typeName"]) &&
    node["typeName"]["type"] === "Identifier" &&
    typeof node["typeName"]["name"] === "string"
  ) {
    const name = node["typeName"]["name"];
    if (name === "Uint8Array" || name === "Buffer") return "bytes";
    if (name === "Pointer" || name === "FfiPtr") return "ptr";
    return name;
  }
  return "unknown";
};

const staticStr = (node: unknown): string | undefined =>
  isRec(node) &&
  node["type"] === "StringLiteral" &&
  typeof node["value"] === "string"
    ? node["value"]
    : undefined;

export const extractTsFfiFunctions = (
  source: string
): R.Result<ReadonlyMap<string, ExtractedFfiSignature>, string> => {
  const parsed = R.try({
    try: () => parse(source, TS_PARSE_OPTS),
    catch: (e) => (e instanceof Error ? e.message : String(e)),
  });
  if (R.isFailure(parsed)) return R.fail(parsed.failure);
  const map = new Map<string, ExtractedFfiSignature>();

  const visitDescriptorObj = (obj: SeamRec): void => {
    if (!Arr.isArray(obj["properties"])) return;
    for (const prop of obj["properties"]) {
      if (!isRec(prop) || prop["type"] !== "ObjectProperty") continue;
      const k = prop["key"];
      const fnName =
        isRec(k) && k["type"] === "Identifier" && typeof k["name"] === "string"
          ? k["name"]
          : staticStr(k);
      const val = prop["value"];
      if (
        fnName === undefined ||
        !isRec(val) ||
        val["type"] !== "ObjectExpression" ||
        !Arr.isArray(val["properties"])
      )
        continue;
      let args: Array<string> | undefined;
      let ret: string | undefined;
      for (const entry of val["properties"]) {
        if (!isRec(entry) || entry["type"] !== "ObjectProperty") continue;
        const ek = entry["key"];
        const eName =
          isRec(ek) && ek["type"] === "Identifier" ? ek["name"] : staticStr(ek);
        if (
          eName === "args" &&
          isRec(entry["value"]) &&
          entry["value"]["type"] === "ArrayExpression" &&
          Arr.isArray(entry["value"]["elements"])
        ) {
          const collected: Array<string> = [];
          let allStrings = true;
          for (const el of entry["value"]["elements"]) {
            const s = staticStr(el);
            if (s === undefined) allStrings = false;
            else collected.push(s);
          }
          if (allStrings) args = collected;
        } else if (eName === "returns") {
          ret = staticStr(entry["value"]);
        }
      }
      if (args !== undefined && ret !== undefined) {
        map.set(fnName, { name: fnName, params: args, returns: ret });
      }
    }
  };

  const programBody: ReadonlyArray<unknown> = parsed.success.program.body;
  for (const stmt of programBody) {
    if (!isRec(stmt)) continue;
    const decl: unknown =
      stmt["type"] === "ExportNamedDeclaration" ? stmt["declaration"] : stmt;
    if (!isRec(decl)) continue;
    if (
      decl["type"] === "FunctionDeclaration" &&
      isRec(decl["id"]) &&
      typeof decl["id"]["name"] === "string"
    ) {
      const fnName = decl["id"]["name"];
      const params: Array<string> = [];
      for (const p of Arr.isArray(decl["params"]) ? decl["params"] : []) {
        const ann =
          isRec(p) && isRec(p["typeAnnotation"])
            ? p["typeAnnotation"]["typeAnnotation"]
            : undefined;
        params.push(mapTsFfiTypeNode(ann));
      }
      const retAnn = isRec(decl["returnType"])
        ? decl["returnType"]["typeAnnotation"]
        : undefined;
      map.set(fnName, {
        name: fnName,
        params,
        returns: mapTsFfiTypeNode(retAnn),
      });
    } else if (
      decl["type"] === "VariableDeclaration" &&
      Arr.isArray(decl["declarations"])
    ) {
      for (const d of decl["declarations"]) {
        if (!isRec(d) || !isRec(d["init"])) continue;
        const init =
          d["init"]["type"] === "TSAsExpression"
            ? d["init"]["expression"]
            : d["init"];
        if (isRec(init) && init["type"] === "ObjectExpression") {
          visitDescriptorObj(init);
        }
      }
    }
  }
  return R.succeed(map);
};

const compatibleTsFfiType = (expected: FfiType, actual: string): boolean => {
  if (expected === actual) return true;
  if (
    actual === "number" &&
    (expected === "u8" ||
      expected === "i8" ||
      expected === "u16" ||
      expected === "i16" ||
      expected === "u32" ||
      expected === "i32" ||
      expected === "f32" ||
      expected === "f64" ||
      expected === "ptr")
  )
    return true;
  if (
    actual === "bigint" &&
    (expected === "u64" ||
      expected === "i64" ||
      expected === "usize" ||
      expected === "isize")
  )
    return true;
  return false;
};

export const tsFfiOps = {
  compatibleTsFfiType,
} as const;
