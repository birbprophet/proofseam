import { parse } from "@babel/parser";
import * as Arr from "effect/Array";
import * as Rec from "effect/Record";
import * as R from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import type { SeamRec } from "../seam-value.ts";
import { matchesSourceGlob } from "../source-glob.ts";
import { parseStrictJson } from "../strict-json.ts";
import { sha256Digest } from "../text.ts";
import { parseWorkflowYaml } from "../workflow-yaml.ts";
import {
  type ArchSeamFinding,
  AssetManifest,
  FfiManifest,
  type FfiType,
  type ObservedAssetFile,
  type WorkflowFfiSeamDecl,
} from "./schema.ts";

const TS_PARSE_OPTS = {
  sourceType: "module" as const,
  plugins: ["typescript" as const, "jsx" as const],
  errorRecovery: false,
};

const isRec = (v: unknown): v is SeamRec =>
  typeof v === "object" && v !== null && !Arr.isArray(v);

const toProbeSample = (pattern: string): string =>
  Str.replaceAll(
    "**",
    "__ps_dir__/__ps_sub__"
  )(Str.replaceAll("*", "__ps_seg__")(Str.replaceAll("?", "x")(pattern)));

const matchesWorkflowPattern = (
  pattern: string,
  targetPath: string
): boolean => {
  const cleanPattern = Str.endsWith("/")(pattern) ? `${pattern}**` : pattern;
  if (matchesSourceGlob({ glob: cleanPattern, file: targetPath })) return true;
  const sample = toProbeSample(targetPath);
  if (
    sample !== targetPath &&
    matchesSourceGlob({ glob: cleanPattern, file: sample })
  )
    return true;
  return false;
};

const evaluateFilterList = (
  patterns: ReadonlyArray<string>,
  targetPath: string
): boolean => {
  let matched = false;
  for (const raw of patterns) {
    if (Str.startsWith("!")(raw)) {
      const inner = Str.slice(1)(raw);
      if (inner !== "" && matchesWorkflowPattern(inner, targetPath)) {
        matched = false;
      }
    } else if (matchesWorkflowPattern(raw, targetPath)) {
      matched = true;
    }
  }
  return matched;
};

const stringArray = (val: unknown): ReadonlyArray<string> | undefined => {
  if (!Arr.isArray(val)) return undefined;
  const out: Array<string> = [];
  for (const item of val) {
    if (typeof item !== "string") return undefined;
    out.push(item);
  }
  return out;
};

const extractTriggerMap = (
  onNode: unknown
): ReadonlyMap<string, SeamRec | null> => {
  const map = new Map<string, SeamRec | null>();
  if (typeof onNode === "string") {
    map.set(onNode, null);
  } else if (Arr.isArray(onNode)) {
    for (const item of onNode)
      if (typeof item === "string") map.set(item, null);
  } else if (isRec(onNode)) {
    for (const key of Rec.keys(onNode)) {
      const v = onNode[key];
      map.set(key, isRec(v) ? v : null);
    }
  }
  return map;
};

interface ExtractedFfiSignature {
  readonly name: string;
  readonly params: ReadonlyArray<string>;
  readonly returns: string;
}

const mapRustFfiType = (raw: string): string => {
  const t = Str.replace(/\s+/gu, "")(raw);
  if (t === "" || t === "()") return "void";
  if (t === "bool") return "bool";
  if (
    t === "u8" ||
    t === "i8" ||
    t === "u16" ||
    t === "i16" ||
    t === "u32" ||
    t === "i32" ||
    t === "u64" ||
    t === "i64" ||
    t === "usize" ||
    t === "isize" ||
    t === "f32" ||
    t === "f64"
  )
    return t;
  if (t === "*constc_char" || t === "*mutc_char" || t === "&str") return "utf8";
  if (t === "&[u8]" || t === "Vec<u8>") return "bytes";
  if (Str.startsWith("*const")(t) || Str.startsWith("*mut")(t)) return "ptr";
  return t;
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
      if (depth !== 0) return R.fail("Unterminated block comment in Rust FFI");
      out += " ";
      continue;
    }
    out += ch;
    i += 1;
  }
  return R.succeed(out);
};

const extractRustFfiFunctions = (
  source: string
): R.Result<ReadonlyMap<string, ExtractedFfiSignature>, string> => {
  const cleanRes = stripRustComments(source);
  if (R.isFailure(cleanRes)) return R.fail(cleanRes.failure);
  const clean = cleanRes.success;
  const map = new Map<string, ExtractedFfiSignature>();
  const fnRe =
    /(?:pub(?:\([^)]*\))?\s+)?(?:unsafe\s+)?extern\s+"C"\s+fn\s+([A-Za-z_][A-Za-z0-9_]*)\s*\(([^)]*)\)\s*(?:->\s*([^{;]+))?[{;]/gu;
  for (const m of clean.matchAll(fnRe)) {
    const name = m[1];
    if (name === undefined) continue;
    const rawParams = Str.trim(m[2] ?? "");
    const rawRet = Str.trim(m[3] ?? "");
    const params: Array<string> = [];
    if (rawParams !== "") {
      for (const part of Str.split(",")(rawParams)) {
        const trimmed = Str.trim(part);
        if (trimmed === "") continue;
        const colonIdx = trimmed.indexOf(":");
        if (colonIdx < 0)
          return R.fail(
            `Unparseable Rust FFI parameter in '${name}': ${trimmed}`
          );
        params.push(mapRustFfiType(Str.slice(colonIdx + 1)(trimmed)));
      }
    }
    map.set(name, { name, params, returns: mapRustFfiType(rawRet) });
  }
  return R.succeed(map);
};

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

const extractTsFfiFunctions = (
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

export const evaluateWorkflowFfiSeam = (input: {
  readonly decl: WorkflowFfiSeamDecl;
  readonly sourceMap: ReadonlyMap<string, string | null>;
  readonly observedAssets: ReadonlyMap<string, ObservedAssetFile>;
}): ReadonlyArray<ArchSeamFinding> => {
  const { decl, sourceMap, observedAssets } = input;
  const findings: Array<ArchSeamFinding> = [];
  const push = (
    code: ArchSeamFinding["code"],
    message: string,
    target?: string
  ) =>
    findings.push({
      code,
      seamKind: "workflow-ffi",
      seamName: decl.name,
      ...(target === undefined ? {} : { target }),
      message,
    });

  if (decl.workflow_filters !== undefined) {
    const wf = decl.workflow_filters;
    const reqTriggers = wf.required_triggers ?? ["pull_request", "push"];
    for (const wfPath of wf.workflows) {
      const raw = sourceMap.get(wfPath);
      if (raw === undefined || raw === null) {
        push("missing-source", `Missing workflow file: ${wfPath}`, wfPath);
        continue;
      }
      const parsed = parseWorkflowYaml(raw);
      if (R.isFailure(parsed) || !isRec(parsed.success)) {
        push(
          "invalid-workflow-yaml",
          `Invalid workflow YAML ${wfPath}: ${R.isFailure(parsed) ? parsed.failure.message : "expected mapping"}`,
          wfPath
        );
        continue;
      }
      const triggers = extractTriggerMap(parsed.success["on"]);
      for (const trigger of reqTriggers) {
        if (!triggers.has(trigger)) {
          push(
            "workflow-trigger-missing",
            `Workflow ${wfPath} is missing required trigger '${trigger}'`,
            wfPath
          );
          continue;
        }
        const cfg = triggers.get(trigger);
        if (cfg === null || cfg === undefined) continue;
        const paths = Rec.has(cfg, "paths")
          ? stringArray(cfg["paths"])
          : undefined;
        const pathsIgnore = Rec.has(cfg, "paths-ignore")
          ? stringArray(cfg["paths-ignore"])
          : undefined;
        if (Rec.has(cfg, "paths") && paths === undefined) {
          push(
            "invalid-workflow-yaml",
            `Workflow ${wfPath} on.${trigger}.paths must be an array of strings`,
            wfPath
          );
          continue;
        }
        if (Rec.has(cfg, "paths-ignore") && pathsIgnore === undefined) {
          push(
            "invalid-workflow-yaml",
            `Workflow ${wfPath} on.${trigger}.paths-ignore must be an array of strings`,
            wfPath
          );
          continue;
        }
        for (const mutPath of wf.seam_mutating_paths) {
          if (paths !== undefined && !evaluateFilterList(paths, mutPath)) {
            push(
              "workflow-path-filter-gap",
              `Workflow ${wfPath} on.${trigger}.paths does not cover seam-mutating path '${mutPath}'`,
              wfPath
            );
          }
          if (
            pathsIgnore !== undefined &&
            evaluateFilterList(pathsIgnore, mutPath)
          ) {
            push(
              "workflow-path-ignored",
              `Workflow ${wfPath} on.${trigger}.paths-ignore excludes seam-mutating path '${mutPath}'`,
              wfPath
            );
          }
        }
        for (const forbidden of wf.forbid_ignored_paths ?? []) {
          if (
            pathsIgnore !== undefined &&
            evaluateFilterList(pathsIgnore, forbidden)
          ) {
            push(
              "workflow-path-ignored",
              `Workflow ${wfPath} on.${trigger}.paths-ignore excludes forbidden path '${forbidden}'`,
              wfPath
            );
          }
        }
      }
    }
  }

  if (decl.ffi !== undefined) {
    const ffiRaw = sourceMap.get(decl.ffi.manifest);
    if (ffiRaw === undefined || ffiRaw === null) {
      push(
        "missing-source",
        `Missing FFI manifest: ${decl.ffi.manifest}`,
        decl.ffi.manifest
      );
    } else {
      const parsedJson = parseStrictJson(ffiRaw);
      const decoded = R.isSuccess(parsedJson)
        ? S.decodeUnknownResult(FfiManifest)(parsedJson.success, {
            onExcessProperty: "error",
          })
        : R.fail({ message: parsedJson.failure.message });
      if (R.isFailure(decoded)) {
        push(
          "invalid-ffi-manifest",
          `Invalid FFI manifest ${decl.ffi.manifest}: ${decoded.failure.message}`,
          decl.ffi.manifest
        );
      } else {
        const manifest = decoded.success;
        const seenFnNames = new Set<string>();
        let hasDup = false;
        for (const fn of manifest.functions) {
          if (seenFnNames.has(fn.name)) {
            hasDup = true;
            push(
              "invalid-ffi-manifest",
              `Duplicate FFI function '${fn.name}' in ${decl.ffi.manifest}`,
              decl.ffi.manifest
            );
          }
          seenFnNames.add(fn.name);
        }
        if (!hasDup) {
          for (const binding of decl.ffi.bindings) {
            const bSrc = sourceMap.get(binding.path);
            if (bSrc === undefined || bSrc === null) {
              push(
                "missing-source",
                `Missing FFI binding file: ${binding.path}`,
                binding.path
              );
              continue;
            }
            const extracted =
              binding.lang === "rust"
                ? extractRustFfiFunctions(bSrc)
                : extractTsFfiFunctions(bSrc);
            if (R.isFailure(extracted)) {
              push(
                "invalid-ffi-manifest",
                `Unable to parse ${binding.lang} FFI binding ${binding.path}: ${extracted.failure}`,
                binding.path
              );
              continue;
            }
            for (const fnSpec of manifest.functions) {
              const actual = extracted.success.get(fnSpec.name);
              if (actual === undefined) {
                push(
                  "ffi-missing-symbol",
                  `${binding.lang} binding ${binding.path} is missing FFI symbol '${fnSpec.name}'`,
                  binding.path
                );
                continue;
              }
              if (actual.params.length !== fnSpec.params.length) {
                push(
                  "ffi-arity-mismatch",
                  `FFI symbol '${fnSpec.name}' in ${binding.path} has ${String(actual.params.length)} param(s), expected ${String(fnSpec.params.length)}`,
                  binding.path
                );
                continue;
              }
              for (let i = 0; i < fnSpec.params.length; i += 1) {
                const expectedParam = fnSpec.params[i];
                const actualType = actual.params[i];
                if (expectedParam === undefined || actualType === undefined)
                  continue;
                const expectedType = expectedParam.type;
                const ok =
                  binding.lang === "rust"
                    ? actualType === expectedType
                    : compatibleTsFfiType(expectedType, actualType);
                if (!ok) {
                  push(
                    "ffi-type-mismatch",
                    `FFI symbol '${fnSpec.name}' param ${String(i)} in ${binding.path} has type '${actualType}', expected '${expectedType}'`,
                    binding.path
                  );
                }
              }
              const retOk =
                binding.lang === "rust"
                  ? actual.returns === fnSpec.returns
                  : compatibleTsFfiType(fnSpec.returns, actual.returns);
              if (!retOk) {
                push(
                  "ffi-type-mismatch",
                  `FFI symbol '${fnSpec.name}' return type in ${binding.path} is '${actual.returns}', expected '${fnSpec.returns}'`,
                  binding.path
                );
              }
            }
          }
        }
      }
    }
  }

  if (decl.assets !== undefined) {
    const assetRaw = sourceMap.get(decl.assets.manifest);
    if (assetRaw === undefined || assetRaw === null) {
      push(
        "missing-source",
        `Missing asset manifest: ${decl.assets.manifest}`,
        decl.assets.manifest
      );
    } else {
      const parsedJson = parseStrictJson(assetRaw);
      const decoded = R.isSuccess(parsedJson)
        ? S.decodeUnknownResult(AssetManifest)(parsedJson.success, {
            onExcessProperty: "error",
          })
        : R.fail({ message: parsedJson.failure.message });
      if (R.isFailure(decoded)) {
        push(
          "invalid-asset-manifest",
          `Invalid asset manifest ${decl.assets.manifest}: ${decoded.failure.message}`,
          decl.assets.manifest
        );
      } else {
        const seenIds = new Set<string>();
        const seenPaths = new Set<string>();
        for (const asset of decoded.success.assets) {
          if (seenIds.has(asset.id) || seenPaths.has(asset.path)) {
            push(
              "invalid-asset-manifest",
              `Duplicate asset id '${asset.id}' or path '${asset.path}' in ${decl.assets.manifest}`,
              decl.assets.manifest
            );
            continue;
          }
          seenIds.add(asset.id);
          seenPaths.add(asset.path);
          if (decl.assets.verify_files === false) continue;
          const obs = observedAssets.get(asset.path);
          if (obs !== undefined) {
            if (obs.sha256 !== asset.sha256) {
              push(
                "asset-digest-mismatch",
                `Asset '${asset.id}' (${asset.path}) SHA-256 ${obs.sha256} disagrees with manifest ${asset.sha256}`,
                asset.path
              );
            }
            if (
              obs.byteLength !== asset.byteLength ||
              (asset.maxBytes !== undefined && obs.byteLength > asset.maxBytes)
            ) {
              push(
                "asset-size-mismatch",
                `Asset '${asset.id}' (${asset.path}) byteLength ${String(obs.byteLength)} disagrees with manifest ${String(asset.byteLength)}`,
                asset.path
              );
            }
            continue;
          }
          const textAsset = sourceMap.get(asset.path);
          if (textAsset === undefined || textAsset === null) {
            push(
              "asset-missing",
              `Declared asset '${asset.id}' missing at ${asset.path}`,
              asset.path
            );
            continue;
          }
          const actualSha = sha256Digest(textAsset);
          const actualBytes = new TextEncoder().encode(textAsset).byteLength;
          if (actualSha !== asset.sha256) {
            push(
              "asset-digest-mismatch",
              `Asset '${asset.id}' (${asset.path}) SHA-256 ${actualSha} disagrees with manifest ${asset.sha256}`,
              asset.path
            );
          }
          if (
            actualBytes !== asset.byteLength ||
            (asset.maxBytes !== undefined && actualBytes > asset.maxBytes)
          ) {
            push(
              "asset-size-mismatch",
              `Asset '${asset.id}' (${asset.path}) byteLength ${String(actualBytes)} disagrees with manifest ${String(asset.byteLength)}`,
              asset.path
            );
          }
        }
      }
    }
  }

  return findings;
};
