import * as Arr from "effect/Array";
import * as Str from "effect/String";

export type Permission = "allow" | "defer" | "wrap" | "run" | "refuse";

const EVERY = ["*"] as const;

const NODE_PURE = new Map<string, ReadonlyArray<string>>([
  ["assert", EVERY],
  ["assert/strict", EVERY],
  ["buffer", EVERY],
  ["crypto", ["createHash", "randomBytes"]],
  ["fs", ["constants"]],
  ["os", ["availableParallelism"]],
  ["path", EVERY],
  ["url", ["fileURLToPath"]],
]);

const PACKAGES = new Set([
  "@babel/parser",
  "@effect/platform-node",
  "effect",
  "smol-toml",
  "web-tree-sitter",
]);

const EFFECT_PURE = new Set([
  "Arbitrary",
  "Array",
  "Cause",
  "Clock",
  "Context",
  "Data",
  "DateTime",
  "Deferred",
  "Duration",
  "Equal",
  "Exit",
  "Function",
  "Hash",
  "HashMap",
  "HashSet",
  "Match",
  "Number",
  "Option",
  "Order",
  "PlatformError",
  "Predicate",
  "Record",
  "Ref",
  "Result",
  "Schema",
  "SchemaAST",
  "SchemaIssue",
  "Scope",
  "Semaphore",
  "String",
  "Struct",
]);

const EFFECT_DEFERRED = new Set([
  "Effect",
  "Layer",
  "Schedule",
  "Stream",
  "cli",
  "process",
  "process/ChildProcessSpawner",
]);

const EFFECT_WRAPPERS = new Set(["Function.dual", "Schema.makeFilter"]);

const GLOBALS = new Set([
  "AbortController",
  "AggregateError",
  "Array",
  "ArrayBuffer",
  "BigInt",
  "BigInt64Array",
  "BigUint64Array",
  "Boolean",
  "Buffer",
  "DataView",
  "Date",
  "Error",
  "EvalError",
  "Float32Array",
  "Float64Array",
  "Infinity",
  "Int16Array",
  "Int32Array",
  "Int8Array",
  "Intl",
  "Iterator",
  "JSON",
  "Map",
  "Math",
  "NaN",
  "Number",
  "Object",
  "Promise",
  "RangeError",
  "ReferenceError",
  "RegExp",
  "Set",
  "String",
  "Symbol",
  "SyntaxError",
  "TextDecoder",
  "TextEncoder",
  "TypeError",
  "URIError",
  "URL",
  "URLSearchParams",
  "Uint16Array",
  "Uint32Array",
  "Uint8Array",
  "Uint8ClampedArray",
  "WeakMap",
  "WeakRef",
  "WeakSet",
  "arguments",
  "decodeURIComponent",
  "encodeURIComponent",
  "isFinite",
  "isNaN",
  "parseFloat",
  "parseInt",
  "structuredClone",
  "undefined",
]);

const PROCESS_FACTS = new Set([
  "arch",
  "execPath",
  "platform",
  "version",
  "versions",
]);

export const permitGlobal = (path: ReadonlyArray<string>): Permission => {
  const [root = "", member = ""] = path;
  if (root === "process") return PROCESS_FACTS.has(member) ? "allow" : "refuse";
  if (root === "Object" && member === "freeze") return "wrap";
  return GLOBALS.has(root) ? "allow" : "refuse";
};

const packageOf = (specifier: string): string =>
  Arr.join(
    Arr.take(Str.split("/")(specifier), Str.startsWith("@")(specifier) ? 2 : 1),
    "/"
  );

const NODE_BUILTIN = /^node:[a-z_\d/]+$/u;

export const isReviewedImport = (specifier: string): boolean =>
  NODE_BUILTIN.test(specifier) || PACKAGES.has(packageOf(specifier));

const permitEffect = (
  module: string,
  member: string | undefined
): Permission => {
  if (EFFECT_DEFERRED.has(module)) {
    if (module !== "Effect") return "defer";
    if (member === undefined || member === "*") return "refuse";
    return Str.startsWith("run")(member) ? "run" : "defer";
  }
  if (!EFFECT_PURE.has(module)) return "refuse";
  return EFFECT_WRAPPERS.has(`${module}.${member ?? ""}`) ? "wrap" : "allow";
};

export const permitImport = ({
  specifier,
  path,
}: {
  readonly specifier: string;
  readonly path: ReadonlyArray<string>;
}): Permission => {
  if (Str.startsWith("node:")(specifier)) {
    const names = NODE_PURE.get(Str.slice("node:".length)(specifier)) ?? [];
    const [first, second] = path;
    const member = first === "default" && second !== undefined ? second : first;
    return names === EVERY || (member !== undefined && names.includes(member))
      ? "allow"
      : "refuse";
  }
  if (specifier === "effect") {
    const [module, member] = path;
    return module === undefined ? "refuse" : permitEffect(module, member);
  }
  if (Str.startsWith("effect/")(specifier))
    return permitEffect(Str.slice("effect/".length)(specifier), path[0]);
  return specifier === "smol-toml" || specifier === "@babel/parser"
    ? "allow"
    : "refuse";
};
