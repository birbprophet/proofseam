import * as fs from "node:fs";
import { Module } from "node:module";
import * as path from "node:path";
import { fileURLToPath } from "node:url";

import * as A from "effect/Array";
import * as R from "effect/Result";
import * as S from "effect/Schema";
import * as T from "effect/String";

import * as Sh from "./cli-shared.ts";

const supported = {
  "@effect/ui-opentui": "4.2.3",
  "@milkenjoyer/formal": "0.27.1",
  "z3-solver": "5.5.0",
} as const;

type Package = keyof typeof supported;

export const failure =
  (name: Package) =>
  (cause: unknown, found: string = supported[name]) =>
    S.is(Sh.ProofseamCliError)(cause)
      ? cause
      : Sh.fail({
          code: "io",
          message: `${name}: found ${found}, supported ${supported[name]} (npm install ${name}@${supported[name]}): ${Sh.causeMsg(cause)}`,
        });

const manifest = S.decodeUnknownSync(
  S.fromJsonString(
    S.Struct({
      name: S.String,
      version: S.NonEmptyString,
    })
  )
);

export const checkVersion = (name: Package) => (found: string) => {
  if (found !== supported[name])
    throw failure(name)("unsupported version", found);
};

const inspect = (name: Package, entry: string) => {
  let dir = path.dirname(entry);
  for (;;) {
    const file = path.join(dir, "package.json");
    if (fs.statSync(file, { throwIfNoEntry: false }) !== undefined) {
      const decoded = Sh.decodeStrictUtf8({
        bytes: fs.readFileSync(file),
        label: file,
      });
      if (R.isFailure(decoded)) throw failure(name)(decoded.failure, "invalid");
      const pkg = manifest(decoded.success);
      if (pkg.name !== name)
        throw failure(name)(`unexpected package ${pkg.name}`, pkg.version);
      checkVersion(name)(pkg.version);
      return { root: dir, version: pkg.version };
    }
    const parent = path.dirname(dir);
    if (parent === dir)
      throw failure(name)("missing package manifest", "unknown");
    dir = parent;
  }
};

declare const PROOFSEAM_NATIVE_VERSIONS: unknown;

const native = typeof Bun !== "undefined" && Bun.isStandaloneExecutable;

export const recordedVersion = (name: Package) => (versions: unknown) => {
  const version = Sh.isRec(versions) ? versions[name] : undefined;
  if (typeof version !== "string" || version === "")
    throw failure(name)("missing native version", "unknown");
  checkVersion(name)(version);
  return version;
};

export const resolveRuntime = (name: Package) => (request: string) => {
  try {
    if (native) {
      if (request === "@effect/ui-opentui/OpenTuiHost")
        throw failure(name)("OpenTuiHost is external", "missing");
      const version = recordedVersion(name)(
        typeof PROOFSEAM_NATIVE_VERSIONS === "undefined"
          ? undefined
          : PROOFSEAM_NATIVE_VERSIONS
      );
      return { file: process.execPath, root: undefined, version };
    }
    const file = fileURLToPath(import.meta.resolve(request));
    return { file, ...inspect(name, file) };
  } catch (cause) {
    throw failure(name)(cause, "missing or malformed");
  }
};

export const functions = (value: unknown) => (keys: ReadonlyArray<string>) =>
  Sh.isRec(value) && A.every(keys, (key) => typeof value[key] === "function");

export const solverAbi = (value: unknown) => {
  if (!functions(value)(["init", "killThreads"]) || !Sh.isRec(value))
    throw failure("z3-solver")("invalid solver exports");
  const flags = value["Z3_lbool"];
  if (
    !Sh.isRec(flags) ||
    flags["Z3_L_FALSE"] !== -1 ||
    flags["Z3_L_UNDEF"] !== 0 ||
    flags["Z3_L_TRUE"] !== 1
  )
    throw failure("z3-solver")("invalid Z3_lbool ABI");
  for (const [group, keys] of [
    [
      "Z3_error_code",
      ["Z3_OK", "Z3_MEMOUT_FAIL", "Z3_INTERNAL_FATAL", "Z3_DEC_REF_ERROR"],
    ],
    ["Z3_ast_print_mode", ["Z3_PRINT_SMTLIB2_COMPLIANT"]],
    ["Z3_sort_kind", ["Z3_INT_SORT"]],
    ["Z3_ast_kind", ["Z3_NUMERAL_AST"]],
  ] as const) {
    const members = value[group];
    if (
      !Sh.isRec(members) ||
      !A.every(keys, (key) => Number.isInteger(members[key]))
    )
      throw failure("z3-solver")(`invalid ${group}`);
  }
};

export const embeddedSolver = () => {
  if (!native) return undefined;
  const files: ReadonlyArray<Blob & { readonly name?: string }> =
    Bun.embeddedFiles;
  const assets = A.filter(
    files,
    (f) =>
      f.name === "z3-built.wasm" ||
      (f.name !== undefined && T.endsWith("/z3-built.wasm")(f.name))
  );
  const asset = assets[0];
  if (assets.length !== 1 || asset === undefined || asset.size === 0)
    throw failure("z3-solver")("expected one nonempty embedded z3-built.wasm");
  return asset;
};

const checkWasm = (root: string | undefined) => {
  if (root === undefined) {
    embeddedSolver();
    return;
  }
  const file = path.join(root, "build", "z3-built.wasm");
  const stat = fs.statSync(file, { throwIfNoEntry: false });
  if (!stat?.isFile() || stat.size === 0)
    throw failure("z3-solver")("missing or empty build/z3-built.wasm");
};

export const loadSolver = async () => {
  try {
    const { root } = resolveRuntime("z3-solver")("z3-solver");
    checkWasm(root);
    const runtime = await import("z3-solver");
    solverAbi(runtime);
    return runtime;
  } catch (cause) {
    throw failure("z3-solver")(cause);
  }
};

export const bunSolverEntry = (entry: string): string =>
  Bun.resolveSync("z3-solver", path.dirname(entry));

export const checkFormalSolver = (entry: string) => {
  let found = "missing or malformed";
  try {
    if (native) {
      resolveRuntime("z3-solver")("z3-solver");
      found = supported["z3-solver"];
      embeddedSolver();
      solverAbi(require("z3-solver"));
      return;
    }
    const file =
      typeof Bun === "undefined"
        ? Module.findPackageJSON("z3-solver", entry)
        : bunSolverEntry(entry);
    if (file === undefined)
      throw failure("z3-solver")("missing dependency", "missing");
    const { root } = inspect("z3-solver", fs.realpathSync(file));
    found = supported["z3-solver"];
    checkWasm(root);
    const loader = new Module(entry);
    loader.filename = entry;
    loader.paths = [path.dirname(root)];
    solverAbi(
      typeof Bun === "undefined"
        ? loader.require("z3-solver")
        : require("z3-solver")
    );
  } catch (cause) {
    throw failure("z3-solver")(cause, found);
  }
};
