import { spawnSync } from "node:child_process";
import * as fs from "node:fs";
import { Module } from "node:module";
import * as path from "node:path";
import { fileURLToPath } from "node:url";

import * as A from "effect/Array";
import * as R from "effect/Result";
import * as S from "effect/Schema";
import * as T from "effect/String";
import type * as Solver from "z3-solver";

import * as Sh from "./cli-shared.ts";

const supported = {
  "@effect/ui-opentui": "4.2.3",
  "@milkenjoyer/formal": "0.27.1",
  "spock-cli": "0.21.0",
  "z3-solver": "5.5.0",
} as const;

type Package = keyof typeof supported;

const SPOCK_PLATFORMS = new Map<string, string>([
  ["darwin:arm64", "darwin-arm64/spock"],
  ["darwin:x64", "darwin-x64/spock"],
  ["linux:x64", "linux-x64/spock"],
  ["linux:arm64", "linux-arm64/spock"],
  ["win32:x64", "win32-x64/spock.exe"],
]);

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

const isMissingModule = (cause: unknown): boolean => {
  if (!Sh.isRec(cause)) return false;
  const code = cause["code"];
  return (
    code === "ERR_MODULE_NOT_FOUND" ||
    code === "MODULE_NOT_FOUND" ||
    cause["name"] === "ResolveMessage"
  );
};

type DynamicRuntimeRequest =
  | "@effect/ui-opentui/OpenTuiHost"
  | "@milkenjoyer/formal/cli"
  | "z3-solver";

export const importRuntime = (
  request: DynamicRuntimeRequest
): Promise<unknown> => {
  switch (request) {
    case "@effect/ui-opentui/OpenTuiHost":
      return import("@effect/ui-opentui/OpenTuiHost");
    case "@milkenjoyer/formal/cli":
      return import("@milkenjoyer/formal/cli");
    case "z3-solver":
      return import("z3-solver");
  }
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

export const parseSpockVersion = (stdout: string): string | undefined => {
  const match =
    /^spock\s+([0-9]+\.[0-9]+\.[0-9]+(?:[-+][0-9A-Za-z.-]+)?)$/u.exec(
      T.trim(stdout)
    );
  return match?.[1];
};

export const spockVendorBinary = (input: {
  readonly root: string;
  readonly platform?: string | undefined;
  readonly arch?: string | undefined;
}): string => {
  const platform = input.platform ?? process.platform;
  const arch = input.arch ?? process.arch;
  const rel = SPOCK_PLATFORMS.get(`${platform}:${arch}`);
  if (rel === undefined)
    throw failure("spock-cli")(
      `no prebuilt spock binary for ${platform}/${arch}`,
      "unsupported-platform"
    );
  const bin = path.join(input.root, "vendor", rel);
  if (fs.statSync(bin, { throwIfNoEntry: false })?.isFile() !== true)
    throw failure("spock-cli")(`missing vendor binary at ${bin}`, "missing");
  return bin;
};

const verifySpockBinary = (binary: string): string => {
  if (fs.statSync(binary, { throwIfNoEntry: false })?.isFile() !== true)
    throw failure("spock-cli")(`spock binary not found: ${binary}`, "missing");
  const probe = spawnSync(binary, ["--version"], {
    encoding: "utf8",
    timeout: 5000,
  });
  if (probe.error !== undefined)
    throw failure("spock-cli")(probe.error, "unexecutable");
  if (probe.status !== 0)
    throw failure("spock-cli")(
      T.trim(probe.stderr) || `spock --version exited ${String(probe.status)}`,
      "invalid"
    );
  const found = parseSpockVersion(probe.stdout);
  if (found === undefined)
    throw failure("spock-cli")(
      `unrecognized spock version output: ${T.trim(probe.stdout) || "empty"}`,
      "unknown"
    );
  checkVersion("spock-cli")(found);
  return found;
};

const findSpockOnPath = (input: {
  readonly envPath: string | undefined;
  readonly platform?: string | undefined;
}): string | undefined => {
  const { envPath } = input;
  if (envPath === undefined || envPath === "") return undefined;
  const platform = input.platform ?? process.platform;
  const binName = platform === "win32" ? "spock.exe" : "spock";
  for (const rawDir of T.split(path.delimiter)(envPath)) {
    const dir = T.trim(rawDir);
    if (dir === "") continue;
    const candidate = path.join(dir, binName);
    const stat = fs.statSync(candidate, { throwIfNoEntry: false });
    if (stat?.isFile() !== true) continue;
    if (platform === "win32") return candidate;
    const access = R.try(() => fs.accessSync(candidate, fs.constants.X_OK));
    if (R.isSuccess(access)) return candidate;
  }
  return undefined;
};

const tryResolveOptional = (
  lookup: () => string
):
  | { readonly found: true; readonly file: string }
  | { readonly found: false } => {
  try {
    return { found: true, file: lookup() };
  } catch (cause) {
    if (isMissingModule(cause)) return { found: false };
    throw cause;
  }
};

const findPackageFrom = (
  pkg: Package,
  bunRequest: string,
  fromFile: string
): string | undefined => {
  try {
    return typeof Bun === "undefined"
      ? Module.findPackageJSON(pkg, fromFile)
      : Bun.resolveSync(bunRequest, path.dirname(fromFile));
  } catch (cause) {
    if (isMissingModule(cause)) return undefined;
    throw cause;
  }
};

const resolveSpockManifest = (
  fromDir?: string,
  allowAmbientPeer = true
): string | undefined => {
  const fromBase =
    fromDir === undefined
      ? undefined
      : path.join(path.resolve(fromDir), "package.json");
  if (allowAmbientPeer) {
    const peer = tryResolveOptional(() =>
      fileURLToPath(import.meta.resolve("spock-cli/package.json"))
    );
    if (peer.found) return peer.file;
  }
  if (fromBase !== undefined) {
    const local = findPackageFrom(
      "spock-cli",
      "spock-cli/package.json",
      fromBase
    );
    if (local !== undefined) return local;
  }
  if (allowAmbientPeer) {
    const formalPeer = tryResolveOptional(() =>
      fileURLToPath(import.meta.resolve("@milkenjoyer/formal/spock"))
    );
    if (formalPeer.found) {
      const shared = findPackageFrom(
        "spock-cli",
        "spock-cli/package.json",
        formalPeer.file
      );
      if (shared !== undefined) return shared;
    }
  }
  if (fromBase !== undefined) {
    const formalLocal = findPackageFrom(
      "@milkenjoyer/formal",
      "@milkenjoyer/formal/spock",
      fromBase
    );
    if (formalLocal !== undefined) {
      const shared = findPackageFrom(
        "spock-cli",
        "spock-cli/package.json",
        formalLocal
      );
      if (shared !== undefined) return shared;
    }
  }
  return undefined;
};

export interface ResolvedSpockBinary {
  readonly binary: string;
  readonly version: string;
  readonly source: "env" | "package" | "path";
}

export const resolveSpockBinary = (input?: {
  readonly cwd?: string | undefined;
  readonly env?: Readonly<Record<string, string | undefined>> | undefined;
  readonly allowAmbientPeer?: boolean | undefined;
}): ResolvedSpockBinary => {
  const env = input?.env ?? process.env;
  const override = T.trim(env["SPOCK_BIN"] ?? "");
  if (override !== "") {
    const version = verifySpockBinary(override);
    return { binary: override, version, source: "env" };
  }
  if (!native || input?.cwd !== undefined) {
    const allowPeer = !native && input?.allowAmbientPeer !== false;
    const manifestFile = resolveSpockManifest(input?.cwd, allowPeer);
    if (manifestFile !== undefined) {
      const { root } = inspect("spock-cli", fs.realpathSync(manifestFile));
      const binary = spockVendorBinary({ root });
      const version = verifySpockBinary(binary);
      return { binary, version, source: "package" };
    }
  }
  const onPath = findSpockOnPath({ envPath: env["PATH"] });
  if (onPath !== undefined) {
    const version = verifySpockBinary(onPath);
    return { binary: onPath, version, source: "path" };
  }
  throw failure("spock-cli")("missing spock binary", "missing");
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

const decodeSolverRuntime = S.decodeUnknownSync(
  S.declare((value): value is typeof Solver => {
    const checked = R.try(() => solverAbi(value));
    return R.isSuccess(checked);
  })
);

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

export const loadSolver = async (): Promise<typeof Solver> => {
  try {
    const { root } = resolveRuntime("z3-solver")("z3-solver");
    checkWasm(root);
    const runtime = await importRuntime("z3-solver");
    solverAbi(runtime);
    return decodeSolverRuntime(runtime);
  } catch (cause) {
    throw failure("z3-solver")(cause);
  }
};

export const bunPackageEntry =
  (request: string) =>
  (entry: string): string =>
    Bun.resolveSync(request, path.dirname(entry));

export const bunSolverEntry = (entry: string): string =>
  bunPackageEntry("z3-solver")(entry);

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

export const checkFormalSpock = (input: {
  readonly entry: string;
  readonly env?: Readonly<Record<string, string | undefined>> | undefined;
}) => {
  const env = input.env ?? process.env;
  const override = T.trim(env["SPOCK_BIN"] ?? "");
  if (override !== "") {
    verifySpockBinary(override);
    return;
  }
  let found = "missing or malformed";
  try {
    if (native) {
      resolveRuntime("spock-cli")("spock-cli/package.json");
      return;
    }
    const file =
      typeof Bun === "undefined"
        ? Module.findPackageJSON("spock-cli", input.entry)
        : bunPackageEntry("spock-cli/package.json")(input.entry);
    if (file === undefined)
      throw failure("spock-cli")("missing dependency", "missing");
    const { root } = inspect("spock-cli", fs.realpathSync(file));
    found = supported["spock-cli"];
    spockVendorBinary({ root });
  } catch (cause) {
    throw failure("spock-cli")(cause, found);
  }
};
