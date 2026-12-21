import { spawnSync } from "node:child_process";
import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";

import * as V from "@proofseam/core/verifier";
import * as W from "@proofseam/core/witness";
import * as A from "effect/Array";
import * as Cfg from "effect/Config";
import * as E from "effect/Effect";
import * as O from "effect/Option";
import * as R from "effect/Result";
import * as S from "effect/Schema";
import * as T from "effect/String";

import * as Sh from "./cli-shared.ts";

export const ENV_USAGE = `proofseam env [--cwd DIR] [--json]
Inspect pinned Lean 4, lake, leanchecker, cargo, rustc, nanoda_bin, con-leche,
and proofseam-kcheck binaries and print shell-safe PATH/toolchain diagnostics.
Exit 0 when required toolchain binaries are present, 1 on usage or IO error,
2 when a required binary is missing. Optional binaries never block exit 0.`;

export const EnvBinaryName = S.Literals([
  "lean",
  "lake",
  "leanchecker",
  "cargo",
  "rustc",
  "nanoda_bin",
  "con-leche",
  "proofseam-kcheck",
]);
export type EnvBinaryName = typeof EnvBinaryName.Type;

export const EnvBinary = S.Struct({
  name: EnvBinaryName,
  required: S.Boolean,
  found: S.Boolean,
  path: S.NullOr(S.String),
  version: S.NullOr(S.String),
});
export type EnvBinary = typeof EnvBinary.Type;

export const EnvReport = S.Struct({
  tool: S.Literal("proofseam"),
  command: S.Literal("env"),
  ok: S.Boolean,
  leanToolchain: S.String,
  rustToolchain: S.NullOr(S.String),
  elanHome: S.String,
  cargoHome: S.String,
  recommendedPath: S.String,
  shellExport: S.String,
  binaries: S.Array(EnvBinary),
});
export type EnvReport = typeof EnvReport.Type;

const BINARY_SPECS: ReadonlyArray<{
  readonly name: EnvBinaryName;
  readonly required: boolean;
  readonly probeVersion: boolean;
}> = [
  { name: "lean", required: true, probeVersion: true },
  { name: "lake", required: true, probeVersion: true },
  { name: "leanchecker", required: true, probeVersion: false },
  { name: "cargo", required: true, probeVersion: true },
  { name: "rustc", required: true, probeVersion: true },
  { name: "nanoda_bin", required: false, probeVersion: false },
  { name: "con-leche", required: false, probeVersion: false },
  { name: "proofseam-kcheck", required: false, probeVersion: false },
];

const encEnv = S.encodeEffect(S.fromJsonString(EnvReport));
const exeSuffix = process.platform === "win32" ? ".exe" : "";

export const shellQuote = (value: string): string =>
  `'${T.replaceAll("'", "'\\''")(value)}'`;

const readTextIfFile = (file: string): string | null => {
  const st = fs.lstatSync(file, { throwIfNoEntry: false });
  if (st === undefined || !st.isFile()) return null;
  const res = R.try(() => fs.readFileSync(file, "utf8"));
  return R.isSuccess(res) ? res.success : null;
};

const readLeanToolchain = (
  cwd: string
): { readonly toolchain: string; readonly elanBinDir: string } => {
  const raw = readTextIfFile(path.join(cwd, "lean", "lean-toolchain"));
  const first =
    raw === null
      ? undefined
      : A.findFirst(A.map(T.split("\n")(raw), T.trim), (line) => line !== "");
  const toolchain =
    first !== undefined && O.isSome(first)
      ? first.value
      : V.KERNEL_PIN.toolchain;
  const derived = R.try(() => V.deriveKernelPin(toolchain));
  return {
    toolchain,
    elanBinDir: R.isSuccess(derived)
      ? derived.success.elanBinDir
      : V.KERNEL_PIN.elanBinDir,
  };
};

const readRustToolchain = (cwd: string): string | null => {
  const raw = readTextIfFile(path.join(cwd, "rust-toolchain.toml"));
  if (raw === null) return null;
  const parsed = W.parseToml(raw);
  if (R.isFailure(parsed)) return null;
  const section = parsed.success["toolchain"];
  return Sh.propS({ v: section, k: "channel" });
};

const findBinary = (
  name: string,
  dirs: ReadonlyArray<string>
): string | null => {
  const fileName = `${name}${exeSuffix}`;
  for (const dir of dirs) {
    if (dir === "") continue;
    const candidate = path.join(dir, fileName);
    const st = fs.statSync(candidate, { throwIfNoEntry: false });
    if (st?.isFile() !== true) continue;
    const ok = R.try(() => {
      fs.accessSync(candidate, fs.constants.X_OK);
    });
    if (R.isSuccess(ok)) return candidate;
  }
  return null;
};

const probeBinaryVersion = (binPath: string): string | null => {
  const run = spawnSync(binPath, ["--version"], {
    encoding: "utf8",
    timeout: 2000,
    stdio: ["ignore", "pipe", "pipe"],
    shell: false,
  });
  if (run.status !== 0) return null;
  const line = A.findFirst(
    A.map(T.split("\n")(run.stdout), T.trim),
    (entry) => entry !== ""
  );
  return O.isSome(line) ? line.value : null;
};

const readEnvOr = (name: string, fallback: string) =>
  Cfg.String(name).pipe(
    Cfg.withDefault(fallback),
    E.orElseSucceed(() => fallback)
  );

export const inspectEnv = E.fnUntraced(function* (cwd: string) {
  const leanPin = readLeanToolchain(cwd);
  const rustToolchain = readRustToolchain(cwd);
  const defaultElan = path.join(os.homedir(), ".elan");
  const defaultCargo = path.join(os.homedir(), ".cargo");
  const elanRaw = yield* readEnvOr("ELAN_HOME", defaultElan);
  const cargoRaw = yield* readEnvOr("CARGO_HOME", defaultCargo);
  const pathEnv = yield* readEnvOr("PATH", "");
  const elanHome = elanRaw !== "" ? elanRaw : defaultElan;
  const cargoHome = cargoRaw !== "" ? cargoRaw : defaultCargo;
  const elanTcBin = path.join(elanHome, leanPin.elanBinDir);
  const elanBin = path.join(elanHome, "bin");
  const cargoBin = path.join(cargoHome, "bin");
  const targetRelease = path.join(cwd, "rust", "target", "release");
  const targetDebug = path.join(cwd, "rust", "target", "debug");
  const currentPathEntries = A.filter(
    T.split(path.delimiter)(pathEnv),
    (entry) => entry !== ""
  );
  const searchDirs = A.dedupe([
    elanTcBin,
    elanBin,
    cargoBin,
    targetRelease,
    targetDebug,
    ...currentPathEntries,
  ]);
  const prependDirs = A.filter([elanTcBin, elanBin, cargoBin], Sh.isDir);
  const recommendedPath = A.join(
    A.dedupe([...prependDirs, ...currentPathEntries]),
    path.delimiter
  );
  const binaries: ReadonlyArray<EnvBinary> = A.map(BINARY_SPECS, (spec) => {
    const binPath = findBinary(spec.name, searchDirs);
    return {
      name: spec.name,
      required: spec.required,
      found: binPath !== null,
      path: binPath,
      version:
        binPath !== null && spec.probeVersion
          ? probeBinaryVersion(binPath)
          : null,
    };
  });
  return {
    tool: "proofseam",
    command: "env",
    ok: A.every(binaries, (b) => !b.required || b.found),
    leanToolchain: leanPin.toolchain,
    rustToolchain,
    elanHome,
    cargoHome,
    recommendedPath,
    shellExport: `export PATH=${shellQuote(recommendedPath)}`,
    binaries,
  } satisfies EnvReport;
});

export const renderEnv = (report: EnvReport): string =>
  A.join(
    [
      `proofseam env: ${report.ok ? "OK" : "MISSING_REQUIRED"}`,
      `lean_toolchain: ${report.leanToolchain}`,
      `rust_toolchain: ${report.rustToolchain ?? "none"}`,
      `elan_home: ${shellQuote(report.elanHome)}`,
      `cargo_home: ${shellQuote(report.cargoHome)}`,
      report.shellExport,
      ...A.map(report.binaries, (b) => {
        const tag = b.required ? "required" : "optional";
        if (!b.found || b.path === null)
          return `bin ${b.name}: MISSING [${tag}]`;
        const ver = b.version === null ? "" : ` (${b.version})`;
        return `bin ${b.name}: ${shellQuote(b.path)}${ver} [${tag}]`;
      }),
    ],
    "\n"
  );

export const executeEnv = (cfg: {
  readonly cwd: O.Option<string>;
  readonly json: boolean;
}) =>
  E.gen(function* () {
    const rawCwd = path.resolve(O.getOrUndefined(cfg.cwd) ?? ".");
    if (!Sh.isDir(rawCwd))
      return yield* Sh.fail({
        code: "io",
        message: `Not a directory: ${rawCwd}`,
      });
    const report = yield* inspectEnv(fs.realpathSync(rawCwd));
    const output = cfg.json
      ? yield* encEnv(report).pipe(
          E.mapError((e) => Sh.fail({ code: "encode", message: String(e) }))
        )
      : renderEnv(report);
    return { output, exitCode: report.ok ? 0 : 2 };
  });
