import { existsSync, mkdirSync, readdirSync, readFileSync } from "node:fs";
import { homedir } from "node:os";
import { delimiter, dirname, join } from "node:path";

import * as C from "@proofseam/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Order from "effect/Order";
import * as Result from "effect/Result";
import * as Schema from "effect/Schema";
import * as Str from "effect/String";

import { ProcExecError, runProcAsync } from "./proc.ts";
import {
  elanBin,
  isExecFile,
  resolveExecutable,
  RUST_LEAN_TOOLCHAIN,
  RUST_TOOLCHAIN_CHANNEL,
  sanitizedEnv,
} from "./rust-guard.ts";
import {
  type ArithRustOp,
  type NoStdRustRealizationConfig,
  OP_META,
} from "./rust-spec.ts";

export const ProvisionStamp = Schema.Struct({
  aeneas: C.WellFormedString,
  charon: C.WellFormedString,
  charonRust: C.WellFormedString,
  lean: C.WellFormedString,
  platform: C.WellFormedString,
});
export type ProvisionStamp = typeof ProvisionStamp.Type;

export const ToolchainProvenance = Schema.Struct({
  leanToolchain: C.WellFormedString,
  leanCommit: C.WellFormedString,
  kernelVersion: C.WellFormedString,
  cargoVersion: C.WellFormedString,
  charonVersion: C.WellFormedString,
  charonCommit: C.WellFormedString,
  aeneasVersion: C.WellFormedString,
  coherent: Schema.Boolean,
  issues: Schema.Array(C.WellFormedString),
  digest: C.Sha256Digest,
});
export type ToolchainProvenance = typeof ToolchainProvenance.Type;

export interface ExpectedToolchainPins {
  readonly leanCommit?: string | undefined;
  readonly charonCommit?: string | undefined;
  readonly aeneasVersion?: string | undefined;
}

export interface ProbedToolchain {
  readonly lean: string;
  readonly kernelVersion: string;
  readonly checker: string;
  readonly cargo: string;
  readonly charon: string;
  readonly aeneas: string;
  readonly leanPaths: ReadonlyArray<string>;
  readonly provenance: ToolchainProvenance;
}

interface SemVer {
  readonly major: number;
  readonly minor: number;
  readonly patch: number;
  readonly suffix: string;
}

const parseSemVer = (raw: string | undefined): SemVer | undefined => {
  if (raw === undefined) return undefined;
  const m = /^(0|[1-9]\d*)\.(0|[1-9]\d*)\.(0|[1-9]\d*)([-+].*)?$/u.exec(raw);
  if (m === null) return undefined;
  return {
    major: Number(m[1]),
    minor: Number(m[2]),
    patch: Number(m[3]),
    suffix: m[4] ?? "",
  };
};

const EXPECTED_LEAN_VERSION = Str.replace(
  /^leanprover\/lean4:v/u,
  ""
)(RUST_LEAN_TOOLCHAIN);

const encJson = Schema.encodeSync(Schema.fromJsonString(Schema.Json));
const decStamp = Schema.decodeUnknownResult(
  Schema.fromJsonString(ProvisionStamp)
);

type ProvisionStampRead =
  | {
      readonly _tag: "Found";
      readonly path: string;
      readonly stamp: ProvisionStamp;
    }
  | {
      readonly _tag: "Invalid";
      readonly path: string;
      readonly reason: string;
    };

const readProvisionStampForBinary = (
  binaryPath: string
): ProvisionStampRead | undefined => {
  const candidate = join(
    dirname(dirname(binaryPath)),
    ".proofseam-provision.json"
  );
  if (!existsSync(candidate)) return undefined;
  const raw = Result.try(() => readFileSync(candidate, "utf8"));
  if (Result.isFailure(raw))
    return {
      _tag: "Invalid",
      path: candidate,
      reason: `Unreadable provision stamp at ${candidate}`,
    };
  const decoded = decStamp(raw.success);
  return Result.isSuccess(decoded)
    ? { _tag: "Found", path: candidate, stamp: decoded.success }
    : {
        _tag: "Invalid",
        path: candidate,
        reason: `Malformed provision stamp at ${candidate}`,
      };
};

const readBundledCharonRustChannel = (
  charonBinaryPath: string
):
  | { readonly _tag: "Found"; readonly channel: string }
  | { readonly _tag: "Invalid"; readonly reason: string }
  | undefined => {
  const candidate = join(dirname(charonBinaryPath), "rust-toolchain");
  if (!existsSync(candidate)) return undefined;
  const raw = Result.try(() => readFileSync(candidate, "utf8"));
  if (Result.isFailure(raw))
    return {
      _tag: "Invalid",
      reason: `Unreadable Charon rust-toolchain file at ${candidate}`,
    };
  const channel = /^channel\s*=\s*"([^"]+)"/mu.exec(raw.success)?.[1];
  return channel !== undefined
    ? { _tag: "Found", channel }
    : {
        _tag: "Invalid",
        reason: `Malformed Charon rust-toolchain file at ${candidate}`,
      };
};

const isValidCommitPin = (pin: string): boolean =>
  /^[0-9a-f]{7,40}$/u.test(pin);

export const verifyToolchainProvenance = (i: {
  readonly leanCommit: string;
  readonly kernelVersion: string;
  readonly cargoVersion: string;
  readonly charonVersion: string;
  readonly charonCommit: string;
  readonly aeneasVersion: string;
  readonly charonStamp?: ProvisionStamp | undefined;
  readonly aeneasStamp?: ProvisionStamp | undefined;
  readonly charonBundledRust?: string | undefined;
  readonly stampErrors?: ReadonlyArray<string> | undefined;
  readonly expected?: ExpectedToolchainPins | undefined;
}): ToolchainProvenance => {
  const issues: Array<string> = [...(i.stampErrors ?? [])];
  if (!isValidCommitPin(i.leanCommit))
    issues.push(`Invalid Lean commit pin: ${i.leanCommit}`);
  if (!isValidCommitPin(i.charonCommit))
    issues.push(`Invalid Charon commit pin: ${i.charonCommit}`);
  if (Str.trim(i.aeneasVersion) === "")
    issues.push("Missing Aeneas version/revision pin");
  if (i.charonStamp !== undefined && i.charonStamp.lean !== RUST_LEAN_TOOLCHAIN)
    issues.push(
      `Charon provision stamp targets ${i.charonStamp.lean}, expected ${RUST_LEAN_TOOLCHAIN}`
    );
  if (i.aeneasStamp !== undefined && i.aeneasStamp.lean !== RUST_LEAN_TOOLCHAIN)
    issues.push(
      `Aeneas provision stamp targets ${i.aeneasStamp.lean}, expected ${RUST_LEAN_TOOLCHAIN}`
    );
  if (i.charonStamp !== undefined && i.charonStamp.aeneas !== i.aeneasVersion)
    issues.push(
      `Charon provision stamp targets Aeneas ${i.charonStamp.aeneas}, got ${i.aeneasVersion}`
    );
  if (i.aeneasStamp !== undefined && i.aeneasStamp.aeneas !== i.aeneasVersion)
    issues.push(
      `Aeneas provision stamp targets Aeneas ${i.aeneasStamp.aeneas}, got ${i.aeneasVersion}`
    );
  if (
    i.charonStamp !== undefined &&
    i.charonBundledRust !== undefined &&
    i.charonStamp.charonRust !== i.charonBundledRust
  )
    issues.push(
      `Charon provision stamp targets Rust ${i.charonStamp.charonRust}, bundled rust-toolchain is ${i.charonBundledRust}`
    );
  if ((i.charonStamp === undefined) !== (i.aeneasStamp === undefined))
    issues.push(
      "Charon/Aeneas provision stamp mismatch (only one binary has .proofseam-provision.json)"
    );
  if (
    i.charonStamp !== undefined &&
    i.aeneasStamp !== undefined &&
    (i.charonStamp.charon !== i.aeneasStamp.charon ||
      i.charonStamp.aeneas !== i.aeneasStamp.aeneas ||
      i.charonStamp.charonRust !== i.aeneasStamp.charonRust ||
      i.charonStamp.lean !== i.aeneasStamp.lean)
  )
    issues.push(
      `Charon/Aeneas provision stamp mismatch (${i.charonStamp.charon}/${i.charonStamp.aeneas}/${i.charonStamp.charonRust} vs ${i.aeneasStamp.charon}/${i.aeneasStamp.aeneas}/${i.aeneasStamp.charonRust})`
    );
  const exp = i.expected;
  if (
    exp?.leanCommit !== undefined &&
    (!isValidCommitPin(exp.leanCommit) ||
      (!Str.startsWith(exp.leanCommit)(i.leanCommit) &&
        !Str.startsWith(i.leanCommit)(exp.leanCommit)))
  )
    issues.push(
      `Lean commit drift: got ${i.leanCommit}, expected ${exp.leanCommit}`
    );
  if (
    exp?.charonCommit !== undefined &&
    (!isValidCommitPin(exp.charonCommit) ||
      (!Str.startsWith(exp.charonCommit)(i.charonCommit) &&
        !Str.startsWith(i.charonCommit)(exp.charonCommit)))
  )
    issues.push(
      `Charon commit drift: got ${i.charonCommit}, expected ${exp.charonCommit}`
    );
  if (
    exp?.aeneasVersion !== undefined &&
    (Str.trim(exp.aeneasVersion) === "" ||
      i.aeneasVersion !== exp.aeneasVersion)
  )
    issues.push(
      `Aeneas version drift: got ${i.aeneasVersion}, expected ${exp.aeneasVersion}`
    );
  const sortedIssues = Arr.sort(Arr.dedupe(issues), Order.String);
  const digest = C.sha256Digest(
    encJson([
      "proofseam:toolchain-provenance/1",
      RUST_LEAN_TOOLCHAIN,
      i.leanCommit,
      i.kernelVersion,
      i.cargoVersion,
      i.charonVersion,
      i.charonCommit,
      i.aeneasVersion,
    ])
  );
  return Object.freeze({
    leanToolchain: RUST_LEAN_TOOLCHAIN,
    leanCommit: i.leanCommit,
    kernelVersion: i.kernelVersion,
    cargoVersion: i.cargoVersion,
    charonVersion: i.charonVersion,
    charonCommit: i.charonCommit,
    aeneasVersion: i.aeneasVersion,
    coherent: sortedIssues.length === 0,
    issues: Object.freeze(sortedIssues),
    digest,
  });
};

export const parsePinnedLeanKernelVersion = (
  stdout: string
): string | undefined => {
  const leanMatch =
    /^Lean \(version ([^,\s)]+),[^)]*\bcommit ([0-9a-f]{7,40})\b/mu.exec(
      stdout
    );
  const version = leanMatch?.[1];
  const commit = leanMatch?.[2];
  const semVer = parseSemVer(version);
  if (
    leanMatch === null ||
    version === undefined ||
    commit === undefined ||
    semVer === undefined ||
    semVer.suffix !== "" ||
    version !== EXPECTED_LEAN_VERSION
  )
    return undefined;
  return `leanchecker:${version}+${Str.slice(0, 12)(commit)}`;
};

const collectAeneasCacheDirs = (
  cache: string,
  dirs: Array<string>,
  pkgRoots: Array<string>
): void => {
  if (!existsSync(cache)) return;
  const directBin = join(cache, "bin");
  if (existsSync(directBin)) dirs.push(directBin);
  const directLp = join(cache, "lake-packages");
  if (existsSync(directLp)) {
    for (const h of Arr.reverse(Arr.sort(readdirSync(directLp), Order.String)))
      pkgRoots.push(join(directLp, h));
  }
  const entries = Arr.filter(readdirSync(cache, { withFileTypes: true }), (e) =>
    e.isDirectory()
  );
  const names = Arr.reverse(
    Arr.sort(
      Arr.map(entries, (e) => e.name),
      Order.String
    )
  );
  for (const d of names) {
    dirs.push(join(cache, d, "bin"));
    const lp = join(cache, d, "lake-packages");
    if (existsSync(lp))
      for (const h of Arr.reverse(Arr.sort(readdirSync(lp), Order.String)))
        pkgRoots.push(join(lp, h));
  }
};

export const findAeneasTools = (cfg: NoStdRustRealizationConfig) => {
  const dirs: Array<string> = [];
  const env: NodeJS.ProcessEnv = { ...process.env };
  const envCache = env["PROOFSEAM_AENEAS_CACHE"];
  const cache =
    envCache !== undefined && envCache !== ""
      ? envCache
      : join(homedir(), ".cache", "aeneas");
  const pkgRoots =
    cfg.aeneasLakePackagesDir === undefined ? [] : [cfg.aeneasLakePackagesDir];
  collectAeneasCacheDirs(cache, dirs, pkgRoots);
  for (const d of Arr.filter(
    Str.split(delimiter)(sanitizedEnv()["PATH"] ?? ""),
    Boolean
  )) {
    dirs.push(d);
  }
  let charon =
    cfg.charonBinary === undefined
      ? undefined
      : resolveExecutable(cfg.charonBinary);
  let aeneas =
    cfg.aeneasBinary === undefined
      ? undefined
      : resolveExecutable(cfg.aeneasBinary);
  if (cfg.charonBinary !== undefined && charon === undefined) return undefined;
  if (cfg.aeneasBinary !== undefined && aeneas === undefined) return undefined;
  for (const d of dirs) {
    if (charon === undefined && isExecFile(join(d, "charon")))
      charon = join(d, "charon");
    if (aeneas === undefined && isExecFile(join(d, "aeneas")))
      aeneas = join(d, "aeneas");
  }
  const leanPaths: Array<string> = [];
  for (const r of pkgRoots) {
    const aLib = join(
      r,
      "aeneas",
      "backends",
      "lean",
      ".lake",
      "build",
      "lib",
      "lean"
    );
    if (!existsSync(join(aLib, "Aeneas.olean"))) continue;
    leanPaths.push(aLib);
    for (const e of readdirSync(r, { withFileTypes: true })) {
      const lib = join(r, e.name, ".lake", "build", "lib", "lean");
      if (e.isDirectory() && existsSync(lib)) leanPaths.push(lib);
    }
    const nestedPackages = join(
      r,
      "aeneas",
      "backends",
      "lean",
      ".lake",
      "packages"
    );
    if (existsSync(nestedPackages))
      for (const e of readdirSync(nestedPackages, { withFileTypes: true })) {
        const lib = join(
          nestedPackages,
          e.name,
          ".lake",
          "build",
          "lib",
          "lean"
        );
        if (e.isDirectory() && existsSync(lib)) leanPaths.push(lib);
      }
    break;
  }
  return charon !== undefined && aeneas !== undefined && leanPaths.length > 0
    ? { charon, aeneas, leanPaths }
    : undefined;
};

const runProcQuiet = (i: {
  readonly cmd: string;
  readonly args: ReadonlyArray<string>;
  readonly cwd: string;
  readonly env?: Record<string, string>;
  readonly input?: string;
}): Effect.Effect<{
  readonly code: number;
  readonly stdout: string;
  readonly stderr: string;
}> =>
  runProcAsync(i).pipe(
    Effect.catch((err) =>
      Effect.succeed({ code: 1, stdout: "", stderr: err.message })
    )
  );

export const probeToolchain = (i: {
  readonly cfg: NoStdRustRealizationConfig;
  readonly stage: string;
  readonly cargoHome: string;
}): Effect.Effect<
  { readonly ok: ProbedToolchain } | { readonly err: string }
> =>
  Effect.gen(function* () {
    const leanBin = resolveExecutable(i.cfg.leanBinary ?? elanBin("lean"));
    if (leanBin === undefined)
      return { err: `Lean ${EXPECTED_LEAN_VERSION} provenance check failed` };
    const checker = resolveExecutable(
      i.cfg.leancheckerBinary ?? elanBin("leanchecker")
    );
    const cargo = resolveExecutable(i.cfg.cargoBinary ?? "cargo");
    const tools = findAeneasTools(i.cfg);
    const probeEmpty = join(i.stage, "probe_empty");
    mkdirSync(probeEmpty, { recursive: true });
    const none = Effect.succeed<
      | {
          readonly code: number;
          readonly stdout: string;
          readonly stderr: string;
        }
      | undefined
    >(undefined);
    const [leanVer, chkProbe, cargoVer, chVer, aeVer] = yield* Effect.all(
      [
        runProcQuiet({
          cmd: leanBin,
          args: ["--version"],
          cwd: i.stage,
          env: { ELAN_TOOLCHAIN: RUST_LEAN_TOOLCHAIN },
        }),
        checker === undefined
          ? none
          : runProcQuiet({
              cmd: checker,
              args: ["--fresh", "__ProofseamProbe__"],
              cwd: probeEmpty,
              env: {
                ELAN_TOOLCHAIN: RUST_LEAN_TOOLCHAIN,
                LEAN_PATH: probeEmpty,
              },
            }),
        cargo === undefined
          ? none
          : runProcQuiet({
              cmd: cargo,
              args: ["--version"],
              cwd: i.stage,
              env: {
                RUSTUP_TOOLCHAIN: RUST_TOOLCHAIN_CHANNEL,
                CARGO_HOME: i.cargoHome,
              },
            }),
        tools === undefined
          ? none
          : runProcQuiet({
              cmd: tools.charon,
              args: ["version"],
              cwd: i.stage,
            }),
        tools === undefined
          ? none
          : runProcQuiet({
              cmd: tools.aeneas,
              args: ["-version"],
              cwd: i.stage,
            }),
      ],
      { concurrency: 5 }
    );
    const leanCommit =
      /^Lean \(version [^,\s)]+,[^)]*\bcommit ([0-9a-f]{7,40})\b/mu.exec(
        leanVer.stdout
      )?.[1];
    const kernelVersion =
      leanVer.code === 0
        ? parsePinnedLeanKernelVersion(leanVer.stdout)
        : undefined;
    if (kernelVersion === undefined || leanCommit === undefined)
      return { err: `Lean ${EXPECTED_LEAN_VERSION} provenance check failed` };
    if (
      checker === undefined ||
      chkProbe === undefined ||
      chkProbe.code === 0 ||
      !Str.includes("Could not find any oleans for: __ProofseamProbe__")(
        `${chkProbe.stderr}\n${chkProbe.stdout}`
      )
    )
      return { err: "leanchecker provenance check failed" };
    const cargoMatch = /^cargo\s+(\S+)/mu.exec(
      cargoVer === undefined ? "" : cargoVer.stdout
    );
    const cargoVersion = cargoMatch?.[1];
    const cargoSemVer = parseSemVer(cargoVersion);
    if (
      cargo === undefined ||
      cargoVer === undefined ||
      cargoVer.code !== 0 ||
      cargoVersion === undefined ||
      cargoSemVer === undefined ||
      cargoSemVer.major !== 1
    )
      return { err: "cargo provenance check failed" };
    if (tools === undefined)
      return {
        err: "Charon/Aeneas toolchain unavailable; proven status requires fresh extraction",
      };
    const chMatch = /^(\S+)\s+\(([0-9a-f]{7,40})\)/mu.exec(
      chVer === undefined ? "" : Str.trim(chVer.stdout)
    );
    const charonVersion = chMatch?.[1];
    const charonCommit = chMatch?.[2];
    const chSemVer = parseSemVer(charonVersion);
    if (
      chVer === undefined ||
      chVer.code !== 0 ||
      charonVersion === undefined ||
      charonCommit === undefined ||
      chSemVer === undefined
    )
      return { err: "Charon provenance check failed" };
    const aeMatch = /^aeneas\s+(\S+)/mu.exec(
      aeVer === undefined ? "" : Str.trim(aeVer.stdout)
    );
    const aeneasVersion = aeMatch?.[1];
    if (aeVer === undefined || aeVer.code !== 0 || aeneasVersion === undefined)
      return { err: "Aeneas provenance check failed" };
    const charonStampRead = readProvisionStampForBinary(tools.charon);
    const aeneasStampRead = readProvisionStampForBinary(tools.aeneas);
    const charonRustRead = readBundledCharonRustChannel(tools.charon);
    const stampErrors: Array<string> = [];
    if (charonStampRead?._tag === "Invalid")
      stampErrors.push(charonStampRead.reason);
    if (aeneasStampRead?._tag === "Invalid")
      stampErrors.push(aeneasStampRead.reason);
    if (charonRustRead?._tag === "Invalid")
      stampErrors.push(charonRustRead.reason);
    const provenance = verifyToolchainProvenance({
      leanCommit: Str.slice(0, 12)(leanCommit),
      kernelVersion,
      cargoVersion,
      charonVersion,
      charonCommit: Str.slice(0, 12)(charonCommit),
      aeneasVersion,
      charonStamp:
        charonStampRead?._tag === "Found" ? charonStampRead.stamp : undefined,
      aeneasStamp:
        aeneasStampRead?._tag === "Found" ? aeneasStampRead.stamp : undefined,
      charonBundledRust:
        charonRustRead?._tag === "Found" ? charonRustRead.channel : undefined,
      stampErrors,
      expected: i.cfg.expectedToolchainPins,
    });
    if (!provenance.coherent)
      return {
        err: `Toolchain provenance drift: ${Arr.join(provenance.issues, "; ")}`,
      };
    return {
      ok: {
        lean: leanBin,
        kernelVersion,
        checker,
        cargo,
        charon: tools.charon,
        aeneas: tools.aeneas,
        leanPaths: tools.leanPaths,
        provenance,
      },
    };
  });

export { ProcExecError, runProcAsync };

export const cargoToml = (crateName: string) =>
  `[workspace]\n\n[package]\nname = "${crateName}"\nversion = "0.1.0"\nedition = "2024"\n\n[lib]\npath = "src/lib.rs"\n\n[lints.rust]\nunsafe_code = "forbid"\nrust_2018_idioms = { level = "deny", priority = -1 }\nunused_must_use = "deny"\n\n[lints.clippy]\nall = { level = "deny", priority = -1 }\npedantic = { level = "deny", priority = -1 }\nnursery = { level = "deny", priority = -1 }\narithmetic_side_effects = "forbid"\nas_conversions = "forbid"\nfloat_arithmetic = "forbid"\nunwrap_used = "forbid"\nexpect_used = "forbid"\npanic = "forbid"\nindexing_slicing = "forbid"\ninteger_division = "forbid"\nprint_stderr = "forbid"\nprint_stdout = "forbid"\nunreachable = "forbid"\nmem_forget = "forbid"\nexit = "forbid"\ncast_possible_truncation = "forbid"\ncast_sign_loss = "forbid"\ncast_lossless = "forbid"\nallow_attributes = "forbid"\nallow_attributes_without_reason = "forbid"\ntodo = "forbid"\nunimplemented = "forbid"\ndbg_macro = "forbid"\n`;

export const rustVectorBin = (i: {
  readonly crateName: string;
  readonly ops: ReadonlyArray<ArithRustOp>;
}) => {
  const arms = Arr.map(i.ops, (op) => {
    const [r, , opt] = OP_META[op];
    return opt
      ? `        "${op}" => match ${i.crateName}::${r}(a, b) { Some(v) => println!("\\"{v}\\""), None => println!("null") },`
      : `        "${op}" => println!("\\"{}\\"", ${i.crateName}::${r}(a, b)),`;
  });
  return `use std::io::{self, BufRead};\nfn main() {\n    for line in io::stdin().lock().lines() {\n        let Ok(l) = line else { return };\n        let mut it = l.split_whitespace();\n        let (Some(op), Some(sa), Some(sb)) = (it.next(), it.next(), it.next()) else { return };\n        let (Ok(a), Ok(b)) = (sa.parse::<u64>(), sb.parse::<u64>()) else { return };\n        match op {\n${Arr.join(arms, "\n")}\n        _ => println!("\\"err\\""),\n        }\n    }\n}\n`;
};
