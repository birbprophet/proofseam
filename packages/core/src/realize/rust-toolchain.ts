import { existsSync, mkdirSync, readdirSync, lstatSync } from "node:fs";
import { homedir } from "node:os";
import { delimiter, dirname, join } from "node:path";

import * as A from "effect/Array";
import * as E from "effect/Effect";
import { dual } from "effect/Function";
import * as Order from "effect/Order";
import * as R from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import * as C from "../contract/index.ts";
import { appendFallbackToolPath } from "../staged-exec.ts";
import { readUtf8Strict } from "../strict-utf8.ts";
import { ProcExecError, runProcAsync, runProcSafe } from "./proc.ts";
import {
  elanBin,
  isExecFile,
  resolveExecutable as resBin,
  RUST_LEAN_TOOLCHAIN as LEAN_TC,
  RUST_TOOLCHAIN_CHANNEL as RUST_TC,
  sanitizedEnv,
} from "./rust-guard.ts";
import type { NoStdRustRealizationConfig as Cfg } from "./rust-spec.ts";

const WF = C.WellFormedString;
export const ProvisionStamp = S.Struct({
  aeneas: WF,
  charon: WF,
  charonRust: WF,
  lean: WF,
  platform: WF,
});
export type ProvisionStamp = typeof ProvisionStamp.Type;
const isFullSha = (p: string) => /^[0-9a-f]{40}$/u.test(p);
const PROVENANCE_IDENTITY = {
  leanToolchain: WF,
  leanCommit: WF,
  kernelVersion: WF,
  cargoVersion: WF,
  charonVersion: WF,
  charonCommit: WF,
  aeneasVersion: WF,
};
export const ToolchainProvenance = S.Struct({
  ...PROVENANCE_IDENTITY,
  coherent: S.Boolean,
  issues: S.Array(WF),
  digest: S.optionalKey(C.Sha256Digest),
}).check(
  S.makeFilter((p) => {
    if (p.coherent !== (p.issues.length === 0))
      return "coherent iff zero provenance issues";
    if (p.coherent !== (p.digest !== undefined))
      return "provenance digest iff coherent";
    return !p.coherent || isFullSha(p.charonCommit)
      ? undefined
      : "coherent provenance requires a full Charon commit";
  })
);
export type ToolchainProvenance = typeof ToolchainProvenance.Type;
export const VerifiedToolchainProvenance = S.Struct({
  ...PROVENANCE_IDENTITY,
  charonCommit: WF.check(
    S.makeFilter(
      (c: string) => isFullSha(c) || "expected a full lowercase Charon commit"
    )
  ),
  coherent: S.Literal(true),
  issues: S.Tuple([]),
  digest: C.Sha256Digest,
});
export type VerifiedToolchainProvenance =
  typeof VerifiedToolchainProvenance.Type;
const isVerifiedProvenance = S.is(VerifiedToolchainProvenance);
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
  readonly provenance: VerifiedToolchainProvenance;
}

const semVer = (raw: string | undefined) => {
  const m = raw
    ? /^(0|[1-9]\d*)\.(0|[1-9]\d*)\.(0|[1-9]\d*)([-+].*)?$/u.exec(raw)
    : null;
  return m ? { major: Number(m[1]), suffix: m[4] ?? "" } : undefined;
};
const EXP_LEAN = Str.replace(/^leanprover\/lean4:v/u, "")(LEAN_TC);
const encJ = S.encodeSync(S.fromJsonString(S.Json));
const decStamp = S.decodeUnknownResult(S.fromJsonString(ProvisionStamp));
const isPin = (p: string) => /^[0-9a-f]{7,40}$/u.test(p);
const pinOk = (got: string, exp: string) =>
  isPin(exp) && (Str.startsWith(exp)(got) || Str.startsWith(got)(exp));
export const matchesFullCommitPin: {
  (expected: string): (observed: string) => boolean;
  (observed: string, expected: string): boolean;
} = dual(
  2,
  (observed: string, expected: string): boolean =>
    isFullSha(expected) && observed === expected
);

export const toolchainPinIssues = (
  pins: ExpectedToolchainPins | undefined
): ReadonlyArray<string> => [
  ...(pins?.charonCommit !== undefined && !isFullSha(pins.charonCommit)
    ? [
        `Expected Charon commit must be a full 40-character lowercase hex SHA: ${pins.charonCommit}`,
      ]
    : []),
  ...(pins?.aeneasVersion !== undefined && !/^\S+$/u.test(pins.aeneasVersion)
    ? [
        `Expected Aeneas version must be non-empty without whitespace: ${pins.aeneasVersion}`,
      ]
    : []),
];

export const parseCharonVersion = (
  stdout: string
): { readonly version: string; readonly commit: string } | undefined => {
  const m = /^(\S+)\s+\(([0-9a-f]{40})\)/mu.exec(Str.trim(stdout));
  const [version, commit] = [m?.[1], m?.[2]];
  return version && commit && semVer(version) ? { version, commit } : undefined;
};

const sidecar = <T>(
  p: string,
  lbl: string,
  parse: (t: string) => T | undefined
): { readonly value?: T; readonly error?: string } => {
  if (lstatSync(p, { throwIfNoEntry: false }) === undefined) return {};
  const raw = R.try(() => readUtf8Strict(p));
  if (R.isFailure(raw)) return { error: `Unreadable ${lbl} at ${p}` };
  const value = parse(raw.success);
  return value === undefined
    ? { error: `Malformed ${lbl} at ${p}` }
    : { value };
};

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
  const iss: Array<string> = [...(i.stampErrors ?? [])];
  if (!isPin(i.leanCommit))
    iss.push(`Invalid Lean commit pin: ${i.leanCommit}`);
  if (!isFullSha(i.charonCommit))
    iss.push(`Invalid Charon commit pin: ${i.charonCommit}`);
  if (Str.trim(i.aeneasVersion) === "")
    iss.push("Missing Aeneas version/revision pin");
  const [cs, as] = [i.charonStamp, i.aeneasStamp];
  for (const [lbl, s] of [
    ["Charon", cs],
    ["Aeneas", as],
  ] as const) {
    if (!s) continue;
    if (s.lean !== LEAN_TC)
      iss.push(`${lbl} provision stamp targets ${s.lean}, expected ${LEAN_TC}`);
    if (s.aeneas !== i.aeneasVersion)
      iss.push(
        `${lbl} provision stamp targets Aeneas ${s.aeneas}, got ${i.aeneasVersion}`
      );
  }
  if (cs && i.charonBundledRust && cs.charonRust !== i.charonBundledRust)
    iss.push(
      `Charon provision stamp targets Rust ${cs.charonRust}, bundled rust-toolchain is ${i.charonBundledRust}`
    );
  if ((cs === undefined) !== (as === undefined))
    iss.push(
      "Charon/Aeneas provision stamp mismatch (only one binary has .proofseam-provision.json)"
    );
  else if (
    cs &&
    as &&
    (cs.charon !== as.charon ||
      cs.aeneas !== as.aeneas ||
      cs.charonRust !== as.charonRust ||
      cs.lean !== as.lean)
  )
    iss.push(
      `Charon/Aeneas provision stamp mismatch (${cs.charon}/${cs.aeneas}/${cs.charonRust} vs ${as.charon}/${as.aeneas}/${as.charonRust})`
    );
  const ex = i.expected;
  if (ex?.leanCommit !== undefined && !pinOk(i.leanCommit, ex.leanCommit))
    iss.push(
      `Lean commit drift: got ${i.leanCommit}, expected ${ex.leanCommit}`
    );
  iss.push(...toolchainPinIssues(ex));
  if (
    ex?.charonCommit !== undefined &&
    !matchesFullCommitPin(i.charonCommit, ex.charonCommit)
  )
    iss.push(
      `Charon commit drift: got ${i.charonCommit}, expected ${ex.charonCommit}`
    );
  if (
    ex?.aeneasVersion !== undefined &&
    (Str.trim(ex.aeneasVersion) === "" || i.aeneasVersion !== ex.aeneasVersion)
  )
    iss.push(
      `Aeneas version drift: got ${i.aeneasVersion}, expected ${ex.aeneasVersion}`
    );
  const issues = A.sort(A.dedupe(iss), Order.String);
  const coherent = issues.length === 0;
  const digest = () =>
    C.sha256Digest(
      encJ([
        "proofseam:toolchain-provenance/1",
        LEAN_TC,
        i.leanCommit,
        i.kernelVersion,
        i.cargoVersion,
        i.charonVersion,
        i.charonCommit,
        i.aeneasVersion,
      ])
    );
  return Object.freeze({
    leanToolchain: LEAN_TC,
    leanCommit: i.leanCommit,
    kernelVersion: i.kernelVersion,
    cargoVersion: i.cargoVersion,
    charonVersion: i.charonVersion,
    charonCommit: i.charonCommit,
    aeneasVersion: i.aeneasVersion,
    coherent,
    issues: Object.freeze(issues),
    ...(coherent ? { digest: digest() } : {}),
  });
};

const BANNER = /^Lean \(version ([^,\s)]+),[^)]*\bcommit ([0-9a-f]{7,40})\b/mu;
export const parsePinnedLeanKernelVersion = (
  stdout: string
): string | undefined => {
  const m = BANNER.exec(stdout);
  const [v, c] = [m?.[1], m?.[2]];
  return v === EXP_LEAN && c && semVer(v)?.suffix === ""
    ? `leanchecker:${v}+${Str.slice(0, 12)(c)}`
    : undefined;
};

const pushLibs = (base: string, out: Array<string>) => {
  if (!existsSync(base)) return;
  for (const e of readdirSync(base, { withFileTypes: true })) {
    const lib = join(base, e.name, ".lake", "build", "lib", "lean");
    if (e.isDirectory() && existsSync(lib)) out.push(lib);
  }
};
const pushPkgs = (lp: string, roots: Array<string>) => {
  if (existsSync(lp))
    for (const h of A.reverse(A.sort(readdirSync(lp), Order.String)))
      roots.push(join(lp, h));
};

export const findAeneasTools = (cfg: Cfg) => {
  const dirs: Array<string> = [];
  const env: NodeJS.ProcessEnv = { ...process.env };
  const envCache = env["PROOFSEAM_AENEAS_CACHE"];
  const cache =
    envCache !== undefined && envCache !== ""
      ? envCache
      : join(homedir(), ".cache", "aeneas");
  const roots = cfg.aeneasLakePackagesDir ? [cfg.aeneasLakePackagesDir] : [];
  if (existsSync(cache)) {
    if (existsSync(join(cache, "bin"))) dirs.push(join(cache, "bin"));
    pushPkgs(join(cache, "lake-packages"), roots);
    const sub = A.filter(readdirSync(cache, { withFileTypes: true }), (e) =>
      e.isDirectory()
    );
    for (const d of A.reverse(
      A.sort(
        A.map(sub, (e) => e.name),
        Order.String
      )
    )) {
      dirs.push(join(cache, d, "bin"));
      pushPkgs(join(cache, d, "lake-packages"), roots);
    }
  }
  const toolEnv = sanitizedEnv();
  const search = appendFallbackToolPath({
    pathEnv: toolEnv["PATH"],
    home: toolEnv["HOME"],
  });
  dirs.push(...A.filter(Str.split(delimiter)(search), Boolean));
  let ch = cfg.charonBinary ? resBin(cfg.charonBinary) : undefined;
  let ae = cfg.aeneasBinary ? resBin(cfg.aeneasBinary) : undefined;
  if ((cfg.charonBinary && !ch) || (cfg.aeneasBinary && !ae)) return undefined;
  for (const d of dirs) {
    if (!ch && isExecFile(join(d, "charon"))) ch = join(d, "charon");
    if (!ae && isExecFile(join(d, "aeneas"))) ae = join(d, "aeneas");
  }
  const leanPaths: Array<string> = [];
  for (const r of roots) {
    const aL = join(r, "aeneas", "backends", "lean");
    const lib = join(aL, ".lake", "build", "lib", "lean");
    if (!existsSync(join(lib, "Aeneas.olean"))) continue;
    leanPaths.push(lib);
    pushLibs(r, leanPaths);
    pushLibs(join(aL, ".lake", "packages"), leanPaths);
    break;
  }
  return ch && ae && leanPaths.length > 0
    ? { charon: ch, aeneas: ae, leanPaths }
    : undefined;
};

export const probeToolchain = (i: {
  readonly cfg: Cfg;
  readonly stage: string;
  readonly cargoHome: string;
}): E.Effect<{ readonly ok: ProbedToolchain } | { readonly err: string }> =>
  E.gen(function* () {
    const lean = resBin(i.cfg.leanBinary ?? elanBin("lean"));
    if (!lean) return { err: `Lean ${EXP_LEAN} provenance check failed` };
    const checker = resBin(i.cfg.leancheckerBinary ?? elanBin("leanchecker"));
    const cargo = resBin(i.cfg.cargoBinary ?? "cargo");
    const tools = findAeneasTools(i.cfg);
    const pe = join(i.stage, "probe_empty");
    mkdirSync(pe, { recursive: true });
    const maybe = (
      cmd: string | undefined,
      args: ReadonlyArray<string>,
      cwd: string,
      env?: Record<string, string>
    ) =>
      cmd
        ? runProcSafe({ cmd, args, cwd, ...(env ? { env } : {}) })
        : E.undefined;
    const [lv, cp, cv, chV, aeV] = yield* E.all(
      [
        runProcSafe({
          cmd: lean,
          args: ["--version"],
          cwd: i.stage,
          env: { ELAN_TOOLCHAIN: LEAN_TC },
        }),
        maybe(checker, ["--fresh", "__ProofseamProbe__"], pe, {
          ELAN_TOOLCHAIN: LEAN_TC,
          LEAN_PATH: pe,
        }),
        maybe(cargo, ["--version"], i.stage, {
          RUSTUP_TOOLCHAIN: RUST_TC,
          CARGO_HOME: i.cargoHome,
        }),
        maybe(tools?.charon, ["version"], i.stage),
        maybe(tools?.aeneas, ["-version"], i.stage),
      ],
      { concurrency: 5 }
    );
    const leanCommit = BANNER.exec(lv.stdout)?.[2];
    const kernelVersion =
      lv.code === 0 ? parsePinnedLeanKernelVersion(lv.stdout) : undefined;
    if (!kernelVersion || !leanCommit)
      return { err: `Lean ${EXP_LEAN} provenance check failed` };
    if (
      !checker ||
      !cp ||
      cp.code === 0 ||
      !Str.includes("Could not find any oleans for: __ProofseamProbe__")(
        `${cp.stderr}\n${cp.stdout}`
      )
    )
      return { err: "leanchecker provenance check failed" };
    const cargoVersion =
      cv?.code === 0 ? /^cargo\s+(\S+)/mu.exec(cv.stdout)?.[1] : undefined;
    if (!cargo || !cargoVersion || semVer(cargoVersion)?.major !== 1)
      return { err: "cargo provenance check failed" };
    if (!tools)
      return {
        err: "Charon/Aeneas toolchain unavailable; proven status requires fresh extraction",
      };
    const charon = chV?.code === 0 ? parseCharonVersion(chV.stdout) : undefined;
    if (!charon) return { err: "Charon provenance check failed" };
    const aeneasVersion =
      aeV?.code === 0
        ? /^aeneas\s+(\S+)/mu.exec(Str.trim(aeV.stdout))?.[1]
        : undefined;
    if (!aeneasVersion) return { err: "Aeneas provenance check failed" };
    const pSt = (s: string) => R.getOrUndefined(decStamp(s));
    const cs = sidecar(
      join(dirname(dirname(tools.charon)), ".proofseam-provision.json"),
      "provision stamp",
      pSt
    );
    const as = sidecar(
      join(dirname(dirname(tools.aeneas)), ".proofseam-provision.json"),
      "provision stamp",
      pSt
    );
    const cr = sidecar(
      join(dirname(tools.charon), "rust-toolchain"),
      "Charon rust-toolchain file",
      (s) => /^channel\s*=\s*"([^"]+)"/mu.exec(s)?.[1]
    );
    const stampErrors = A.filter(
      [cs.error, as.error, cr.error],
      (x): x is string => x !== undefined
    );
    const provenance = verifyToolchainProvenance({
      leanCommit: Str.slice(0, 12)(leanCommit),
      kernelVersion,
      cargoVersion,
      charonVersion: charon.version,
      charonCommit: charon.commit,
      aeneasVersion,
      charonStamp: cs.value,
      aeneasStamp: as.value,
      charonBundledRust: cr.value,
      stampErrors,
      expected: i.cfg.expectedToolchainPins,
    });
    if (!isVerifiedProvenance(provenance))
      return {
        err: `Toolchain provenance drift: ${A.join(provenance.issues, "; ")}`,
      };
    return {
      ok: {
        lean,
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
