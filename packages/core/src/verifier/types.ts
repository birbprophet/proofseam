import {
  accessSync,
  constants,
  existsSync,
  realpathSync,
  statSync,
} from "node:fs";
import { availableParallelism } from "node:os";
import * as P from "node:path";

import * as Arr from "effect/Array";
import type * as Effect from "effect/Effect";
import type * as FS from "effect/FileSystem";
import * as Num from "effect/Number";
import * as Order from "effect/Order";
import type * as CPS from "effect/process/ChildProcessSpawner";
import * as Result from "effect/Result";
import * as Schema from "effect/Schema";
import * as Str from "effect/String";

import * as C from "../contract/index.ts";
import type { MemGuard } from "../mem.ts";
import { isForbiddenKernelAxiom } from "./verdict-axioms.ts";
export const OLEAN_CODES = [
  "olean-extension",
  "definition-choice",
  "unresolved-dependency",
] as const;

export const oleanFailure = (message: string) =>
  Arr.findFirst(OLEAN_CODES, (code) =>
    Str.startsWith(`uncaught exception: ${code} `)(message)
  );

export const SandboxMode = C.SandboxMode;
export type SandboxMode = C.SandboxMode;

export const VerifierDiagnosticCode = Schema.Literals([
  ...OLEAN_CODES,
  "missing-theorem",
  "sandbox-unavailable",
  "forbidden-syntax",
  "unaudited-import",
  "unexpected-axiom",
  "opaque-declaration",
  "proof-zone-violation",
  "internal-axiom",
  "budget-exceeded",
  "vacuous-theorem",
  "forbidden-dependency",
  "timeout",
  "invalid-input",
  "process-failed",
  "spoofing",
]);
export type VerifierDiagnosticCode = typeof VerifierDiagnosticCode.Type;

export const ProofZoneDeclKind = Schema.Literals([
  "theorem",
  "lemma",
  "def",
  "abbrev",
  "structure",
  "class",
  "inductive",
  "instance",
  "opaque",
  "axiom",
]);
export type ProofZoneDeclKind = typeof ProofZoneDeclKind.Type;

interface DeclRecord<K> {
  readonly moduleName: string;
  readonly name: string;
  readonly kind: K;
}
export type ModuleDeclaration = DeclRecord<ProofZoneDeclKind>;
export type ProofZoneViolation = DeclRecord<
  Exclude<ProofZoneDeclKind, "theorem" | "lemma">
>;

interface OleanCompanion {
  readonly suffix: string;
  readonly sha256: C.Sha256Digest;
}
export interface OleanArtifact {
  readonly moduleName: string;
  readonly sha256: C.Sha256Digest;
  readonly companions?: ReadonlyArray<OleanCompanion> | undefined;
}

export interface ElaboratedDefInfo {
  readonly name: string;
  readonly moduleName: string;
  readonly kind: "def" | "abbrev" | "instance";
  readonly isPublic: boolean;
  readonly isAuxiliary: boolean;
  readonly isProp: boolean;
  readonly isType: boolean;
  readonly isDerived: boolean;
  readonly isChoiceSpec: boolean;
  readonly calls: ReadonlyArray<string>;
}

export interface ElaboratedTheoremInfo {
  readonly name: string;
  readonly moduleName: string;
  readonly universality: "universal" | "groundRfl";
  readonly isAuxiliary?: boolean | undefined;
  readonly isDerived: boolean;
  readonly typeRefs: ReadonlyArray<string>;
  readonly valueRefs: ReadonlyArray<string>;
}

export interface LeanAuditReport {
  readonly receipt: C.VerificationReceipt;
  readonly metrics: C.AuditSurfaceMetrics;
  readonly parameterLaunderingTheorems: ReadonlyArray<string>;
  readonly compiledDefs: ReadonlyArray<C.CompiledDefAuditEntry>;
  readonly vacuity: ReadonlyArray<C.TheoremVacuityOutcome>;
  readonly vacuousTheorems: ReadonlyArray<string>;
  readonly reusedOleans?: ReadonlyArray<OleanArtifact> | undefined;
  readonly moduleSourceHash?: C.Sha256Digest | undefined;
  readonly elaboratedDefs?: ReadonlyArray<ElaboratedDefInfo> | undefined;
  readonly elaboratedTheorems?:
    | ReadonlyArray<ElaboratedTheoremInfo>
    | undefined;
}

export class VerifierError extends Schema.TaggedError<
  VerifierError,
  { readonly brand: unique symbol }
>()("VerifierError", {
  backend: C.VerifierBackendKind,
  moduleName: Schema.String,
  code: VerifierDiagnosticCode,
  message: Schema.String,
}) {}

export const VerifyRequest = Schema.Struct({
  moduleName: C.WellFormedString,
  specHash: Schema.Union([Schema.Literal("unpinned"), C.Sha256Digest]),
  sourcePath: C.WellFormedString,
});
export type VerifyRequest = typeof VerifyRequest.Type;

export const DRIVER_CACHE_BRAND = Symbol("LeanDriverCache");
export interface LeanDriverCache {
  readonly [DRIVER_CACHE_BRAND]: true;
  readonly dispose: () => void;
}

export interface LeanDependency {
  readonly root: string;
  readonly sha256?: C.Sha256Digest | undefined;
  readonly meta?: boolean | undefined;
}

export interface LeanDependencyConfig {
  readonly leanPaths?: ReadonlyArray<string> | undefined;
  readonly leanDeps?: ReadonlyArray<LeanDependency> | undefined;
  readonly reuseOleans?: boolean | undefined;
  readonly oleanDir?: string | undefined;
  readonly maxTcbLoc?: number | undefined;
}

export interface LeanPolicyConfig extends LeanDependencyConfig {
  readonly forbiddenDecls?: ReadonlyArray<string> | undefined;
}

export interface Lean4VerifierConfig extends LeanPolicyConfig {
  readonly projectDir: string;
  readonly workspaceDir: string;
  readonly lakeCommand?: string | undefined;
  readonly expectedAxioms?: ReadonlyArray<string> | undefined;
  readonly proofOnlyModules?: ReadonlyArray<string> | undefined;
  readonly internalModulePrefixes?: ReadonlyArray<string> | undefined;
  readonly sandboxMode?: SandboxMode | undefined;
  readonly sandboxCommand?: string | undefined;
  readonly timeoutMs?: number | undefined;
  readonly memoryMaxMiB?: number | undefined;
  readonly nonVacuityMode?: C.NonVacuityMode | undefined;
  readonly driverCache?: LeanDriverCache | undefined;
}

export interface StatementInspectConfig extends LeanPolicyConfig {
  readonly projectDir: string;
  readonly workspaceDir: string;
  readonly lakeCommand?: string | undefined;
  readonly expectedAxioms?: ReadonlyArray<string> | undefined;
  readonly sandboxMode?: SandboxMode | undefined;
  readonly sandboxCommand?: string | undefined;
  readonly timeoutMs?: number | undefined;
  readonly memoryMaxMiB?: number | undefined;
  readonly zeroCache?: boolean | undefined;
  readonly driverCache?: LeanDriverCache | undefined;
}

export interface SandboxSpec {
  readonly platform: NodeJS.Platform;
  readonly sandboxBin: string;
  readonly stageDir: string;
  readonly tmpDir?: string | undefined;
  readonly writableStage?: boolean | undefined;
  readonly driverDir?: string | undefined;
  readonly extraLeanPaths?: ReadonlyArray<string> | undefined;
  readonly elanHome: string;
  readonly env?: Readonly<Record<string, string>> | undefined;
  readonly command: string;
  readonly args: ReadonlyArray<string>;
}

export interface VerifierBackendShape {
  readonly kind: C.VerifierBackendKind;
  readonly toolchain: string;
  readonly verifyModule: (
    request: VerifyRequest
  ) => Effect.Effect<C.VerificationReceipt, VerifierError>;
  readonly auditModule: (
    request: VerifyRequest
  ) => Effect.Effect<LeanAuditReport, VerifierError>;
}

export type Spawner = CPS.ChildProcessSpawner["Service"];
export type Fs = FS.FileSystem;
export type Cfg = Lean4VerifierConfig;
export type Code = VerifierDiagnosticCode;
export type BK = C.VerifierBackendKind;
export type EnvMap = Record<string, string>;
export type Pair = readonly [string, string];
export type Args = ReadonlyArray<string>;
export type ActiveSandbox =
  | readonly [false]
  | readonly [true, string, "linux" | "darwin"];
export interface LeanAuditStage {
  readonly report: LeanAuditReport;
  readonly stageDir: string;
  readonly tmpDir: string;
  readonly closure: ReadonlyArray<string>;
  readonly env: Readonly<Record<string, string>>;
  readonly elanHome: string;
  readonly leanBin: string;
  readonly sandbox: ActiveSandbox;
  readonly memGuard: MemGuard;
  readonly run: (
    label: string,
    command: string,
    args: ReadonlyArray<string>,
    opts?: {
      readonly rw?: boolean;
      readonly drv?: string;
      readonly retrySilentCrash?: number;
    }
  ) => Effect.Effect<
    { readonly out: string; readonly err: string },
    VerifierError
  >;
}
export type SetMap = Map<string, Set<string>>;
export type ProcO = { cwd?: string; env: EnvMap };
export type StepO = { rw?: boolean; drv?: string; retrySilentCrash?: number };
export interface RawDef {
  readonly moduleName: string;
  readonly kind: "def" | "abbrev" | "instance";
  readonly name: string;
  readonly calls: Args;
  readonly bodyDigest: C.Sha256Digest;
}

export const TOOLCHAIN = "leanprover/lean4:v4.36.0";
export const DEFAULT_MEMORY_MAX_MIB = 4096;
export const LEAN_THREADS = Num.clamp(Math.floor(availableParallelism() / 2), {
  minimum: 1,
  maximum: 8,
});
export const leanJ = ["-j", String(LEAN_THREADS)] as const;
export const sp = Str.split(" ");
const w = (s: string) => new Set(sp(s));
export const re = ({
  s,
  f = "u",
}: {
  readonly s: string;
  readonly f?: string;
}) => new RegExp(s, f);
export const mkSet = () => new Set<string>();
export const splitCsv = (raw: string) =>
  raw === "" ? [] : Str.split(",")(raw);
export const joinCsv = (xs: Args) => Arr.join(xs, ", ");
export const sortStr = (xs: Args) => Arr.sort(xs, Order.String);
export const hexHash = (s: string) => Str.slice(7)(C.sha256Digest(s));
export const addSet = ({
  m,
  k,
  v,
}: {
  readonly m: SetMap;
  readonly k: string;
  readonly v: string;
}) => m.get(k)?.add(v) ?? m.set(k, new Set([v]));
export const STD_AX = new Set<string>(C.STANDARD_KERNEL_AXIOMS);
export const RES_ROOTS = w("Init Lean Std Lake");
const STD_OK = sp("Std.Data Std.Do Std.WP Std.Tactic.Do Std.Internal.ForIn");
const LIBRARY_TOOLCHAIN = sp("Init Std Lean");
export const AENEAS_ROOTS = sp("Aeneas AeneasMeta");
const STD_BLOCKED = sp("Std.Net Std.Internal");
export const STD_ALLOWED = [...STD_OK, "Std", ...AENEAS_ROOTS];
export const under = ({
  r,
  t,
  sep = "/",
}: {
  readonly r: string;
  readonly t: string;
  readonly sep?: string;
}) => t === r || Str.startsWith(`${r}${sep}`)(t);
const stdOk = (m: string) =>
  m === "Std" ||
  Arr.some(STD_OK, (p) => under({ r: p, t: m, sep: "." })) ||
  Arr.some(AENEAS_ROOTS, (p) => under({ r: p, t: m, sep: "." }));
export const stdTransOk = ({
  m,
  full = false,
}: {
  readonly m: string;
  readonly full?: boolean | undefined;
}) =>
  stdOk(m) ||
  (under({ r: "Std", t: m, sep: "." }) &&
    (full || !Arr.some(STD_BLOCKED, (p) => under({ r: p, t: m, sep: "." }))));
export const auditedToolchainImport = (m: string) => {
  const root = Str.split(".")(m)[0];
  return root === "Init" || (!AENEAS_ROOTS.includes(root) && stdOk(m));
};
export const isLibraryToolchain = (m: string) =>
  Arr.some(LIBRARY_TOOLCHAIN, (r) => under({ r, t: m, sep: "." }));
export const DRV_STD = `[${Arr.join(
  Arr.map([...STD_OK, ...AENEAS_ROOTS], (p) => `\`${p}`),
  ", "
)}]`;
export const badAx = isForbiddenKernelAxiom;
export const MOD_TOK = "[A-Za-z_][A-Za-z0-9_'.]*";
export const MOD_RE = /^[A-Za-z_][A-Za-z0-9_']*(\.[A-Za-z_][A-Za-z0-9_']*)*$/;
export const isAuditableModuleName = (name: string): boolean =>
  MOD_RE.test(name) && !RES_ROOTS.has(Str.split(".")(name)[0]);
const NAME_HEAD = "[\\p{L}_][\\p{L}\\p{N}_'!?]*";
const NAME_PART = "[\\p{L}\\p{N}_'!?]+";
const HYGIENE_MARK = `(?:_@|«_@»)(?=(?:\\.${NAME_PART})+?\\._hyg\\.\\d+(?![\\p{L}\\p{N}_!?]|'(?!:)))`;
export const CONST_RE = re({ s: `^${NAME_HEAD}(?:\\.${NAME_PART})*$` });
export const CONST_SRC = `${NAME_HEAD}(?:\\.(?:${HYGIENE_MARK}|${NAME_PART}))*`;
export const LIST_SRC = `(?:${CONST_SRC}(?:,${CONST_SRC})*)?`;
export const SB_TAG = { linux: "bwrap", darwin: "sandbox-exec" } as const;

export const drvCode = (raw: string): Code => {
  if (!Str.startsWith("uncaught exception: ")(raw)) return "process-failed";
  const r = Str.slice(20)(raw);
  if (/^forbidden token opaque(?:\s|$)/.test(r)) return "opaque-declaration";
  if (/^(?:forbidden |prelude forbidden|meta import |missing syntax)/.test(r))
    return "forbidden-syntax";
  if (Str.startsWith("unaudited import ")(r)) return "unaudited-import";
  if (/^TCB LOC \d+ exceeds budget/.test(r)) return "budget-exceeded";
  const t =
    /^[^\n]*\.lean:\d+:\d+: error: (?:\(deterministic\) timeout|maximum recursion depth)/;
  return t.test(r) ? "timeout" : "process-failed";
};
export const errStr = (e: unknown): string => {
  if (typeof e === "string") return e;
  return e instanceof Error ? e.message : String(e);
};
export const mkErr = ({
  m,
  msg,
  code,
  backend = "lean4",
}: {
  readonly m: string;
  readonly msg: string;
  readonly code: Code;
  readonly backend?: BK;
}) => VerifierError.make({ backend, moduleName: m, code, message: msg });
export const toErr = (m: string) => (c: unknown) => {
  if (!Schema.is(VerifierError)(c))
    return mkErr({ m, msg: errStr(c), code: "process-failed" });
  return c.moduleName === ""
    ? mkErr({ m, msg: c.message, code: c.code, backend: c.backend })
    : c;
};
export const modFile = ({ d, m }: { readonly d: string; readonly m: string }) =>
  P.join(d, `${Str.replace(/\./g, P.sep)(m)}.lean`);
type FailFn = (args: { readonly msg: string; readonly code?: Code }) => never;
export const fail: FailFn = ({ msg, code = "invalid-input" }) => {
  throw mkErr({ m: "", msg, code });
};
export const spf: (msg: string) => never = (msg) =>
  fail({ msg, code: "spoofing" });
export const axErr: (msg: string) => never = (msg) =>
  fail({ msg, code: "unexpected-axiom" });

const TOOLCHAIN_RE = /^leanprover\/lean4:v(\d+\.\d+\.\d+(?:-rc\d+)?)$/u;
const escapeRegExp = (s: string) =>
  Str.replace(/[.*+?^${}()|[\]\\]/g, "\\$&")(s);
export interface KernelPin {
  readonly toolchain: string;
  readonly version: string;
  readonly driverVersionSrc: string;
  readonly startMarker: string;
  readonly elanBinDir: string;
}
export const deriveKernelPin = (toolchain: string): KernelPin => {
  const version = TOOLCHAIN_RE.exec(toolchain)?.[1];
  if (version === undefined)
    fail({ msg: `Invalid Lean toolchain pin: ${toolchain}` });
  const dir = Str.replace(":", "---")(Str.replace("/", "--")(toolchain));
  return {
    toolchain,
    version,
    driverVersionSrc: `DRV:${escapeRegExp(version)}`,
    startMarker: `START:${version}`,
    elanBinDir: `toolchains/${dir}/bin`,
  };
};
export const KERNEL_PIN = deriveKernelPin(TOOLCHAIN);
export const KERNEL_VERSION = KERNEL_PIN.version;

export const isExec = (p: string) => {
  const s = statSync(p, { throwIfNoEntry: false });
  if (s === undefined || !s.isFile()) return false;
  return Result.isSuccess(Result.try(() => accessSync(p, constants.X_OK)));
};
export const safe = ({
  v,
  req = false,
}: {
  readonly v: string;
  readonly req?: boolean;
}) =>
  (req && v === "") || /[\0\r\n]/.test(v)
    ? fail({ msg: "Invalid control char" })
    : v;
export const safeKey = (k: string) =>
  /^[A-Za-z_][A-Za-z0-9_]*$/.test(k) ? k : fail({ msg: "Invalid env key" });
export const canon = (p: string) =>
  existsSync(safe({ v: p, req: true }))
    ? safe({ v: realpathSync(p), req: true })
    : P.resolve(p);
