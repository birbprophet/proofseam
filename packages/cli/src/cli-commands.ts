import * as path from "node:path";

import * as C from "@proofseam/core/contract";
import * as V from "@proofseam/core/verifier";
import * as A from "effect/Array";
import * as E from "effect/Effect";
import * as Exit from "effect/Exit";
import * as O from "effect/Option";
import * as R from "effect/Result";
import * as S from "effect/Schema";
import * as T from "effect/String";

import type { AnalyzeReport } from "./analyze.ts";
import * as B from "./boundary-gate.ts";
import type { CacheReport } from "./cache.ts";
import * as Sh from "./cli-shared.ts";
import {
  executeContractLockGate,
  executeImmutabilityGate,
  verifyAgainstBaseReceipt,
} from "./contract-gates.ts";
import {
  applyStatefulDriftKnownViolations,
  loadKnownViolations,
} from "./known-violations.ts";
import { statefulDrift } from "./stateful-drift.ts";
import { parseVerifyDeps, type VerifyDepInput } from "./verify-deps.ts";

const cf = (code: Sh.ProofseamCliError["code"], message: string) =>
  Sh.fail({ code, message });
const encReceipts = S.encodeEffect(
  S.fromJsonString(S.Array(C.VerificationReceipt))
);
const encVerifyAssay = S.encodeEffect(S.fromJsonString(Sh.VerifyAssayReport));
const encInspect = S.encodeEffect(S.fromJsonString(V.StatementInspectReport));
const encGate = S.encodeEffect(S.fromJsonString(Sh.GateReport));
const decSandbox = S.decodeUnknownResult(V.SandboxMode);
const decGate = S.decodeUnknownResult(Sh.GateName);

export interface CliResult {
  readonly output: string;
  readonly exitCode: number;
  readonly check?: Sh.CheckReport | undefined;
  readonly analyze?: AnalyzeReport | undefined;
  readonly gate?: Sh.GateReport | undefined;
  readonly cache?: CacheReport | undefined;
}
const runDec = <X, Y>(
  r: R.Result<X, { readonly message: string }>,
  f: (v: X) => Y
): R.Result<Y, string> =>
  R.isFailure(r) ? R.fail(r.failure.message) : R.succeed(f(r.success));
type GateVerdict =
  | C.AntiTheaterVerdict
  | C.TranscriptVerdict
  | C.QuorumVerdict
  | B.BoundaryGateVerdict;
const evalGate = (
  g: Sh.GateName,
  i: unknown
): R.Result<GateVerdict, string> => {
  if (g === "anti-theater")
    return runDec(C.decodeAntiTheaterReceipt(i), C.acceptAntiTheaterReceipt);
  if (g === "transcript")
    return runDec(C.decodeWitnessTranscript(i), C.verifyWitnessTranscript);
  if (g === "boundary") {
    const d = S.decodeUnknownResult(B.BoundaryGateInput)(i, Sh.STRICT);
    return R.isFailure(d)
      ? R.fail(d.failure.message)
      : B.evaluateBoundaryGate(d.success);
  }
  return runDec(C.decodeKernelQuorumInput(i), C.evaluateKernelQuorum);
};
const gateRep = (
  gate: Sh.GateName,
  ok: boolean,
  verdict: unknown,
  error: Sh.GateError | null = null
): Sh.GateReport => ({
  tool: "proofseam",
  command: "gate",
  gate,
  ok,
  verdict,
  error,
});
const gateCode = (r: Sh.GateReport) => {
  if (r.error !== null) return 1;
  if (r.gate === "stateful-drift" && S.is(C.GateVerdict)(r.verdict)) {
    if (r.knownViolations !== undefined) return r.ok ? 0 : 2;
    return C.gateExitCode(r.verdict);
  }
  return r.ok ? 0 : 2;
};
const finishGate = (rep: Sh.GateReport) =>
  encGate(rep).pipe(
    E.mapBoth({
      onFailure: (e) => cf("encode", String(e)),
      onSuccess: (output) => ({ output, exitCode: gateCode(rep), gate: rep }),
    })
  );
export const parseNameList = ({
  flag,
  raw,
}: {
  readonly flag: string;
  readonly raw: ReadonlyArray<string>;
}) =>
  E.try({
    try: () => {
      const out: Array<string> = [];
      for (const item of raw)
        for (const p of T.split(",")(item)) {
          const n = T.trim(p);
          if (n === "") throw cf("usage", `Empty name in ${flag}`);
          out.push(n);
        }
      return out;
    },
    catch: (e) =>
      S.is(Sh.ProofseamCliError)(e) ? e : cf("usage", `Invalid ${flag}`),
  });

export const parseAssaySamples = (raw: string | undefined) =>
  E.try({
    try: () => {
      if (raw === undefined) return undefined;
      if (!/^\d+$/u.test(raw))
        throw cf("usage", `Invalid --assay-samples: ${raw}`);
      const n = Number(raw);
      if (!Number.isSafeInteger(n) || n < 1 || n > 100_000)
        throw cf("usage", `Out-of-range --assay-samples: ${raw}`);
      return n;
    },
    catch: (e) =>
      S.is(Sh.ProofseamCliError)(e)
        ? e
        : cf("usage", "Invalid --assay-samples"),
  });

const renderVerifyAssayText = (rep: Sh.VerifyAssayReport): string => {
  const head = `verify: ${rep.moduleName} ${rep.ok ? "PASS" : "FAIL"} | theorems ${String(rep.receipt.theoremCount)} | spec ${rep.specHash} | Assay ${Sh.formatAssaySummary(rep.assay)}`;
  const lines: Array<string> = [head];
  if (rep.targets.length === 0)
    lines.push("  refusal [Assay]: no eligible emitters discovered");
  for (const r of rep.assay) {
    for (const h of r.holeMessages) lines.push(`  hole [${r.target}]: ${h}`);
    for (const w of r.warnings) lines.push(`  warning [${r.target}]: ${w}`);
  }
  return A.join(lines, "\n");
};

export const executeVerify = (cfg: {
  readonly moduleName: O.Option<string>;
  readonly project: O.Option<string>;
  readonly source: O.Option<string>;
  readonly cwd: O.Option<string>;
  readonly sandbox: O.Option<string>;
  readonly specHash: O.Option<string>;
  readonly baseReceipt: O.Option<string>;
  readonly baseStatements: O.Option<string>;
  readonly closureDigest: O.Option<string>;
  readonly patchDigest: O.Option<string>;
  readonly show: boolean;
  readonly allowEmpty: boolean;
  readonly theorem: ReadonlyArray<string>;
  readonly forbidDecl: ReadonlyArray<string>;
  readonly deps: VerifyDepInput;
  readonly assay: ReadonlyArray<string>;
  readonly checkEmitters: boolean;
  readonly assaySamples: O.Option<string>;
  readonly json: boolean;
}) =>
  E.gen(function* () {
    const g = O.getOrUndefined;
    const mod = g(cfg.moduleName);
    if (mod === undefined)
      return yield* cf(
        "usage",
        `verify needs exactly one MODULE\n${Sh.VERIFY_USAGE}`
      );
    const sbRaw = g(cfg.sandbox);
    const sb = sbRaw === undefined ? undefined : decSandbox(sbRaw);
    if (sb !== undefined && R.isFailure(sb))
      return yield* cf("usage", `Invalid --sandbox: ${sbRaw ?? ""}`);
    if (cfg.show && cfg.allowEmpty)
      return yield* cf("usage", "--allow-empty cannot be combined with --show");
    if (!cfg.show && cfg.theorem.length > 0)
      return yield* cf("usage", "--theorem requires --show");
    const forbiddenDecls = yield* parseNameList({
      flag: "--forbid-decl",
      raw: cfg.forbidDecl,
    });
    const assayTargets = yield* parseNameList({
      flag: "--assay",
      raw: cfg.assay,
    });
    const samples = yield* parseAssaySamples(g(cfg.assaySamples));
    const assayRequested = assayTargets.length > 0 || cfg.checkEmitters;
    if (cfg.show && (assayRequested || samples !== undefined))
      return yield* cf(
        "usage",
        "--show cannot be combined with --assay, --check-emitters, or --assay-samples"
      );
    if (samples !== undefined && !assayRequested)
      return yield* cf(
        "usage",
        "--assay-samples requires --assay or --check-emitters"
      );
    const baseReceiptPath = g(cfg.baseReceipt);
    const baseStatementsPath = g(cfg.baseStatements);
    const closureDigest = g(cfg.closureDigest);
    const patchDigest = g(cfg.patchDigest);
    if (
      cfg.show &&
      (baseReceiptPath !== undefined ||
        baseStatementsPath !== undefined ||
        closureDigest !== undefined ||
        patchDigest !== undefined)
    )
      return yield* cf(
        "usage",
        "--show cannot be combined with --base-receipt, --base-statements, --closure-digest, or --patch-digest"
      );
    if (assayRequested && baseReceiptPath !== undefined)
      return yield* cf(
        "usage",
        "--base-receipt cannot be combined with --assay or --check-emitters"
      );
    if (
      baseReceiptPath === undefined &&
      (baseStatementsPath !== undefined ||
        closureDigest !== undefined ||
        patchDigest !== undefined)
    )
      return yield* cf(
        "usage",
        "--base-statements, --closure-digest, and --patch-digest require --base-receipt"
      );
    const cwd = path.resolve(g(cfg.cwd) ?? ".");
    const deps = parseVerifyDeps({ input: cfg.deps, cwd, show: cfg.show });
    if (R.isFailure(deps)) return yield* cf("usage", deps.failure);
    const project = g(cfg.project) ?? "lean";
    const sourcePath =
      g(cfg.source) ??
      path.join(project, `${T.replaceAll(".", "/")(mod)}.lean`);
    const pin = g(cfg.specHash);
    const vf = (m: string): CliResult => ({
      output: Sh.renderVerifyRefusal({
        json: cfg.json,
        moduleName: mod,
        message: m,
      }),
      exitCode: 2,
    });
    const refusesEmpty = (audit: V.LeanAuditReport) =>
      V.authoredTheoremCount(audit) === 0 && !cfg.allowEmpty;
    const empty = vf(
      `${mod} audited 0 theorems; pass --allow-empty to accept an empty module`
    );
    const config = {
      projectDir: path.resolve(cwd, project),
      workspaceDir: cwd,
      ...(sb === undefined ? {} : { sandboxMode: sb.success }),
      ...deps.success,
      ...(forbiddenDecls.length === 0 ? {} : { forbiddenDecls }),
    };
    const enc = (ef: E.Effect<string, S.SchemaError>, raw: () => string) =>
      cfg.json
        ? ef.pipe(E.mapError((e) => cf("encode", String(e))))
        : E.succeed(raw());
    if (cfg.show) {
      const theorems = yield* parseNameList({
        flag: "--theorem",
        raw: cfg.theorem,
      });
      const ex = yield* E.exit(
        V.inspectStatements({
          config: { ...config, zeroCache: true },
          request: {
            moduleName: mod,
            sourcePath,
            ...(theorems.length === 0
              ? { includeImports: true }
              : { theorems }),
            ...(pin === undefined ? {} : { specHash: pin }),
          },
        })
      );
      if (Exit.isFailure(ex)) return vf(Sh.errorMessage(ex.cause));
      return {
        output: yield* enc(encInspect(ex.value), () =>
          V.formatStatementInspectReport(ex.value)
        ),
        exitCode: 0,
      } satisfies CliResult;
    }
    const specPin =
      pin === undefined
        ? R.succeed(Sh.UNPINNED)
        : S.decodeResult(C.Sha256Digest)(pin);
    if (R.isFailure(specPin))
      return vf(`${mod} invalid spec hash pin: ${pin ?? ""}`);
    if (assayRequested) {
      const ex = yield* E.exit(
        Sh.verifyModuleWithAssay({
          config,
          request: { moduleName: mod, specHash: specPin.success, sourcePath },
          assayTargets,
          checkEmitters: cfg.checkEmitters,
          samples,
        })
      );
      if (Exit.isFailure(ex)) return vf(Sh.errorMessage(ex.cause));
      const { ok, audit, targets, assay } = ex.value;
      if (pin !== undefined && pin !== audit.receipt.specHash)
        return vf(
          `${mod} spec hash ${audit.receipt.specHash} != pinned ${pin}`
        );
      if (refusesEmpty(audit)) return empty;
      const specHash = S.is(C.Sha256Digest)(audit.receipt.specHash)
        ? audit.receipt.specHash
        : C.sha256Digest(audit.receipt.specHash);
      const report: Sh.VerifyAssayReport = {
        tool: "proofseam",
        command: "verify",
        ok,
        moduleName: audit.receipt.moduleName,
        specHash,
        receipt: audit.receipt,
        targets,
        assay: assay?.reports ?? [],
        ...(ok
          ? {}
          : {
              error: {
                code: "refused",
                message: Sh.assayRefusalMessage({
                  moduleName: mod,
                  reports: assay?.reports ?? [],
                }),
              },
            }),
      };
      return {
        output: yield* enc(encVerifyAssay(report), () =>
          renderVerifyAssayText(report)
        ),
        exitCode: ok ? 0 : 2,
      } satisfies CliResult;
    }
    const ex = yield* E.exit(
      Sh.auditModuleStrict({
        config,
        request: { moduleName: mod, specHash: specPin.success, sourcePath },
      })
    );
    if (Exit.isFailure(ex)) return vf(Sh.errorMessage(ex.cause));
    const rec = ex.value.receipt;
    if (pin !== undefined && pin !== rec.specHash)
      return vf(`${mod} spec hash ${rec.specHash} != pinned ${pin}`);
    if (refusesEmpty(ex.value)) return empty;
    if (baseReceiptPath !== undefined) {
      let headStatements: V.StatementInspectReport | undefined;
      if (baseStatementsPath !== undefined) {
        const stmtEx = yield* E.exit(
          V.inspectStatements({
            config: { ...config, zeroCache: true },
            request: {
              moduleName: mod,
              sourcePath,
              specHash: rec.specHash,
              includeImports: true,
            },
          })
        );
        if (Exit.isFailure(stmtEx)) return vf(Sh.errorMessage(stmtEx.cause));
        headStatements = stmtEx.value;
      }
      return yield* verifyAgainstBaseReceipt({
        baseReceiptPath,
        baseStatementsPath,
        headReceipt: rec,
        headStatements,
        closureDigest,
        patchDigest,
        json: cfg.json,
      });
    }
    const loc =
      deps.success.maxTcbLoc === undefined
        ? ""
        : ` | tcb ${rec.tcbLoc}/${rec.deBruijnBudgetLoc} loc`;
    const txt = () =>
      `verify: ${mod} kernel-checked ${rec.theoremCount} theorems | spec ${rec.specHash} | ${rec.toolchain}${loc}`;
    return {
      output: yield* enc(encReceipts([rec]), txt),
      exitCode: 0,
    } satisfies CliResult;
  });

type GateSpecificOption =
  | "knownViolations"
  | "baseReceipt"
  | "headReceipt"
  | "baseStatements"
  | "headStatements"
  | "closureDigest"
  | "patchDigest"
  | "manifest"
  | "baseManifest"
  | "observed"
  | "cwd";

const GATE_OPTION_FLAGS: ReadonlyArray<readonly [GateSpecificOption, string]> =
  [
    ["knownViolations", "--known-violations"],
    ["baseReceipt", "--base-receipt"],
    ["headReceipt", "--head-receipt"],
    ["baseStatements", "--base-statements"],
    ["headStatements", "--head-statements"],
    ["closureDigest", "--closure-digest"],
    ["patchDigest", "--patch-digest"],
    ["manifest", "--manifest"],
    ["baseManifest", "--base-manifest"],
    ["observed", "--observed"],
    ["cwd", "--cwd"],
  ];

const GATE_ALLOWED_OPTIONS: Readonly<
  Record<Sh.GateName, ReadonlySet<GateSpecificOption>>
> = {
  "anti-theater": new Set(),
  transcript: new Set(),
  quorum: new Set(),
  boundary: new Set(),
  "stateful-drift": new Set(["knownViolations"]),
  immutability: new Set([
    "baseReceipt",
    "headReceipt",
    "baseStatements",
    "headStatements",
    "closureDigest",
    "patchDigest",
  ]),
  "contract-lock": new Set(["manifest", "baseManifest", "observed", "cwd"]),
};

const findDisallowedGateOption = (
  name: Sh.GateName,
  cfg: Readonly<Record<GateSpecificOption, O.Option<string>>>
): string | undefined => {
  const allowedOptions = GATE_ALLOWED_OPTIONS[name];
  for (const [optKey, flag] of GATE_OPTION_FLAGS) {
    if (O.isSome(cfg[optKey]) && !allowedOptions.has(optKey)) return flag;
  }
  return undefined;
};

export const executeGate = (cfg: {
  readonly name: O.Option<string>;
  readonly inputArg: O.Option<string>;
  readonly inputFlag: O.Option<string>;
  readonly knownViolations: O.Option<string>;
  readonly baseReceipt: O.Option<string>;
  readonly headReceipt: O.Option<string>;
  readonly baseStatements: O.Option<string>;
  readonly headStatements: O.Option<string>;
  readonly closureDigest: O.Option<string>;
  readonly patchDigest: O.Option<string>;
  readonly manifest: O.Option<string>;
  readonly baseManifest: O.Option<string>;
  readonly observed: O.Option<string>;
  readonly cwd: O.Option<string>;
  readonly json: boolean;
}) =>
  E.gen(function* () {
    const g = O.getOrUndefined;
    const dName = decGate(g(cfg.name));
    if (R.isFailure(dName))
      return yield* cf(
        "usage",
        `gate needs a gate name and input\n${Sh.GATE_USAGE}`
      );
    const name = dName.success;
    const disallowedFlag = findDisallowedGateOption(name, cfg);
    if (disallowedFlag !== undefined)
      return yield* cf(
        "usage",
        `Option ${disallowedFlag} is not allowed for gate ${name}`
      );
    if (name === "immutability") {
      return yield* executeImmutabilityGate({
        inputArg: cfg.inputArg,
        inputFlag: cfg.inputFlag,
        baseReceipt: cfg.baseReceipt,
        headReceipt: cfg.headReceipt,
        baseStatements: cfg.baseStatements,
        headStatements: cfg.headStatements,
        closureDigest: cfg.closureDigest,
        patchDigest: cfg.patchDigest,
      });
    }
    if (name === "contract-lock") {
      return yield* executeContractLockGate({
        inputArg: cfg.inputArg,
        inputFlag: cfg.inputFlag,
        manifest: cfg.manifest,
        baseManifest: cfg.baseManifest,
        observed: cfg.observed,
        cwd: cfg.cwd,
      });
    }
    const [inFlag, inPos] = [g(cfg.inputFlag), g(cfg.inputArg)];
    if (inFlag !== undefined && inPos !== undefined)
      return yield* cf("usage", "Use either INPUT or --input, not both");
    const gf = (err: Sh.GateError) =>
      finishGate(gateRep(name, false, null, err));
    const raw = yield* Sh.readGateInput(inFlag ?? inPos);
    if (R.isFailure(raw))
      return yield* gf({ code: "io", message: raw.failure });
    const json = Sh.decJson(raw.success);
    if (R.isFailure(json))
      return yield* gf({
        code: "schema",
        message: `Invalid JSON: ${json.failure.message}`,
      });
    if (name === "stateful-drift") {
      const v = yield* statefulDrift(json.success);
      const kv = g(cfg.knownViolations);
      if (kv === undefined)
        return yield* finishGate(gateRep(name, v.verdict === "PASS_SEALED", v));
      const loaded = loadKnownViolations({ file: kv });
      if (R.isFailure(loaded)) return yield* gf(loaded.failure);
      const app = applyStatefulDriftKnownViolations({
        rawInput: json.success,
        verdict: v,
        manifest: loaded.success,
      });
      return yield* finishGate(
        app === undefined
          ? gateRep(name, false, v)
          : { ...gateRep(name, app.ok, v), knownViolations: app.annotations }
      );
    }
    const ev = evalGate(name, json.success);
    return R.isFailure(ev)
      ? yield* gf({ code: "schema", message: ev.failure })
      : yield* finishGate(gateRep(name, ev.success.accepted, ev.success));
  });
