import * as path from "node:path";

import * as C from "@proofseam/core/contract";
import * as V from "@proofseam/core/verifier";
import * as W from "@proofseam/core/witness";
import * as A from "effect/Array";
import * as E from "effect/Effect";
import * as Exit from "effect/Exit";
import * as O from "effect/Option";
import * as Rec from "effect/Record";
import * as R from "effect/Result";
import * as S from "effect/Schema";
import * as T from "effect/String";

import type { AnalyzeReport } from "./analyze.ts";
import { describeMint, mintEvidence, readBinding } from "./anti-theater.ts";
import * as B from "./boundary-gate.ts";
import type { CacheReport } from "./cache.ts";
import * as Sh from "./cli-shared.ts";
import {
  type ContractLockSource,
  evaluateAdversarialRevertCostOnDisk,
  evaluateHostPremiseWitnessOnDisk,
  evaluateEnvBindingOnDisk,
  evaluateCacheScopeKeyOnDisk,
  evaluateConfigParityOnDisk,
  evaluateRefinementPreconditionOnDisk,
  evaluateSeamManifestOnDisk,
  evaluateTargetedMutationOnDisk,
  evaluateTestReceiptIntegrityOnDisk,
  executeContractLockGate,
  executeImmutabilityGate,
  type ImmutabilitySource,
  verifyAgainstBaseReceipt,
} from "./contract-gates.ts";
import { evaluateDecisionLockOnDisk } from "./decision-lock-gate.ts";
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
const encMint = S.encodeEffect(S.fromJsonString(Sh.VerifyAntiTheaterReport));
const encInspect = S.encodeEffect(S.fromJsonString(V.StatementInspectReport));
const encGate = S.encodeEffect(S.fromJsonString(Sh.GateReport));
const decSandbox = S.decodeUnknownResult(V.SandboxMode);
const decGate = S.decodeUnknownResult(Sh.GateName);

export interface CliResult {
  readonly output: string;
  readonly exitCode: number;
  readonly check?: Sh.CheckReport | undefined;
  readonly analyze?: AnalyzeReport | undefined;
  readonly coverage?: W.CoverageReport | undefined;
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
type VerdictGate = "anti-theater" | "transcript" | "quorum" | "boundary";
const evalGate = (
  g: VerdictGate,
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
  if (r.gate === "decision-lock") return r.ok ? 0 : 1;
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

interface VerifyModeFlags {
  readonly source: O.Option<string>;
  readonly sandbox: O.Option<string>;
  readonly baseReceipt: O.Option<string>;
  readonly baseStatements: O.Option<string>;
  readonly closureDigest: O.Option<string>;
  readonly patchDigest: O.Option<string>;
  readonly antiTheater: O.Option<string>;
  readonly show: boolean;
  readonly allowEmpty: boolean;
  readonly theorem: ReadonlyArray<string>;
  readonly forbidDecl: ReadonlyArray<string>;
  readonly deps: VerifyDepInput;
  readonly assay: ReadonlyArray<string>;
  readonly checkEmitters: boolean;
  readonly assaySamples: O.Option<string>;
}

type VerifyMode =
  | { readonly _tag: "Standard" }
  | { readonly _tag: "Show"; readonly theorems: ReadonlyArray<string> }
  | {
      readonly _tag: "Assay";
      readonly assayTargets: ReadonlyArray<string>;
      readonly checkEmitters: boolean;
      readonly samples: number | undefined;
    }
  | {
      readonly _tag: "ImmutabilityDiff";
      readonly baseReceiptPath: string;
      readonly baseStatementsPath: string | undefined;
      readonly closureDigest: string | undefined;
      readonly patchDigest: string | undefined;
    }
  | { readonly _tag: "AntiTheater"; readonly bindingPath: string };

const mintConflict = (cfg: VerifyModeFlags): string | undefined => {
  const { deps } = cfg;
  const taken: ReadonlyArray<readonly [string, boolean]> = [
    ["--show", cfg.show],
    ["--allow-empty", cfg.allowEmpty],
    ["--assay", cfg.assay.length > 0],
    ["--check-emitters", cfg.checkEmitters],
    ["--assay-samples", O.isSome(cfg.assaySamples)],
    ["--base-receipt", O.isSome(cfg.baseReceipt)],
    ["--source", O.isSome(cfg.source)],
    ["--sandbox", O.isSome(cfg.sandbox)],
    ["--forbid-decl", cfg.forbidDecl.length > 0],
    ["--lean-path", deps.leanPath.length > 0],
    ["--lean-dep", deps.leanDep.length > 0],
    ["--lean-meta-dep", deps.leanMetaDep.length > 0],
    ["--olean-dir", O.isSome(deps.oleanDir)],
    ["--reuse-oleans", deps.reuseOleans],
    ["--max-tcb-loc", O.isSome(deps.maxTcbLoc)],
  ];
  return A.findFirst(taken, ([, used]) => used).pipe(
    O.map(([flag]) => flag),
    O.getOrUndefined
  );
};

const parseVerifyMode = (
  cfg: VerifyModeFlags
): E.Effect<VerifyMode, Sh.ProofseamCliError> =>
  E.gen(function* () {
    const g = O.getOrUndefined;
    if (cfg.show && cfg.allowEmpty)
      return yield* cf("usage", "--allow-empty cannot be combined with --show");
    if (!cfg.show && cfg.theorem.length > 0)
      return yield* cf("usage", "--theorem requires --show");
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
    const bindingPath = g(cfg.antiTheater);
    if (bindingPath !== undefined) {
      const conflict = mintConflict(cfg);
      return conflict === undefined
        ? { _tag: "AntiTheater", bindingPath }
        : yield* cf(
            "usage",
            `--anti-theater cannot be combined with ${conflict}`
          );
    }
    if (cfg.show)
      return {
        _tag: "Show",
        theorems: yield* parseNameList({ flag: "--theorem", raw: cfg.theorem }),
      };
    if (assayRequested)
      return {
        _tag: "Assay",
        assayTargets,
        checkEmitters: cfg.checkEmitters,
        samples,
      };
    return baseReceiptPath === undefined
      ? { _tag: "Standard" }
      : {
          _tag: "ImmutabilityDiff",
          baseReceiptPath,
          baseStatementsPath,
          closureDigest,
          patchDigest,
        };
  });

export const executeVerify = (
  cfg: VerifyModeFlags & {
    readonly moduleName: O.Option<string>;
    readonly project: O.Option<string>;
    readonly cwd: O.Option<string>;
    readonly specHash: O.Option<string>;
    readonly auditTimeoutMs?: O.Option<string>;
    readonly json: boolean;
  }
) =>
  E.gen(function* () {
    const g = O.getOrUndefined;
    const auditTimeoutRes = Sh.parseAuditTimeoutMs(
      cfg.auditTimeoutMs === undefined ? undefined : g(cfg.auditTimeoutMs)
    );
    if (R.isFailure(auditTimeoutRes))
      return yield* cf("usage", auditTimeoutRes.failure);
    const auditTimeoutMs = auditTimeoutRes.success;
    const withLimit = <X, Err, Env>(eff: E.Effect<X, Err, Env>) =>
      auditTimeoutMs === undefined
        ? eff
        : E.provideService(eff, Sh.VerifyStepLimit, auditTimeoutMs);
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
    const forbiddenDecls = yield* parseNameList({
      flag: "--forbid-decl",
      raw: cfg.forbidDecl,
    });
    const mode = yield* parseVerifyMode(cfg);
    const cwd = path.resolve(g(cfg.cwd) ?? ".");
    const deps = parseVerifyDeps({
      input: cfg.deps,
      cwd,
      show: mode._tag === "Show",
    });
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
    if (mode._tag === "Show") {
      const { theorems } = mode;
      const ex = yield* E.exit(
        withLimit(
          V.inspectStatements({
            config: {
              ...config,
              zeroCache: true,
              ...(auditTimeoutMs === undefined
                ? {}
                : { timeoutMs: auditTimeoutMs }),
            },
            request: {
              moduleName: mod,
              sourcePath,
              ...(theorems.length === 0
                ? { includeImports: true }
                : { theorems }),
              ...(pin === undefined ? {} : { specHash: pin }),
            },
          })
        )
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
    if (mode._tag === "AntiTheater") {
      const minted = yield* E.result(
        withLimit(
          E.flatMap(
            readBinding({ cwd, file: mode.bindingPath, moduleName: mod }),
            (binding) =>
              mintEvidence({
                cwd,
                projectDir: config.projectDir,
                specHash: specPin.success,
                binding,
              })
          )
        )
      );
      if (R.isFailure(minted)) return vf(minted.failure.message);
      const evidence = minted.success;
      return {
        output: yield* enc(
          encMint({
            tool: "proofseam",
            command: "verify",
            ok: true,
            moduleName: mod,
            ...evidence,
          }),
          () =>
            `verify: ${mod} ${describeMint(evidence)} | spec ${evidence.receipt.specHash}`
        ),
        exitCode: 0,
      } satisfies CliResult;
    }
    if (mode._tag === "Assay") {
      const { assayTargets, checkEmitters, samples } = mode;
      const ex = yield* E.exit(
        withLimit(
          Sh.verifyModuleWithAssay({
            config,
            request: { moduleName: mod, specHash: specPin.success, sourcePath },
            assayTargets,
            checkEmitters,
            samples,
          })
        )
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
      withLimit(
        Sh.auditModuleStrict({
          config,
          request: { moduleName: mod, specHash: specPin.success, sourcePath },
        })
      )
    );
    if (Exit.isFailure(ex)) return vf(Sh.errorMessage(ex.cause));
    const rec = ex.value.receipt;
    if (pin !== undefined && pin !== rec.specHash)
      return vf(`${mod} spec hash ${rec.specHash} != pinned ${pin}`);
    if (refusesEmpty(ex.value)) return empty;
    if (mode._tag === "ImmutabilityDiff") {
      const { baseReceiptPath, baseStatementsPath } = mode;
      const { closureDigest, patchDigest } = mode;
      let headStatements: V.StatementInspectReport | undefined;
      if (baseStatementsPath !== undefined) {
        const stmtEx = yield* E.exit(
          V.inspectStatements({
            config: {
              ...config,
              zeroCache: true,
              ...(auditTimeoutMs === undefined
                ? {}
                : { timeoutMs: auditTimeoutMs }),
            },
            request: {
              moduleName: mod,
              sourcePath,
              specHash: rec.specHash,
              includeImports: true,
            },
          }).pipe(withLimit)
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
  "coverage-drop": new Set(),
  "seam-manifest": new Set(["baseManifest", "cwd"]),
  "decision-lock": new Set(["manifest", "baseManifest", "cwd"]),
  "planted-fault": new Set(),
  "zero-magic-constant": new Set(),
  "refinement-precondition": new Set(["cwd"]),
  "adversarial-revert-cost": new Set(["cwd"]),
  "host-premise-witness": new Set(["cwd"]),
  "env-binding": new Set(["cwd"]),
  "test-receipt-integrity": new Set(["cwd"]),
  "cache-scope-key": new Set(["cwd"]),
  "config-parity": new Set(["cwd"]),
  "targeted-mutation": new Set(["cwd"]),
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

interface GateFlags extends Readonly<
  Record<GateSpecificOption, O.Option<string>>
> {
  readonly name: O.Option<string>;
  readonly inputArg: O.Option<string>;
  readonly inputFlag: O.Option<string>;
  readonly replace?: ReadonlyArray<string> | undefined;
}

type GateMode =
  | { readonly gate: VerdictGate; readonly input: string | undefined }
  | {
      readonly gate: "stateful-drift";
      readonly input: string | undefined;
      readonly knownViolations: string | undefined;
    }
  | { readonly gate: "coverage-drop"; readonly input: string | undefined }
  | { readonly gate: "planted-fault"; readonly input: string | undefined }
  | {
      readonly gate: "seam-manifest";
      readonly input: string | undefined;
      readonly baseManifestPath: string | undefined;
      readonly cwd: string;
    }
  | {
      readonly gate: "decision-lock";
      readonly input: string | undefined;
      readonly baseManifestPath: string | undefined;
      readonly replace: ReadonlyArray<string>;
      readonly cwd: string;
    }
  | { readonly gate: "zero-magic-constant"; readonly input: string | undefined }
  | {
      readonly gate: "refinement-precondition";
      readonly input: string | undefined;
      readonly cwd: string | undefined;
    }
  | {
      readonly gate: "adversarial-revert-cost";
      readonly input: string | undefined;
      readonly cwd: string | undefined;
    }
  | {
      readonly gate: "host-premise-witness";
      readonly input: string | undefined;
      readonly cwd: string | undefined;
    }
  | {
      readonly gate: "env-binding";
      readonly input: string | undefined;
      readonly cwd: string | undefined;
    }
  | {
      readonly gate: "test-receipt-integrity";
      readonly input: string | undefined;
      readonly cwd: string | undefined;
    }
  | {
      readonly gate: "cache-scope-key";
      readonly input: string | undefined;
      readonly cwd: string | undefined;
    }
  | {
      readonly gate: "config-parity";
      readonly input: string | undefined;
      readonly cwd: string | undefined;
    }
  | {
      readonly gate: "targeted-mutation";
      readonly input: string | undefined;
      readonly cwd: string | undefined;
    }
  | { readonly gate: "immutability"; readonly source: ImmutabilitySource }
  | {
      readonly gate: "contract-lock";
      readonly source: ContractLockSource;
      readonly cwd: string;
    };

const withSeamManifestInput = (cfg: GateFlags): GateFlags =>
  O.contains(cfg.name, "seam-manifest") &&
  O.isNone(cfg.inputArg) &&
  O.isNone(cfg.inputFlag)
    ? { ...cfg, inputFlag: cfg.manifest, manifest: O.none() }
    : cfg;

const parseGateMode = (
  cfg: GateFlags
): E.Effect<GateMode, Sh.ProofseamCliError> =>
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
    const replace = cfg.replace ?? [];
    if (replace.length > 0 && name !== "decision-lock")
      return yield* cf(
        "usage",
        `Option --replace is not allowed for gate ${name}`
      );
    const [inFlag, inPos] = [g(cfg.inputFlag), g(cfg.inputArg)];
    if (inFlag !== undefined && inPos !== undefined)
      return yield* cf("usage", "Use either INPUT or --input, not both");
    const input = inFlag ?? inPos;
    if (name === "decision-lock") {
      const manifest = g(cfg.manifest);
      if (manifest !== undefined && input !== undefined)
        return yield* cf(
          "usage",
          "Use either INPUT, --input, or --manifest, not more than one"
        );
      return {
        gate: name,
        input: input ?? manifest,
        baseManifestPath: g(cfg.baseManifest),
        replace,
        cwd: path.resolve(g(cfg.cwd) ?? "."),
      };
    }
    if (name === "immutability") {
      const files = {
        basePath: g(cfg.baseReceipt),
        headPath: g(cfg.headReceipt),
        baseStmtPath: g(cfg.baseStatements),
        headStmtPath: g(cfg.headStatements),
        closureDigest: g(cfg.closureDigest),
        patchDigest: g(cfg.patchDigest),
      };
      if (!A.some(Rec.values(files), (file) => file !== undefined))
        return { gate: name, source: { _tag: "Envelope", input } };
      if (input !== undefined)
        return yield* cf(
          "usage",
          "Cannot combine INPUT/--input with --base-receipt/--head-receipt flags"
        );
      return { gate: name, source: { _tag: "Receipts", ...files } };
    }
    if (name === "contract-lock") {
      const cwd = path.resolve(g(cfg.cwd) ?? ".");
      const files = {
        manifestPath: g(cfg.manifest),
        baseManifestPath: g(cfg.baseManifest),
        observedPath: g(cfg.observed),
      };
      if (!A.some(Rec.values(files), (file) => file !== undefined))
        return {
          gate: name,
          cwd,
          source: { _tag: "Envelope", input },
        };
      if (input !== undefined)
        return yield* cf(
          "usage",
          "Cannot combine INPUT/--input with --manifest/--base-manifest/--observed flags"
        );
      return {
        gate: name,
        cwd,
        source: { _tag: "Manifest", ...files },
      };
    }
    if (name === "seam-manifest")
      return {
        gate: name,
        input,
        baseManifestPath: g(cfg.baseManifest),
        cwd: path.resolve(g(cfg.cwd) ?? "."),
      };
    if (name === "refinement-precondition") {
      const cwdRaw = g(cfg.cwd);
      return {
        gate: name,
        input,
        cwd: cwdRaw === undefined ? undefined : path.resolve(cwdRaw),
      };
    }
    if (name === "adversarial-revert-cost") {
      const cwdRaw = g(cfg.cwd);
      return {
        gate: name,
        input,
        cwd: cwdRaw === undefined ? undefined : path.resolve(cwdRaw),
      };
    }
    if (name === "host-premise-witness") {
      const cwdRaw = g(cfg.cwd);
      return {
        gate: name,
        input,
        cwd: cwdRaw === undefined ? undefined : path.resolve(cwdRaw),
      };
    }
    if (name === "env-binding") {
      const cwdRaw = g(cfg.cwd);
      return {
        gate: name,
        input,
        cwd: cwdRaw === undefined ? undefined : path.resolve(cwdRaw),
      };
    }
    if (name === "test-receipt-integrity") {
      const cwdRaw = g(cfg.cwd);
      return {
        gate: name,
        input,
        cwd: cwdRaw === undefined ? undefined : path.resolve(cwdRaw),
      };
    }
    if (name === "cache-scope-key") {
      const cwdRaw = g(cfg.cwd);
      return {
        gate: name,
        input,
        cwd: cwdRaw === undefined ? undefined : path.resolve(cwdRaw),
      };
    }
    if (name === "config-parity") {
      const cwdRaw = g(cfg.cwd);
      return {
        gate: name,
        input,
        cwd: cwdRaw === undefined ? undefined : path.resolve(cwdRaw),
      };
    }
    if (name === "targeted-mutation") {
      const cwdRaw = g(cfg.cwd);
      return {
        gate: name,
        input,
        cwd: cwdRaw === undefined ? undefined : path.resolve(cwdRaw),
      };
    }
    return name === "stateful-drift"
      ? { gate: name, input, knownViolations: g(cfg.knownViolations) }
      : { gate: name, input };
  });

export const executeGate = (cfg: GateFlags & { readonly json: boolean }) =>
  E.gen(function* () {
    const mode = yield* parseGateMode(withSeamManifestInput(cfg));
    if (mode.gate === "immutability")
      return yield* executeImmutabilityGate(mode.source);
    if (mode.gate === "contract-lock")
      return yield* executeContractLockGate(mode);
    const { gate: name } = mode;
    const gf = (err: Sh.GateError) =>
      finishGate(gateRep(name, false, null, err));
    const raw = yield* Sh.readGateInput(mode.input);
    if (R.isFailure(raw))
      return yield* gf({ code: "io", message: raw.failure });
    if (mode.gate === "coverage-drop") {
      const v = C.evaluateCoverageDropJson(raw.success);
      return yield* finishGate(gateRep(name, v.accepted, v));
    }
    if (mode.gate === "planted-fault") {
      const strength = C.evaluateFaultStrengthDiffJson(raw.success);
      return yield* finishGate(gateRep(name, strength.accepted, strength));
    }
    if (mode.gate === "seam-manifest") {
      const verdict = evaluateSeamManifestOnDisk({
        cwd: mode.cwd,
        baseManifestPath: mode.baseManifestPath,
        raw: raw.success,
      });
      return yield* finishGate(gateRep(name, verdict.accepted, verdict));
    }
    if (mode.gate === "decision-lock") {
      const verdict = evaluateDecisionLockOnDisk({
        cwd: mode.cwd,
        raw: raw.success,
        baseManifestPath: mode.baseManifestPath,
        replace: mode.replace,
      });
      return yield* finishGate(gateRep(name, verdict.accepted, verdict));
    }
    if (mode.gate === "zero-magic-constant") {
      const formula = yield* E.promise(() =>
        W.runZeroMagicConstantGateJson(raw.success)
      );
      return yield* finishGate(gateRep(name, formula.accepted, formula));
    }
    if (mode.gate === "refinement-precondition") {
      const verdict =
        mode.cwd === undefined
          ? C.evaluateRefinementPreconditionSeamJson(raw.success)
          : evaluateRefinementPreconditionOnDisk({
              cwd: mode.cwd,
              raw: raw.success,
            });
      return yield* finishGate(gateRep(name, verdict.accepted, verdict));
    }
    if (mode.gate === "adversarial-revert-cost") {
      const verdict =
        mode.cwd === undefined
          ? C.evaluateAdversarialRevertCostSeamJson(raw.success)
          : evaluateAdversarialRevertCostOnDisk({
              cwd: mode.cwd,
              raw: raw.success,
            });
      return yield* finishGate(gateRep(name, verdict.accepted, verdict));
    }
    if (mode.gate === "host-premise-witness") {
      const verdict =
        mode.cwd === undefined
          ? C.evaluateHostPremiseWitnessSeamJson(raw.success)
          : evaluateHostPremiseWitnessOnDisk({
              cwd: mode.cwd,
              raw: raw.success,
            });
      return yield* finishGate(gateRep(name, verdict.accepted, verdict));
    }
    if (mode.gate === "env-binding") {
      const verdict =
        mode.cwd === undefined
          ? C.evaluateEnvBindingSeamJson(raw.success)
          : evaluateEnvBindingOnDisk({
              cwd: mode.cwd,
              raw: raw.success,
            });
      return yield* finishGate(gateRep(name, verdict.accepted, verdict));
    }
    if (mode.gate === "test-receipt-integrity") {
      const verdict =
        mode.cwd === undefined
          ? C.evaluateTestReceiptIntegritySeamJson(raw.success)
          : evaluateTestReceiptIntegrityOnDisk({
              cwd: mode.cwd,
              raw: raw.success,
            });
      return yield* finishGate(gateRep(name, verdict.accepted, verdict));
    }
    if (mode.gate === "cache-scope-key") {
      const verdict =
        mode.cwd === undefined
          ? C.evaluateCacheScopeKeySeamJson(raw.success)
          : evaluateCacheScopeKeyOnDisk({
              cwd: mode.cwd,
              raw: raw.success,
            });
      return yield* finishGate(gateRep(name, verdict.accepted, verdict));
    }
    if (mode.gate === "config-parity") {
      const verdict =
        mode.cwd === undefined
          ? C.evaluateConfigParitySeamJson(raw.success)
          : evaluateConfigParityOnDisk({
              cwd: mode.cwd,
              raw: raw.success,
            });
      return yield* finishGate(gateRep(name, verdict.accepted, verdict));
    }
    if (mode.gate === "targeted-mutation") {
      const verdict =
        mode.cwd === undefined
          ? C.evaluateTargetedMutationJson(raw.success)
          : evaluateTargetedMutationOnDisk({
              cwd: mode.cwd,
              raw: raw.success,
            });
      return yield* finishGate(gateRep(name, verdict.accepted, verdict));
    }
    if (mode.gate === "stateful-drift") {
      const json = C.parseStrictJson(raw.success);
      if (R.isFailure(json))
        return yield* gf({
          code: "schema",
          message: `Invalid JSON: ${json.failure.message}`,
        });
      const v = yield* statefulDrift(json.success);
      const kv = mode.knownViolations;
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
    const json = Sh.decJson(raw.success);
    if (R.isFailure(json))
      return yield* gf({
        code: "schema",
        message: `Invalid JSON: ${json.failure.message}`,
      });
    const ev = evalGate(mode.gate, json.success);
    return R.isFailure(ev)
      ? yield* gf({ code: "schema", message: ev.failure })
      : yield* finishGate(gateRep(name, ev.success.accepted, ev.success));
  });
