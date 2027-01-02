import * as path from "node:path";

import * as C from "@proofseam/core/contract";
import * as V from "@proofseam/core/verifier";
import type * as W from "@proofseam/core/witness";
import * as A from "effect/Array";
import * as E from "effect/Effect";
import * as O from "effect/Option";
import * as Rec from "effect/Record";
import * as R from "effect/Result";
import * as S from "effect/Schema";

import type { AnalyzeReport } from "./analyze.ts";
import { describeMint, mintEvidence, readBinding } from "./anti-theater.ts";
import { evaluateArchSeamsOnDisk } from "./arch-seams-gate.ts";
import * as B from "./boundary-gate.ts";
import type { CacheReport } from "./cache.ts";
import * as Sh from "./cli-shared.ts";
import {
  type ContractLockSource,
  evaluateConfigParityOnDisk,
  type ImmutabilitySource,
} from "./contract-gates.ts";
import { evaluateDecisionLockOnDisk } from "./decision-lock-gate.ts";
import {
  applyStatefulDriftKnownViolations,
  loadKnownViolations,
} from "./known-violations.ts";
import { statefulDriftIn } from "./stateful-drift.ts";
import type { VerifyDepInput } from "./verify-deps.ts";

export const encVerifyAssay = S.encodeEffect(
  S.fromJsonString(Sh.VerifyAssayReport)
);
const encReceipts = S.encodeEffect(
  S.fromJsonString(S.Array(C.VerificationReceipt))
);
const encMint = S.encodeEffect(S.fromJsonString(Sh.VerifyAntiTheaterReport));
export const encInspect = S.encodeEffect(
  S.fromJsonString(V.StatementInspectReport)
);
const encGate = S.encodeEffect(S.fromJsonString(Sh.GateReport));
const decSandbox = S.decodeUnknownResult(V.SandboxMode);
export const decGate = S.decodeUnknownResult(Sh.GateName);

export interface CliResult {
  readonly output: string;
  readonly exitCode: number;
  readonly check?: Sh.CheckReport | undefined;
  readonly analyze?: AnalyzeReport | undefined;
  readonly coverage?: W.CoverageReport | undefined;
  readonly gate?: Sh.GateReport | undefined;
  readonly cache?: CacheReport | undefined;
  readonly seamRun?: C.SeamRunnerReport | undefined;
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

const gateCode = (r: Sh.GateReport) => {
  if (r.error !== null) return 1;
  if (r.gate === "decision-lock") return r.ok ? 0 : 1;
  if (r.gate === "stateful-drift" && S.is(C.GateVerdict)(r.verdict)) {
    if (r.knownViolations !== undefined) return r.ok ? 0 : 2;
    return C.gateExitCode(r.verdict);
  }
  return r.ok ? 0 : 2;
};

export const finishGate = (rep: Sh.GateReport) =>
  encGate(rep).pipe(
    E.mapBoth({
      onFailure: (e) => Sh.fail({ code: "encode", message: String(e) }),
      onSuccess: (output) => ({ output, exitCode: gateCode(rep), gate: rep }),
    })
  );

export const renderVerifyAssayText = (rep: Sh.VerifyAssayReport): string => {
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

export interface VerifyModeFlags {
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

export type VerifyMode =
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

export type GateSpecificOption =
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

export const GATE_OPTION_FLAGS: ReadonlyArray<
  readonly [GateSpecificOption, string]
> = [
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

export interface GateFlags extends Readonly<
  Record<GateSpecificOption, O.Option<string>>
> {
  readonly name: O.Option<string>;
  readonly inputArg: O.Option<string>;
  readonly inputFlag: O.Option<string>;
  readonly replace?: ReadonlyArray<string> | undefined;
}

export type GateMode =
  | { readonly gate: VerdictGate; readonly input: string | undefined }
  | {
      readonly gate: "stateful-drift";
      readonly input: string | undefined;
      readonly knownViolations: string | undefined;
    }
  | { readonly gate: "coverage-drop"; readonly input: string | undefined }
  | { readonly gate: "planted-fault"; readonly input: string | undefined }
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
  | {
      readonly gate: "mutation-uniqueness";
      readonly input: string | undefined;
      readonly cwd: string | undefined;
    }
  | {
      readonly gate: "arch-seams";
      readonly input: string | undefined;
      readonly cwd: string | undefined;
    }
  | { readonly gate: "immutability"; readonly source: ImmutabilitySource }
  | {
      readonly gate: "contract-lock";
      readonly source: ContractLockSource;
      readonly cwd: string;
    };

const makeGateRep = (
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

export const cliCommandsOps = {
  parseVerifyPreamble: (cfg: {
    readonly moduleName: O.Option<string>;
    readonly sandbox: O.Option<string>;
    readonly auditTimeoutMs?: O.Option<string>;
  }) =>
    E.gen(function* () {
      const g = O.getOrUndefined;
      const auditTimeoutRes = Sh.parseAuditTimeoutMs(
        cfg.auditTimeoutMs === undefined ? undefined : g(cfg.auditTimeoutMs)
      );
      if (R.isFailure(auditTimeoutRes))
        return yield* Sh.fail({
          code: "usage",
          message: auditTimeoutRes.failure,
        });
      const auditTimeoutMs = auditTimeoutRes.success;
      const withLimit = <X, Err, Env>(eff: E.Effect<X, Err, Env>) =>
        auditTimeoutMs === undefined
          ? eff
          : E.provideService(eff, Sh.VerifyStepLimit, auditTimeoutMs);
      const mod = g(cfg.moduleName);
      if (mod === undefined)
        return yield* Sh.fail({
          code: "usage",
          message: `verify needs exactly one MODULE\n${Sh.VERIFY_USAGE}`,
        });
      const sbRaw = g(cfg.sandbox);
      const sb = sbRaw === undefined ? undefined : decSandbox(sbRaw);
      if (sb !== undefined && R.isFailure(sb))
        return yield* Sh.fail({
          code: "usage",
          message: `Invalid --sandbox: ${sbRaw ?? ""}`,
        });
      return {
        auditTimeoutMs,
        withLimit,
        mod,
        sandboxMode: sb?.success,
      };
    }),
  cf: (code: Sh.ProofseamCliError["code"], message: string) =>
    Sh.fail({ code, message }),
  gateRep: makeGateRep,
  resolveGateMode: (
    name: Sh.GateName,
    cfg: GateFlags,
    input: string | undefined,
    replace: ReadonlyArray<string>
  ): E.Effect<GateMode, Sh.ProofseamCliError> =>
    E.gen(function* () {
      const g = O.getOrUndefined;
      if (name === "decision-lock") {
        const manifest = g(cfg.manifest);
        if (manifest !== undefined && input !== undefined)
          return yield* Sh.fail({
            code: "usage",
            message:
              "Use either INPUT, --input, or --manifest, not more than one",
          });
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
          return yield* Sh.fail({
            code: "usage",
            message:
              "Cannot combine INPUT/--input with --base-receipt/--head-receipt flags",
          });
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
          return { gate: name, cwd, source: { _tag: "Envelope", input } };
        if (input !== undefined)
          return yield* Sh.fail({
            code: "usage",
            message:
              "Cannot combine INPUT/--input with --manifest/--base-manifest/--observed flags",
          });
        return { gate: name, cwd, source: { _tag: "Manifest", ...files } };
      }
      if (
        name === "refinement-precondition" ||
        name === "adversarial-revert-cost" ||
        name === "host-premise-witness" ||
        name === "env-binding" ||
        name === "test-receipt-integrity" ||
        name === "cache-scope-key" ||
        name === "config-parity" ||
        name === "targeted-mutation" ||
        name === "mutation-uniqueness" ||
        name === "arch-seams"
      ) {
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
    }),
  finishVerifyMode: (input: {
    readonly show: boolean;
    readonly assayRequested: boolean;
    readonly assayTargets: ReadonlyArray<string>;
    readonly checkEmitters: boolean;
    readonly samples: number | undefined;
    readonly theorems: ReadonlyArray<string>;
    readonly baseReceiptPath: string | undefined;
    readonly baseStatementsPath: string | undefined;
    readonly closureDigest: string | undefined;
    readonly patchDigest: string | undefined;
  }): VerifyMode => {
    if (input.show) return { _tag: "Show", theorems: input.theorems };
    if (input.assayRequested)
      return {
        _tag: "Assay",
        assayTargets: input.assayTargets,
        checkEmitters: input.checkEmitters,
        samples: input.samples,
      };
    return input.baseReceiptPath === undefined
      ? { _tag: "Standard" }
      : {
          _tag: "ImmutabilityDiff",
          baseReceiptPath: input.baseReceiptPath,
          baseStatementsPath: input.baseStatementsPath,
          closureDigest: input.closureDigest,
          patchDigest: input.patchDigest,
        };
  },
  finishStandardVerify: (input: {
    readonly mod: string;
    readonly rec: C.VerificationReceipt;
    readonly maxTcbLoc: number | undefined;
    readonly enc: (
      ef: E.Effect<string, S.SchemaError>,
      raw: () => string
    ) => E.Effect<string, Sh.ProofseamCliError>;
  }) =>
    E.gen(function* () {
      const { enc, maxTcbLoc, mod, rec } = input;
      const loc =
        maxTcbLoc === undefined
          ? ""
          : ` | tcb ${rec.tcbLoc}/${rec.deBruijnBudgetLoc} loc`;
      const txt = () =>
        `verify: ${mod} kernel-checked ${rec.theoremCount} theorems | spec ${rec.specHash} | ${rec.toolchain}${loc}`;
      return {
        output: yield* enc(encReceipts([rec]), txt),
        exitCode: 0,
      } satisfies CliResult;
    }),
  runAntiTheaterVerify: (input: {
    readonly cwd: string;
    readonly projectDir: string;
    readonly bindingPath: string;
    readonly mod: string;
    readonly specPin: C.Sha256Digest;
    readonly withLimit: <X, Err, Env>(
      eff: E.Effect<X, Err, Env>
    ) => E.Effect<X, Err, Env>;
    readonly vf: (m: string) => CliResult;
    readonly enc: (
      ef: E.Effect<string, S.SchemaError>,
      raw: () => string
    ) => E.Effect<string, Sh.ProofseamCliError>;
  }) =>
    E.gen(function* () {
      const minted = yield* E.result(
        input.withLimit(
          E.flatMap(
            readBinding({
              cwd: input.cwd,
              file: input.bindingPath,
              moduleName: input.mod,
            }),
            (binding) =>
              mintEvidence({
                cwd: input.cwd,
                projectDir: input.projectDir,
                specHash: input.specPin,
                binding,
              })
          )
        )
      );
      if (R.isFailure(minted)) return input.vf(minted.failure.message);
      const evidence = minted.success;
      return {
        output: yield* input.enc(
          encMint({
            tool: "proofseam",
            command: "verify",
            ok: true,
            moduleName: input.mod,
            ...evidence,
          }),
          () =>
            `verify: ${input.mod} ${describeMint(evidence)} | spec ${evidence.receipt.specHash}`
        ),
        exitCode: 0,
      } satisfies CliResult;
    }),
  runDecisionLockGate: (
    mode: Extract<GateMode, { readonly gate: "decision-lock" }>,
    raw: string
  ) => {
    const verdict = evaluateDecisionLockOnDisk({
      cwd: mode.cwd,
      raw,
      baseManifestPath: mode.baseManifestPath,
      replace: mode.replace,
    });
    return finishGate(makeGateRep("decision-lock", verdict.accepted, verdict));
  },
  runConfigParityGate: (cwd: string | undefined, raw: string) => {
    const verdict =
      cwd === undefined
        ? C.evaluateConfigParitySeamJson(raw)
        : evaluateConfigParityOnDisk({ cwd, raw });
    return finishGate(makeGateRep("config-parity", verdict.accepted, verdict));
  },
  runArchSeamsGate: (cwd: string | undefined, raw: string) => {
    const verdict =
      cwd === undefined
        ? C.evaluateArchSeamsJson(raw)
        : evaluateArchSeamsOnDisk({ cwd, raw });
    return finishGate(makeGateRep("arch-seams", verdict.accepted, verdict));
  },
  runStatefulDriftLoaded: (
    rawInput: S.Json,
    kv: string | undefined,
    gf: (err: Sh.GateError) => E.Effect<CliResult, Sh.ProofseamCliError>,
    cwd?: string
  ) =>
    E.gen(function* () {
      const v = yield* statefulDriftIn({ input: rawInput, cwd });
      if (kv === undefined)
        return yield* finishGate(
          makeGateRep("stateful-drift", v.verdict === "PASS_SEALED", v)
        );
      const loaded = loadKnownViolations({ file: kv });
      if (R.isFailure(loaded)) return yield* gf(loaded.failure);
      const app = applyStatefulDriftKnownViolations({
        rawInput,
        verdict: v,
        manifest: loaded.success,
      });
      return yield* finishGate(
        app === undefined
          ? makeGateRep("stateful-drift", false, v)
          : {
              ...makeGateRep("stateful-drift", app.ok, v),
              knownViolations: app.annotations,
            }
      );
    }),
  runVerdictGate: (
    gate: VerdictGate,
    raw: string,
    gf: (err: Sh.GateError) => E.Effect<CliResult, Sh.ProofseamCliError>
  ) =>
    E.gen(function* () {
      const json = Sh.decJson(raw);
      if (R.isFailure(json))
        return yield* gf({
          code: "schema",
          message: `Invalid JSON: ${json.failure.message}`,
        });
      const ev = evalGate(gate, json.success);
      return R.isFailure(ev)
        ? yield* gf({ code: "schema", message: ev.failure })
        : yield* finishGate(makeGateRep(gate, ev.success.accepted, ev.success));
    }),
};
