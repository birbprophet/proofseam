import * as path from "node:path";

import * as C from "@proofseam/core/contract";
import * as V from "@proofseam/core/verifier";
import * as E from "effect/Effect";
import * as Exit from "effect/Exit";
import * as Option from "effect/Option";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import type { AnalyzeReport } from "./analyze.ts";
import * as B from "./boundary-gate.ts";
import type { CacheReport, MerkleCacheStoreError } from "./cache.ts";
import {
  CheckReport,
  decJson,
  errorMessage,
  fail as failObj,
  GATE_USAGE,
  type GateError,
  GateName,
  GateReport,
  ProofseamCliError,
  readGateInput,
  UNPINNED,
  VERIFY_USAGE,
  verifyModules,
} from "./cli-shared.ts";
import {
  applyStatefulDriftKnownViolations,
  loadKnownViolations,
} from "./known-violations.ts";
import { statefulDrift } from "./stateful-drift.ts";

const STRICT = { onExcessProperty: "error" } as const;
const fail = (code: ProofseamCliError["code"], message: string) =>
  failObj({ code, message });

const encReceipts = S.encodeEffect(
  S.fromJsonString(S.Array(C.VerificationReceipt))
);
const encStatementInspect = S.encodeEffect(
  S.fromJsonString(V.StatementInspectReport)
);
const encGate = S.encodeEffect(S.fromJsonString(GateReport));
const decodeSandbox = S.decodeUnknownResult(V.SandboxMode);
const decodeGateName = S.decodeUnknownResult(GateName);

export interface CliResult {
  readonly output: string;
  readonly exitCode: number;
  readonly check?: CheckReport | undefined;
  readonly analyze?: AnalyzeReport | undefined;
  readonly gate?: GateReport | undefined;
  readonly cache?: CacheReport | undefined;
}

export const cacheReport = (input: {
  readonly action: CacheReport["action"];
  readonly patch: Partial<CacheReport>;
}): CacheReport => ({
  tool: "proofseam",
  command: "cache",
  action: input.action,
  ok: false,
  hit: null,
  status: "ok",
  cacheDir: null,
  entryPath: null,
  key: null,
  entry: null,
  reason: null,
  ...input.patch,
});

export const renderCache = (r: CacheReport): string => {
  if (r.action === "key")
    return `cache key: ${r.key?.cacheKey ?? ""} (closure ${r.key?.closureHash ?? ""})`;
  if (r.action === "put")
    return `cache put: ${r.key?.cacheKey ?? ""} -> ${r.entryPath ?? ""}`;
  if (r.status === "hit")
    return `cache ${r.action}: HIT ${r.key?.cacheKey ?? ""} (${r.entry?.receipt.moduleName ?? ""})`;
  if (r.status === "miss")
    return `cache ${r.action}: MISS (${r.reason ?? "cache miss"})`;
  return `cache ${r.action}: TAMPERED (${r.reason ?? "invalid cache entry"})`;
};

export const mapStoreError = (input: {
  readonly err: MerkleCacheStoreError;
  readonly unsafeAsUsage: boolean;
}): ProofseamCliError => {
  const { err, unsafeAsUsage } = input;
  if (err.code === "unsafe-path")
    return fail(unsafeAsUsage ? "usage" : "io", err.message);
  return fail(err.code, err.message);
};

type GateVerdict =
  | C.AntiTheaterVerdict
  | C.TranscriptVerdict
  | C.QuorumVerdict
  | B.BoundaryGateVerdict;

const evaluateGate = (
  gate: GateName,
  input: unknown
): Result.Result<GateVerdict, string> => {
  if (gate === "anti-theater") {
    const d = C.decodeAntiTheaterReceipt(input);
    return Result.isFailure(d)
      ? Result.fail(d.failure.message)
      : Result.succeed(C.acceptAntiTheaterReceipt(d.success));
  }
  if (gate === "transcript") {
    const d = C.decodeWitnessTranscript(input);
    return Result.isFailure(d)
      ? Result.fail(d.failure.message)
      : Result.succeed(C.verifyWitnessTranscript(d.success));
  }
  if (gate === "boundary") {
    const d = S.decodeUnknownResult(B.BoundaryGateInput)(input, STRICT);
    return Result.isFailure(d)
      ? Result.fail(d.failure.message)
      : B.evaluateBoundaryGate(d.success);
  }
  const d = C.decodeKernelQuorumInput(input);
  return Result.isFailure(d)
    ? Result.fail(d.failure.message)
    : Result.succeed(C.evaluateKernelQuorum(d.success));
};

const gateReport = (
  gate: GateName,
  ok: boolean,
  verdict: unknown,
  error: GateError | null = null
): GateReport => ({
  tool: "proofseam",
  command: "gate",
  gate,
  ok,
  verdict,
  error,
});

const gateExitCode = (report: GateReport) => {
  if (report.error !== null) return 1;
  if (report.gate === "stateful-drift" && S.is(C.GateVerdict)(report.verdict)) {
    if (report.knownViolations !== undefined) return report.ok ? 0 : 2;
    return C.gateExitCode(report.verdict);
  }
  if (report.ok) return 0;
  return 2;
};

const finishGate = (report: GateReport) =>
  encGate(report).pipe(
    E.mapBoth({
      onFailure: (e) => fail("encode", String(e)),
      onSuccess: (output) => ({
        output,
        exitCode: gateExitCode(report),
        gate: report,
      }),
    })
  );

export const executeVerify = (cfg: {
  readonly moduleName: Option.Option<string>;
  readonly project: Option.Option<string>;
  readonly source: Option.Option<string>;
  readonly cwd: Option.Option<string>;
  readonly sandbox: Option.Option<string>;
  readonly specHash: Option.Option<string>;
  readonly show: boolean;
  readonly theorem: ReadonlyArray<string>;
  readonly json: boolean;
}) =>
  E.gen(function* () {
    const g = Option.getOrUndefined;
    const moduleName = g(cfg.moduleName);
    if (moduleName === undefined)
      return yield* fail(
        "usage",
        `verify needs exactly one MODULE\n${VERIFY_USAGE}`
      );
    const sandboxRaw = g(cfg.sandbox);
    const sandbox =
      sandboxRaw === undefined ? undefined : decodeSandbox(sandboxRaw);
    if (sandbox !== undefined && Result.isFailure(sandbox))
      return yield* fail("usage", `Invalid --sandbox: ${sandboxRaw ?? ""}`);
    if (!cfg.show && cfg.theorem.length > 0)
      return yield* fail("usage", "--theorem requires --show");
    const cwd = path.resolve(g(cfg.cwd) ?? ".");
    const project = g(cfg.project) ?? "lean";
    const sourcePath =
      g(cfg.source) ??
      path.join(project, `${Str.replaceAll(".", "/")(moduleName)}.lean`);
    const pinned = g(cfg.specHash);
    const vfail = (message: string): CliResult => ({
      output: `verify: ${message}`,
      exitCode: 2,
    });
    const config = {
      projectDir: path.resolve(cwd, project),
      workspaceDir: cwd,
      ...(sandbox === undefined ? {} : { sandboxMode: sandbox.success }),
    };
    if (cfg.show) {
      const theorems = yield* E.try({
        try: () => {
          const out: Array<string> = [];
          for (const raw of cfg.theorem)
            for (const part of Str.split(",")(raw)) {
              const name = Str.trim(part);
              if (name === "")
                throw fail("usage", "Empty theorem name in --theorem");
              out.push(name);
            }
          return out;
        },
        catch: (e) =>
          S.is(ProofseamCliError)(e) ? e : fail("usage", "Invalid --theorem"),
      });
      const exit = yield* E.exit(
        V.inspectStatements({
          config: { ...config, zeroCache: true },
          request: {
            moduleName,
            sourcePath,
            ...(theorems.length === 0 ? {} : { theorems }),
            ...(pinned === undefined ? {} : { specHash: pinned }),
          },
        })
      );
      if (Exit.isFailure(exit)) return vfail(errorMessage(exit.cause));
      const output = cfg.json
        ? yield* encStatementInspect(exit.value).pipe(
            E.mapError((e) => fail("encode", String(e)))
          )
        : V.formatStatementInspectReport(exit.value);
      return { output, exitCode: 0 } satisfies CliResult;
    }
    const specPin =
      pinned === undefined
        ? Result.succeed(UNPINNED)
        : S.decodeResult(C.Sha256Digest)(pinned);
    if (Result.isFailure(specPin))
      return vfail(`${moduleName} invalid spec hash pin: ${pinned ?? ""}`);
    const exit = yield* E.exit(
      verifyModules({
        config,
        requests: [{ moduleName, specHash: specPin.success, sourcePath }],
      })
    );
    if (Exit.isFailure(exit)) return vfail(errorMessage(exit.cause));
    const receipt = exit.value[0];
    if (receipt === undefined)
      return yield* fail("encode", "verifier returned no receipt");
    if (pinned !== undefined && pinned !== receipt.specHash)
      return vfail(
        `${moduleName} spec hash ${receipt.specHash} != pinned ${pinned}`
      );
    const output = cfg.json
      ? yield* encReceipts(exit.value).pipe(
          E.mapError((e) => fail("encode", String(e)))
        )
      : `verify: ${moduleName} kernel-checked ${String(receipt.theoremCount)} theorems | spec ${receipt.specHash} | ${receipt.toolchain}`;
    return { output, exitCode: 0 } satisfies CliResult;
  });

export const executeGate = (cfg: {
  readonly name: Option.Option<string>;
  readonly inputArg: Option.Option<string>;
  readonly inputFlag: Option.Option<string>;
  readonly knownViolations: Option.Option<string>;
  readonly json: boolean;
}) =>
  E.gen(function* () {
    const g = Option.getOrUndefined;
    const decodedName = decodeGateName(g(cfg.name));
    if (Result.isFailure(decodedName))
      return yield* fail(
        "usage",
        `gate needs a gate name and input\n${GATE_USAGE}`
      );
    const name = decodedName.success;
    const inputFlag = g(cfg.inputFlag);
    const inputPos = g(cfg.inputArg);
    if (inputFlag !== undefined && inputPos !== undefined)
      return yield* fail("usage", "Use either INPUT or --input, not both");
    const raw = yield* readGateInput(inputFlag ?? inputPos);
    const gateFail = (error: GateError) =>
      finishGate(gateReport(name, false, null, error));
    if (Result.isFailure(raw))
      return yield* gateFail({ code: "io", message: raw.failure });
    const json = decJson(raw.success);
    if (Result.isFailure(json))
      return yield* gateFail({
        code: "schema",
        message: `Invalid JSON: ${json.failure.message}`,
      });
    if (name === "stateful-drift") {
      const verdict = yield* statefulDrift(json.success);
      const knownFile = g(cfg.knownViolations);
      if (knownFile === undefined)
        return yield* finishGate(
          gateReport(name, verdict.verdict === "PASS_SEALED", verdict)
        );
      const loaded = loadKnownViolations({ file: knownFile });
      if (Result.isFailure(loaded))
        return yield* gateFail({
          code: loaded.failure.code,
          message: loaded.failure.message,
        });
      const applied = applyStatefulDriftKnownViolations({
        rawInput: json.success,
        verdict,
        manifest: loaded.success,
      });
      if (applied === undefined)
        return yield* finishGate(gateReport(name, false, verdict));
      return yield* finishGate({
        ...gateReport(name, applied.ok, verdict),
        knownViolations: applied.annotations,
      });
    }
    const evaluated = evaluateGate(name, json.success);
    if (Result.isFailure(evaluated))
      return yield* gateFail({ code: "schema", message: evaluated.failure });
    return yield* finishGate(
      gateReport(name, evaluated.success.accepted, evaluated.success)
    );
  });
