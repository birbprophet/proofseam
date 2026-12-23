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
  applyStatefulDriftKnownViolations,
  loadKnownViolations,
} from "./known-violations.ts";
import { statefulDrift } from "./stateful-drift.ts";

const cf = (code: Sh.ProofseamCliError["code"], message: string) =>
  Sh.fail({ code, message });
const encReceipts = S.encodeEffect(
  S.fromJsonString(S.Array(C.VerificationReceipt))
);
const encVerifyGate = S.encodeEffect(S.fromJsonString(Sh.VerifyGateReport));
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

const parseIntRange = (
  flag: string,
  raw: string | undefined,
  min: number,
  max: number
) =>
  E.try({
    try: () => {
      if (raw === undefined) return undefined;
      if (!/^\d+$/u.test(raw)) throw cf("usage", `Invalid ${flag}: ${raw}`);
      const n = Number(raw);
      if (!Number.isSafeInteger(n) || n < min || n > max)
        throw cf("usage", `Out-of-range ${flag}: ${raw}`);
      return n;
    },
    catch: (e) =>
      S.is(Sh.ProofseamCliError)(e) ? e : cf("usage", `Invalid ${flag}`),
  });

export const parseGateNumbers = (cfg: {
  readonly assaySamples: string | undefined;
  readonly minMutantPct: string | undefined;
}) =>
  E.all(
    {
      samples: parseIntRange("--assay-samples", cfg.assaySamples, 1, 100_000),
      minMutantKillPct: parseIntRange(
        "--min-mutant-pct",
        cfg.minMutantPct,
        1,
        100
      ),
    },
    { concurrency: 1 }
  );

const renderVerifyGateText = (rep: Sh.VerifyGateReport): string => {
  const head = `verify: ${rep.moduleName} ${rep.ok ? "PASS" : "FAIL"} | theorems ${String(rep.receipt.theoremCount)} | spec ${rep.specHash} | assay ${Sh.formatAssaySummary(rep.assay)} | anti-theater ${rep.verdict.accepted ? "accepted" : "refused"}`;
  const lines: Array<string> = [head];
  for (const r of rep.assay) {
    for (const h of r.holeMessages) lines.push(`  hole [${r.target}]: ${h}`);
    for (const w of r.warnings) lines.push(`  warning [${r.target}]: ${w}`);
  }
  for (const ref of rep.verdict.refusals)
    lines.push(`  refusal [${ref.check}]: ${ref.reason}`);
  return A.join(lines, "\n");
};

export const executeVerify = (cfg: {
  readonly moduleName: O.Option<string>;
  readonly project: O.Option<string>;
  readonly source: O.Option<string>;
  readonly cwd: O.Option<string>;
  readonly sandbox: O.Option<string>;
  readonly specHash: O.Option<string>;
  readonly show: boolean;
  readonly theorem: ReadonlyArray<string>;
  readonly assay: ReadonlyArray<string>;
  readonly checkEmitters: boolean;
  readonly antiTheater: boolean;
  readonly assaySamples: O.Option<string>;
  readonly minMutantPct: O.Option<string>;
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
    if (!cfg.show && cfg.theorem.length > 0)
      return yield* cf("usage", "--theorem requires --show");
    const assayTargets = yield* parseNameList({
      flag: "--assay",
      raw: cfg.assay,
    });
    const { samples, minMutantKillPct } = yield* parseGateNumbers({
      assaySamples: g(cfg.assaySamples),
      minMutantPct: g(cfg.minMutantPct),
    });
    const assayRequested = assayTargets.length > 0 || cfg.checkEmitters;
    const gateMode = assayRequested || cfg.antiTheater;
    if (
      cfg.show &&
      (gateMode || samples !== undefined || minMutantKillPct !== undefined)
    )
      return yield* cf(
        "usage",
        "--show cannot be combined with --assay, --check-emitters, or --anti-theater"
      );
    if (samples !== undefined && !assayRequested)
      return yield* cf(
        "usage",
        "--assay-samples requires --assay or --check-emitters"
      );
    if (minMutantKillPct !== undefined && !gateMode)
      return yield* cf(
        "usage",
        "--min-mutant-pct requires --anti-theater, --assay, or --check-emitters"
      );
    const cwd = path.resolve(g(cfg.cwd) ?? ".");
    const project = g(cfg.project) ?? "lean";
    const sourcePath =
      g(cfg.source) ??
      path.join(project, `${T.replaceAll(".", "/")(mod)}.lean`);
    const pin = g(cfg.specHash);
    const vf = (m: string): CliResult => ({
      output: `verify: ${m}`,
      exitCode: 2,
    });
    const config = {
      projectDir: path.resolve(cwd, project),
      workspaceDir: cwd,
      ...(sb === undefined ? {} : { sandboxMode: sb.success }),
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
            ...(theorems.length === 0 ? {} : { theorems }),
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
    if (gateMode) {
      const ex = yield* E.exit(
        Sh.verifyModuleWithGates({
          config,
          request: { moduleName: mod, specHash: specPin.success, sourcePath },
          assayTargets,
          checkEmitters: cfg.checkEmitters,
          ...(cfg.antiTheater && !assayRequested ? { runVacuity: true } : {}),
          samples,
          minMutantKillPct,
        })
      );
      if (Exit.isFailure(ex)) return vf(Sh.errorMessage(ex.cause));
      const { ok, audit, gateReport } = ex.value;
      const report: Sh.VerifyGateReport = {
        tool: "proofseam",
        command: "verify",
        ok,
        moduleName: gateReport.moduleName,
        specHash: gateReport.specHash,
        receipt: audit.receipt,
        antiTheater: gateReport.receipt,
        verdict: gateReport.verdict,
        assay: gateReport.assayReports,
        vacuity: gateReport.vacuityGates,
      };
      return {
        output: yield* enc(encVerifyGate(report), () =>
          renderVerifyGateText(report)
        ),
        exitCode: ok ? 0 : 2,
      } satisfies CliResult;
    }
    const ex = yield* E.exit(
      Sh.verifyModules({
        config,
        requests: [{ moduleName: mod, specHash: specPin.success, sourcePath }],
      })
    );
    if (Exit.isFailure(ex)) return vf(Sh.errorMessage(ex.cause));
    const rec = ex.value[0];
    if (rec === undefined)
      return yield* cf("encode", "verifier returned no receipt");
    if (pin !== undefined && pin !== rec.specHash)
      return vf(`${mod} spec hash ${rec.specHash} != pinned ${pin}`);
    const txt = () =>
      `verify: ${mod} kernel-checked ${rec.theoremCount} theorems | spec ${rec.specHash} | ${rec.toolchain}`;
    return {
      output: yield* enc(encReceipts(ex.value), txt),
      exitCode: 0,
    } satisfies CliResult;
  });

export const executeGate = (cfg: {
  readonly name: O.Option<string>;
  readonly inputArg: O.Option<string>;
  readonly inputFlag: O.Option<string>;
  readonly knownViolations: O.Option<string>;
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
