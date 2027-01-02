import { realpathSync } from "node:fs";
import { join } from "node:path";

import * as Arr from "effect/Array";
import * as Context from "effect/Context";
import * as Duration from "effect/Duration";
import * as Effect from "effect/Effect";
import * as FS from "effect/FileSystem";
import * as Layer from "effect/Layer";
import * as Option from "effect/Option";
import * as CPS from "effect/process/ChildProcessSpawner";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import * as C from "../../contract/index.ts";
import { nodeProbeHost, probeMemGuard, spawnOk } from "../../mem.ts";
import {
  assayGatePassed,
  assayOpt,
  COMPILE_ELAB_FLAGS,
  compileDiagnosticText,
  finalizeProbeReport,
  isValidAssayOpt,
  type ModuleAssayReport,
  resolveAssayTargets,
  runModuleDefinitionHoleGate,
} from "../assay-gate.ts";
import { DEFAULT_LEAN_DIR } from "../assay-libs.ts";
import { stageAssayLibraries } from "../assay-provision.ts";
import {
  type Lean4VerifierConfig,
  type LeanAuditReport,
  type LeanDriverCache,
  makeLean4VerifierLayer,
  runStrictLeanAudit,
  type SandboxMode,
  scanStatementSource,
  VerifierBackend,
  VerifierError,
  type VerifyRequest,
} from "../index.ts";
import { choiceTargetError, prepareLeanEnv } from "../lean-audit.ts";
import {
  buildSandboxInvocation,
  execRaw,
  pickEnv,
  resolveBins,
  resolveSb,
  wrapErr,
} from "../sandbox.ts";
import { CONST_RE, DEFAULT_MEMORY_MAX_MIB, leanJ } from "../types.ts";
import {
  certifyMutationOutcome,
  computeMutationLedgerDigest,
  evaluateVacuityGate,
  type Mutant,
  type MutationOutcome,
  type MutationResult,
  plan,
  prove,
  refute,
  type Target,
} from "./mutations.ts";

const moduleName = "Gate";
const sourcePath = moduleName + ".lean";
const failure = (code: VerifierError["code"], message: string) =>
  VerifierError.make({ backend: "lean4", moduleName, code, message });

export const runVacuityGate = Effect.fn("runVacuityGate")(function* ({
  source,
  target,
  sandboxMode = "strict",
  timeoutMs,
  driverCache,
}: Target & {
  readonly sandboxMode?: SandboxMode;
  readonly timeoutMs?: number;
  readonly driverCache?: LeanDriverCache;
}) {
  if (sandboxMode !== "strict" && sandboxMode !== "auto")
    return yield* failure("sandbox-unavailable", "OS sandbox required");
  const scan = scanStatementSource({ raw: source, path: sourcePath });
  if (Result.isFailure(scan))
    return yield* failure(scan.failure.code, scan.failure.message);
  const fs = yield* FS.FileSystem;
  return yield* Effect.scoped(
    Effect.gen(function* () {
      const dir = yield* fs.makeTempDirectoryScoped({ prefix: "ps-gate-" });
      const layer = makeLean4VerifierLayer({
        projectDir: dir,
        workspaceDir: dir,
        sandboxMode: "strict",
        timeoutMs,
        driverCache,
      });
      const services = yield* Layer.build(layer);
      const backend = Context.get(services, VerifierBackend);
      const request = { moduleName, sourcePath, specHash: "unpinned" as const };
      const claims = (code: string) =>
        fs.writeFileString(join(dir, sourcePath), code).pipe(
          Effect.andThen(backend.auditModule(request)),
          Effect.map((r): ReadonlyArray<C.SurfaceClaim> => r.receipt.claims),
          Effect.catch((e) =>
            Effect.succeed<MutationOutcome>(
              S.is(VerifierError)(e) && e.code === "timeout"
                ? "timeout"
                : "error"
            )
          )
        );
      const judge = (
        got: ReadonlyArray<C.SurfaceClaim> | MutationOutcome,
        name: string,
        verdict: MutationOutcome
      ): MutationOutcome =>
        typeof got === "string"
          ? got
          : certifyMutationOutcome({ claims: got, name, verdict });
      yield* fs.writeFileString(join(dir, sourcePath), source);
      const original = yield* backend.verifyModule(request);
      const p = plan({ source, target });
      if (
        !p ||
        !Arr.some(
          original.claims,
          (c) => c.name === target && c.status === "proven"
        )
      )
        return yield* failure("missing-theorem", target);
      if (p.trivial) return yield* failure("vacuous-theorem", target);
      const scope = Str.slice(
        0,
        Str.lastIndexOf(".")(target).pipe(Option.getOrElse(() => -1)) + 1
      )(target);
      const probe = (lines: ReadonlyArray<string>) =>
        Str.slice(0, p.site.end)(source) +
        "\n" +
        Arr.join(lines, "") +
        Str.slice(p.site.end)(source);
      const kill = (i: number, m: Mutant) =>
        `theorem vacuity_k${i} : ¬ (${m.statement}) := by ${refute(m.statement)}\n`;
      const batch = yield* claims(
        probe(Arr.map(p.mutants, (m, i) => kill(i, m)))
      );
      const results = yield* Effect.reduce(
        p.mutants,
        (): ReadonlyArray<MutationResult> => [],
        (acc, m, i) => {
          if (Arr.some(acc, (r) => r.outcome === "survived"))
            return Effect.succeed(acc);
          const killName = `${scope}vacuity_k${i}`;
          const steps: Array<readonly [string, string, MutationOutcome]> = [
            [
              probe([
                `theorem vacuity_s${i} : ${m.statement} := by ${prove}\n`,
              ]),
              `${scope}vacuity_s${i}`,
              "survived",
            ],
            [probe([kill(i, m)]), killName, "killed"],
            [m.replay, target, "survived"],
          ];
          const batched = judge(batch, killName, "killed") === "killed";
          const settled = Arr.some(acc, (r) => r.outcome !== "killed");
          const todo = settled ? steps.slice(0, 1) : steps;
          return Effect.reduce(
            batched ? [] : todo,
            (): MutationOutcome => (batched ? "killed" : "error"),
            (o, [code, name, verdict]) =>
              o === "killed" || o === "survived"
                ? Effect.succeed(o)
                : Effect.map(claims(code), (got) => {
                    const next = judge(got, name, verdict);
                    return next === "error" ? o : next;
                  })
          ).pipe(Effect.map((outcome) => [...acc, { spec: m.spec, outcome }]));
        }
      );
      const ledger = {
        required: Arr.map(p.mutants, (m) => m.spec),
        results,
      };
      const digest = computeMutationLedgerDigest(ledger);
      return {
        ...ledger,
        verdict: evaluateVacuityGate({ ...ledger, digest }),
        digest,
      };
    })
  );
});

export const runDefinitionHoleGate = Effect.fn("runDefinitionHoleGate")(
  function* ({
    source,
    target,
    sandboxMode = "strict",
    timeoutMs = 60_000,
    memoryMaxMiB = DEFAULT_MEMORY_MAX_MIB,
    samples,
    maxSize,
    seed,
  }: Target & {
    readonly sandboxMode?: SandboxMode;
    readonly timeoutMs?: number;
    readonly memoryMaxMiB?: number;
    readonly samples?: number;
    readonly maxSize?: number;
    readonly seed?: number;
  }) {
    if (sandboxMode !== "strict" && sandboxMode !== "auto")
      return yield* failure("sandbox-unavailable", "OS sandbox required");
    if (!CONST_RE.test(target))
      return yield* failure("invalid-input", `Invalid Assay target: ${target}`);
    if (
      !Number.isFinite(timeoutMs) ||
      timeoutMs <= 0 ||
      !Number.isSafeInteger(memoryMaxMiB) ||
      memoryMaxMiB < 64 ||
      !isValidAssayOpt({ value: samples, min: 1 }) ||
      !isValidAssayOpt({ value: maxSize, min: 0 }) ||
      !isValidAssayOpt({ value: seed, min: 0 })
    )
      return yield* failure("invalid-input", "Invalid Assay gate options");
    const scan = scanStatementSource({ raw: source, path: "Target.lean" });
    if (Result.isFailure(scan))
      return yield* failure(scan.failure.code, scan.failure.message);
    const fs = yield* FS.FileSystem;
    const spawner = yield* CPS.ChildProcessSpawner;
    const [env, eh] = pickEnv(process.env);
    const cfg = {
      projectDir: DEFAULT_LEAN_DIR,
      workspaceDir: DEFAULT_LEAN_DIR,
      sandboxMode: "strict" as const,
    };
    const s0 = yield* resolveSb({ s: spawner, c: cfg, ep: env.PATH });
    const [lean] = yield* Effect.try({
      try: () => resolveBins({ c: {}, eh, ep: env.PATH }),
      catch: (e) =>
        VerifierError.make({
          backend: "lean4",
          moduleName: "AssayProbe",
          code: "process-failed",
          message: e instanceof Error ? e.message : String(e),
        }),
    });
    const mg = yield* probeMemGuard({
      run: spawnOk(spawner),
      host: nodeProbeHost(process.env),
      maxMiB: memoryMaxMiB,
    });
    const e1 = prepareLeanEnv({ lean, env, eh });
    return yield* Effect.scoped(
      Effect.gen(function* () {
        const dir = yield* fs.makeTempDirectoryScoped({ prefix: "ps-assay-" });
        const tmpDir = yield* fs.makeTempDirectoryScoped({
          prefix: "ps-assay-tmp-",
        });
        const extraLeanPaths = [yield* stageAssayLibraries("AssayProbe")];
        yield* fs.writeFileString(join(dir, "Target.lean"), source);
        const probeSource = Arr.join(
          [
            "import Assay",
            "import Target",
            "",
            "set_option assay.failOnHole true in",
            ...assayOpt({ name: "assay.samples", value: samples }),
            ...assayOpt({ name: "assay.maxSize", value: maxSize }),
            ...assayOpt({ name: "assay.seed", value: seed }),
            `#assay ${target}`,
            "",
          ],
          "\n"
        );
        yield* fs.writeFileString(join(dir, "AssayProbe.lean"), probeSource);
        const [rS, rT] = [realpathSync(dir), realpathSync(tmpDir)];
        const sEnv = { ...e1, LEAN_SRC_PATH: rS };
        const runLean = (lbl: string, args: ReadonlyArray<string>) =>
          Effect.gen(function* () {
            if (!s0[0])
              return yield* failure(
                "sandbox-unavailable",
                "OS sandbox required"
              );
            const inv = buildSandboxInvocation({
              platform: s0[2],
              sandboxBin: s0[1],
              stageDir: rS,
              tmpDir: rT,
              writableStage: true,
              extraLeanPaths,
              elanHome: eh,
              env: sEnv,
              command: lean,
              args,
            });
            const { out, err, status } = yield* execRaw({
              s: spawner,
              c0: inv.command,
              a0: inv.args,
              o: { cwd: rS, env: inv.env },
              g: mg,
            });
            return {
              out,
              err,
              code: status._tag === "Exited" ? Number(status.code) : -1,
            };
          }).pipe(
            Effect.timeout(Duration.millis(timeoutMs)),
            Effect.mapError(wrapErr({ mod: "AssayProbe", lbl, ms: timeoutMs }))
          );
        const compiled = yield* runLean("Assay compile", [
          ...leanJ,
          ...COMPILE_ELAB_FLAGS,
          "-o",
          join(rS, "Target.olean"),
          join(rS, "Target.lean"),
        ]);
        const compileDiagnostics = compileDiagnosticText({
          out: compiled.out,
          err: compiled.err,
        });
        if (compiled.code !== 0 || compileDiagnostics !== "")
          return yield* failure(
            "process-failed",
            compileDiagnostics ||
              `Target compile exited ${String(compiled.code)}`
          );
        const probed = yield* runLean("Assay probe", [
          ...leanJ,
          join(rS, "AssayProbe.lean"),
        ]);
        const report = finalizeProbeReport({
          target,
          out: probed.out,
          err: probed.err,
          code: probed.code,
        });
        if (
          probed.code !== 0 &&
          report.total === 0 &&
          report.holeMessages.length === 0
        )
          return yield* failure(
            "process-failed",
            compileDiagnosticText({ out: probed.out, err: probed.err }) ||
              `Assay probe exited ${String(probed.code)}`
          );
        return report;
      })
    );
  }
);

export interface VerifyModuleWithAssayGateInput {
  readonly config: Lean4VerifierConfig;
  readonly request: VerifyRequest;
  readonly assayTargets?: ReadonlyArray<string> | undefined;
  readonly checkEmitters?: boolean | undefined;
  readonly samples?: number | undefined;
  readonly maxSize?: number | undefined;
  readonly seed?: number | undefined;
}

export interface VerifyModuleWithAssayGateResult {
  readonly ok: boolean;
  readonly audit: LeanAuditReport;
  readonly targets: ReadonlyArray<string>;
  readonly assay: ModuleAssayReport | undefined;
}

export const verifyModuleWithAssayGate = Effect.fn("verifyModuleWithAssayGate")(
  function* (
    input: VerifyModuleWithAssayGateInput
  ): Effect.fn.Return<
    VerifyModuleWithAssayGateResult,
    VerifierError,
    CPS.ChildProcessSpawner | FS.FileSystem
  > {
    const mod = input.request.moduleName;
    const sandboxMode = input.config.sandboxMode ?? "strict";
    if (sandboxMode !== "strict" && sandboxMode !== "auto")
      return yield* VerifierError.make({
        backend: "lean4",
        moduleName: mod,
        code: "sandbox-unavailable",
        message: "OS sandbox required",
      });
    const audit = yield* runStrictLeanAudit({
      config: input.config,
      request: input.request,
    });
    const targets = resolveAssayTargets({
      audit,
      moduleName: mod,
      assayTargets: input.assayTargets,
      checkEmitters: input.checkEmitters,
    });
    if (targets.length === 0)
      return { ok: false, audit, targets, assay: undefined };
    const choiceError = choiceTargetError({ audit, moduleName: mod, targets });
    if (choiceError !== undefined) return yield* choiceError;
    const pinnedSpecHash: VerifyRequest["specHash"] = S.is(C.Sha256Digest)(
      audit.receipt.specHash
    )
      ? audit.receipt.specHash
      : input.request.specHash;
    const assay = yield* runModuleDefinitionHoleGate({
      config: input.config,
      request: { ...input.request, specHash: pinnedSpecHash },
      targets,
      samples: input.samples,
      maxSize: input.maxSize,
      seed: input.seed,
    });
    const ok =
      assay.specHash === audit.receipt.specHash &&
      assayGatePassed(assay.reports);
    return { ok, audit, targets, assay };
  }
);
