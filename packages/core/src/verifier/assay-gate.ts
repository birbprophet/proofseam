import { realpathSync } from "node:fs";
import { dirname, isAbsolute, join, relative, resolve, sep } from "node:path";

import * as Arr from "effect/Array";
import * as Duration from "effect/Duration";
import * as Effect from "effect/Effect";
import * as FS from "effect/FileSystem";
import * as Order from "effect/Order";
import * as CPS from "effect/process/ChildProcessSpawner";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import * as C from "../contract/index.ts";
import { nodeProbeHost, probeMemGuard, spawnOk } from "../mem.ts";
import { shadowsAssayLibrary } from "./assay-libs.ts";
import { stageAssayLibraries } from "./assay-provision.ts";
import {
  type EmissionReport,
  ModuleAssayReport,
  finalizeProbeReport,
} from "./assay-report.ts";
import { prepareLeanEnv, scanClosure } from "./lean-audit.ts";
import { resolveDepPolicy } from "./olean-deps.ts";
import {
  buildSandboxInvocation,
  execRaw,
  pickEnv,
  resolveBins,
  resolveSb,
  wrapErr,
} from "./sandbox.ts";
import { scanStatementSource } from "./statement-inspect.ts";
import {
  CONST_RE,
  DEFAULT_MEMORY_MAX_MIB,
  type Lean4VerifierConfig,
  type LeanAuditReport,
  type LeanDependencyConfig,
  leanJ,
  MOD_RE,
  toErr,
  VerifierError,
  type VerifyRequest,
} from "./types.ts";

export {
  VacuityVerdict,
  AssayReport,
  ModuleAssayReport,
  parseAssayOutput,
  assayGatePassed,
  finalizeProbeReport,
} from "./assay-report.ts";
export const COMPILE_ELAB_FLAGS = [
  "-DautoImplicit=false",
  "-DwarningAsError=true",
] as const;

const assayErr = (
  moduleName: string,
  code: VerifierError["code"],
  message: string
) => VerifierError.make({ backend: "lean4", moduleName, code, message });

export const selectModuleEmitterTargets = ({
  audit,
  moduleName,
}: {
  readonly audit: LeanAuditReport;
  readonly moduleName: string;
}): ReadonlyArray<string> => {
  const defs = audit.elaboratedDefs;
  if (defs === undefined) return [];
  return Arr.sort(
    Arr.map(
      Arr.filter(
        defs,
        (d) =>
          d.moduleName === moduleName &&
          d.isPublic &&
          !d.isAuxiliary &&
          !d.isDerived &&
          !d.isProp &&
          !d.isType
      ),
      (d) => d.name
    ),
    Order.String
  );
};

export const resolveAssayTargets = ({
  audit,
  moduleName,
  assayTargets,
  checkEmitters,
}: {
  readonly audit: LeanAuditReport;
  readonly moduleName: string;
  readonly assayTargets?: ReadonlyArray<string> | undefined;
  readonly checkEmitters?: boolean | undefined;
}): ReadonlyArray<string> => {
  const explicitTargets = Arr.dedupe(assayTargets ?? []);
  const emitterTargets =
    checkEmitters === true
      ? selectModuleEmitterTargets({ audit, moduleName })
      : [];
  return Arr.dedupe([...explicitTargets, ...emitterTargets]);
};

export const assayOpt = ({
  name,
  value,
}: {
  readonly name: string;
  readonly value: number | undefined;
}) => (value === undefined ? [] : [`set_option ${name} ${String(value)} in`]);

export const isValidAssayOpt = ({
  value,
  min,
}: {
  readonly value: number | undefined;
  readonly min: number;
}) => value === undefined || (Number.isSafeInteger(value) && value >= min);

export const compileDiagnosticText = ({
  out,
  err,
}: {
  readonly out: string;
  readonly err: string;
}): string =>
  Arr.join(
    Arr.filter([Str.trim(out), Str.trim(err)], (s) => s !== ""),
    "\n"
  );

const suppliesExternalConfig = (config: LeanDependencyConfig): boolean =>
  (config.leanDeps ?? []).length > 0 ||
  (config.leanPaths ?? []).length > 0 ||
  config.oleanDir !== undefined ||
  config.reuseOleans === true;

const isContainedInside = (root: string, target: string): boolean => {
  const rel = relative(root, target);
  return rel !== "" && !isAbsolute(rel) && !Str.startsWith("..")(rel);
};

export interface EmissionRequest {
  readonly entry: string;
  readonly seed: number;
  readonly artifactDigest: C.Sha256Digest;
}

export interface ModuleDefinitionHoleGateInput {
  readonly config: Lean4VerifierConfig;
  readonly request: VerifyRequest;
  readonly targets: ReadonlyArray<string>;
  readonly samples?: number | undefined;
  readonly maxSize?: number | undefined;
  readonly seed?: number | undefined;
  readonly emission?: EmissionRequest | undefined;
}

export const runModuleDefinitionHoleGate = Effect.fn(
  "runModuleDefinitionHoleGate"
)(function* ({
  config,
  request,
  targets,
  samples,
  maxSize,
  seed,
  emission,
}: ModuleDefinitionHoleGateInput): Effect.fn.Return<
  ModuleAssayReport,
  VerifierError,
  CPS.ChildProcessSpawner | FS.FileSystem
> {
  const mod = request.moduleName;
  const sandboxMode = config.sandboxMode ?? "strict";
  if (sandboxMode !== "strict" && sandboxMode !== "auto")
    return yield* assayErr(mod, "sandbox-unavailable", "OS sandbox required");
  if (!MOD_RE.test(mod))
    return yield* assayErr(mod, "invalid-input", `Invalid module: ${mod}`);
  const timeoutMs = config.timeoutMs ?? 60_000;
  const memoryMaxMiB = config.memoryMaxMiB ?? DEFAULT_MEMORY_MAX_MIB;
  if (
    !Number.isFinite(timeoutMs) ||
    timeoutMs <= 0 ||
    !Number.isSafeInteger(memoryMaxMiB) ||
    memoryMaxMiB < 64 ||
    !isValidAssayOpt({ value: samples, min: 1 }) ||
    !isValidAssayOpt({ value: maxSize, min: 0 }) ||
    !isValidAssayOpt({ value: seed, min: 0 })
  )
    return yield* assayErr(mod, "invalid-input", "Invalid Assay gate options");
  if (
    emission !== undefined &&
    (!CONST_RE.test(emission.entry) ||
      !Number.isSafeInteger(emission.seed) ||
      emission.seed < 0)
  )
    return yield* assayErr(mod, "invalid-input", "Invalid emission request");
  const uniqueTargets = Arr.dedupe(targets);
  if (uniqueTargets.length === 0)
    return yield* assayErr(
      mod,
      "invalid-input",
      "At least one Assay target definition is required"
    );
  const badTarget = Arr.findFirst(uniqueTargets, (t) => !CONST_RE.test(t));
  if (badTarget._tag === "Some")
    return yield* assayErr(
      mod,
      "invalid-input",
      `Invalid Assay target: ${badTarget.value}`
    );
  const projectDir = resolve(config.projectDir);
  const sc = yield* Effect.try({
    try: () =>
      scanClosure({
        c: config,
        dir: projectDir,
        req: request,
        policy: resolveDepPolicy(config),
      }),
    catch: toErr(mod),
  });
  if (sc.externals.length > 0)
    return yield* assayErr(
      mod,
      "unaudited-import",
      `Assay gate does not support external .olean dependencies: ${Arr.join(sc.externals, ", ")}`
    );
  if (suppliesExternalConfig(config))
    return yield* assayErr(
      mod,
      "invalid-input",
      "Assay gate refuses supplied external dependency options even when no module imports them"
    );
  const shadow = Arr.findFirst(sc.closure, shadowsAssayLibrary);
  if (shadow._tag === "Some")
    return yield* assayErr(
      mod,
      "unaudited-import",
      `Project module shadows a verifier library: ${shadow.value}`
    );
  if (request.specHash !== "unpinned" && request.specHash !== sc.specHash)
    return yield* assayErr(
      mod,
      "invalid-input",
      `spec hash ${sc.specHash} != pinned ${request.specHash}`
    );
  const scanError = Arr.findFirst(
    Arr.map(sc.files, ([m, raw]) =>
      scanStatementSource({
        raw,
        path: `${Str.replaceAll(".", sep)(m)}.lean`,
      })
    ),
    Result.isFailure
  );
  if (scanError._tag === "Some")
    return yield* assayErr(
      mod,
      scanError.value.failure.code,
      scanError.value.failure.message
    );
  const fs = yield* FS.FileSystem;
  const spawner = yield* CPS.ChildProcessSpawner;
  const [env, eh] = pickEnv(process.env);
  const s0 = yield* resolveSb({
    s: spawner,
    c: { ...config, sandboxMode: "strict" },
    ep: env.PATH,
  });
  const [lean] = yield* Effect.try({
    try: () => resolveBins({ c: config, eh, ep: env.PATH }),
    catch: toErr(mod),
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
      const extraLeanPaths = [yield* stageAssayLibraries(mod)];
      const [rS, rT] = [realpathSync(dir), realpathSync(tmpDir)];
      yield* Effect.forEach(
        sc.files,
        ([m, text]) =>
          Effect.gen(function* () {
            if (!MOD_RE.test(m))
              return yield* assayErr(
                mod,
                "invalid-input",
                `Invalid closure module: ${m}`
              );
            const relLean = `${Str.replaceAll(".", sep)(m)}.lean`;
            if (!isContainedInside(rS, resolve(rS, relLean)))
              return yield* assayErr(
                mod,
                "invalid-input",
                `Staged module escapes sandbox: ${m}`
              );
            const dst = join(dir, relLean);
            yield* fs.makeDirectory(dirname(dst), { recursive: true });
            yield* fs.writeFileString(dst, text);
            if (!isContainedInside(rS, realpathSync(dst)))
              return yield* assayErr(
                mod,
                "invalid-input",
                `Staged module realpath escapes sandbox: ${m}`
              );
          }),
        { concurrency: 1 }
      );
      const sEnv = { ...e1, LEAN_SRC_PATH: rS };
      const runLean = (lbl: string, args: ReadonlyArray<string>) =>
        Effect.gen(function* () {
          if (!s0[0])
            return yield* assayErr(
              mod,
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
          Effect.mapError(wrapErr({ mod, lbl, ms: timeoutMs }))
        );
      yield* Effect.forEach(
        sc.waves,
        (wave) =>
          Effect.forEach(
            wave,
            (m) =>
              Effect.gen(function* () {
                const rel = Str.replaceAll(".", sep)(m);
                const oleanPath = resolve(rS, `${rel}.olean`);
                const leanPath = resolve(rS, `${rel}.lean`);
                if (
                  !isContainedInside(rS, oleanPath) ||
                  !isContainedInside(rS, leanPath)
                )
                  return yield* assayErr(
                    mod,
                    "invalid-input",
                    `Compile target escapes sandbox: ${m}`
                  );
                const compiled = yield* runLean(`Assay compile ${m}`, [
                  ...leanJ,
                  ...COMPILE_ELAB_FLAGS,
                  "-o",
                  oleanPath,
                  leanPath,
                ]);
                const diagnostics = compileDiagnosticText({
                  out: compiled.out,
                  err: compiled.err,
                });
                if (compiled.code !== 0 || diagnostics !== "")
                  return yield* assayErr(
                    mod,
                    "process-failed",
                    diagnostics ||
                      `Module ${m} compile exited ${String(compiled.code)}`
                  );
              }),
            { concurrency: 4 }
          ),
        { concurrency: 1 }
      );
      const emit = Effect.fnUntraced(function* (wanted: EmissionRequest) {
        const probe = "EmissionProbe.lean";
        yield* fs.writeFileString(
          join(dir, probe),
          `import ${mod}\n#eval (_root_.${wanted.entry} ${String(wanted.seed)}).forM IO.println\n`
        );
        const ran = yield* runLean(`emission ${wanted.entry}`, [
          ...leanJ,
          resolve(rS, probe),
        ]);
        if (ran.code !== 0 || Str.trim(ran.err) !== "")
          return yield* assayErr(
            mod,
            "process-failed",
            compileDiagnosticText({ out: ran.out, err: ran.err }) ||
              `Emission ${wanted.entry} exited ${String(ran.code)}`
          );
        return {
          ...wanted,
          outputDigest: C.sha256Digest(ran.out),
        } satisfies EmissionReport;
      });
      const [emitted, reports] = yield* Effect.all(
        [
          emission === undefined ? Effect.undefined : emit(emission),
          Effect.forEach(
            uniqueTargets,
            (target, idx) =>
              Effect.gen(function* () {
                const probeName = `AssayProbe_${String(idx)}.lean`;
                const probeSource = Arr.join(
                  [
                    "import Assay",
                    `import ${mod}`,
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
                yield* fs.writeFileString(join(dir, probeName), probeSource);
                const probed = yield* runLean(`Assay probe ${target}`, [
                  ...leanJ,
                  resolve(rS, probeName),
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
                  return yield* assayErr(
                    mod,
                    "process-failed",
                    compileDiagnosticText({
                      out: probed.out,
                      err: probed.err,
                    }) || `Assay probe ${target} exited ${String(probed.code)}`
                  );
                return report;
              }),
            { concurrency: 3 }
          ),
        ],
        { concurrency: 2 }
      );
      return {
        moduleName: mod,
        specHash: sc.specHash,
        reports,
        ...(emitted === undefined ? {} : { emission: emitted }),
      } satisfies ModuleAssayReport;
    })
  ).pipe(Effect.mapError(toErr(mod)));
});
