import {
  existsSync,
  mkdirSync,
  mkdtempSync,
  readFileSync,
  realpathSync,
  rmSync,
} from "node:fs";
import { homedir } from "node:os";
import { join, relative, resolve } from "node:path";

import {
  AssuranceArtifact,
  AssuranceManifest,
  CaseId,
  ConformanceVector,
  conformanceVectorDigest,
  makeAssuranceManifest,
  RealizationKind,
  type RealizedArtifact,
  Sha256Digest,
  sha256Digest,
  WellFormedString,
} from "@proofseam/contract";
import * as Arr from "effect/Array";
import * as Context from "effect/Context";
import * as Effect from "effect/Effect";
import * as Layer from "effect/Layer";
import * as Option from "effect/Option";
import * as Order from "effect/Order";
import * as Result from "effect/Result";
import * as Schema from "effect/Schema";
import * as Str from "effect/String";

import { writeAtomicFile } from "./differential.ts";
import { runProcAsync } from "./proc.ts";
import { resolveInsideWorkspace } from "./rust-guard.ts";
import type {
  NoStdRustRealizationConfig,
  RustKernelManifest,
} from "./rust-spec.ts";
import { realizeNoStdRust } from "./rust.ts";

export class RealizationError extends Schema.TaggedError<
  RealizationError,
  { readonly brand: unique symbol }
>()("RealizationError", {
  kind: RealizationKind,
  moduleName: Schema.String,
  message: Schema.String,
}) {}

const TypeScriptIdentifier = Schema.NonEmptyString.check(
  Schema.isPattern(
    /^(?!(?:await|break|case|catch|class|const|continue|debugger|default|delete|do|else|enum|export|extends|false|finally|for|function|if|implements|import|in|instanceof|interface|let|new|null|package|private|protected|public|return|static|super|switch|this|throw|true|try|typeof|var|void|while|with|yield|__proto__)$)[A-Za-z_$][A-Za-z0-9_$]*$/
  )
);
const LeanIdentifier = Schema.NonEmptyString.check(
  Schema.isPattern(/^[A-Za-z_][A-Za-z0-9_']*(\.[A-Za-z_][A-Za-z0-9_']*)*$/)
);
const SchemaVectorPrimitive = Schema.Literals([
  "string",
  "number",
  "integer",
  "boolean",
]);
type SchemaVectorPrimitive = typeof SchemaVectorPrimitive.Type;
const SchemaVectorField = Schema.Struct({
  name: TypeScriptIdentifier,
  type: SchemaVectorPrimitive,
  optional: Schema.optionalKey(Schema.Boolean),
});
const SchemaVectorConstant = Schema.Struct({
  name: TypeScriptIdentifier,
  value: Schema.Json,
});
export const SchemaVectorsManifest = Schema.Struct({
  sourcePath: WellFormedString,
  evaluator: LeanIdentifier,
  payloadName: TypeScriptIdentifier,
  fields: Schema.Array(SchemaVectorField),
  constants: Schema.Array(SchemaVectorConstant).pipe(Schema.optionalKey),
  errors: Schema.Array(TypeScriptIdentifier).pipe(Schema.optionalKey),
});
export type SchemaVectorsManifest = typeof SchemaVectorsManifest.Type;
export const RealizeRequest = Schema.Struct({
  moduleName: WellFormedString,
  specHash: WellFormedString,
  relativePath: WellFormedString,
  vectors: Schema.Array(ConformanceVector),
  rejectCaseIds: Schema.optionalKey(CaseId.pipe(Schema.Array)),
  manifest: Schema.optionalKey(SchemaVectorsManifest),
});
export type RealizeRequest = typeof RealizeRequest.Type;

const generatedBinding =
  /^(?:Schema|realizationMetadata|ConformanceVector|conformanceVectors)$/;
const hasDuplicates = (values: ReadonlyArray<string>): boolean =>
  new Set(values).size !== values.length;

const validManifest = (manifest: SchemaVectorsManifest): boolean => {
  const bindings = [
    manifest.payloadName,
    ...Arr.map(manifest.constants ?? [], (constant) => constant.name),
    ...(manifest.errors ?? []),
  ];
  return (
    !hasDuplicates(Arr.map(manifest.fields, (field) => field.name)) &&
    !hasDuplicates(bindings) &&
    Arr.every(bindings, (name) => !generatedBinding.test(name))
  );
};

export interface RealizationBackendShape {
  readonly kind: RealizationKind;
  readonly realize: (
    request: RealizeRequest
  ) => Effect.Effect<RealizedArtifact, RealizationError>;
}

export class RealizationBackend extends Context.Service<
  RealizationBackend,
  RealizationBackendShape
>()("@proofseam/realize/RealizationBackend") {}

const vectorOrder: Order.Order<ConformanceVector> = Order.mapInput(
  Order.String,
  (vector: ConformanceVector) => vector.caseId
);

export const canonicalizeVectors = (
  vectors: ReadonlyArray<ConformanceVector>
): ReadonlyArray<ConformanceVector> => Arr.sort(vectors, vectorOrder);

const primitiveSchemas = {
  string: "Schema.String",
  number: "Schema.Number",
  integer: "Schema.Int",
  boolean: "Schema.Boolean",
} satisfies Record<SchemaVectorPrimitive, string>;

const encodeString = Schema.encodeSync(Schema.fromJsonString(Schema.String));
const encodeJson = Schema.encodeSync(Schema.fromJsonString(Schema.Json));
const JsonRecord = Schema.Record(Schema.String, Schema.Json);

type ReplayOutcome = "accept" | "reject";
type ReplayCase = {
  readonly caseId: string;
  readonly outcome: ReplayOutcome;
  readonly inputJson: string;
  readonly expectedJson: string;
};

const wrongPrimitive = (type: SchemaVectorPrimitive): Schema.Json =>
  type === "string" ? 1 : "1";

const synthesizedReject = (
  manifest: SchemaVectorsManifest,
  vector: ConformanceVector
): ReplayCase | undefined => {
  const parsed = Schema.decodeResult(Schema.fromJsonString(JsonRecord))(
    vector.inputJson
  );
  if (Result.isFailure(parsed)) return undefined;
  const record = parsed.success;
  const field = Option.getOrUndefined(
    Arr.findFirst(manifest.fields, (candidate) => candidate.name in record)
  );
  if (field === undefined) return undefined;
  const mutated = { ...record, [field.name]: wrongPrimitive(field.type) };
  return {
    caseId: `${vector.caseId}#negative`,
    outcome: "reject",
    inputJson: encodeJson(mutated),
    expectedJson: vector.inputJson,
  };
};

const renderVector = (vector: ConformanceVector): string =>
  `  { caseId: ${encodeString(vector.caseId)}, inputJson: ${encodeString(vector.inputJson)}, expectedJson: ${encodeString(vector.expectedJson)} },`;

const renderSchemaVectorsTypeScript = (
  moduleName: string,
  specHash: string,
  manifest: SchemaVectorsManifest,
  vectors: ReadonlyArray<ConformanceVector>
): string => {
  const fields = Arr.map(manifest.fields, (field) => {
    const schema = primitiveSchemas[field.type];
    return `  ${field.name}: ${field.optional === true ? `Schema.optionalKey(${schema})` : schema},`;
  });
  const constants = Arr.map(
    manifest.constants ?? [],
    (constant) =>
      `export const ${constant.name} = ${encodeJson(constant.value)}${constant.value === null ? "" : " as const"}`
  );
  const errors = Arr.map(
    manifest.errors ?? [],
    (name) =>
      `export class ${name} extends Schema.TaggedError<${name}, { readonly brand: unique symbol }>()(${encodeString(name)}, {\n  message: Schema.String\n}) {}`
  );
  return `${Arr.join(
    [
      'import * as Schema from "effect/Schema"',
      `export const realizationMetadata = { moduleName: ${encodeString(moduleName)}, specHash: ${encodeString(specHash)}, kind: "schema-vectors" } as const`,
      `export const ${manifest.payloadName} = Schema.Struct({\n${Arr.join(fields, "\n")}\n})\nexport type ${manifest.payloadName} = typeof ${manifest.payloadName}.Type`,
      Arr.join(constants, "\n"),
      Arr.join(errors, "\n"),
      "export interface ConformanceVector { readonly caseId: string; readonly inputJson: string; readonly expectedJson: string }",
      `export const conformanceVectors: ReadonlyArray<ConformanceVector> = [\n${Arr.join(Arr.map(canonicalizeVectors(vectors), renderVector), "\n")}\n]`,
    ],
    "\n\n"
  )}\n`;
};

export interface SchemaVectorsRealizationConfig {
  readonly workspaceRoot: string;
  readonly leanBinary?: string;
  readonly lakeBinary?: string;
  readonly lakeDirectory?: string;
}

type ProcessOutput = {
  readonly code: number;
  readonly stdout: string;
  readonly stderr: string;
};

const failWith = (moduleName: string) => (message: string) =>
  RealizationError.make({ kind: "schema-vectors", moduleName, message });
type Fail = ReturnType<typeof failWith>;
const errorMessage = (cause: unknown): string =>
  cause instanceof Error ? cause.message : String(cause);

const io = <A>(
  fail: Fail,
  message: string,
  run: () => A
): Effect.Effect<A, RealizationError> =>
  Effect.try({
    try: run,
    catch: (cause) => fail(`${message}: ${errorMessage(cause)}`),
  });

const captureProcess = (
  fail: Fail,
  command: string,
  args: ReadonlyArray<string>,
  cwd: string
): Effect.Effect<ProcessOutput, RealizationError> =>
  runProcAsync({
    cmd: command,
    args,
    cwd,
    envMode: "inherit",
    timeoutMs: 30_000,
  }).pipe(
    Effect.mapError((err) =>
      fail(`Failed to execute ${command}: ${err.message}`)
    )
  );

const writeFileAtomic = (fail: Fail, path: string, data: string) =>
  writeAtomicFile({ path, data }).pipe(
    Effect.filterOrFail(Boolean, () => fail("Failed to write atomic file")),
    Effect.asVoid
  );

const elanBinary = (name: string): string => {
  const candidate = join(homedir(), ".elan", "bin", name);
  return existsSync(candidate) ? candidate : name;
};

const resolveInside = (root: string, path: string): string | undefined =>
  resolveInsideWorkspace({ root, relPath: path });

const resolveOutput = (
  root: string,
  relativePath: string,
  sourcePath: string
): string | undefined => {
  const outputPath = resolveInside(root, relativePath);
  if (outputPath === undefined) return undefined;
  const realRoot = existsSync(root) ? realpathSync(root) : resolve(root);
  const rel = relative(realRoot, outputPath);
  const invalid =
    !Str.endsWith(".ts")(rel) ||
    outputPath === sourcePath ||
    /(?:^|[/])(?:\.git|node_modules)(?:[/]|$)/u.test(rel);
  return invalid ? undefined : outputPath;
};

const leanString = encodeString;

const renderHarness = (
  source: string,
  evaluator: string,
  vectors: ReadonlyArray<ConformanceVector>
): string => {
  const evaluations = Arr.map(
    vectors,
    (vector) =>
      `  _root_.IO.println (if _root_.${evaluator} ${leanString(vector.inputJson)} ${leanString(vector.expectedJson)} then ${leanString(`${vector.caseId}\tpass`)} else ${leanString(`${vector.caseId}\tfail`)})`
  );
  return `${source}\n\n#eval do\n${Arr.join(evaluations, "\n")}\n`;
};

const runLean = Effect.fnUntraced(function* (
  config: SchemaVectorsRealizationConfig,
  fail: Fail,
  harness: string,
  expected: ReadonlyArray<string>
) {
  const root = resolve(config.workspaceRoot);
  const leanBinary = config.leanBinary ?? elanBinary("lean");
  const lakeBinary = config.lakeBinary ?? elanBinary("lake");
  const useLake = config.lakeDirectory !== undefined;
  const leanCwd = resolve(root, config.lakeDirectory ?? "");
  const leanCommand = useLake ? lakeBinary : leanBinary;
  const directArgs =
    config.leanBinary === undefined ? ["+leanprover/lean4:v4.36.0"] : [];
  const leanArgs = useLake ? ["env", leanBinary] : directArgs;
  const leanOptions = ["-DwarningAsError=true", "-DautoImplicit=false"];
  const version = yield* captureProcess(
    fail,
    leanCommand,
    [...leanArgs, "--version"],
    leanCwd
  );
  const wrongLean =
    version.code !== 0 || !/version 4\.36\.0(?:[,)\s]|$)/u.test(version.stdout);
  if (wrongLean) return yield* fail("Lean version 4.36.0 required");
  const temporary = yield* io(
    fail,
    "Failed to create temporary Lean workspace",
    () => {
      mkdirSync(join(root, ".cache"), { recursive: true });
      return mkdtempSync(join(root, ".cache", "proofseam-realize-"));
    }
  );
  const harnessPath = join(temporary, "Conformance.lean");
  const evaluate = Effect.gen(function* () {
    yield* writeFileAtomic(fail, harnessPath, harness);
    const result = yield* captureProcess(
      fail,
      leanCommand,
      [...leanArgs, ...leanOptions, harnessPath],
      leanCwd
    );
    if (result.code !== 0) {
      const detail = Str.trim(`${result.stderr}\n${result.stdout}`);
      return yield* fail(`Lean conformance evaluation failed: ${detail}`);
    }
    if (result.stdout !== `${Arr.join(expected, "\n")}\n`) {
      return yield* fail(
        `Lean conformance vector mismatch: ${Str.trim(result.stdout)}`
      );
    }
  });
  return yield* evaluate.pipe(
    Effect.ensuring(
      Effect.sync(() => rmSync(temporary, { recursive: true, force: true }))
    )
  );
});

const renderReplayRunner = (
  moduleName: string,
  specHash: string,
  manifest: SchemaVectorsManifest,
  vectors: ReadonlyArray<ConformanceVector>,
  cases: ReadonlyArray<ReplayCase>
): string => {
  const expectedVectors = Arr.map(canonicalizeVectors(vectors), (vector) => ({
    caseId: vector.caseId,
    inputJson: vector.inputJson,
    expectedJson: vector.expectedJson,
  }));
  const lines = [
    'import * as Schema from "effect/Schema"',
    'import * as emitted from "./candidate.ts"',
    `const expectedMetadata = ${encodeJson({ moduleName, specHash, kind: "schema-vectors" })}`,
    `const expectedVectors = ${encodeJson(expectedVectors)}`,
    `const cases = ${encodeJson(cases)}`,
    `const schema = emitted[${encodeString(manifest.payloadName)}]`,
    "const encodeValue = Schema.encodeSync(Schema.fromJsonString(Schema.Json))",
    'const canon = (v) => Array.isArray(v) ? `[${v.map(canon).join(",")}]` : v !== null && typeof v === "object" ? `{${Object.keys(v).sort().map((k) => `${encodeValue(k)}:${canon(v[k])}`).join(",")}}` : encodeValue(v)',
    "const failures = []",
    'if (canon(emitted.realizationMetadata) !== canon(expectedMetadata)) failures.push("metadata\\tmismatch")',
    'if (canon(emitted.conformanceVectors) !== canon(expectedVectors)) failures.push("vectors\\tmismatch")',
    'if (schema === undefined) failures.push("payload\\tmissing")',
    "for (const c of cases) {",
    '  let observed = "reject"',
    "  try {",
    "    const decoded = Schema.decodeUnknownSync(schema)(JSON.parse(c.inputJson))",
    '    observed = c.outcome === "accept" && canon(decoded) !== canon(JSON.parse(c.expectedJson)) ? "mismatch" : "accept"',
    '  } catch { observed = "reject" }',
    "  const pass = schema !== undefined && observed === c.outcome",
    '  console.log(`${c.caseId}\\t${pass ? "pass" : "fail"}`)',
    "  if (!pass) failures.push(`${c.caseId}\\t${c.outcome}\\t${observed}`)",
    "}",
    'if (failures.length > 0) { console.error(failures.join("\\n")); process.exitCode = 1 }',
  ];
  return `${Arr.join(lines, "\n")}\n`;
};

const runEmittedReplay = Effect.fnUntraced(function* (
  root: string,
  fail: Fail,
  content: string,
  runner: string,
  expected: ReadonlyArray<string>
) {
  const temporary = yield* io(
    fail,
    "Failed to create staging workspace",
    () => {
      mkdirSync(join(root, ".cache"), { recursive: true });
      return mkdtempSync(join(root, ".cache", "proofseam-realize-stage-"));
    }
  );
  const replay = Effect.gen(function* () {
    yield* writeFileAtomic(fail, join(temporary, "candidate.ts"), content);
    yield* writeFileAtomic(fail, join(temporary, "runner.mjs"), runner);
    const result = yield* captureProcess(
      fail,
      process.execPath,
      [join(temporary, "runner.mjs")],
      temporary
    );
    if (result.code !== 0) {
      const detail = Str.trim(`${result.stderr}\n${result.stdout}`);
      return yield* fail(`Emitted decoder replay failed: ${detail}`);
    }
    if (result.stdout !== `${Arr.join(expected, "\n")}\n`) {
      return yield* fail(
        `Emitted decoder replay mismatch: ${Str.trim(result.stdout)}`
      );
    }
  });
  return yield* replay.pipe(
    Effect.ensuring(
      Effect.sync(() => rmSync(temporary, { recursive: true, force: true }))
    )
  );
});

export const assuranceArtifact = (artifact: RealizedArtifact) =>
  Schema.decodeResult(AssuranceArtifact)({
    path: artifact.relativePath,
    role: "realized",
    digest: artifact.contentHash,
  });

export const differentialVectorDigests = (
  vs: ReadonlyArray<ConformanceVector>
) =>
  Arr.map(canonicalizeVectors(vs), (v) => ({
    caseId: v.caseId,
    digest: conformanceVectorDigest(v),
  }));

const replayedArtifacts = new WeakMap<RealizedArtifact, string>();

const realizationFingerprint = (artifact: RealizedArtifact): string =>
  sha256Digest(
    encodeJson([
      artifact.moduleName,
      artifact.specHash,
      artifact.kind,
      artifact.relativePath,
      artifact.contentHash,
      Arr.map(artifact.vectors, (vector) => [
        vector.caseId,
        vector.inputJson,
        vector.expectedJson,
      ]),
    ])
  );

export type RealizationAssuranceInput = Omit<
  Parameters<typeof makeAssuranceManifest>[0],
  "moduleName" | "artifacts" | "differentialVectors"
> & {
  readonly artifact: RealizedArtifact;
  readonly manifest: SchemaVectorsManifest;
  readonly expectedSpecHash: string;
  readonly expectedContentHash?: string;
  readonly extraArtifacts?: ReadonlyArray<typeof AssuranceArtifact.Type>;
};

type RealizationMismatch = "realization-mismatch";

const crossCheckRealization = (
  input: RealizationAssuranceInput,
  vectors: ReadonlyArray<ConformanceVector>
): boolean => {
  const artifact = input.artifact;
  if (replayedArtifacts.get(artifact) !== realizationFingerprint(artifact))
    return false;
  if (input.expectedSpecHash !== artifact.specHash) return false;
  if (
    input.expectedContentHash !== undefined &&
    input.expectedContentHash !== artifact.contentHash
  )
    return false;
  if (hasDuplicates(Arr.map(vectors, (vector) => vector.caseId))) return false;
  const canonical = canonicalizeVectors(vectors);
  if (
    Arr.some(
      Arr.zip(canonical, vectors),
      ([expected, actual]) =>
        expected.caseId !== actual.caseId ||
        expected.inputJson !== actual.inputJson ||
        expected.expectedJson !== actual.expectedJson
    )
  )
    return false;
  const regenerated = renderSchemaVectorsTypeScript(
    artifact.moduleName,
    artifact.specHash,
    input.manifest,
    vectors
  );
  return sha256Digest(regenerated) === artifact.contentHash;
};

type SealResult = Result.Result<
  AssuranceManifest,
  Schema.SchemaError | RealizationMismatch
>;

export const sealRealizationAssurance = (
  i: RealizationAssuranceInput
): SealResult =>
  Result.flatMap(assuranceArtifact(i.artifact), (r) =>
    Result.flatMap(
      Schema.decodeResult(Schema.Array(ConformanceVector))(i.artifact.vectors),
      (vs): SealResult =>
        crossCheckRealization(i, vs)
          ? makeAssuranceManifest({
              ...i,
              moduleName: i.artifact.moduleName,
              artifacts: [r, ...(i.extraArtifacts ?? [])],
              differentialVectors: differentialVectorDigests(vs),
            })
          : Result.fail<RealizationMismatch>("realization-mismatch")
    )
  );

export const makeSchemaVectorsRealizationLayer = (
  config: SchemaVectorsRealizationConfig
): Layer.Layer<RealizationBackend> =>
  Layer.succeed(RealizationBackend, {
    kind: "schema-vectors",
    realize: Effect.fn("RealizationBackend.realize")(function* (
      request: RealizeRequest
    ) {
      const fail = failWith(request.moduleName);
      if (!Schema.is(RealizeRequest)(request))
        return yield* fail("Invalid realization request");
      const manifest = request.manifest;
      if (manifest === undefined) return yield* fail("Manifest required");
      if (request.vectors.length === 0)
        return yield* fail("At least one conformance vector required");
      if (!validManifest(manifest))
        return yield* fail("Invalid manifest field or export names");
      if (hasDuplicates(Arr.map(request.vectors, (vector) => vector.caseId))) {
        return yield* fail("Conformance vector case IDs must be unique");
      }
      const root = resolve(config.workspaceRoot);
      const sourcePath = resolveInside(root, manifest.sourcePath);
      if (sourcePath === undefined)
        return yield* fail("Paths must stay inside the workspace root");
      const outputPath = resolveOutput(root, request.relativePath, sourcePath);
      if (outputPath === undefined) return yield* fail("Invalid output path");
      const vectors = canonicalizeVectors(request.vectors);
      const rejectIds = request.rejectCaseIds ?? [];
      const rejectSet = new Set(rejectIds);
      const vectorIds = new Set(Arr.map(vectors, (vector) => vector.caseId));
      if (
        hasDuplicates(rejectIds) ||
        Arr.some(rejectIds, (caseId) => !vectorIds.has(caseId))
      ) {
        return yield* fail(
          "Reject case IDs must reference unique conformance vectors"
        );
      }
      yield* Effect.forEach(
        vectors,
        (vector) => {
          const malformed =
            Result.isFailure(
              Schema.decodeResult(Schema.fromJsonString(Schema.Json))(
                vector.inputJson
              )
            ) ||
            Result.isFailure(
              Schema.decodeResult(Schema.fromJsonString(Schema.Json))(
                vector.expectedJson
              )
            );
          return malformed
            ? fail(`Malformed JSON payload for case ${vector.caseId}`)
            : Effect.void;
        },
        { concurrency: 1 }
      );
      const acceptVectors = Arr.filter(
        vectors,
        (vector) => !rejectSet.has(vector.caseId)
      );
      const rejectVectors = Arr.filter(vectors, (vector) =>
        rejectSet.has(vector.caseId)
      );
      if (acceptVectors.length === 0)
        return yield* fail("At least one accept conformance vector required");
      const source = yield* io(fail, "Failed to read Lean spec", () =>
        readFileSync(sourcePath, "utf8")
      );
      yield* runLean(
        config,
        fail,
        renderHarness(source, manifest.evaluator, acceptVectors),
        Arr.map(acceptVectors, (vector) => `${vector.caseId}\tpass`)
      );
      const content = renderSchemaVectorsTypeScript(
        request.moduleName,
        request.specHash,
        manifest,
        vectors
      );
      const replayCases: ReadonlyArray<ReplayCase> = [
        ...Arr.map(acceptVectors, (vector): ReplayCase => ({
          caseId: vector.caseId,
          outcome: "accept",
          inputJson: vector.inputJson,
          expectedJson: vector.expectedJson,
        })),
        ...Arr.map(rejectVectors, (vector): ReplayCase => ({
          caseId: vector.caseId,
          outcome: "reject",
          inputJson: vector.inputJson,
          expectedJson: vector.expectedJson,
        })),
        ...Arr.flatMap(acceptVectors, (vector) => {
          const negative = synthesizedReject(manifest, vector);
          return negative === undefined ? [] : [negative];
        }),
      ];
      yield* runEmittedReplay(
        root,
        fail,
        content,
        renderReplayRunner(
          request.moduleName,
          request.specHash,
          manifest,
          vectors,
          replayCases
        ),
        Arr.map(replayCases, (replayCase) => `${replayCase.caseId}\tpass`)
      );
      yield* writeFileAtomic(fail, outputPath, content);
      const artifact = {
        moduleName: request.moduleName,
        specHash: request.specHash,
        kind: "schema-vectors",
        relativePath: request.relativePath,
        contentHash: sha256Digest(content),
        vectors,
      } satisfies RealizedArtifact;
      replayedArtifacts.set(artifact, realizationFingerprint(artifact));
      return artifact;
    }),
  });

export const makeNoStdRustRealizationLayer = (input: {
  readonly config: NoStdRustRealizationConfig;
  readonly manifest: RustKernelManifest;
}): Layer.Layer<RealizationBackend> =>
  Layer.succeed(RealizationBackend, {
    kind: "no-std-rust",
    realize: Effect.fn("RealizationBackend.realize")(function* (
      request: RealizeRequest
    ) {
      const fail = (message: string) =>
        RealizationError.make({
          kind: "no-std-rust",
          moduleName: request.moduleName,
          message,
        });
      const [first, ...rest] = request.vectors;
      if (first === undefined)
        return yield* fail("At least one conformance vector required");
      const expectedSpecHash = Schema.decodeResult(Sha256Digest)(
        request.specHash
      );
      if (Result.isFailure(expectedSpecHash))
        return yield* fail("Invalid specHash");
      const res = yield* realizeNoStdRust({
        config: input.config,
        request: {
          moduleName: request.moduleName,
          relativePath: request.relativePath,
          vectors: [first, ...rest],
          manifest: input.manifest,
          expectedSpecHash: expectedSpecHash.success,
        },
      }).pipe(Effect.mapError((err) => fail(err.message)));
      return res.artifact;
    }),
  });

export {
  auditRustCrate,
  CrateAuditError,
  CrateAuditOptions,
  CrateAuditReport,
  type CrateAuditRequest,
  DEFAULT_CRATE_AUDIT_MAX_FILE_BYTES,
} from "./crate-audit.ts";
export { runDifferentialCampaign, runHarnessChecks } from "./differential.ts";
export {
  type EphemeralStagedFile,
  stageEphemeralFiles,
  writeStagedFile,
} from "./ephemeral-stage.ts";
export {
  computeNoStdRustSpecHash,
  RustRealizationError,
  type RustRealizationResult,
  type RustVerificationAudit,
  realizeNoStdRust,
  sealRustRealizationAssurance,
  verifyRustSourceAgainstSpec,
} from "./rust.ts";
export {
  charonIncludeArgs,
  type CrateFunctionOwner,
  type CrateFunctionPath,
  crateFunctionPaths,
  type CrateScope,
  type CrateScopeFailure,
  type CrateScopeFile,
  crateScopeFailureMessage,
  type CrateScopeOwner,
  resolveCrateScope,
  stripRustCfgTestItems,
  trimCargoWorkspaceToml,
} from "./rust-crate.ts";
export {
  collectAndValidateRustCrate,
  collectAndValidateRustCrateDetailed,
  LeanBundleModule,
  LeanProofBundleSpec,
  RustCrateManifest,
  RustEdition,
  RustTargetFunction,
  type ValidatedCrateFile,
  type ValidatedLeanFile,
  type ValidatedRustCrate,
  validateCrateRustSource,
  validateLeanBundleSource,
} from "./rust-crate-collect.ts";
export {
  AllowedNoStdDep,
  type CrateValidationFailure,
  validateCrateCargoToml,
} from "./rust-crate-toml.ts";
export {
  analyzeCrateDeadCode,
  classifyAuditIssue,
  classifyRustCompilerDiagnostics,
  CrateDiagnostic,
  CrateDiagnosticCategory,
  CrateDiagnosticCode,
  type CrateDiagnosticInput,
  CrateDiagnosticSeverity,
  CrateDiagnosticVisibility,
  type DeadCodeAnalysisInput,
  makeCrateDiagnostic,
  schemaErrorDiagnostic,
  sortCrateDiagnostics,
} from "./rust-diagnostics.ts";
export { renderRustAuditScript } from "./rust-exec.ts";
export {
  auditRustFunctionCoverage,
  extractQualifiedRustFunctionNames,
  extractRustFunctionNames,
  type RustFunctionCoverage,
  sanitizedEnv,
  validateRustSource,
} from "./rust-guard.ts";
export { buildRustAssumptionsEntries } from "./rust-seal.ts";
export {
  ArithRustOp,
  type ConcreteDisagreement,
  extractSchemaIssueFieldPath,
  formatSchemaIssueSummary,
  type NoStdRustRealizationConfig,
  RealizeRustRequest,
  RequiredEquivTheorem,
  RustCoveragePolicy,
  RustKernelManifest,
} from "./rust-spec.ts";
export {
  type ExpectedToolchainPins,
  ProvisionStamp,
  ToolchainProvenance,
  verifyToolchainProvenance,
} from "./rust-toolchain.ts";
export { shrinkTaggedValue } from "./shrink.ts";
export { acquireWorkerProcess, type WorkerHandle } from "./worker-process.ts";
export {
  LeanQualifiedIdent,
  renderAeneasLeanType,
  renderLeanPreconditionProp,
  renderRustLiteral,
  renderRustPreconditionExpr,
  renderRustType,
  RustFnPath,
  RustFunctionSignature,
  RustIdent,
  RustIntType,
  RustParam,
  RustPrecondition,
  RustPreconditionOp,
  RustPreconditionRhs,
  RustScalarType,
  RustType,
  SignedOrUnsignedDecimalString,
  type ValidatedTypedConformanceVector,
  validateRustFunctionSignature,
  validateRustValue,
  validateTypedConformanceVector,
} from "./rust-ir.ts";

export { runCrateRustRealization } from "./rust-crate-exec.ts";
export {
  buildLeancheckerReplayArgs,
  DEFAULT_MAX_REPLAY_MS,
  expectedStatement,
  LeancheckerReplayModuleReport,
  LeancheckerReplayReport,
  leadingLeanImports,
  renderCrateAuditScript,
  summarizeReplayReport,
  topoLeanModuleOrder,
  vecHarnessCall,
  vecHarnessCargoToml,
} from "./rust-crate-lean.ts";
export {
  computeCrateSpecHash,
  CrateRealizationStage,
  CrateRustRealizationRequest,
  TypedConformanceVectorInput,
} from "./rust-crate-prepare.ts";
export type { CrateRustRealizationOutcome } from "./rust-crate-prepare.ts";
export {
  bisectTrace,
  compareTraceNumbers,
  DEFAULT_TRACE_COMMAND_TIMEOUT_MS,
  DEFAULT_TRACE_PREFIX_CAP,
  diffTrace,
  diffTraceDetailed,
  diffTraceJsonl,
  EXACT_TOLERANCE,
  hashEntrypointFile,
  type NumericComparison,
  parseTraceJsonl,
  runTraceCommand,
  runTraceDiffCommands,
  splitCommand,
  type TraceCommandOptions,
  type TraceCommandRun,
  type TraceCommandSide,
  TraceDiffError,
  type TraceDiffOptions,
  type TraceDiffOutcome,
  type TraceEntrypoint,
  type TraceSideSteps,
  type TraceStepSource,
  ulpDistance,
} from "./trace-diff.ts";
export {
  auditTraceSeamCoverage,
  formatTraceAuditMarkdown,
  formatTraceAuditText,
  formatTraceDiffMarkdown,
  formatTraceDiffText,
  toleranceAtLeastAsStrict,
} from "./trace-diff-audit.ts";
