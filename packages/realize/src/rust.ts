import { existsSync, readFileSync, realpathSync } from "node:fs";
import { join, relative, resolve } from "node:path";

import * as C from "@proofseam/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Order from "effect/Order";
import * as Result from "effect/Result";
import * as Schema from "effect/Schema";
import * as Str from "effect/String";

import { writeAtomicFile } from "./differential.ts";
import { runFreshRustKernelVerification } from "./rust-exec.ts";
import {
  auditRustFunctionCoverage,
  resolveInsideWorkspace,
  RUST_LEAN_TOOLCHAIN,
  type RustFunctionCoverage,
  validateLeanProofSource,
  validateRustSource,
} from "./rust-guard.ts";
import {
  buildRustEvidence,
  computeNoStdRustSpecHash,
  type ProvenRecord,
  registerProvenPair,
  sealRustRealizationAssurance,
} from "./rust-seal.ts";
import {
  type ConcreteDisagreement,
  emitArithRustFromLean,
  type NoStdRustRealizationConfig,
  OP_META,
  type RealizeRustRequest,
  validateRustRequest,
} from "./rust-spec.ts";

export interface RustRealizationResult {
  readonly artifact: C.RealizedArtifact;
  readonly receipt: C.VerificationReceipt;
  readonly manifest: C.AssuranceManifest;
  readonly bindings: ReadonlyArray<C.RealizationEvidenceBinding>;
  readonly extractionDigest: C.Sha256Digest;
  readonly wasmChecked: true;
  readonly coverage: RustFunctionCoverage;
}

export type RustVerificationAudit =
  | ({ readonly _tag: "Verified" } & RustRealizationResult)
  | {
      readonly _tag: "Rejected";
      readonly reason: string;
      readonly extractionSucceeded: boolean;
      readonly extractionDigest: C.Sha256Digest | undefined;
      readonly proofPassed: boolean;
      readonly concreteDisagreements: ReadonlyArray<ConcreteDisagreement>;
      readonly wasmChecked: boolean;
      readonly coverage?: RustFunctionCoverage;
    };

export class RustRealizationError extends Schema.TaggedError<
  RustRealizationError,
  { readonly brand: unique symbol }
>()("RustRealizationError", {
  code: Schema.Literals([
    "validation",
    "missing-source",
    "spec-mismatch",
    "io",
    "verification",
    "rejected",
  ]),
  message: Schema.String,
}) {}

const rustError = (code: RustRealizationError["code"], message: string) =>
  RustRealizationError.make({ code, message });
const encJson = Schema.encodeSync(Schema.fromJsonString(Schema.Json));
const errMsg = (c: unknown) => (c instanceof Error ? c.message : String(c));
const readUtf8File = (
  path: string
): Effect.Effect<string, RustRealizationError> =>
  Effect.try({
    try: () => readFileSync(path, "utf8"),
    catch: (c) => rustError("io", errMsg(c)),
  });

const runPipeline = Effect.fnUntraced(function* (input: {
  readonly config: NoStdRustRealizationConfig;
  readonly rawReq: unknown;
  readonly rustCode: string;
  readonly writeOutputs: boolean;
}) {
  const root = resolve(input.config.workspaceRoot);
  if (!existsSync(root))
    return yield* rustError("missing-source", "Workspace root missing");
  const realRoot = realpathSync(root);
  const val = validateRustRequest({ raw: input.rawReq, root: realRoot });
  if (Result.isFailure(val)) return yield* rustError("validation", val.failure);
  const { req, outPath, proofPath, assurancePath, parsedVectors } = val.success;
  const arithPath = resolveInsideWorkspace({
    root: realRoot,
    relPath: join(
      input.config.lakeDirectory ?? "lean",
      "proofseam",
      "arith.lean"
    ),
  });
  if (arithPath === undefined || !existsSync(arithPath))
    return yield* rustError(
      "missing-source",
      "Canonical lean/proofseam/arith.lean missing"
    );
  if (arithPath === proofPath)
    return yield* rustError(
      "validation",
      "Equivalence proof path cannot equal arith.lean"
    );
  const arithSrc = yield* readUtf8File(arithPath);
  const proofSrc = yield* readUtf8File(proofPath);
  const leanErr = validateLeanProofSource({
    proofSrc,
    aeneasModuleName: req.manifest.aeneasModuleName,
  });
  if (leanErr !== undefined) return yield* rustError("validation", leanErr);
  const rustErr = validateRustSource(input.rustCode);
  if (rustErr !== undefined) return yield* rustError("validation", rustErr);
  const coverage = auditRustFunctionCoverage({
    code: input.rustCode,
    provenFunctions: Arr.map(req.manifest.ops, (op) => OP_META[op][0]),
    policy: req.manifest.coveragePolicy ?? "strict",
  });
  let covReason: string | undefined;
  if (coverage.missingProvenFunctions.length > 0)
    covReason = `Missing expected proven Rust functions in artifact: ${Arr.join(coverage.missingProvenFunctions, ", ")}`;
  else if (
    coverage.uncoveredFunctions.length > 0 &&
    coverage.policy === "strict"
  )
    covReason = `Uncovered Rust functions in verified file: ${Arr.join(coverage.uncoveredFunctions, ", ")}`;
  if (covReason !== undefined) {
    return {
      _tag: "Rejected",
      reason: covReason,
      extractionSucceeded: false,
      extractionDigest: undefined,
      proofPassed: false,
      concreteDisagreements: [],
      wasmChecked: false,
      coverage,
    } satisfies RustVerificationAudit;
  }
  const specSources = [
    {
      path: Str.replaceAll("\\", "/")(relative(realRoot, arithPath)),
      digest: C.sha256Digest(arithSrc),
    },
    {
      path: Str.replaceAll("\\", "/")(relative(realRoot, proofPath)),
      digest: C.sha256Digest(proofSrc),
    },
  ];
  const specHash = C.sha256Digest(
    encJson(["proofseam:rust-spec/1", RUST_LEAN_TOOLCHAIN, specSources])
  );
  if (req.expectedSpecHash !== undefined && req.expectedSpecHash !== specHash)
    return yield* rustError("spec-mismatch", "Expected specHash mismatch");
  const artifactDigest = C.sha256Digest(input.rustCode);
  const canonicalVecs = Object.freeze(
    Arr.map(parsedVectors, (p) => Object.freeze({ ...p.vector }))
  );
  const vecDigestRes = C.checkedDifferentialVectorsDigest(canonicalVecs);
  if (Result.isFailure(vecDigestRes))
    return yield* rustError(
      "validation",
      `Invalid vectors: ${vecDigestRes.failure}`
    );
  const vectorsDigest = vecDigestRes.success;
  const outcome = yield* runFreshRustKernelVerification({
    cfg: input.config,
    validated: val.success,
    arithSrc,
    rustCode: input.rustCode,
    proofSrc,
  }).pipe(Effect.mapError((c) => rustError("verification", errMsg(c))));
  if (outcome._tag === "Failed") {
    const { _tag: _t, ...rest } = outcome;
    return {
      _tag: "Rejected",
      ...rest,
      coverage,
    } satisfies RustVerificationAudit;
  }
  const bindings: Array<C.RealizationEvidenceBinding> = [];
  const claims: Array<C.VerificationReceipt["claims"][number]> = [];
  const theorems = Arr.map(outcome.theorems, (t) => {
    const ev = buildRustEvidence({
      moduleName: req.moduleName,
      artifactDigest,
      extractionDigest: outcome.extractionDigest,
      theoremDigest: t.digest,
      vectorsDigest,
      specHash,
      wasmChecked: outcome.wasmChecked,
      axioms: t.axioms,
    });
    bindings.push(ev.binding);
    claims.push(
      Object.freeze({
        name: t.name,
        status: "proven" as const,
        evidence: ev.raw,
      })
    );
    return Object.freeze({ op: t.op, name: t.name, digest: t.digest });
  });
  const tcbLoc =
    Arr.filter(Str.split("\n")(arithSrc), (l) => Str.trim(l) !== "").length +
    Arr.filter(Str.split("\n")(proofSrc), (l) => Str.trim(l) !== "").length;
  const receipt: C.VerificationReceipt = Object.freeze({
    moduleName: req.moduleName,
    specHash,
    backend: "lean4",
    toolchain: RUST_LEAN_TOOLCHAIN,
    tcbLoc,
    deBruijnBudgetLoc: C.DEFAULT_DE_BRUIJN_BUDGET_LOC,
    theoremCount: claims.length,
    claims: Object.freeze(Arr.sortWith(claims, (c) => c.name, Order.String)),
  });
  const artifact: C.RealizedArtifact = Object.freeze({
    moduleName: req.moduleName,
    specHash,
    kind: "no-std-rust",
    relativePath: req.relativePath,
    contentHash: artifactDigest,
    vectors: canonicalVecs,
  });
  const record: ProvenRecord = Object.freeze({
    workspaceRoot: realRoot,
    moduleName: req.moduleName,
    specHash,
    kind: "no-std-rust",
    relativePath: req.relativePath,
    artifactDigest,
    extractionDigest: outcome.extractionDigest,
    vectorsDigest,
    vectors: canonicalVecs,
    ops: Object.freeze([...req.manifest.ops]),
    specSources: Object.freeze(specSources),
    theorems: Object.freeze(theorems),
    axioms: Object.freeze([...outcome.allAxioms]),
    allowedAxioms: Object.freeze([
      ...(req.manifest.allowedAxioms ?? C.STANDARD_KERNEL_AXIOMS),
    ]),
    receiptDigest: C.receiptDigest(receipt),
    wasmChecked: outcome.wasmChecked,
    kernelVersion: outcome.kernelVersion,
    coverage,
  });
  registerProvenPair({ artifact, receipt, record });
  if (input.writeOutputs) {
    const okW = yield* writeAtomicFile({ path: outPath, data: input.rustCode });
    if (!okW)
      return yield* rustError("io", "Failed to write realized Rust file");
  }
  const sealed = sealRustRealizationAssurance({
    workspaceRoot: realRoot,
    artifact,
    receipt,
    ...(req.allowedExternalDeps === undefined
      ? {}
      : { allowedExternalDeps: req.allowedExternalDeps }),
  });
  if (Result.isFailure(sealed))
    return yield* rustError("verification", sealed.failure);
  if (input.writeOutputs && assurancePath !== undefined) {
    const okA = yield* writeAtomicFile({
      path: assurancePath,
      data: `${encJson(sealed.success)}\n`,
    });
    if (!okA) return yield* rustError("io", "Failed to write assurance.json");
  }
  return {
    _tag: "Verified",
    artifact,
    receipt,
    manifest: sealed.success,
    bindings,
    extractionDigest: outcome.extractionDigest,
    wasmChecked: outcome.wasmChecked,
    coverage,
  } satisfies RustVerificationAudit;
});

export const realizeNoStdRust = Effect.fn(
  "RealizationBackend.realizeNoStdRust"
)(function* (input: {
  readonly config: NoStdRustRealizationConfig;
  readonly request: RealizeRustRequest;
}) {
  const root = resolve(input.config.workspaceRoot);
  const val = validateRustRequest({ raw: input.request, root });
  if (Result.isFailure(val)) return yield* rustError("validation", val.failure);
  if (val.success.req.expectedSpecHash !== undefined) {
    const curSpec = computeNoStdRustSpecHash({
      workspaceRoot: root,
      ...(input.config.lakeDirectory === undefined
        ? {}
        : { lakeDirectory: input.config.lakeDirectory }),
      equivalenceProofPath: val.success.req.manifest.equivalenceProofPath,
    });
    if (
      Result.isFailure(curSpec) ||
      curSpec.success !== val.success.req.expectedSpecHash
    )
      return yield* rustError("spec-mismatch", "Expected specHash mismatch");
  }
  const rustCode = yield* emitArithRustFromLean({
    cfg: input.config,
    ops: val.success.req.manifest.ops,
  }).pipe(Effect.mapError((err) => rustError("verification", err.message)));
  const audit = yield* runPipeline({
    config: input.config,
    rawReq: input.request,
    rustCode,
    writeOutputs: true,
  });
  if (audit._tag === "Rejected")
    return yield* rustError("rejected", audit.reason);
  const {
    artifact,
    receipt,
    manifest,
    bindings,
    extractionDigest,
    wasmChecked,
    coverage,
  } = audit;
  return {
    artifact,
    receipt,
    manifest,
    bindings,
    extractionDigest,
    wasmChecked,
    coverage,
  } satisfies RustRealizationResult;
});

export const verifyRustSourceAgainstSpec = Effect.fn(
  "RealizationBackend.verifyRustSourceAgainstSpec"
)(function* (input: {
  readonly config: NoStdRustRealizationConfig;
  readonly request: RealizeRustRequest;
  readonly rustRelativePath: string;
}) {
  const root = resolve(input.config.workspaceRoot);
  const full = resolveInsideWorkspace({
    root,
    relPath: input.rustRelativePath,
  });
  if (full === undefined || !existsSync(full))
    return yield* rustError(
      "missing-source",
      "Target Rust file missing or outside workspace"
    );
  const code = yield* readUtf8File(full);
  return yield* runPipeline({
    config: input.config,
    rawReq: { ...input.request, relativePath: input.rustRelativePath },
    rustCode: code,
    writeOutputs: false,
  });
});

export { computeNoStdRustSpecHash, sealRustRealizationAssurance };
