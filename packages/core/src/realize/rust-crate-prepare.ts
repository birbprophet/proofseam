import * as A from "effect/Array";
import * as N from "effect/Number";
import * as Order from "effect/Order";
import * as R from "effect/Result";
import * as S from "effect/Schema";

import * as C from "../contract/index.ts";
import { byKey } from "./proc.ts";
import {
  collectAndValidateRustCrateDetailed as collect,
  RustCrateManifest,
  RustTargetFunction,
  type ValidatedLeanFile,
  type ValidatedRustCrate,
} from "./rust-crate-collect.ts";
import {
  DEFAULT_MAX_REPLAY_MS,
  encJ,
  type KernelVector,
  leadingLeanImports,
  type LeancheckerReplayReport,
  sha,
  topoLeanModuleOrder,
} from "./rust-crate-lean.ts";
import { linkableCrateToml } from "./rust-crate-toml.ts";
import {
  type CrateFunctionPath,
  crateFunctionPaths,
  type CrateScope,
  crateScopeFailureMessage as sMsg,
  resolveCrateScope,
} from "./rust-crate.ts";
import {
  analyzeCrateDeadCode as deadCode,
  classifyAuditIssue,
  codeDiag,
  type CrateDiagnostic as CD,
  type CrateDiagnosticCode as Code,
  schemaErrorDiagnostic,
  sortCrateDiagnostics as sortD,
} from "./rust-diagnostics.ts";
import { guardOps, type RustFunctionCoverage } from "./rust-guard.ts";
import {
  exceedsKernelSequence,
  LeanQualifiedIdent,
  MAX_KERNEL_SEQUENCE_LENGTH,
  renderAeneasLeanLiteral,
  renderAeneasLeanType,
  renderRustLiteral,
  renderRustType,
  RustFunctionSignature,
  validateRustFunctionSignature as valSig,
  validateTypedConformanceVector as valVec,
} from "./rust-ir.ts";
import type { ConcreteDisagreement } from "./rust-spec.ts";
import type { VerifiedToolchainProvenance } from "./rust-toolchain.ts";

export const TypedConformanceVectorInput = S.Struct({
  caseId: C.CaseId,
  fnName: RustTargetFunction,
  args: S.Array(S.Json),
  expected: S.Json,
});
export type TypedConformanceVectorInput =
  typeof TypedConformanceVectorInput.Type;
export const ConformanceVectorPolicy = S.Literals([
  "required",
  "kernel",
  "none",
]);
export type ConformanceVectorPolicy = typeof ConformanceVectorPolicy.Type;
export const CrateRustRealizationRequest = S.Struct({
  crateManifest: RustCrateManifest,
  signatures: S.Array(RustFunctionSignature),
  vectors: S.Array(TypedConformanceVectorInput),
  vectorPolicy: S.optionalKey(ConformanceVectorPolicy),
  aeneasModuleName: LeanQualifiedIdent,
  allowedAxioms: S.optionalKey(S.Array(C.KernelAxiom)),
  coveragePolicy: S.optionalKey(S.Literals(["strict", "disclose"])),
  checkWasm: S.optionalKey(S.Boolean),
  freshReplay: S.optionalKey(S.Boolean),
  maxReplayMs: S.optionalKey(
    S.Int.check(S.makeFilter(N.between({ minimum: 1_000, maximum: 600_000 })))
  ),
});
export type CrateRustRealizationRequest =
  typeof CrateRustRealizationRequest.Type;
export const CrateRealizationStage = S.Literals([
  "validate",
  "coverage",
  "toolchain",
  "charon",
  "aeneas",
  "lean-proof",
  "vectors",
  "wasm",
]);
export type CrateRealizationStage = typeof CrateRealizationStage.Type;

export type CrateRustRealizationOutcome =
  | {
      readonly _tag: "Verified";
      readonly crateSourceHash: C.Sha256Digest;
      readonly leanBundleHash: C.Sha256Digest;
      readonly extractionDigest: C.Sha256Digest;
      readonly crateSpecHash: C.Sha256Digest;
      readonly verifiedFunctions: ReadonlyArray<string>;
      readonly vectorsChecked: number;
      readonly vectorPolicy: ConformanceVectorPolicy;
      readonly vectorsDigest?: C.Sha256Digest;
      readonly coverage: RustFunctionCoverage;
      readonly wasmChecked: boolean;
      readonly kernelVersion: string;
      readonly leancheckerModules: ReadonlyArray<string>;
      readonly diagnostics: ReadonlyArray<CD>;
      readonly toolchainProvenance: VerifiedToolchainProvenance;
      readonly replayReport: LeancheckerReplayReport;
    }
  | {
      readonly _tag: "Rejected";
      readonly stage: CrateRealizationStage;
      readonly reason: string;
      readonly extractionDigest?: C.Sha256Digest;
      readonly concreteDisagreements: ReadonlyArray<ConcreteDisagreement>;
      readonly coverage?: RustFunctionCoverage;
      readonly diagnostics: ReadonlyArray<CD>;
      readonly replayReport?: LeancheckerReplayReport;
    };

type Rej = Extract<CrateRustRealizationOutcome, { _tag: "Rejected" }>;
type RejX = Partial<
  Pick<
    Rej,
    | "extractionDigest"
    | "concreteDisagreements"
    | "coverage"
    | "diagnostics"
    | "replayReport"
  >
>;
type Dx = {
  readonly path?: string | undefined;
  readonly symbol?: string | undefined;
  readonly fieldPath?: string | undefined;
  readonly context?: string | undefined;
  readonly category?: "schema";
};

const SC: Record<CrateRealizationStage, Code> = {
  validate: "CRATE_INVALID_REQUEST",
  coverage: "CRATE_UNCOVERED_FUNCTION",
  toolchain: "CRATE_TOOLCHAIN_UNAVAILABLE",
  charon: "CRATE_FORBIDDEN_RUST",
  aeneas: "CRATE_LEAN_BUNDLE_INVALID",
  "lean-proof": "CRATE_LEAN_BUNDLE_INVALID",
  vectors: "CRATE_VECTOR_DISAGREEMENT",
  wasm: "CRATE_WASM_CHECK_FAILED",
};

export const rejected = (i: {
  readonly stage: CrateRealizationStage;
  readonly reason: string;
  readonly extra?: RejX;
}): Rej => {
  const x = i.extra ?? {};
  const ds =
    x.diagnostics !== undefined && x.diagnostics.length > 0
      ? x.diagnostics
      : [codeDiag({ code: SC[i.stage], message: i.reason })];
  return {
    _tag: "Rejected",
    stage: i.stage,
    reason: i.reason,
    concreteDisagreements: x.concreteDisagreements ?? [],
    diagnostics: sortD(ds),
    ...(x.extractionDigest === undefined
      ? {}
      : { extractionDigest: x.extractionDigest }),
    ...(x.coverage === undefined ? {} : { coverage: x.coverage }),
    ...(x.replayReport === undefined ? {} : { replayReport: x.replayReport }),
  };
};

const rjD = (
  stage: CrateRealizationStage,
  code: Code,
  reason: string,
  dx?: Dx,
  ex?: RejX
) =>
  rejected({
    stage,
    reason,
    extra: {
      ...ex,
      diagnostics: [
        codeDiag({ code, message: reason, ...dx }),
        ...(ex?.diagnostics ?? []),
      ],
    },
  });

type CrateManifestPolicy = Partial<
  Pick<
    RustCrateManifest,
    "allowedNoStdDeps" | "allowedFeatures" | "allowedCrateTypes"
  >
>;
const policyFields = (p: CrateManifestPolicy) => {
  const [deps, features, types] = [
    A.sort(p.allowedNoStdDeps ?? [], byKey("name")),
    A.sort(p.allowedFeatures ?? [], Order.String),
    A.sort(p.allowedCrateTypes ?? [], Order.String),
  ];
  return {
    ...(deps.length === 0 ? {} : { allowedNoStdDeps: deps }),
    ...(features.length === 0 ? {} : { allowedFeatures: features }),
    ...(types.length === 0 ? {} : { allowedCrateTypes: types }),
  };
};

export const computeCrateSpecHash = (i: {
  readonly crateSourceHash: string;
  readonly leanBundleHash: string;
  readonly extractionDigest: string;
  readonly signatures: ReadonlyArray<RustFunctionSignature>;
  readonly vectors: ReadonlyArray<TypedConformanceVectorInput>;
  readonly aeneasModuleName: string;
  readonly allowedAxioms: ReadonlyArray<string>;
  readonly coveragePolicy: string;
  readonly stagedSourceHash?: string | undefined;
  readonly workspaceSubset?: boolean | undefined;
  readonly excludeCfgTest?: boolean | undefined;
  readonly policy?: CrateManifestPolicy | undefined;
  readonly vectorPolicy?: ConformanceVectorPolicy | undefined;
}): C.Sha256Digest =>
  sha({
    ...policyFields(i.policy ?? {}),
    aeneasModuleName: i.aeneasModuleName,
    allowedAxioms: A.sort([...i.allowedAxioms], Order.String),
    coveragePolicy: i.coveragePolicy,
    crateSourceHash: i.crateSourceHash,
    excludeCfgTest: i.excludeCfgTest ?? false,
    extractionDigest: i.extractionDigest,
    leanBundleHash: i.leanBundleHash,
    signatures: A.sort(i.signatures, byKey("rustPath")),
    stagedSourceHash: i.stagedSourceHash ?? i.crateSourceHash,
    ...(i.vectorPolicy === undefined || i.vectorPolicy === "required"
      ? {}
      : { vectorPolicy: i.vectorPolicy }),
    vectors: A.sort(i.vectors, byKey("caseId")),
    workspaceSubset: i.workspaceSubset ?? false,
  });

export const typedVectorsDigest = (
  vectors: ReadonlyArray<TypedConformanceVectorInput>
) =>
  C.checkedDifferentialVectorsDigest(
    A.map(vectors, (v) => ({
      caseId: v.caseId,
      inputJson: C.canonicalJson({ args: v.args, fnName: v.fnName }),
      expectedJson: C.canonicalJson(v.expected),
    }))
  );

type ValVec = {
  readonly input: TypedConformanceVectorInput;
  readonly renderedArgs: ReadonlyArray<string>;
  readonly renderedExpected: string;
  readonly kernel: KernelVector;
  readonly returnType: string;
  readonly fnName: string;
};
export interface PreparedCrateRealization {
  readonly req: CrateRustRealizationRequest;
  readonly freshReplay: boolean;
  readonly maxReplayMs: number;
  readonly allowedAxioms: ReadonlyArray<string>;
  readonly coveragePolicy: "strict" | "disclose";
  readonly sigs: ReadonlyArray<RustFunctionSignature>;
  readonly targets: ReadonlyArray<string>;
  readonly validatedVectors: ReadonlyArray<ValVec>;
  readonly vectorPolicy: ConformanceVectorPolicy;
  readonly vectorsDigest: C.Sha256Digest | undefined;
  readonly validated: ValidatedRustCrate;
  readonly scope: CrateScope;
  readonly deadCodeDiags: ReadonlyArray<CD>;
  readonly stagedText: (rel: string) => string;
  readonly stagedSourceHash: C.Sha256Digest;
  readonly coverage: RustFunctionCoverage;
  readonly targetPaths: ReadonlyArray<CrateFunctionPath>;
  readonly pathById: ReadonlyMap<string, CrateFunctionPath>;
  readonly leanFileByName: ReadonlyMap<string, ValidatedLeanFile>;
  readonly bundleDeps: ReadonlyMap<string, ReadonlyArray<string>>;
  readonly topo: {
    readonly order: ReadonlyArray<string>;
    readonly cycle: ReadonlyArray<string>;
  };
}

const DecReq = S.decodeUnknownResult(CrateRustRealizationRequest);

const checkVectorPolicy = (
  policy: ConformanceVectorPolicy,
  vectors: ReadonlyArray<TypedConformanceVectorInput>
): R.Result<C.Sha256Digest | undefined, Rej> => {
  const bad = (msg: string) =>
    R.fail(
      rjD("validate", "CRATE_INVALID_VECTOR", msg, {
        fieldPath: "vectors",
        context: `vectorPolicy=${policy}`,
      })
    );
  if (policy === "none")
    return vectors.length === 0
      ? R.succeed(undefined)
      : bad("vectorPolicy none forbids conformance vectors");
  const digest = typedVectorsDigest(vectors);
  if (R.isSuccess(digest)) return R.succeed(digest.success);
  return bad(
    digest.failure === "empty-vectors"
      ? "At least one conformance vector is required unless vectorPolicy is none"
      : "Duplicate conformance vector caseId"
  );
};

const validateVecs = (
  sigs: ReadonlyArray<RustFunctionSignature>,
  vecs: ReadonlyArray<TypedConformanceVectorInput>,
  policy: ConformanceVectorPolicy
): R.Result<ReadonlyArray<ValVec>, Rej> => {
  const byFn = new Map(A.map(sigs, (s) => [s.rustPath, s] as const));
  const out: Array<ValVec> = [];
  const bad = (v: TypedConformanceVectorInput, msg: string) =>
    R.fail(
      rjD("validate", "CRATE_INVALID_VECTOR", msg, {
        fieldPath: "vectors",
        symbol: v.fnName,
        context: v.caseId,
      })
    );
  for (const v of vecs) {
    const sig = byFn.get(v.fnName);
    if (!sig) return bad(v, `Unknown vector function: ${v.fnName}`);
    if (v.args.length !== sig.params.length)
      return bad(v, `${v.caseId}: arg count mismatch`);
    const obj: Record<string, S.Json> = {};
    for (let k = 0; k < sig.params.length; k += 1) {
      const p = sig.params[k];
      const arg = v.args[k];
      if (p && arg !== undefined) obj[p.name] = arg;
    }
    const vr = valVec({
      signature: sig,
      vector: {
        caseId: v.caseId,
        inputJson: encJ(obj),
        expectedJson: encJ(v.expected),
      },
    });
    if (R.isFailure(vr)) return bad(v, vr.failure);
    if (
      policy === "kernel" &&
      A.some([...v.args, v.expected], exceedsKernelSequence)
    )
      return bad(
        v,
        `${v.caseId}: vectorPolicy kernel supports at most ${String(MAX_KERNEL_SEQUENCE_LENGTH)} elements per sequence`
      );
    const pw = sig.pointerWidth ?? 32;
    const args: Array<string> = [];
    const leanArgs: Array<string> = [];
    for (let k = 0; k < sig.params.length; k += 1) {
      const p = sig.params[k];
      if (!p) return bad(v, `${v.caseId}: missing param`);
      const lit = { type: p.type, value: v.args[k], pointerWidth: pw };
      const rl = renderRustLiteral(lit);
      if (R.isFailure(rl)) return bad(v, `${v.caseId}: ${rl.failure}`);
      args.push(rl.success);
      const ll = renderAeneasLeanLiteral(lit);
      if (R.isFailure(ll)) return bad(v, `${v.caseId}: ${ll.failure}`);
      leanArgs.push(ll.success);
    }
    const expected = {
      type: sig.returnType,
      value: v.expected,
      pointerWidth: pw,
    };
    const re = renderRustLiteral(expected);
    if (R.isFailure(re)) return bad(v, `${v.caseId}: ${re.failure}`);
    const le = renderAeneasLeanLiteral(expected);
    if (R.isFailure(le)) return bad(v, `${v.caseId}: ${le.failure}`);
    out.push({
      input: v,
      renderedArgs: args,
      renderedExpected: re.success,
      kernel: {
        leanName: sig.leanName,
        renderedArgs: leanArgs,
        renderedExpected: le.success,
        returnType: renderAeneasLeanType(sig.returnType),
      },
      returnType: renderRustType(sig.returnType),
      fnName: v.fnName,
    });
  }
  return R.succeed(out);
};

export const prepareCrateRealization = (i: {
  readonly workspaceRoot: string;
  readonly request: unknown;
}): { readonly _tag: "Ok"; readonly data: PreparedCrateRealization } | Rej => {
  const dec = DecReq(i.request, { onExcessProperty: "error" });
  if (R.isFailure(dec)) {
    const info = schemaErrorDiagnostic({
      code: "CRATE_INVALID_REQUEST",
      prefix: "Invalid request",
      error: dec.failure,
    });
    return rejected({
      stage: "validate",
      reason: info.summary,
      extra: { diagnostics: [info.diagnostic] },
    });
  }
  const req = dec.success;
  const [freshReplay, maxReplayMs, coveragePolicy] = [
    req.freshReplay === true,
    req.maxReplayMs ?? DEFAULT_MAX_REPLAY_MS,
    req.coveragePolicy ?? "strict",
  ];
  const allowedAxioms = req.allowedAxioms ?? [
    "propext",
    "Classical.choice",
    "Quot.sound",
  ];
  const sigs = req.signatures;
  const targets = A.sort(req.crateManifest.targetFunctions, Order.String);
  const sigPaths = A.sort(
    A.map(sigs, (s) => s.rustPath),
    Order.String
  );
  const seen = new Set<string>();
  for (const s of sigs) {
    if (seen.has(s.rustPath))
      return rjD(
        "validate",
        "CRATE_DUPLICATE_ENTRY",
        `Duplicate signature: ${s.rustPath}`,
        { category: "schema", fieldPath: "signatures", symbol: s.rustPath }
      );
    seen.add(s.rustPath);
    const sv = valSig(s);
    if (R.isFailure(sv))
      return rjD("validate", "CRATE_INVALID_SIGNATURE", sv.failure, {
        fieldPath: "signatures",
        symbol: s.rustPath,
      });
  }
  if (
    sigPaths.length !== targets.length ||
    !A.every(sigPaths, (p, k) => p === targets[k])
  ) {
    const [ss, ts] = [new Set(sigPaths), new Set(targets)];
    const [miss, ext] = [
      A.filter(targets, (t) => !ss.has(t)),
      A.filter(sigPaths, (s) => !ts.has(s)),
    ];
    const ctx = A.join(
      [
        ...(miss.length > 0 ? [`missing=[${A.join(miss, ", ")}]`] : []),
        ...(ext.length > 0 ? [`extra=[${A.join(ext, ", ")}]`] : []),
      ],
      "; "
    );
    return rjD(
      "validate",
      "CRATE_SIGNATURE_TARGET_MISMATCH",
      "Signature/targetFunctions bijection mismatch",
      { fieldPath: "signatures", context: ctx }
    );
  }
  const vectorPolicy = req.vectorPolicy ?? "required";
  const vd = checkVectorPolicy(vectorPolicy, req.vectors);
  if (R.isFailure(vd)) return vd.failure;
  const vr = validateVecs(sigs, req.vectors, vectorPolicy);
  if (R.isFailure(vr)) return vr.failure;
  const cr = collect({
    workspaceRoot: i.workspaceRoot,
    manifest: req.crateManifest,
    aeneasModuleName: req.aeneasModuleName,
  });
  if (R.isFailure(cr))
    return rejected({
      stage: "validate",
      reason: cr.failure.legacyReason,
      extra: { diagnostics: [cr.failure.diagnostic] },
    });
  const v = cr.success;
  const dev = req.crateManifest.excludeCfgTest === true;
  const sc = resolveCrateScope({
    crateRoot: req.crateManifest.crateRoot,
    memberPaths: v.memberPaths,
    contents: v.contents,
    excludeCfgTest: dev,
    trim: true,
    workspaceToml:
      req.crateManifest.workspaceSubset === true
        ? v.contents.get("Cargo.toml")
        : undefined,
    strippedContents: v.strippedContents,
  });
  if (R.isFailure(sc)) {
    const msg = sMsg(sc.failure);
    return rejected({
      stage: "validate",
      reason: msg,
      extra: { diagnostics: [classifyAuditIssue(msg)] },
    });
  }
  const scope = sc.success;
  const dc = deadCode({ scope, targetFunctions: targets, excludeCfgTest: dev });
  const rsMap = new Map(A.map(scope.files, (f) => [f.path, f.code] as const));
  const stagedSource = (rel: string): string =>
    rel === "Cargo.toml" && scope.workspaceToml !== undefined
      ? scope.workspaceToml
      : (rsMap.get(rel) ?? v.contents.get(rel) ?? "");
  const stagedText = (rel: string): string =>
    /(?:^|\/)Cargo\.toml$/u.test(rel)
      ? linkableCrateToml(stagedSource(rel))
      : stagedSource(rel);
  const stagedSourceHash = C.sha256Digest(
    A.join(
      A.map(
        v.files,
        (f) =>
          `${f.relativePath}\0${C.sha256Digest(stagedText(f.relativePath))}\n`
      ),
      ""
    )
  );
  const coverage = guardOps.buildCoverage(
    coveragePolicy,
    scope.qualifiedFunctions,
    targets
  );
  if (coverage.missingProvenFunctions.length > 0) {
    const ds = A.map(coverage.missingProvenFunctions, (sym) =>
      codeDiag({
        code: "CRATE_MISSING_TARGET_FUNCTION",
        symbol: sym,
        fieldPath: "crateManifest.targetFunctions",
        message: `Target function "${sym}" was not found in crate scope`,
      })
    );
    return rejected({
      stage: "coverage",
      reason: `Missing target functions: ${A.join(coverage.missingProvenFunctions, ", ")}`,
      extra: { coverage, diagnostics: [...ds, ...dc] },
    });
  }
  if (coveragePolicy === "strict" && coverage.uncoveredFunctions.length > 0) {
    const ds = A.map(coverage.uncoveredFunctions, (sym) =>
      codeDiag({
        code: "CRATE_UNCOVERED_FUNCTION",
        symbol: sym,
        message: `Function "${sym}" is defined in crate scope without a bound theorem under strict coveragePolicy`,
      })
    );
    return rejected({
      stage: "coverage",
      reason: `Uncovered functions: ${A.join(coverage.uncoveredFunctions, ", ")}`,
      extra: { coverage, diagnostics: [...ds, ...dc] },
    });
  }
  const pr = crateFunctionPaths({
    scope,
    crateName: req.crateManifest.crateName,
    ids: targets,
  });
  if (R.isFailure(pr))
    return rjD(
      "validate",
      "CRATE_UNOWNED_TARGET_FUNCTION",
      pr.failure,
      undefined,
      { coverage, diagnostics: dc }
    );
  const targetPaths = pr.success;
  const bundleDeps = new Map(
    A.map(
      v.leanFiles,
      (lf) =>
        [
          lf.moduleName,
          leadingLeanImports(v.leanContents.get(lf.relativePath) ?? ""),
        ] as const
    )
  );
  const topo = topoLeanModuleOrder({
    names: A.map(v.leanFiles, (lf) => lf.moduleName),
    deps: bundleDeps,
  });
  if (topo.cycle.length > 0) {
    const ctx = A.join(topo.cycle, ", ");
    return rjD(
      "lean-proof",
      "CRATE_LEAN_DEPENDENCY_CYCLE",
      `Lean bundle dependency cycle: ${ctx}`,
      { context: ctx },
      { coverage, diagnostics: dc }
    );
  }
  return {
    _tag: "Ok",
    data: {
      req,
      freshReplay,
      maxReplayMs,
      allowedAxioms,
      coveragePolicy,
      sigs,
      targets,
      validatedVectors: vr.success,
      vectorPolicy,
      vectorsDigest: vd.success,
      validated: v,
      scope,
      deadCodeDiags: dc,
      stagedText,
      stagedSourceHash,
      coverage,
      targetPaths,
      pathById: new Map(A.map(targetPaths, (p) => [p.id, p] as const)),
      leanFileByName: new Map(
        A.map(v.leanFiles, (lf) => [lf.moduleName, lf] as const)
      ),
      bundleDeps,
      topo,
    },
  };
};
