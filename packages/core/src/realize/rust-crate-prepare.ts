import * as A from "effect/Array";
import * as Num from "effect/Number";
import * as Order from "effect/Order";
import * as R from "effect/Result";
import * as S from "effect/Schema";

import * as C from "../contract/index.ts";
import {
  collectAndValidateRustCrateDetailed,
  RustCrateManifest,
  RustTargetFunction,
  type ValidatedLeanFile,
  type ValidatedRustCrate,
} from "./rust-crate-collect.ts";
import {
  byS,
  DEFAULT_MAX_REPLAY_MS,
  encJ,
  leadingLeanImports,
  type LeancheckerReplayReport,
  sha,
  topoLeanModuleOrder,
} from "./rust-crate-lean.ts";
import {
  type CrateFunctionPath,
  crateFunctionPaths,
  type CrateScope,
  crateScopeFailureMessage,
  resolveCrateScope,
} from "./rust-crate.ts";
import {
  analyzeCrateDeadCode,
  classifyAuditIssue,
  type CrateDiagnostic,
  type CrateDiagnosticCategory,
  type CrateDiagnosticCode,
  makeCrateDiagnostic,
  schemaErrorDiagnostic,
  sortCrateDiagnostics,
} from "./rust-diagnostics.ts";
import type { RustFunctionCoverage } from "./rust-guard.ts";
import {
  LeanQualifiedIdent,
  renderRustLiteral,
  renderRustType,
  RustFunctionSignature,
  validateRustFunctionSignature,
  validateTypedConformanceVector,
} from "./rust-ir.ts";
import type { ConcreteDisagreement } from "./rust-spec.ts";
import type { ToolchainProvenance } from "./rust-toolchain.ts";

export const TypedConformanceVectorInput = S.Struct({
  caseId: C.CaseId,
  fnName: RustTargetFunction,
  args: S.Array(S.Json),
  expected: S.Json,
});
export type TypedConformanceVectorInput =
  typeof TypedConformanceVectorInput.Type;

export const CrateRustRealizationRequest = S.Struct({
  crateManifest: RustCrateManifest,
  signatures: S.Array(RustFunctionSignature),
  vectors: S.Array(TypedConformanceVectorInput),
  aeneasModuleName: LeanQualifiedIdent,
  allowedAxioms: S.optionalKey(S.Array(C.KernelAxiom)),
  coveragePolicy: S.optionalKey(S.Literals(["strict", "disclose"])),
  checkWasm: S.optionalKey(S.Boolean),
  freshReplay: S.optionalKey(S.Boolean),
  maxReplayMs: S.optionalKey(
    S.Int.check(S.makeFilter(Num.between({ minimum: 1_000, maximum: 600_000 })))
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

const DecReq = S.decodeUnknownResult(CrateRustRealizationRequest);

export type CrateRustRealizationOutcome =
  | {
      readonly _tag: "Verified";
      readonly crateSourceHash: C.Sha256Digest;
      readonly leanBundleHash: C.Sha256Digest;
      readonly extractionDigest: C.Sha256Digest;
      readonly crateSpecHash: C.Sha256Digest;
      readonly verifiedFunctions: ReadonlyArray<string>;
      readonly vectorsChecked: number;
      readonly coverage: RustFunctionCoverage;
      readonly wasmChecked: boolean;
      readonly kernelVersion: string;
      readonly leancheckerModules: ReadonlyArray<string>;
      readonly diagnostics: ReadonlyArray<CrateDiagnostic>;
      readonly toolchainProvenance: ToolchainProvenance;
      readonly replayReport: LeancheckerReplayReport;
    }
  | {
      readonly _tag: "Rejected";
      readonly stage: CrateRealizationStage;
      readonly reason: string;
      readonly extractionDigest?: C.Sha256Digest;
      readonly concreteDisagreements: ReadonlyArray<ConcreteDisagreement>;
      readonly coverage?: RustFunctionCoverage;
      readonly diagnostics: ReadonlyArray<CrateDiagnostic>;
      readonly replayReport?: LeancheckerReplayReport;
    };

const STAGE_DEFAULT_DIAG = {
  validate: ["CRATE_INVALID_REQUEST", "schema"],
  coverage: ["CRATE_UNCOVERED_FUNCTION", "coverage"],
  toolchain: ["CRATE_TOOLCHAIN_UNAVAILABLE", "toolchain"],
  charon: ["CRATE_FORBIDDEN_RUST", "source"],
  aeneas: ["CRATE_LEAN_BUNDLE_INVALID", "lean-bundle"],
  "lean-proof": ["CRATE_LEAN_BUNDLE_INVALID", "lean-bundle"],
  vectors: ["CRATE_VECTOR_DISAGREEMENT", "vectors"],
  wasm: ["CRATE_WASM_CHECK_FAILED", "wasm"],
} as const satisfies Record<
  CrateRealizationStage,
  readonly [CrateDiagnosticCode, CrateDiagnosticCategory]
>;

export const rejected = (i: {
  readonly stage: CrateRealizationStage;
  readonly reason: string;
  readonly extra?: Partial<
    Pick<
      Extract<CrateRustRealizationOutcome, { _tag: "Rejected" }>,
      | "extractionDigest"
      | "concreteDisagreements"
      | "coverage"
      | "diagnostics"
      | "replayReport"
    >
  >;
}): Extract<CrateRustRealizationOutcome, { _tag: "Rejected" }> => {
  const { stage, reason } = i;
  const extra = i.extra ?? {};
  const [defaultCode, defaultCategory] = STAGE_DEFAULT_DIAG[stage];
  const rawDiags =
    extra.diagnostics !== undefined && extra.diagnostics.length > 0
      ? extra.diagnostics
      : [
          makeCrateDiagnostic({
            code: defaultCode,
            severity: "error",
            category: defaultCategory,
            message: reason,
          }),
        ];
  return {
    _tag: "Rejected",
    stage,
    reason,
    concreteDisagreements: extra.concreteDisagreements ?? [],
    diagnostics: sortCrateDiagnostics(rawDiags),
    ...(extra.extractionDigest === undefined
      ? {}
      : { extractionDigest: extra.extractionDigest }),
    ...(extra.coverage === undefined ? {} : { coverage: extra.coverage }),
    ...(extra.replayReport === undefined
      ? {}
      : { replayReport: extra.replayReport }),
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
}): C.Sha256Digest =>
  sha({
    aeneasModuleName: i.aeneasModuleName,
    allowedAxioms: A.sort([...i.allowedAxioms], Order.String),
    coveragePolicy: i.coveragePolicy,
    crateSourceHash: i.crateSourceHash,
    excludeCfgTest: i.excludeCfgTest ?? false,
    extractionDigest: i.extractionDigest,
    leanBundleHash: i.leanBundleHash,
    signatures: A.sort(i.signatures, byS("rustPath")),
    stagedSourceHash: i.stagedSourceHash ?? i.crateSourceHash,
    vectors: A.sort(i.vectors, byS("caseId")),
    workspaceSubset: i.workspaceSubset ?? false,
  });

interface ValidatedCrateVector {
  readonly input: TypedConformanceVectorInput;
  readonly renderedArgs: ReadonlyArray<string>;
  readonly renderedExpected: string;
  readonly returnType: string;
  readonly fnName: string;
}

export interface PreparedCrateRealization {
  readonly req: CrateRustRealizationRequest;
  readonly freshReplay: boolean;
  readonly maxReplayMs: number;
  readonly allowedAxioms: ReadonlyArray<string>;
  readonly coveragePolicy: "strict" | "disclose";
  readonly sigs: ReadonlyArray<RustFunctionSignature>;
  readonly targets: ReadonlyArray<string>;
  readonly validatedVectors: ReadonlyArray<ValidatedCrateVector>;
  readonly validated: ValidatedRustCrate;
  readonly scope: CrateScope;
  readonly deadCodeDiags: ReadonlyArray<CrateDiagnostic>;
  readonly stagedText: (relativePath: string) => string;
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

export const prepareCrateRealization = (i: {
  readonly workspaceRoot: string;
  readonly request: unknown;
}):
  | { readonly _tag: "Ok"; readonly data: PreparedCrateRealization }
  | Extract<CrateRustRealizationOutcome, { _tag: "Rejected" }> => {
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
  const freshReplay = req.freshReplay === true;
  const maxReplayMs = req.maxReplayMs ?? DEFAULT_MAX_REPLAY_MS;
  const allowedAxioms = req.allowedAxioms ?? [
    "propext",
    "Classical.choice",
    "Quot.sound",
  ];
  const coveragePolicy = req.coveragePolicy ?? "strict";
  const sigs = req.signatures;
  const targets = A.sort(req.crateManifest.targetFunctions, Order.String);
  const sigPaths = A.sort(
    A.map(sigs, (s) => s.rustPath),
    Order.String
  );
  const seen = new Set<string>();
  for (const s of sigs) {
    if (seen.has(s.rustPath)) {
      const msg = `Duplicate signature: ${s.rustPath}`;
      return rejected({
        stage: "validate",
        reason: msg,
        extra: {
          diagnostics: [
            makeCrateDiagnostic({
              code: "CRATE_DUPLICATE_ENTRY",
              severity: "error",
              category: "schema",
              fieldPath: "signatures",
              symbol: s.rustPath,
              message: msg,
              hint: "Provide exactly one RustFunctionSignature per target function.",
            }),
          ],
        },
      });
    }
    seen.add(s.rustPath);
    const sv = validateRustFunctionSignature(s);
    if (R.isFailure(sv))
      return rejected({
        stage: "validate",
        reason: sv.failure,
        extra: {
          diagnostics: [
            makeCrateDiagnostic({
              code: "CRATE_INVALID_SIGNATURE",
              severity: "error",
              category: "schema",
              fieldPath: "signatures",
              symbol: s.rustPath,
              message: sv.failure,
              hint: "Fix parameter types, returnType, or preconditions for this function signature.",
            }),
          ],
        },
      });
  }
  if (
    sigPaths.length !== targets.length ||
    !A.every(sigPaths, (p, idx) => p === targets[idx])
  ) {
    const sigSet = new Set(sigPaths);
    const tgtSet = new Set(targets);
    const missingSigs = A.filter(targets, (t) => !sigSet.has(t));
    const extraSigs = A.filter(sigPaths, (s) => !tgtSet.has(s));
    const ctxParts: Array<string> = [];
    if (missingSigs.length > 0)
      ctxParts.push(`missing=[${A.join(missingSigs, ", ")}]`);
    if (extraSigs.length > 0)
      ctxParts.push(`extra=[${A.join(extraSigs, ", ")}]`);
    return rejected({
      stage: "validate",
      reason: "Signature/targetFunctions bijection mismatch",
      extra: {
        diagnostics: [
          makeCrateDiagnostic({
            code: "CRATE_SIGNATURE_TARGET_MISMATCH",
            severity: "error",
            category: "schema",
            fieldPath: "signatures",
            context: A.join(ctxParts, "; "),
            message: "Signature/targetFunctions bijection mismatch",
            hint: "Ensure signatures[].rustPath matches crateManifest.targetFunctions 1-to-1.",
          }),
        ],
      },
    });
  }
  const sigByFn = new Map(A.map(sigs, (s) => [s.rustPath, s] as const));
  const validatedVectors: Array<ValidatedCrateVector> = [];
  const rejectVector = (v: TypedConformanceVectorInput, message: string) =>
    rejected({
      stage: "validate",
      reason: message,
      extra: {
        diagnostics: [
          makeCrateDiagnostic({
            code: "CRATE_INVALID_VECTOR",
            severity: "error",
            category: "vectors",
            fieldPath: "vectors",
            symbol: v.fnName,
            context: v.caseId,
            message,
            hint: "Ensure vector args, expected value, and preconditions match the target RustFunctionSignature.",
          }),
        ],
      },
    });
  for (const v of req.vectors) {
    const sig = sigByFn.get(v.fnName);
    if (sig === undefined)
      return rejectVector(v, `Unknown vector function: ${v.fnName}`);
    if (v.args.length !== sig.params.length)
      return rejectVector(v, `${v.caseId}: arg count mismatch`);
    const inputObj: Record<string, unknown> = {};
    for (let idx = 0; idx < sig.params.length; idx += 1) {
      const p = sig.params[idx];
      if (p !== undefined) inputObj[p.name] = v.args[idx];
    }
    const vr = validateTypedConformanceVector({
      signature: sig,
      vector: {
        caseId: v.caseId,
        inputJson: encJ(inputObj),
        expectedJson: encJ(v.expected),
      },
    });
    if (R.isFailure(vr)) return rejectVector(v, vr.failure);
    const renderedArgs: Array<string> = [];
    for (let idx = 0; idx < sig.params.length; idx += 1) {
      const param = sig.params[idx];
      if (param === undefined)
        return rejectVector(v, `${v.caseId}: missing param`);
      const rl = renderRustLiteral({
        type: param.type,
        value: v.args[idx],
        pointerWidth: sig.pointerWidth ?? 32,
      });
      if (R.isFailure(rl)) return rejectVector(v, `${v.caseId}: ${rl.failure}`);
      renderedArgs.push(rl.success);
    }
    const re = renderRustLiteral({
      type: sig.returnType,
      value: v.expected,
      pointerWidth: sig.pointerWidth ?? 32,
    });
    if (R.isFailure(re)) return rejectVector(v, `${v.caseId}: ${re.failure}`);
    validatedVectors.push({
      input: v,
      renderedArgs,
      renderedExpected: re.success,
      returnType: renderRustType(sig.returnType),
      fnName: v.fnName,
    });
  }
  const crate = collectAndValidateRustCrateDetailed({
    workspaceRoot: i.workspaceRoot,
    manifest: req.crateManifest,
    aeneasModuleName: req.aeneasModuleName,
  });
  if (R.isFailure(crate))
    return rejected({
      stage: "validate",
      reason: crate.failure.legacyReason,
      extra: { diagnostics: [crate.failure.diagnostic] },
    });
  const validated = crate.success;
  const rootToml =
    req.crateManifest.workspaceSubset === true
      ? validated.contents.get("Cargo.toml")
      : undefined;
  const scoped = resolveCrateScope({
    crateRoot: req.crateManifest.crateRoot,
    memberPaths: validated.memberPaths,
    contents: validated.contents,
    excludeCfgTest: req.crateManifest.excludeCfgTest === true,
    trim: true,
    workspaceToml: rootToml,
    strippedContents: validated.strippedContents,
  });
  if (R.isFailure(scoped)) {
    const msg = crateScopeFailureMessage(scoped.failure);
    return rejected({
      stage: "validate",
      reason: msg,
      extra: { diagnostics: [classifyAuditIssue(msg)] },
    });
  }
  const scope = scoped.success;
  const deadCodeDiags = analyzeCrateDeadCode({
    scope,
    targetFunctions: targets,
    excludeCfgTest: req.crateManifest.excludeCfgTest === true,
  });
  const stagedWorkspaceToml = scope.workspaceToml;
  const extractionRs = new Map(
    A.map(scope.files, (f) => [f.path, f.code] as const)
  );
  const stagedText = (relativePath: string): string =>
    relativePath === "Cargo.toml" && stagedWorkspaceToml !== undefined
      ? stagedWorkspaceToml
      : (extractionRs.get(relativePath) ??
        validated.contents.get(relativePath) ??
        "");
  const stagedSourceHash = C.sha256Digest(
    A.join(
      A.map(
        validated.files,
        (f) =>
          `${f.relativePath}\0${C.sha256Digest(stagedText(f.relativePath))}\n`
      ),
      ""
    )
  );
  const defined = scope.qualifiedFunctions;
  const provenSet = new Set(targets);
  const definedSet = new Set(defined);
  const coverage: RustFunctionCoverage = Object.freeze({
    policy: coveragePolicy,
    definedFunctions: Object.freeze(defined),
    provenFunctions: Object.freeze(A.filter(defined, (n) => provenSet.has(n))),
    uncoveredFunctions: Object.freeze(
      A.filter(defined, (n) => !provenSet.has(n))
    ),
    missingProvenFunctions: Object.freeze(
      A.filter(targets, (n) => !definedSet.has(n))
    ),
  });
  if (coverage.missingProvenFunctions.length > 0)
    return rejected({
      stage: "coverage",
      reason: `Missing target functions: ${A.join(coverage.missingProvenFunctions, ", ")}`,
      extra: {
        coverage,
        diagnostics: [
          ...A.map(coverage.missingProvenFunctions, (sym) =>
            makeCrateDiagnostic({
              code: "CRATE_MISSING_TARGET_FUNCTION",
              severity: "error",
              category: "coverage",
              symbol: sym,
              fieldPath: "crateManifest.targetFunctions",
              message: `Target function "${sym}" was not found in crate scope`,
              hint: "Check the qualified module::function path (and owner crate prefix for path dependencies).",
            })
          ),
          ...deadCodeDiags,
        ],
      },
    });
  if (coveragePolicy === "strict" && coverage.uncoveredFunctions.length > 0)
    return rejected({
      stage: "coverage",
      reason: `Uncovered functions: ${A.join(coverage.uncoveredFunctions, ", ")}`,
      extra: {
        coverage,
        diagnostics: [
          ...A.map(coverage.uncoveredFunctions, (sym) =>
            makeCrateDiagnostic({
              code: "CRATE_UNCOVERED_FUNCTION",
              severity: "error",
              category: "coverage",
              symbol: sym,
              message: `Function "${sym}" is defined in crate scope without a bound theorem under strict coveragePolicy`,
              hint: "Add the function to targetFunctions with a proved theorem, or set coveragePolicy to disclose for partial coverage.",
            })
          ),
          ...deadCodeDiags,
        ],
      },
    });
  const pathsRes = crateFunctionPaths({
    scope,
    crateName: req.crateManifest.crateName,
    ids: targets,
  });
  if (R.isFailure(pathsRes))
    return rejected({
      stage: "validate",
      reason: pathsRes.failure,
      extra: {
        coverage,
        diagnostics: [
          makeCrateDiagnostic({
            code: "CRATE_UNOWNED_TARGET_FUNCTION",
            severity: "error",
            category: "coverage",
            message: pathsRes.failure,
            hint: "Ensure every target function belongs to the target crate or a retained workspace member.",
          }),
          ...deadCodeDiags,
        ],
      },
    });
  const targetPaths = pathsRes.success;
  const pathById = new Map(A.map(targetPaths, (p) => [p.id, p] as const));
  const leanFileByName = new Map(
    A.map(validated.leanFiles, (lf) => [lf.moduleName, lf] as const)
  );
  const bundleDeps = new Map(
    A.map(
      validated.leanFiles,
      (lf) =>
        [
          lf.moduleName,
          leadingLeanImports(validated.leanContents.get(lf.relativePath) ?? ""),
        ] as const
    )
  );
  const topo = topoLeanModuleOrder({
    names: A.map(validated.leanFiles, (lf) => lf.moduleName),
    deps: bundleDeps,
  });
  if (topo.cycle.length > 0)
    return rejected({
      stage: "lean-proof",
      reason: `Lean bundle dependency cycle: ${A.join(topo.cycle, ", ")}`,
      extra: {
        coverage,
        diagnostics: [
          makeCrateDiagnostic({
            code: "CRATE_LEAN_DEPENDENCY_CYCLE",
            severity: "error",
            category: "lean-bundle",
            context: A.join(topo.cycle, ", "),
            message: `Lean bundle dependency cycle: ${A.join(topo.cycle, ", ")}`,
            hint: "Break cyclic imports between Lean spec, helper, and proof modules.",
          }),
          ...deadCodeDiags,
        ],
      },
    });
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
      validatedVectors,
      validated,
      scope,
      deadCodeDiags,
      stagedText,
      stagedSourceHash,
      coverage,
      targetPaths,
      pathById,
      leanFileByName,
      bundleDeps,
      topo,
    },
  };
};
