import { existsSync, readFileSync, realpathSync } from "node:fs";
import { join, relative, resolve } from "node:path";

import * as C from "@proofseam/contract";
import * as Arr from "effect/Array";
import * as Order from "effect/Order";
import * as Result from "effect/Result";
import * as Schema from "effect/Schema";
import * as Str from "effect/String";

import {
  resolveInsideWorkspace,
  RUST_LEAN_TOOLCHAIN,
  type RustFunctionCoverage,
} from "./rust-guard.ts";
import { type ArithRustOp, formatSchemaIssueSummary } from "./rust-spec.ts";

export interface ProvenRecord {
  readonly workspaceRoot: string;
  readonly moduleName: string;
  readonly specHash: C.Sha256Digest;
  readonly kind: "no-std-rust";
  readonly relativePath: string;
  readonly artifactDigest: C.Sha256Digest;
  readonly extractionDigest: C.Sha256Digest;
  readonly vectorsDigest: C.Sha256Digest;
  readonly vectors: ReadonlyArray<C.ConformanceVector>;
  readonly ops: ReadonlyArray<ArithRustOp>;
  readonly specSources: ReadonlyArray<{
    readonly path: string;
    readonly digest: C.Sha256Digest;
  }>;
  readonly theorems: ReadonlyArray<{
    readonly op: ArithRustOp;
    readonly name: string;
    readonly digest: C.Sha256Digest;
  }>;
  readonly axioms: ReadonlyArray<C.KernelAxiom>;
  readonly allowedAxioms: ReadonlyArray<C.KernelAxiom>;
  readonly receiptDigest: C.Sha256Digest;
  readonly wasmChecked: true;
  readonly kernelVersion: string;
  readonly coverage: RustFunctionCoverage;
}

const provenReceipts = new WeakMap<C.VerificationReceipt, ProvenRecord>();
const provenArtifacts = new WeakMap<C.RealizedArtifact, ProvenRecord>();
const encJson = Schema.encodeSync(Schema.fromJsonString(Schema.Json));
const vecOrd = Order.mapInput(
  Order.String,
  (v: { readonly caseId: string }) => v.caseId
);
const hasDup = (xs: ReadonlyArray<string>) => new Set(xs).size !== xs.length;

export const registerProvenPair = (i: {
  readonly artifact: C.RealizedArtifact;
  readonly receipt: C.VerificationReceipt;
  readonly record: ProvenRecord;
}): void => {
  provenArtifacts.set(i.artifact, i.record);
  provenReceipts.set(i.receipt, i.record);
};

export const buildRustEvidence = (b: {
  readonly moduleName: string;
  readonly artifactDigest: C.Sha256Digest;
  readonly extractionDigest: C.Sha256Digest;
  readonly theoremDigest: C.Sha256Digest;
  readonly vectorsDigest: C.Sha256Digest;
  readonly specHash: C.Sha256Digest;
  readonly wasmChecked: boolean;
  readonly axioms: ReadonlyArray<C.KernelAxiom>;
}) => {
  const axioms = Arr.dedupe(Arr.sort(b.axioms, Order.String));
  const body = {
    schemaVersion: "rust-equiv-evidence/1" as const,
    moduleName: b.moduleName,
    kind: "no-std-rust" as const,
    artifactDigest: b.artifactDigest,
    extractionDigest: b.extractionDigest,
    theoremDigest: b.theoremDigest,
    vectorsDigest: b.vectorsDigest,
    specHash: b.specHash,
    toolchain: RUST_LEAN_TOOLCHAIN,
    wasmChecked: b.wasmChecked,
    axioms,
  };
  const evidenceDigest = C.sha256Digest(
    encJson([
      "proofseam:rust-equiv-evidence/1",
      body.schemaVersion,
      body.moduleName,
      body.kind,
      body.artifactDigest,
      body.extractionDigest,
      body.theoremDigest,
      body.vectorsDigest,
      body.specHash,
      body.toolchain,
      body.wasmChecked,
      body.axioms,
    ])
  );
  const raw = `proofseam:rust-equiv/1:${encJson({ ...body, evidenceDigest })}`;
  const parsed = C.parseRealizationEvidence(raw);
  if (Result.isFailure(parsed)) throw new Error("Internal evidence mismatch");
  return { raw, binding: parsed.success };
};

const SealRustInputSchema = Schema.Struct({
  workspaceRoot: C.WellFormedString,
  artifact: Schema.Unknown,
  receipt: Schema.Unknown,
  intent: Schema.optionalKey(Schema.Unknown),
  allowedExternalDeps: C.WellFormedString.pipe(
    Schema.Array,
    Schema.optionalKey
  ),
});

const vectorsEqual = (
  a: ReadonlyArray<C.ConformanceVector>,
  b: ReadonlyArray<C.ConformanceVector>
): boolean =>
  a.length === b.length &&
  Arr.every(
    Arr.zip(a, b),
    ([x, y]) =>
      x.caseId === y.caseId &&
      x.inputJson === y.inputJson &&
      x.expectedJson === y.expectedJson
  );

export const computeNoStdRustSpecHash = (i: {
  readonly workspaceRoot: string;
  readonly lakeDirectory?: string;
  readonly equivalenceProofPath: string;
}): Result.Result<C.Sha256Digest, string> => {
  const root = resolve(i.workspaceRoot);
  if (!existsSync(root)) return Result.fail("Workspace root missing");
  const realRoot = realpathSync(root);
  const arithPath = resolveInsideWorkspace({
    root: realRoot,
    relPath: join(i.lakeDirectory ?? "lean", "proofseam", "arith.lean"),
  });
  const proofPath = resolveInsideWorkspace({
    root: realRoot,
    relPath: i.equivalenceProofPath,
  });
  if (arithPath === undefined || !existsSync(arithPath))
    return Result.fail("Canonical lean/proofseam/arith.lean missing");
  if (proofPath === undefined || !existsSync(proofPath))
    return Result.fail("Missing or invalid equivalence proof path");
  const specSources = [
    {
      path: Str.replaceAll("\\", "/")(relative(realRoot, arithPath)),
      digest: C.sha256Digest(readFileSync(arithPath, "utf8")),
    },
    {
      path: Str.replaceAll("\\", "/")(relative(realRoot, proofPath)),
      digest: C.sha256Digest(readFileSync(proofPath, "utf8")),
    },
  ];
  return Result.succeed(
    C.sha256Digest(
      encJson(["proofseam:rust-spec/1", RUST_LEAN_TOOLCHAIN, specSources])
    )
  );
};

const MAX_COV_STMT = 512;
const sNames = (xs: ReadonlyArray<string>) =>
  Arr.dedupe(Arr.sort(xs, Order.String));
const boundCovStmt = (raw: string, c: RustFunctionCoverage): string => {
  if (raw.length <= MAX_COV_STMT) return raw;
  const h = C.sha256Digest(
    encJson([
      "proofseam:rust-coverage/1",
      c.policy,
      sNames(c.definedFunctions),
      sNames(c.provenFunctions),
      sNames(c.uncoveredFunctions),
      sNames(c.missingProvenFunctions),
    ])
  );
  const tail = `... [${h}]`;
  return `${Str.slice(0, MAX_COV_STMT - tail.length)(raw)}${tail}`;
};

export const buildRustAssumptionsEntries = (i: {
  readonly moduleName: string;
  readonly axioms: ReadonlyArray<C.KernelAxiom>;
  readonly receiptDigest: C.Sha256Digest;
  readonly coverage?: RustFunctionCoverage;
}): ReadonlyArray<C.AssumptionEntry> => {
  const base: ReadonlyArray<C.AssumptionEntry> =
    i.axioms.length > 0
      ? Arr.map(i.axioms, (ax) => ({
          id: `lean-axiom:${ax}`,
          kind: "axiom" as const,
          scope: i.moduleName,
          statement: `Standard Lean 4 kernel axiom ${ax}`,
          evidence: i.receiptDigest,
        }))
      : [
          {
            id: "lean-axioms:none",
            kind: "precondition" as const,
            scope: i.moduleName,
            statement: "Zero extra Lean 4 kernel axioms collected",
            evidence: i.receiptDigest,
          },
        ];
  const c = i.coverage;
  if (c === undefined) return base;
  const ok =
    c.uncoveredFunctions.length === 0 &&
    c.missingProvenFunctions.length === 0 &&
    c.provenFunctions.length > 0;
  const miss =
    c.missingProvenFunctions.length > 0
      ? `; missing=[${Arr.join(c.missingProvenFunctions, ", ")}]`
      : "";
  const raw = ok
    ? `All Rust functions in artifact are kernel-proven: ${Arr.join(c.provenFunctions, ", ")}`
    : `Explicitly disclosed partial Rust function coverage (policy=${c.policy}); proven=[${Arr.join(c.provenFunctions, ", ")}]; uncovered=[${Arr.join(c.uncoveredFunctions, ", ")}]${miss}`;
  return [
    ...base,
    {
      id: ok ? "rust-coverage:complete" : "rust-coverage:partial",
      kind: "precondition" as const,
      scope: i.moduleName,
      statement: boundCovStmt(raw, c),
      evidence: i.receiptDigest,
    },
  ];
};

export const sealRustRealizationAssurance = (input: {
  readonly workspaceRoot: string;
  readonly artifact: C.RealizedArtifact;
  readonly receipt: C.VerificationReceipt;
  readonly intent?: C.IntentLedger;
  readonly allowedExternalDeps?: ReadonlyArray<string>;
}): Result.Result<C.AssuranceManifest, string> => {
  const dec = Schema.decodeResult(SealRustInputSchema)(input, {
    onExcessProperty: "error",
  });
  if (Result.isFailure(dec)) {
    const detail = formatSchemaIssueSummary(dec.failure);
    return Result.fail(
      detail === ""
        ? "Invalid seal input or forbidden caller proof flag"
        : `Invalid seal input or forbidden caller proof flag: ${detail}`
    );
  }
  const [recA, recR] = [
    provenArtifacts.get(input.artifact),
    provenReceipts.get(input.receipt),
  ];
  if (recA === undefined || recA !== recR)
    return Result.fail("Unproven or caller-minted artifact/receipt rejected");
  if (
    input.artifact.moduleName !== recA.moduleName ||
    input.artifact.specHash !== recA.specHash ||
    input.artifact.kind !== recA.kind ||
    input.artifact.relativePath !== recA.relativePath ||
    input.artifact.contentHash !== recA.artifactDigest ||
    !vectorsEqual(Arr.sort(input.artifact.vectors, vecOrd), recA.vectors)
  )
    return Result.fail("Artifact fields mutated after verification");
  if (recA.ops.length === 0 || recA.theorems.length !== recA.ops.length)
    return Result.fail("Incomplete op theorem coverage at seal time");
  const thmOps = new Set(Arr.map(recA.theorems, (t) => t.op));
  if (!Arr.every(recA.ops, (op) => thmOps.has(op)))
    return Result.fail("Incomplete op theorem coverage at seal time");
  if (
    recA.coverage.missingProvenFunctions.length > 0 ||
    recA.coverage.provenFunctions.length !== recA.ops.length
  )
    return Result.fail("Missing expected proven Rust functions at seal time");
  if (
    recA.coverage.uncoveredFunctions.length > 0 &&
    recA.coverage.policy !== "disclose"
  )
    return Result.fail("Uncovered Rust functions rejected at seal time");
  if (
    input.allowedExternalDeps !== undefined &&
    hasDup(input.allowedExternalDeps)
  )
    return Result.fail("Duplicate allowedExternalDeps");
  const root = resolve(input.workspaceRoot);
  if (!existsSync(root) || realpathSync(root) !== recA.workspaceRoot)
    return Result.fail("Workspace root mismatch at seal time");
  const checkFile = (
    relPath: string,
    digest: C.Sha256Digest,
    label: string
  ) => {
    const p = resolveInsideWorkspace({ root: recA.workspaceRoot, relPath });
    if (p === undefined || !existsSync(p)) return `Missing ${label} ${relPath}`;
    return C.sha256Digest(readFileSync(p, "utf8")) === digest
      ? undefined
      : `Stale or mutated ${label} ${relPath}`;
  };
  const artErr = checkFile(
    recA.relativePath,
    recA.artifactDigest,
    "Rust artifact"
  );
  if (artErr !== undefined) return Result.fail(artErr);
  for (const src of recA.specSources) {
    const srcErr = checkFile(src.path, src.digest, "spec source");
    if (srcErr !== undefined) return Result.fail(srcErr);
  }
  const vecDigestRes = C.checkedDifferentialVectorsDigest(recA.vectors);
  if (
    Result.isFailure(vecDigestRes) ||
    vecDigestRes.success !== recA.vectorsDigest
  )
    return Result.fail("Differential vectors digest mismatch");
  const thmPins = Arr.map(recA.theorems, ({ name, digest }) => ({
    name,
    digest,
  }));
  const bound = C.checkReceiptEvidenceStructure({
    moduleName: recA.moduleName,
    kind: recA.kind,
    specHash: recA.specHash,
    backend: "lean4",
    toolchain: RUST_LEAN_TOOLCHAIN,
    artifactDigest: recA.artifactDigest,
    extractionDigest: recA.extractionDigest,
    vectorsDigest: recA.vectorsDigest,
    theorems: thmPins,
    receipt: input.receipt,
    expectedReceiptDigest: recA.receiptDigest,
    allowedAxioms: recA.allowedAxioms,
    maxTcbLoc: C.DEFAULT_DE_BRUIJN_BUDGET_LOC,
  });
  if (Result.isFailure(bound))
    return Result.fail(`Binding rejected: ${bound.failure}`);
  const axEntries = buildRustAssumptionsEntries({
    moduleName: recA.moduleName,
    axioms: recA.axioms,
    receiptDigest: recA.receiptDigest,
    coverage: recA.coverage,
  });
  const ledger = C.makeAssumptionsLedger({
    status: "verified",
    sealed: true,
    entries: axEntries,
  });
  const intentRes =
    input.intent !== undefined
      ? Schema.decodeResult(C.IntentLedger)(input.intent, {
          onExcessProperty: "error",
        })
      : C.makeIntentLedger([]);
  if (Result.isFailure(intentRes)) return Result.fail("Invalid intent ledger");
  if (Result.isFailure(ledger))
    return Result.fail("Invalid assumptions ledger");
  const manifest = C.makeAssuranceManifest({
    moduleName: recA.moduleName,
    specSources: recA.specSources,
    theorems: thmPins,
    receiptDigest: recA.receiptDigest,
    receipt: input.receipt,
    artifacts: [
      {
        path: recA.relativePath,
        role: "realized",
        digest: recA.artifactDigest,
      },
    ],
    toolchain: {
      toolchain: RUST_LEAN_TOOLCHAIN,
      backend: "lean4",
      kernelVersion: recA.kernelVersion,
    },
    allowedExternalDeps: input.allowedExternalDeps ?? [],
    assumptions: ledger.success,
    intent: intentRes.success,
    differentialVectors: Arr.map(recA.vectors, (v) => ({
      caseId: v.caseId,
      digest: C.conformanceVectorDigest(v),
    })),
  });
  return Result.isFailure(manifest) || manifest.success.status !== "verified"
    ? Result.fail("Failed to seal verified AssuranceManifest")
    : Result.succeed(manifest.success);
};
