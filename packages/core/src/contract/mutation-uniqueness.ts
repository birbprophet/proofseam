import * as Arr from "effect/Array";
import * as Order from "effect/Order";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { analyzeLeanTheoremClaim } from "./mutation-uniqueness/lean-proof.ts";
import {
  verifyOracleBinding,
  verifySeamObservation,
} from "./mutation-uniqueness/oracle.ts";
import {
  FORBIDDEN_KEYS,
  MAX_MUTATION_UNIQUENESS_DIAGNOSTICS,
  MAX_MUTATION_UNIQUENESS_FAULTS,
  MAX_MUTATION_UNIQUENESS_JSON_CHARS,
  MAX_MUTATION_UNIQUENESS_PROOFS,
  MAX_MUTATION_UNIQUENESS_SEAM_MUTATIONS,
  MAX_MUTATION_UNIQUENESS_SOURCE_CHARS,
  MAX_MUTATION_UNIQUENESS_SOURCES,
  MUTATION_UNIQUENESS_SCHEMA_VERSION,
  type MutationUniquenessFinding,
  MutationUniquenessInput,
  type MutationUniquenessSource,
  type MutationUniquenessVerdict,
  type MutationUniquenessViolationCode,
  sortedUnique,
  type VerifiedFaultRecord,
  type VerifiedProofRecord,
  type VerifiedSeamMutationRecord,
} from "./mutation-uniqueness/schema.ts";
import { decodeMutationUniquenessToml } from "./mutation-uniqueness/seam-toml.ts";
import { canonicalJson } from "./receipt.ts";
import { isPlainRecord, type SeamRec } from "./seam-value.ts";
import { parseStrictJson } from "./strict-json.ts";
import {
  digestOf,
  kit,
  type Sha256Digest,
  sha256Digest,
  strict,
} from "./text.ts";

export {
  analyzeLeanTheoremClaim,
  type LeanTheoremAnalysis,
  tokenizeLean,
} from "./mutation-uniqueness/lean-proof.ts";
export {
  isOracleTargetValidForKind,
  type OracleCheckOutcome,
  verifyOracleBinding,
  verifySeamObservation,
} from "./mutation-uniqueness/oracle.ts";
export {
  CheckLabel,
  ClassifiedProofScope,
  MAX_MUTATION_UNIQUENESS_DIAGNOSTICS,
  MAX_MUTATION_UNIQUENESS_FAULTS,
  MAX_MUTATION_UNIQUENESS_ID_LENGTH,
  MAX_MUTATION_UNIQUENESS_JSON_CHARS,
  MAX_MUTATION_UNIQUENESS_PATH_LENGTH,
  MAX_MUTATION_UNIQUENESS_PROOFS,
  MAX_MUTATION_UNIQUENESS_SEAM_MUTATIONS,
  MAX_MUTATION_UNIQUENESS_SOURCE_CHARS,
  MAX_MUTATION_UNIQUENESS_SOURCES,
  MAX_MUTATION_UNIQUENESS_SYMBOL_LENGTH,
  MUTATION_UNIQUENESS_SCHEMA_VERSION,
  MutationUniquenessFinding,
  MutationUniquenessInput,
  MutationUniquenessSource,
  MutationUniquenessTotals,
  MutationUniquenessVerdict,
  MutationUniquenessViolationCode,
  OneSidedSeamMutationEntry,
  OracleBinding,
  OracleKind,
  PlantedFaultEntry,
  ProofClaimEntry,
  ProofScopeKind,
  SeamMutationObservation,
  SeamSide,
  TheoremSymbol,
  UniquenessId,
  UniquenessRepoPath,
  VerifiedFaultRecord,
  VerifiedProofRecord,
  VerifiedSeamMutationRecord,
} from "./mutation-uniqueness/schema.ts";
export {
  decodeMutationUniquenessToml,
  decodeProofClaimEntriesUnknown,
  decodeSeamMutationEntriesUnknown,
  isTomlPath,
} from "./mutation-uniqueness/seam-toml.ts";

const collectForbiddenKeys = (
  value: unknown,
  out: Set<string>,
  depth = 0
): void => {
  if (depth > 64 || value === null || typeof value !== "object") return;
  if (Arr.isArray(value)) {
    for (const item of value) collectForbiddenKeys(item, out, depth + 1);
    return;
  }
  if (!isPlainRecord(value)) return;
  for (const key of Arr.sort(Rec.keys(value), Order.String)) {
    if (FORBIDDEN_KEYS.has(key)) out.add(key);
    collectForbiddenKeys(value[key], out, depth + 1);
  }
};

const canonicalizeKeys = (value: unknown, depth = 0): unknown => {
  if (depth > 64 || value === null || typeof value !== "object") return value;
  if (Arr.isArray(value))
    return Arr.map(value, (item) => canonicalizeKeys(item, depth + 1));
  if (!isPlainRecord(value)) return value;
  const out: SeamRec = {};
  for (const key of Arr.sort(Rec.keys(value), Order.String)) {
    Object.defineProperty(out, key, {
      value: canonicalizeKeys(value[key], depth + 1),
      enumerable: true,
      configurable: true,
      writable: true,
    });
  }
  return out;
};

const EMPTY_DIGEST = digestOf("mutation-uniqueness-empty/1", []);

export const refuseMutationUniquenessWithCode = (input: {
  readonly code: MutationUniquenessViolationCode;
  readonly message: string;
  readonly target?: string;
}): MutationUniquenessVerdict => {
  const violation: MutationUniquenessFinding = {
    code: input.code,
    target: input.target ?? "<input>",
    message: input.message,
  };
  const totals = {
    faults: 0,
    uniqueMutatedOutputs: 0,
    proofs: 0,
    universalProofs: 0,
    groundExampleLocks: 0,
    vacuousProofs: 0,
    seamMutations: 0,
    verifiedOracles: 0,
    violations: 1,
  };
  return {
    schemaVersion: MUTATION_UNIQUENESS_SCHEMA_VERSION,
    accepted: false,
    totals,
    faults: [],
    proofs: [],
    seamMutations: [],
    violations: [violation],
    inputDigest: EMPTY_DIGEST,
    sourcesDigest: EMPTY_DIGEST,
    verdictDigest: digestOf("mutation-uniqueness-verdict/1", [
      false,
      totals,
      [violation],
    ]),
  };
};

export const refuseMutationUniqueness = (
  message: string
): MutationUniquenessVerdict =>
  refuseMutationUniquenessWithCode({ code: "invalid-input", message });

export interface ExactFaultOutcome {
  readonly applied: boolean;
  readonly code?: MutationUniquenessViolationCode;
  readonly message?: string;
  readonly originalDigest: Sha256Digest;
  readonly mutatedDigest: Sha256Digest | null;
  readonly mutatedSource?: string;
  readonly matchCount: number;
}

export const applyExactFault = (input: {
  readonly source: string;
  readonly find: string;
  readonly replace: string;
  readonly occurrence?: number | undefined;
}): ExactFaultOutcome => {
  const { source, find, replace, occurrence } = input;
  const originalDigest = sha256Digest(source);
  if (find === replace || Str.trim(find) === Str.trim(replace)) {
    return {
      applied: false,
      code: "noop-fault",
      message:
        "Planted fault find and replace are identical or whitespace-equivalent",
      originalDigest,
      mutatedDigest: null,
      matchCount: 0,
    };
  }
  const offsets: Array<number> = [];
  let cursor = 0;
  while (cursor <= source.length - find.length) {
    const idx = source.indexOf(find, cursor);
    if (idx < 0) break;
    offsets.push(idx);
    cursor = idx + 1;
  }
  const matchCount = offsets.length;
  if (matchCount === 0) {
    return {
      applied: false,
      code: "target-missing",
      message: `Target substring not found (${String(find.length)} chars)`,
      originalDigest,
      mutatedDigest: null,
      matchCount: 0,
    };
  }
  let chosenIdx: number | undefined;
  if (occurrence === undefined) {
    if (matchCount > 1) {
      return {
        applied: false,
        code: "ambiguous-target",
        message: `Target substring matched ${String(matchCount)} times; specify occurrence index`,
        originalDigest,
        mutatedDigest: null,
        matchCount,
      };
    }
    chosenIdx = offsets[0];
  } else {
    if (occurrence < 0 || occurrence >= matchCount) {
      return {
        applied: false,
        code: "occurrence-out-of-range",
        message: `Occurrence ${String(occurrence)} out of range (found ${String(matchCount)})`,
        originalDigest,
        mutatedDigest: null,
        matchCount,
      };
    }
    chosenIdx = offsets[occurrence];
  }
  if (chosenIdx === undefined) {
    return {
      applied: false,
      code: "target-missing",
      message: "Target occurrence could not be resolved",
      originalDigest,
      mutatedDigest: null,
      matchCount,
    };
  }
  const mutated =
    Str.slice(0, chosenIdx)(source) +
    replace +
    Str.slice(chosenIdx + find.length)(source);
  const mutatedDigest = sha256Digest(mutated);
  if (mutatedDigest === originalDigest || mutated === source) {
    return {
      applied: false,
      code: "noop-fault",
      message:
        "Planted fault produced output byte-identical to original source",
      originalDigest,
      mutatedDigest: null,
      matchCount,
    };
  }
  return {
    applied: true,
    originalDigest,
    mutatedDigest,
    mutatedSource: mutated,
    matchCount,
  };
};

export const mutationUniquenessSourcePaths = (
  input: MutationUniquenessInput
): ReadonlyArray<string> => {
  const paths = new Set<string>();
  for (const f of input.faults ?? []) paths.add(f.file);
  for (const p of input.proofs ?? []) {
    paths.add(p.file);
  }
  for (const sm of input.seamMutations ?? []) {
    paths.add(sm.file);
    paths.add(sm.oracle.target);
  }
  return sortedUnique(paths);
};

const sortFindings = (
  findings: ReadonlyArray<MutationUniquenessFinding>
): ReadonlyArray<MutationUniquenessFinding> =>
  kit
    .sortBy(findings, (f) => `${f.code}\0${f.target}\0${f.message}`)
    .slice(0, MAX_MUTATION_UNIQUENESS_DIAGNOSTICS);

const canonicalInputDigest = (input: MutationUniquenessInput): Sha256Digest =>
  digestOf("mutation-uniqueness-input/1", [
    input.requireUniversal === true,
    kit.sortBy(input.faults ?? [], (f) => f.id),
    kit.sortBy(input.proofs ?? [], (p) => p.id),
    kit.sortBy(input.seamMutations ?? [], (sm) => sm.id),
  ]);

const canonicalSourcesDigest = (
  sources: ReadonlyArray<MutationUniquenessSource>
): Sha256Digest =>
  digestOf(
    "mutation-uniqueness-sources/1",
    Arr.map(
      kit.sortBy(sources, (s) => s.path),
      (s) => [s.path, s.content === null ? null : sha256Digest(s.content)]
    )
  );

const checkCaps = (
  input: MutationUniquenessInput,
  sources: ReadonlyArray<MutationUniquenessSource>
): MutationUniquenessVerdict | undefined => {
  if ((input.faults?.length ?? 0) > MAX_MUTATION_UNIQUENESS_FAULTS) {
    return refuseMutationUniquenessWithCode({
      code: "oversized-input",
      message: `Faults count exceeds limit ${String(MAX_MUTATION_UNIQUENESS_FAULTS)}`,
    });
  }
  if ((input.proofs?.length ?? 0) > MAX_MUTATION_UNIQUENESS_PROOFS) {
    return refuseMutationUniquenessWithCode({
      code: "oversized-input",
      message: `Proofs count exceeds limit ${String(MAX_MUTATION_UNIQUENESS_PROOFS)}`,
    });
  }
  if (
    (input.seamMutations?.length ?? 0) > MAX_MUTATION_UNIQUENESS_SEAM_MUTATIONS
  ) {
    return refuseMutationUniquenessWithCode({
      code: "oversized-input",
      message: `Seam mutations count exceeds limit ${String(MAX_MUTATION_UNIQUENESS_SEAM_MUTATIONS)}`,
    });
  }
  if (sources.length > MAX_MUTATION_UNIQUENESS_SOURCES) {
    return refuseMutationUniquenessWithCode({
      code: "oversized-input",
      message: `Sources count exceeds limit ${String(MAX_MUTATION_UNIQUENESS_SOURCES)}`,
    });
  }
  for (const s of sources) {
    if (
      s.content !== null &&
      s.content.length > MAX_MUTATION_UNIQUENESS_SOURCE_CHARS
    ) {
      return refuseMutationUniquenessWithCode({
        code: "oversized-input",
        target: s.path,
        message: `Source ${s.path} exceeds limit ${String(MAX_MUTATION_UNIQUENESS_SOURCE_CHARS)} chars`,
      });
    }
  }
  return undefined;
};

const evaluateDecoded = (
  input: MutationUniquenessInput,
  sources: ReadonlyArray<MutationUniquenessSource>
): MutationUniquenessVerdict => {
  const capErr = checkCaps(input, sources);
  if (capErr !== undefined) return capErr;

  const violations: Array<MutationUniquenessFinding> = [];
  const faultRecords: Array<VerifiedFaultRecord> = [];
  const proofRecords: Array<VerifiedProofRecord> = [];
  const seamRecords: Array<VerifiedSeamMutationRecord> = [];

  const faults = input.faults ?? [];
  const proofs = input.proofs ?? [];
  const seamMutations = input.seamMutations ?? [];

  if (
    faults.length === 0 &&
    proofs.length === 0 &&
    seamMutations.length === 0
  ) {
    violations.push({
      code: "empty-input",
      target: "<input>",
      message:
        "At least one planted fault, proof claim, or seam mutation must be declared",
    });
  }

  const sourceMap = new Map<string, string | null>();
  const dupSources = new Set<string>();
  for (const s of kit.sortBy(sources, (item) => item.path)) {
    if (sourceMap.has(s.path)) {
      dupSources.add(s.path);
    } else {
      sourceMap.set(s.path, s.content);
    }
  }
  for (const dup of sortedUnique(dupSources)) {
    violations.push({
      code: "duplicate-source-path",
      target: dup,
      message: `Duplicate source entry for ${dup}`,
    });
  }

  const seenSpecs = new Map<string, string>();
  const seenOutputs = new Map<string, string>();

  const registerAppliedFault = (args: {
    readonly id: string;
    readonly file: string;
    readonly find: string;
    readonly replace: string;
    readonly occurrence?: number | undefined;
    readonly sourceKind: "fault" | "seam-mutation";
    readonly side?: "reference" | "candidate";
    readonly seam?: string;
  }): VerifiedFaultRecord => {
    const specKey = canonicalJson([
      args.file,
      args.find,
      args.replace,
      args.occurrence ?? null,
    ]);
    const prevSpec = seenSpecs.get(specKey);
    if (prevSpec !== undefined) {
      violations.push({
        code: "duplicate-fault-spec",
        target: args.id,
        message: `Fault ${args.id} duplicates spec of ${prevSpec} on ${args.file}`,
      });
    } else {
      seenSpecs.set(specKey, args.id);
    }

    const content = dupSources.has(args.file)
      ? undefined
      : sourceMap.get(args.file);
    if (content === undefined || content === null) {
      violations.push({
        code: "source-missing",
        target: args.id,
        message: `Source file missing or unreadable for ${args.id}: ${args.file}`,
      });
      return {
        id: args.id,
        file: args.file,
        sourceKind: args.sourceKind,
        ...(args.side === undefined ? {} : { side: args.side }),
        ...(args.seam === undefined ? {} : { seam: args.seam }),
        applied: false,
        originalDigest: null,
        mutatedDigest: null,
        matchCount: 0,
      };
    }

    const res = applyExactFault({
      source: content,
      find: args.find,
      replace: args.replace,
      occurrence: args.occurrence,
    });
    if (!res.applied || res.mutatedDigest === null) {
      violations.push({
        code: res.code ?? "invalid-input",
        target: args.id,
        message: `Fault ${args.id} (${args.file}): ${res.message ?? "failed to apply"}`,
      });
      return {
        id: args.id,
        file: args.file,
        sourceKind: args.sourceKind,
        ...(args.side === undefined ? {} : { side: args.side }),
        ...(args.seam === undefined ? {} : { seam: args.seam }),
        applied: false,
        originalDigest: res.originalDigest,
        mutatedDigest: null,
        matchCount: res.matchCount,
      };
    }

    const outKey = `${args.file}\0${res.mutatedDigest}`;
    const prevOut = seenOutputs.get(outKey);
    if (prevOut !== undefined) {
      violations.push({
        code: "duplicate-mutated-output",
        target: args.id,
        message: `Fault ${args.id} produces byte-identical mutated output to ${prevOut} on ${args.file} (${res.mutatedDigest})`,
      });
    } else {
      seenOutputs.set(outKey, args.id);
    }

    return {
      id: args.id,
      file: args.file,
      sourceKind: args.sourceKind,
      ...(args.side === undefined ? {} : { side: args.side }),
      ...(args.seam === undefined ? {} : { seam: args.seam }),
      applied: true,
      originalDigest: res.originalDigest,
      mutatedDigest: res.mutatedDigest,
      matchCount: res.matchCount,
    };
  };

  const dupFaultIds = new Set<string>();
  const seenFaultIds = new Set<string>();
  for (const f of faults) {
    if (seenFaultIds.has(f.id)) dupFaultIds.add(f.id);
    seenFaultIds.add(f.id);
  }
  for (const dup of sortedUnique(dupFaultIds)) {
    violations.push({
      code: "duplicate-fault-id",
      target: dup,
      message: `Duplicate planted fault id: ${dup}`,
    });
  }
  for (const f of kit.sortBy(faults, (item) => item.id)) {
    if (dupFaultIds.has(f.id)) continue;
    faultRecords.push(
      registerAppliedFault({
        id: f.id,
        file: f.file,
        find: f.find,
        replace: f.replace,
        occurrence: f.occurrence,
        sourceKind: "fault",
      })
    );
  }

  const dupProofIds = new Set<string>();
  const seenProofIds = new Set<string>();
  for (const p of proofs) {
    if (seenProofIds.has(p.id)) dupProofIds.add(p.id);
    seenProofIds.add(p.id);
  }
  for (const dup of sortedUnique(dupProofIds)) {
    violations.push({
      code: "duplicate-proof-id",
      target: dup,
      message: `Duplicate proof claim id: ${dup}`,
    });
  }
  for (const p of kit.sortBy(proofs, (item) => item.id)) {
    if (dupProofIds.has(p.id)) continue;
    const rawSrc = dupSources.has(p.file)
      ? null
      : (sourceMap.get(p.file) ?? null);
    const analysis = analyzeLeanTheoremClaim({
      theorem: p.theorem,
      source: rawSrc,
      statement: p.statement,
      proofBody: p.proofBody,
    });
    if (analysis.status === "missing") {
      violations.push({
        code: "theorem-missing",
        target: p.id,
        message:
          analysis.reason ?? `Theorem ${p.theorem} not found in ${p.file}`,
      });
    } else if (analysis.status === "mismatch") {
      violations.push({
        code: "theorem-mismatch",
        target: p.id,
        message:
          analysis.reason ??
          `Inline claim for ${p.theorem} does not match ${p.file}`,
      });
    } else if (analysis.status === "unparseable") {
      violations.push({
        code: "unparseable-theorem",
        target: p.id,
        message: analysis.reason ?? `Theorem ${p.theorem} could not be parsed`,
      });
    } else if (analysis.scope === "vacuous") {
      violations.push({
        code: "vacuous-proof",
        target: p.id,
        message: analysis.reason ?? `Theorem ${p.theorem} is vacuous`,
      });
    } else if (
      p.claimedScope === "universal" &&
      analysis.scope === "ground-example"
    ) {
      violations.push({
        code: "ground-example-masquerading-as-universal",
        target: p.id,
        message: `Theorem ${p.theorem} claims universal scope but locks only ground examples`,
      });
    } else if (
      input.requireUniversal === true &&
      analysis.scope === "ground-example"
    ) {
      violations.push({
        code: "ground-example-disallowed",
        target: p.id,
        message: `Theorem ${p.theorem} is a ground-example lock while requireUniversal is enabled`,
      });
    }
    proofRecords.push({
      id: p.id,
      file: p.file,
      theorem: p.theorem,
      claimedScope: p.claimedScope,
      classifiedScope: analysis.scope,
      universalBinders: analysis.universalBinders,
      unusedBinders: analysis.unusedBinders,
      digest: analysis.digest,
    });
  }

  const dupSeamIds = new Set<string>();
  const seenSeamIds = new Set<string>();
  for (const sm of seamMutations) {
    if (seenSeamIds.has(sm.id)) dupSeamIds.add(sm.id);
    seenSeamIds.add(sm.id);
  }
  for (const dup of sortedUnique(dupSeamIds)) {
    violations.push({
      code: "duplicate-seam-mutation-id",
      target: dup,
      message: `Duplicate seam mutation id: ${dup}`,
    });
  }

  const seamEditSides = new Map<
    string,
    { readonly id: string; readonly side: "reference" | "candidate" }
  >();

  for (const sm of kit.sortBy(seamMutations, (item) => item.id)) {
    if (dupSeamIds.has(sm.id)) continue;

    if (
      sm.referenceFile !== undefined &&
      sm.candidateFile !== undefined &&
      sm.referenceFile === sm.candidateFile
    ) {
      violations.push({
        code: "two-sided-mutation",
        target: sm.id,
        message: `Seam mutation ${sm.id} shares file ${sm.referenceFile} across both reference and candidate sides`,
      });
    }
    if (
      sm.side === "reference" &&
      sm.referenceFile !== undefined &&
      sm.file !== sm.referenceFile
    ) {
      violations.push({
        code: "two-sided-mutation",
        target: sm.id,
        message: `Reference-side seam mutation ${sm.id} targets ${sm.file} instead of referenceFile ${sm.referenceFile}`,
      });
    }
    if (
      sm.side === "candidate" &&
      sm.candidateFile !== undefined &&
      sm.file !== sm.candidateFile
    ) {
      violations.push({
        code: "two-sided-mutation",
        target: sm.id,
        message: `Candidate-side seam mutation ${sm.id} targets ${sm.file} instead of candidateFile ${sm.candidateFile}`,
      });
    }
    if (
      (sm.side === "reference" &&
        sm.candidateFile !== undefined &&
        sm.file === sm.candidateFile) ||
      (sm.side === "candidate" &&
        sm.referenceFile !== undefined &&
        sm.file === sm.referenceFile)
    ) {
      violations.push({
        code: "two-sided-mutation",
        target: sm.id,
        message: `Seam mutation ${sm.id} targets opposite side's file ${sm.file}`,
      });
    }

    const editKey = canonicalJson([sm.seam, sm.find, sm.replace]);
    const prevSide = seamEditSides.get(editKey);
    if (prevSide !== undefined && prevSide.side !== sm.side) {
      violations.push({
        code: "two-sided-mutation",
        target: sm.id,
        message: `Seam mutation ${sm.id} mirrors edit of ${prevSide.id} on the opposite side of seam ${sm.seam}`,
      });
    } else if (prevSide === undefined) {
      seamEditSides.set(editKey, { id: sm.id, side: sm.side });
    }

    const appliedRec = registerAppliedFault({
      id: sm.id,
      file: sm.file,
      find: sm.find,
      replace: sm.replace,
      occurrence: sm.occurrence,
      sourceKind: "seam-mutation",
      side: sm.side,
      seam: sm.seam,
    });
    faultRecords.push(appliedRec);

    const oracleSource = dupSources.has(sm.oracle.target)
      ? null
      : (sourceMap.get(sm.oracle.target) ?? null);
    const oracleCheck = verifyOracleBinding({
      oracle: sm.oracle,
      oracleSource,
    });
    if (!oracleCheck.ok) {
      violations.push({
        code: oracleCheck.code ?? "invalid-oracle-binding",
        target: sm.id,
        message: oracleCheck.message ?? `Invalid oracle binding for ${sm.id}`,
      });
    }

    const obsRes = verifySeamObservation({
      id: sm.id,
      oracle: sm.oracle,
      observation: sm.observation,
    });
    let killed: boolean | null;
    if (!obsRes.ok) {
      violations.push({
        code: obsRes.code ?? "mutant-survived",
        target: sm.id,
        message:
          obsRes.message ?? `Seam mutation ${sm.id} failed observation check`,
      });
      killed = sm.observation === undefined ? null : false;
    } else {
      killed = true;
    }

    seamRecords.push({
      id: sm.id,
      seam: sm.seam,
      side: sm.side,
      file: sm.file,
      oracleKind: sm.oracle.kind,
      oracleTarget: sm.oracle.target,
      oracleCheck: sm.oracle.check,
      applied: appliedRec.applied,
      mutatedDigest: appliedRec.mutatedDigest,
      oracleVerified: oracleCheck.ok && obsRes.ok,
      killed,
    });
  }

  const finalViolations = sortFindings(violations);
  const universalProofs = Arr.filter(
    proofRecords,
    (p) => p.classifiedScope === "universal"
  ).length;
  const groundExampleLocks = Arr.filter(
    proofRecords,
    (p) => p.classifiedScope === "ground-example"
  ).length;
  const vacuousProofs = Arr.filter(
    proofRecords,
    (p) => p.classifiedScope === "vacuous"
  ).length;
  const verifiedOracles = Arr.filter(
    seamRecords,
    (s) => s.oracleVerified
  ).length;

  const totals = {
    faults: faultRecords.length,
    uniqueMutatedOutputs: seenOutputs.size,
    proofs: proofRecords.length,
    universalProofs,
    groundExampleLocks,
    vacuousProofs,
    seamMutations: seamRecords.length,
    verifiedOracles,
    violations: finalViolations.length,
  };
  const accepted = finalViolations.length === 0;
  const inputDigest = canonicalInputDigest(input);
  const sourcesDigest = canonicalSourcesDigest(sources);

  return {
    schemaVersion: MUTATION_UNIQUENESS_SCHEMA_VERSION,
    accepted,
    totals,
    faults: faultRecords,
    proofs: proofRecords,
    seamMutations: seamRecords,
    violations: finalViolations,
    inputDigest,
    sourcesDigest,
    verdictDigest: digestOf("mutation-uniqueness-verdict/1", [
      accepted,
      totals,
      inputDigest,
      sourcesDigest,
      finalViolations,
    ]),
  };
};

const decodeUnknownInput = S.decodeUnknownResult(MutationUniquenessInput);

const decodeChecked = (
  raw: unknown,
  label: string
): Result.Result<MutationUniquenessInput, MutationUniquenessVerdict> => {
  const found = new Set<string>();
  collectForbiddenKeys(raw, found, 0);
  if (found.size > 0) {
    return Result.fail(
      refuseMutationUniquenessWithCode({
        code: "prototype-pollution",
        message: `Disallowed prototype key(s) in ${label}: ${Arr.join(sortedUnique(found), ", ")}`,
      })
    );
  }
  const decoded = decodeUnknownInput(canonicalizeKeys(raw), strict);
  return Result.isFailure(decoded)
    ? Result.fail(
        refuseMutationUniqueness(
          label === "input JSON"
            ? `Invalid mutation-uniqueness input: ${decoded.failure.message}`
            : decoded.failure.message
        )
      )
    : Result.succeed(decoded.success);
};

export const decodeMutationUniquenessInputJson = (
  raw: string
): Result.Result<MutationUniquenessInput, string> => {
  if (raw.length > MAX_MUTATION_UNIQUENESS_JSON_CHARS) {
    return Result.fail(
      `mutation-uniqueness input exceeds ${String(MAX_MUTATION_UNIQUENESS_JSON_CHARS)} characters`
    );
  }
  const parsed = parseStrictJson(raw);
  if (Result.isFailure(parsed)) return Result.fail(parsed.failure.message);
  const found = new Set<string>();
  collectForbiddenKeys(parsed.success, found, 0);
  if (found.size > 0) {
    return Result.fail(
      `Disallowed prototype key(s) in input JSON: ${Arr.join(sortedUnique(found), ", ")}`
    );
  }
  const decoded = decodeUnknownInput(canonicalizeKeys(parsed.success), strict);
  return Result.isFailure(decoded)
    ? Result.fail(
        `Invalid mutation-uniqueness input: ${decoded.failure.message}`
      )
    : Result.succeed(decoded.success);
};

export const evaluateMutationUniqueness = (
  raw: MutationUniquenessInput
): MutationUniquenessVerdict => {
  const checked = decodeChecked(raw, "input");
  return Result.isFailure(checked)
    ? checked.failure
    : evaluateDecoded(checked.success, checked.success.sources ?? []);
};

export const evaluateMutationUniquenessWithSources = (input: {
  readonly input: MutationUniquenessInput;
  readonly sources: ReadonlyArray<MutationUniquenessSource>;
}): MutationUniquenessVerdict => {
  const checked = decodeChecked(input.input, "input");
  return Result.isFailure(checked)
    ? checked.failure
    : evaluateDecoded(checked.success, input.sources);
};

export const evaluateMutationUniquenessJson = (
  raw: string
): MutationUniquenessVerdict => {
  if (raw.length > MAX_MUTATION_UNIQUENESS_JSON_CHARS) {
    return refuseMutationUniquenessWithCode({
      code: "oversized-input",
      message: `mutation-uniqueness input exceeds ${String(MAX_MUTATION_UNIQUENESS_JSON_CHARS)} characters`,
    });
  }
  const parsed = parseStrictJson(raw);
  if (Result.isFailure(parsed))
    return refuseMutationUniqueness(parsed.failure.message);
  const checked = decodeChecked(parsed.success, "input JSON");
  return Result.isFailure(checked)
    ? checked.failure
    : evaluateDecoded(checked.success, checked.success.sources ?? []);
};

export const evaluateMutationUniquenessTomlWithSources = (input: {
  readonly toml: string;
  readonly sources: ReadonlyArray<MutationUniquenessSource>;
  readonly requireUniversal?: boolean;
}): MutationUniquenessVerdict => {
  const decoded = decodeMutationUniquenessToml(input.toml);
  if (Result.isFailure(decoded)) {
    return refuseMutationUniqueness(decoded.failure);
  }
  const nextInput: MutationUniquenessInput =
    input.requireUniversal === undefined
      ? decoded.success
      : { ...decoded.success, requireUniversal: input.requireUniversal };
  return evaluateDecoded(nextInput, input.sources);
};
