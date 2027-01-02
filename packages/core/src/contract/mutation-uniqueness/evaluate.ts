import * as Arr from "effect/Array";

import { canonicalJson } from "../receipt.ts";
import { digestOf, kit } from "../text.ts";
import { analyzeLeanTheoremClaim } from "./lean-proof.ts";
import { verifyOracleBinding, verifySeamObservation } from "./oracle.ts";
import {
  MUTATION_UNIQUENESS_SCHEMA_VERSION,
  type MutationUniquenessFinding,
  type MutationUniquenessInput,
  type MutationUniquenessSource,
  type MutationUniquenessVerdict,
  sortedUnique,
  type VerifiedFaultRecord,
  type VerifiedProofRecord,
  type VerifiedSeamMutationRecord,
} from "./schema.ts";
import {
  applyExactFault,
  canonicalInputDigest,
  canonicalSourcesDigest,
  checkCaps,
  sortFindings,
} from "./support.ts";

export const evaluateDecoded = (args: {
  readonly input: MutationUniquenessInput;
  readonly sources: ReadonlyArray<MutationUniquenessSource>;
}): MutationUniquenessVerdict => {
  const { input, sources } = args;
  const capErr = checkCaps({ input, sources });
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
