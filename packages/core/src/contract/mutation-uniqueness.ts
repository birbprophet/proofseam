import * as Arr from "effect/Array";
import * as Result from "effect/Result";
import * as S from "effect/Schema";

import { evaluateDecoded } from "./mutation-uniqueness/evaluate.ts";
import {
  MAX_MUTATION_UNIQUENESS_JSON_CHARS,
  MutationUniquenessInput,
  type MutationUniquenessSource,
  type MutationUniquenessVerdict,
  sortedUnique,
} from "./mutation-uniqueness/schema.ts";
import { decodeMutationUniquenessToml } from "./mutation-uniqueness/seam-toml.ts";
import {
  canonicalizeKeys,
  collectForbiddenKeys,
  refuseMutationUniqueness,
  refuseMutationUniquenessWithCode,
} from "./mutation-uniqueness/support.ts";
import { parseStrictJson } from "./strict-json.ts";
import { strict } from "./text.ts";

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
export {
  applyExactFault,
  type ExactFaultOutcome,
  mutationUniquenessSourcePaths,
  refuseMutationUniqueness,
  refuseMutationUniquenessWithCode,
} from "./mutation-uniqueness/support.ts";

const decodeUnknownInput = S.decodeUnknownResult(MutationUniquenessInput);

const decodeChecked = (
  raw: unknown,
  label: string
): Result.Result<MutationUniquenessInput, MutationUniquenessVerdict> => {
  const found = collectForbiddenKeys(raw);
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
  const found = collectForbiddenKeys(parsed.success);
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
    : evaluateDecoded({
        input: checked.success,
        sources: checked.success.sources ?? [],
      });
};

export const evaluateMutationUniquenessWithSources = (input: {
  readonly input: MutationUniquenessInput;
  readonly sources: ReadonlyArray<MutationUniquenessSource>;
}): MutationUniquenessVerdict => {
  const checked = decodeChecked(input.input, "input");
  return Result.isFailure(checked)
    ? checked.failure
    : evaluateDecoded({ input: checked.success, sources: input.sources });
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
    : evaluateDecoded({
        input: checked.success,
        sources: checked.success.sources ?? [],
      });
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
  return evaluateDecoded({ input: nextInput, sources: input.sources });
};
