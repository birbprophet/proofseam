import * as Arr from "effect/Array";
import * as Order from "effect/Order";
import * as Rec from "effect/Record";
import * as Str from "effect/String";

import { isPlainRecord, type SeamRec } from "../seam-value.ts";
import { digestOf, kit, type Sha256Digest, sha256Digest } from "../text.ts";
import {
  FORBIDDEN_KEYS,
  MAX_MUTATION_UNIQUENESS_DIAGNOSTICS,
  MAX_MUTATION_UNIQUENESS_FAULTS,
  MAX_MUTATION_UNIQUENESS_PROOFS,
  MAX_MUTATION_UNIQUENESS_SEAM_MUTATIONS,
  MAX_MUTATION_UNIQUENESS_SOURCE_CHARS,
  MAX_MUTATION_UNIQUENESS_SOURCES,
  MUTATION_UNIQUENESS_SCHEMA_VERSION,
  type MutationUniquenessFinding,
  type MutationUniquenessInput,
  type MutationUniquenessSource,
  type MutationUniquenessVerdict,
  type MutationUniquenessViolationCode,
  sortedUnique,
} from "./schema.ts";

const collectForbiddenKeysRec = (
  value: unknown,
  out: Set<string>,
  depth: number
): void => {
  if (depth > 64 || value === null || typeof value !== "object") return;
  if (Arr.isArray(value)) {
    for (const item of value) collectForbiddenKeysRec(item, out, depth + 1);
    return;
  }
  if (!isPlainRecord(value)) return;
  for (const key of Arr.sort(Rec.keys(value), Order.String)) {
    if (FORBIDDEN_KEYS.has(key)) out.add(key);
    collectForbiddenKeysRec(value[key], out, depth + 1);
  }
};

export const collectForbiddenKeys = (value: unknown): ReadonlySet<string> => {
  const out = new Set<string>();
  collectForbiddenKeysRec(value, out, 0);
  return out;
};

const canonicalizeKeysRec = (value: unknown, depth: number): unknown => {
  if (depth > 64 || value === null || typeof value !== "object") return value;
  if (Arr.isArray(value))
    return Arr.map(value, (item) => canonicalizeKeysRec(item, depth + 1));
  if (!isPlainRecord(value)) return value;
  const out: SeamRec = {};
  for (const key of Arr.sort(Rec.keys(value), Order.String)) {
    Object.defineProperty(out, key, {
      value: canonicalizeKeysRec(value[key], depth + 1),
      enumerable: true,
      configurable: true,
      writable: true,
    });
  }
  return out;
};

export const canonicalizeKeys = (value: unknown): unknown =>
  canonicalizeKeysRec(value, 0);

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

export const sortFindings = (
  findings: ReadonlyArray<MutationUniquenessFinding>
): ReadonlyArray<MutationUniquenessFinding> =>
  kit
    .sortBy(findings, (f) => `${f.code}\0${f.target}\0${f.message}`)
    .slice(0, MAX_MUTATION_UNIQUENESS_DIAGNOSTICS);

export const canonicalInputDigest = (
  input: MutationUniquenessInput
): Sha256Digest =>
  digestOf("mutation-uniqueness-input/1", [
    input.requireUniversal === true,
    kit.sortBy(input.faults ?? [], (f) => f.id),
    kit.sortBy(input.proofs ?? [], (p) => p.id),
    kit.sortBy(input.seamMutations ?? [], (sm) => sm.id),
  ]);

export const canonicalSourcesDigest = (
  sources: ReadonlyArray<MutationUniquenessSource>
): Sha256Digest =>
  digestOf(
    "mutation-uniqueness-sources/1",
    Arr.map(
      kit.sortBy(sources, (s) => s.path),
      (s) => [s.path, s.content === null ? null : sha256Digest(s.content)]
    )
  );

export const checkCaps = (args: {
  readonly input: MutationUniquenessInput;
  readonly sources: ReadonlyArray<MutationUniquenessSource>;
}): MutationUniquenessVerdict | undefined => {
  const { input, sources } = args;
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
