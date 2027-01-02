import * as Arr from "effect/Array";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";
import * as Toml from "smol-toml";

import { isPlainRecord } from "../seam-value.ts";
import { NonBlankWellFormedString as NB } from "../seam-value.ts";
import { strict } from "../text.ts";
import { WellFormedText as Txt } from "../text.ts";
import {
  CheckLabel,
  FORBIDDEN_KEYS,
  MAX_MUTATION_UNIQUENESS_JSON_CHARS,
  MUTATION_UNIQUENESS_SCHEMA_VERSION,
  type MutationUniquenessInput,
  type OneSidedSeamMutationEntry,
  OracleKind,
  type ProofClaimEntry,
  ProofScopeKind,
  SeamSide,
  TheoremSymbol,
  UniquenessId,
  UniquenessRepoPath,
} from "./schema.ts";
import { decodeTraceDiffSeamsUnknown, SafeNat } from "./seam-toml-trace.ts";

const JSON_OWNED_SETTINGS: ReadonlySet<string> = new Set([
  "version",
  "mode",
  "witness",
  "realize",
  "verifier",
  "gates",
  "contractLocks",
  "traceChecks",
  "coverage",
]);

const ALLOWED_TOML_SECTIONS: ReadonlySet<string> = new Set([
  "trace-diff",
  "seam-mutation",
  "proof-claim",
]);

const { Struct: St, optionalKey: Opt, Boolean: B } = S;

const SafeInt = S.Int.check(
  S.makeFilter(
    (n: number) =>
      (Number.isSafeInteger(n) && !Object.is(n, -0)) ||
      "expected a safe integer"
  )
);

const TomlOracle = St({
  kind: OracleKind,
  target: UniquenessRepoPath,
  check: CheckLabel,
});

const TomlObservation = St({
  killed: B,
  exit_code: SafeInt,
  timed_out: Opt(B),
  killed_by: Opt(CheckLabel),
});

const TomlSeamMutation = St({
  name: UniquenessId,
  seam: UniquenessId,
  side: SeamSide,
  file: UniquenessRepoPath,
  reference_file: Opt(UniquenessRepoPath),
  candidate_file: Opt(UniquenessRepoPath),
  find: NB,
  replace: Txt,
  occurrence: Opt(SafeNat),
  oracle: TomlOracle,
  observation: Opt(TomlObservation),
});

const TomlProofClaim = St({
  name: UniquenessId,
  file: UniquenessRepoPath,
  theorem: TheoremSymbol,
  claimed_scope: ProofScopeKind,
  statement: Opt(NB),
  proof_body: Opt(Txt),
});

const decodeSeamMutation = S.decodeUnknownResult(TomlSeamMutation);
const decodeProofClaim = S.decodeUnknownResult(TomlProofClaim);

const hasForbiddenKeyDeep = (value: unknown, depth = 0): string | undefined => {
  if (depth > 32 || value === null || typeof value !== "object")
    return undefined;
  if (Arr.isArray(value)) {
    for (const item of value) {
      const hit = hasForbiddenKeyDeep(item, depth + 1);
      if (hit !== undefined) return hit;
    }
    return undefined;
  }
  if (!isPlainRecord(value)) return undefined;
  for (const key of Rec.keys(value)) {
    if (FORBIDDEN_KEYS.has(key)) return key;
    const hit = hasForbiddenKeyDeep(value[key], depth + 1);
    if (hit !== undefined) return hit;
  }
  return undefined;
};

const toSeamMutationEntry = (
  entry: typeof TomlSeamMutation.Type
): OneSidedSeamMutationEntry => ({
  id: entry.name,
  seam: entry.seam,
  side: entry.side,
  file: entry.file,
  ...(entry.reference_file === undefined
    ? {}
    : { referenceFile: entry.reference_file }),
  ...(entry.candidate_file === undefined
    ? {}
    : { candidateFile: entry.candidate_file }),
  find: entry.find,
  replace: entry.replace,
  ...(entry.occurrence === undefined ? {} : { occurrence: entry.occurrence }),
  oracle: entry.oracle,
  ...(entry.observation === undefined
    ? {}
    : {
        observation: {
          killed: entry.observation.killed,
          exitCode: entry.observation.exit_code,
          ...(entry.observation.timed_out === undefined
            ? {}
            : { timedOut: entry.observation.timed_out }),
          ...(entry.observation.killed_by === undefined
            ? {}
            : { killedBy: entry.observation.killed_by }),
        },
      }),
});

const toProofClaimEntry = (
  entry: typeof TomlProofClaim.Type
): ProofClaimEntry => ({
  id: entry.name,
  file: entry.file,
  theorem: entry.theorem,
  claimedScope: entry.claimed_scope,
  ...(entry.statement === undefined ? {} : { statement: entry.statement }),
  ...(entry.proof_body === undefined ? {} : { proofBody: entry.proof_body }),
});

export const decodeSeamMutationEntriesUnknown = (
  entries: unknown
): Result.Result<ReadonlyArray<OneSidedSeamMutationEntry>, string> => {
  if (!Arr.isArray(entries) || entries.length === 0) {
    return Result.fail("expected non-empty [[seam-mutation]] declarations");
  }
  const out: Array<OneSidedSeamMutationEntry> = [];
  const seen = new Set<string>();
  for (const [i, raw] of entries.entries()) {
    const decoded = decodeSeamMutation(raw, strict);
    if (Result.isFailure(decoded)) {
      return Result.fail(
        `seam-mutation[${String(i)}]: ${decoded.failure.message}`
      );
    }
    const item = decoded.success;
    if (seen.has(item.name)) {
      return Result.fail(
        `seam-mutation[${String(i)}]: duplicate name ${item.name}`
      );
    }
    seen.add(item.name);
    out.push(toSeamMutationEntry(item));
  }
  return Result.succeed(out);
};

export const decodeProofClaimEntriesUnknown = (
  entries: unknown
): Result.Result<ReadonlyArray<ProofClaimEntry>, string> => {
  if (!Arr.isArray(entries) || entries.length === 0) {
    return Result.fail("expected non-empty [[proof-claim]] declarations");
  }
  const out: Array<ProofClaimEntry> = [];
  const seen = new Set<string>();
  for (const [i, raw] of entries.entries()) {
    const decoded = decodeProofClaim(raw, strict);
    if (Result.isFailure(decoded)) {
      return Result.fail(
        `proof-claim[${String(i)}]: ${decoded.failure.message}`
      );
    }
    const item = decoded.success;
    if (seen.has(item.name)) {
      return Result.fail(
        `proof-claim[${String(i)}]: duplicate name ${item.name}`
      );
    }
    seen.add(item.name);
    out.push(toProofClaimEntry(item));
  }
  return Result.succeed(out);
};

export const decodeMutationUniquenessToml = (
  source: string
): Result.Result<MutationUniquenessInput, string> => {
  if (source.length > MAX_MUTATION_UNIQUENESS_JSON_CHARS) {
    return Result.fail(
      `mutation-uniqueness TOML exceeds ${String(MAX_MUTATION_UNIQUENESS_JSON_CHARS)} characters`
    );
  }
  const parsed = Result.try({
    try: () =>
      Toml.parse(source, {
        unsafeKeyBehaviour: "throw",
        integersAsBigInt: "asNeeded",
        maxDepth: 16,
      }),
    catch: (e) =>
      `Invalid proofseam.toml: ${e instanceof Error ? e.message : String(e)}`,
  });
  if (Result.isFailure(parsed)) return Result.fail(parsed.failure);
  const root = parsed.success;
  const forbidden = hasForbiddenKeyDeep(root);
  if (forbidden !== undefined) {
    return Result.fail(
      `Disallowed prototype key in proofseam.toml: ${forbidden}`
    );
  }
  for (const key of Rec.keys(root)) {
    if (JSON_OWNED_SETTINGS.has(key)) {
      return Result.fail(`${key} belongs in proofseam.json`);
    }
    if (!ALLOWED_TOML_SECTIONS.has(key)) {
      return Result.fail(`unknown section ${key}`);
    }
  }

  let declaredTraceSeams: ReadonlySet<string> | undefined;
  if (Rec.has(root, "trace-diff")) {
    const decodedTraces = decodeTraceDiffSeamsUnknown(root["trace-diff"]);
    if (Result.isFailure(decodedTraces)) {
      return Result.fail(decodedTraces.failure);
    }
    declaredTraceSeams = decodedTraces.success;
  }

  let seamMutations: ReadonlyArray<OneSidedSeamMutationEntry> | undefined;
  if (Rec.has(root, "seam-mutation")) {
    const decoded = decodeSeamMutationEntriesUnknown(root["seam-mutation"]);
    if (Result.isFailure(decoded)) return Result.fail(decoded.failure);
    if (declaredTraceSeams !== undefined) {
      for (const sm of decoded.success) {
        if (!declaredTraceSeams.has(sm.seam)) {
          return Result.fail(
            `seam-mutation ${sm.id} references undeclared trace-diff seam ${sm.seam}`
          );
        }
      }
    }
    seamMutations = decoded.success;
  }

  let proofs: ReadonlyArray<ProofClaimEntry> | undefined;
  if (Rec.has(root, "proof-claim")) {
    const decoded = decodeProofClaimEntriesUnknown(root["proof-claim"]);
    if (Result.isFailure(decoded)) return Result.fail(decoded.failure);
    proofs = decoded.success;
  }

  if (
    (seamMutations === undefined || seamMutations.length === 0) &&
    (proofs === undefined || proofs.length === 0)
  ) {
    return Result.fail(
      "proofseam.toml contains no [[seam-mutation]] or [[proof-claim]] declarations"
    );
  }

  return Result.succeed({
    schemaVersion: MUTATION_UNIQUENESS_SCHEMA_VERSION,
    ...(seamMutations === undefined ? {} : { seamMutations }),
    ...(proofs === undefined ? {} : { proofs }),
  });
};

export const isTomlPath = (filePath: string | undefined): boolean =>
  filePath !== undefined && Str.endsWith(".toml")(Str.toLowerCase(filePath));
