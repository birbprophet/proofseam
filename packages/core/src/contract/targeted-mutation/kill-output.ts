import * as Arr from "effect/Array";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import { canonicalJson } from "../receipt.ts";
import { isPlainRecord } from "../seam-value.ts";
import { parseStrictJson } from "../strict-json.ts";
import { digestOf, kit } from "../text.ts";
import { rustBodyValidateOps } from "./rust-body-validate.ts";
import { type RustFnTarget, rustLexerOps } from "./rust-lexer.ts";
import {
  type AppliedMutationResult,
  isAttributionToken,
  type KillAttributionResult,
  MAX_TARGETED_MUTATION_DIAGNOSTICS,
  MAX_TARGETED_MUTATION_OUTPUT_CHARS,
  MAX_TARGETED_MUTATION_SOURCE_CHARS,
  type MutationKillObservation,
  type MutationKind,
  type ReplacementEdit,
  schemaOps,
  TARGETED_MUTATION_SCHEMA_VERSION,
  type TargetedMutationEntry,
  type TargetedMutationFinding,
  type TargetedMutationSource,
  type TargetedMutationTotals,
  type TargetedMutationVerdict,
  type TargetedMutationViolationCode,
} from "./schema.ts";

const RUNTIME_CRASH_CASE_RE =
  /\b(?:SyntaxError|ReferenceError|TypeError|RangeError|EvalError|URIError|AggregateError|InternalError|SystemError|FatalError|Cannot find module|Module not found|ERR_MODULE_NOT_FOUND|ENOENT|EACCES|SIGSEGV|SIGABRT)\b/u;
const RUNTIME_CRASH_ICASE_RE =
  /fatal error:|segmentation fault|\bpanicked at\b|\bpanic:/iu;
const isRuntimeCrash = (text: string): boolean =>
  RUNTIME_CRASH_CASE_RE.test(text) || RUNTIME_CRASH_ICASE_RE.test(text);
const COMPILE_ERROR_LINE_RE = /\berror TS\d+\b|^error(?:\[E\d+\])?:\s/mu;
const COMPILE_ERROR_CODE_RE = /error\[E\d+\]/u;
const isCompileError = (text: string): boolean =>
  COMPILE_ERROR_LINE_RE.test(text) || COMPILE_ERROR_CODE_RE.test(text);
const isGenericCrash = (text: string): boolean =>
  isRuntimeCrash(text) || isCompileError(text);
const RUST_SOURCE_EXCERPT_LINE_RE = /^\s*\d*\s*\|/u;

const EVIDENCE_SKIP_KEYS = new Set([
  "expected",
  "expectedInvariantId",
  "expectedErrorCode",
  "expectedInvariant",
  "expectedCode",
  "reference",
  "referenceValue",
  "spec",
  "contract",
  "config",
  "input",
]);

const INVARIANT_KV_RE =
  /(?:^|[^A-Za-z0-9_])(?:invariantId|invariant_id|INVARIANT_ID)\s*[:=]\s*["']?([A-Za-z0-9][A-Za-z0-9_.:/#-]*)["']?(?![A-Za-z0-9_.:/#-])/gu;
const INVARIANT_BRACKET_RE =
  /\[invariant:\s*([A-Za-z0-9][A-Za-z0-9_.:/#-]*)\]/gu;
const ERROR_CODE_KV_RE =
  /(?:^|[^A-Za-z0-9_])(?:errorCode|error_code|ERROR_CODE)\s*[:=]\s*["']?([A-Za-z0-9][A-Za-z0-9_.:/#-]*)["']?(?![A-Za-z0-9_.:/#-])/gu;
const ERROR_BRACKET_RE =
  /\[error:\s*([A-Za-z0-9][A-Za-z0-9_.:/#-]*)\]|error\[([A-Za-z0-9]+)\]:/gu;

const addIfToken = (target: Set<string>, v: unknown): void => {
  if (isAttributionToken(v)) target.add(v);
};

const collectJsonKillFields = (
  value: unknown,
  invariantIds: Set<string>,
  errorCodes: Set<string>,
  depth = 0
): void => {
  if (depth > 16 || value === null || typeof value !== "object") return;
  if (Arr.isArray(value)) {
    for (const item of value)
      collectJsonKillFields(item, invariantIds, errorCodes, depth + 1);
    return;
  }
  if (!isPlainRecord(value)) return;
  for (const [k, v] of Rec.toEntries(value)) {
    if (EVIDENCE_SKIP_KEYS.has(k)) continue;
    if (k === "invariantId" || k === "invariant_id")
      addIfToken(invariantIds, v);
    else if (k === "observedInvariantIds" && Arr.isArray(v)) {
      for (const item of v) addIfToken(invariantIds, item);
    } else if (k === "errorCode" || k === "error_code" || k === "code")
      addIfToken(errorCodes, v);
    else if (k === "observedErrorCodes" && Arr.isArray(v)) {
      for (const item of v) addIfToken(errorCodes, item);
    } else if (typeof v === "object" && v !== null) {
      collectJsonKillFields(v, invariantIds, errorCodes, depth + 1);
    }
  }
};

export interface ParsedKillOutput {
  readonly invariantIds: ReadonlyArray<string>;
  readonly errorCodes: ReadonlyArray<string>;
  readonly genericCrash: boolean;
}

export const parseStructuredKillOutput = (output: string): ParsedKillOutput => {
  const invariantIds = new Set<string>();
  const errorCodes = new Set<string>();
  const bounded = Str.slice(0, MAX_TARGETED_MUTATION_OUTPUT_CHARS)(output);
  const genericCrash = isGenericCrash(bounded);

  const trimmedAll = Str.trim(bounded);
  const wholeParsed =
    Str.startsWith("{")(trimmedAll) || Str.startsWith("[")(trimmedAll)
      ? parseStrictJson(trimmedAll)
      : undefined;
  if (wholeParsed !== undefined && Result.isSuccess(wholeParsed)) {
    collectJsonKillFields(wholeParsed.success, invariantIds, errorCodes);
    return {
      invariantIds: schemaOps.sortedUnique(invariantIds),
      errorCodes: schemaOps.sortedUnique(errorCodes),
      genericCrash,
    };
  }

  const lines = Str.split("\n")(bounded);
  const textLines: Array<string> = [];
  for (const rawLine of lines) {
    const line = Str.trim(rawLine);
    if (Str.startsWith("{")(line) || Str.startsWith("[")(line)) {
      const parsed = parseStrictJson(line);
      if (Result.isSuccess(parsed)) {
        collectJsonKillFields(parsed.success, invariantIds, errorCodes);
        continue;
      }
    }
    if (RUST_SOURCE_EXCERPT_LINE_RE.test(rawLine)) continue;
    textLines.push(rawLine);
  }

  const freeText = Arr.join(textLines, "\n");
  for (const re of [INVARIANT_KV_RE, INVARIANT_BRACKET_RE]) {
    for (const m of Str.matchAll(re)(freeText)) {
      addIfToken(invariantIds, m[1]);
    }
  }
  for (const m of Str.matchAll(ERROR_CODE_KV_RE)(freeText)) {
    addIfToken(errorCodes, m[1]);
  }
  for (const m of Str.matchAll(ERROR_BRACKET_RE)(freeText)) {
    addIfToken(errorCodes, m[1] ?? m[2]);
  }

  return {
    invariantIds: schemaOps.sortedUnique(invariantIds),
    errorCodes: schemaOps.sortedUnique(errorCodes),
    genericCrash,
  };
};

const applyRustMutateFnBody = (
  entry: Extract<TargetedMutationEntry, { readonly kind: "mutateFnBody" }>,
  target: RustFnTarget
): Result.Result<ReplacementEdit, AppliedMutationResult> => {
  const trimmed = Str.trim(entry.body);
  if (trimmed === "")
    return Result.fail(
      schemaOps.makeFailedApply(
        entry,
        "rust",
        "invalid-input",
        "Replacement function body must be non-blank"
      )
    );
  const text =
    Str.startsWith("{")(trimmed) && Str.endsWith("}")(trimmed)
      ? trimmed
      : `{ ${trimmed} }`;
  const bodyScan = rustLexerOps.scanRustTokens(text);
  if (Result.isFailure(bodyScan))
    return Result.fail(
      schemaOps.makeFailedApply(
        entry,
        "rust",
        "mutation-parse-error",
        bodyScan.failure
      )
    );
  const bodyErr = rustBodyValidateOps.validateRustBodyTokens(
    rustLexerOps.codeTokensOf(bodyScan.success)
  );
  if (bodyErr !== undefined)
    return Result.fail(
      schemaOps.makeFailedApply(entry, "rust", "mutation-parse-error", bodyErr)
    );
  return Result.succeed({ span: target.bodySpan, text });
};

const finalizeRustMutation = (
  source: string,
  entry: TargetedMutationEntry,
  kind: MutationKind,
  symbol: string,
  edit: ReplacementEdit
): AppliedMutationResult => {
  const mutatedSource = schemaOps.spliceSpan(source, edit.span, edit.text);
  if (mutatedSource === source)
    return schemaOps.makeFailedApply(
      entry,
      "rust",
      "noop-mutation",
      `Mutation ${entry.id} produced no change`
    );
  const reScanned = rustLexerOps.scanRustTokens(mutatedSource);
  if (
    Result.isFailure(reScanned) ||
    !rustLexerOps.checkRustBalancedDelims(
      rustLexerOps.codeTokensOf(reScanned.success)
    )
  )
    return schemaOps.makeFailedApply(
      entry,
      "rust",
      "mutation-parse-error",
      `Mutated Rust source for ${entry.id} failed delimiter/lexer check`
    );
  return {
    id: entry.id,
    file: entry.file,
    kind,
    symbol,
    applied: true,
    language: "rust",
    mutatedSource,
    replacementSpan: edit.span,
  };
};

const indexSources = (
  sources: ReadonlyArray<TargetedMutationSource>,
  violations: Array<TargetedMutationFinding>
): {
  readonly duplicateSourcePaths: ReadonlySet<string>;
  readonly sourceMap: ReadonlyMap<string, string | null>;
} => {
  const sourceCounts = new Map<string, number>();
  const oversizedSourcePaths = new Set<string>();
  for (const s of sources) {
    sourceCounts.set(s.path, (sourceCounts.get(s.path) ?? 0) + 1);
    if (
      s.content !== null &&
      s.content.length > MAX_TARGETED_MUTATION_SOURCE_CHARS
    ) {
      oversizedSourcePaths.add(s.path);
    }
  }
  const duplicateSourcePaths = new Set<string>();
  for (const [p, count] of sourceCounts) {
    if (count > 1) duplicateSourcePaths.add(p);
  }
  for (const dupPath of schemaOps.sortedUnique(duplicateSourcePaths)) {
    violations.push({
      code: "duplicate-source-path",
      target: dupPath,
      file: dupPath,
      message: `Duplicate source path: ${dupPath}`,
    });
  }
  for (const bigPath of schemaOps.sortedUnique(oversizedSourcePaths)) {
    violations.push({
      code: "oversized-input",
      target: bigPath,
      file: bigPath,
      message: `Source file ${bigPath} exceeds ${String(MAX_TARGETED_MUTATION_SOURCE_CHARS)} characters`,
    });
  }
  const sourceMap = new Map<string, string | null>();
  for (const s of sources) {
    if (duplicateSourcePaths.has(s.path)) continue;
    sourceMap.set(s.path, s.content);
  }
  return { duplicateSourcePaths, sourceMap };
};

const indexObservations = (
  observations: ReadonlyArray<MutationKillObservation> | undefined,
  duplicateMutantIds: ReadonlySet<string>,
  mutantById: ReadonlyMap<string, TargetedMutationEntry>,
  violations: Array<TargetedMutationFinding>
): {
  readonly duplicateObsIds: ReadonlySet<string>;
  readonly obsById: ReadonlyMap<string, MutationKillObservation>;
} => {
  const obsIdCounts = new Map<string, number>();
  const oversizedObsIds = new Set<string>();
  if (observations !== undefined) {
    for (const obs of observations) {
      obsIdCounts.set(obs.id, (obsIdCounts.get(obs.id) ?? 0) + 1);
      if (
        obs.output !== undefined &&
        obs.output.length > MAX_TARGETED_MUTATION_OUTPUT_CHARS
      ) {
        oversizedObsIds.add(obs.id);
      }
    }
  }
  const duplicateObsIds = new Set<string>();
  for (const [id, count] of obsIdCounts) {
    if (count > 1) duplicateObsIds.add(id);
  }
  for (const dupObsId of schemaOps.sortedUnique(duplicateObsIds)) {
    violations.push({
      code: "duplicate-observation",
      target: dupObsId,
      message: `Duplicate kill observation for mutant id: ${dupObsId}`,
    });
  }
  for (const bigObsId of schemaOps.sortedUnique(oversizedObsIds)) {
    violations.push({
      code: "oversized-input",
      target: bigObsId,
      message: `Observation output for ${bigObsId} exceeds ${String(MAX_TARGETED_MUTATION_OUTPUT_CHARS)} characters`,
    });
  }
  const obsById = new Map<string, MutationKillObservation>();
  if (observations !== undefined) {
    for (const obs of Arr.sort(observations, (a, b) =>
      a.id < b.id ? -1 : a.id > b.id ? 1 : 0
    )) {
      if (duplicateObsIds.has(obs.id)) continue;
      if (duplicateMutantIds.has(obs.id)) continue;
      if (!mutantById.has(obs.id)) {
        violations.push({
          code: "unmatched-observation",
          target: obs.id,
          message: `Kill observation references unknown mutant id: ${obs.id}`,
        });
        continue;
      }
      obsById.set(obs.id, obs);
    }
  }
  return { duplicateObsIds, obsById };
};

const makeUnrunAttribution = (
  id: string,
  entry: TargetedMutationEntry,
  reason: string
): KillAttributionResult => ({
  id,
  status: "UNRUN",
  killed: false,
  ...(entry.expectedInvariantId === undefined
    ? {}
    : { expectedInvariantId: entry.expectedInvariantId }),
  ...(entry.expectedErrorCode === undefined
    ? {}
    : { expectedErrorCode: entry.expectedErrorCode }),
  observedInvariantIds: [],
  observedErrorCodes: [],
  reason,
});

const recordAttributionOutcome = (
  attr: KillAttributionResult,
  id: string,
  file: string,
  counts: {
    killed: number;
    survived: number;
    wrongKills: number;
    maskedKills: number;
    compileOrSetupErrors: number;
    timedOut: number;
  },
  violations: Array<TargetedMutationFinding>
): void => {
  if (attr.status === "KILLED") {
    counts.killed += 1;
  } else if (attr.status === "SURVIVED") {
    counts.survived += 1;
    violations.push({
      code: "mutant-survived",
      target: id,
      file,
      message: attr.reason,
    });
  } else if (attr.status === "MASKED_KILL") {
    counts.maskedKills += 1;
    violations.push({
      code: "masked-kill",
      target: id,
      file,
      message: attr.reason,
    });
  } else if (attr.status === "WRONG_KILL") {
    counts.wrongKills += 1;
    violations.push({
      code: "wrong-kill",
      target: id,
      file,
      message: attr.reason,
    });
  } else if (attr.status === "COMPILE_OR_SETUP_ERROR") {
    counts.compileOrSetupErrors += 1;
    violations.push({
      code: "compile-or-setup-error",
      target: id,
      file,
      message: attr.reason,
    });
  } else if (attr.status === "TIMED_OUT") {
    counts.timedOut += 1;
    violations.push({
      code: "timed-out",
      target: id,
      file,
      message: attr.reason,
    });
  }
};

const findingSortKey = (f: TargetedMutationFinding): string =>
  canonicalJson([f.code, f.target, f.file ?? "", f.message]);

const EMPTY_TOTALS: TargetedMutationTotals = {
  mutants: 0,
  applied: 0,
  killed: 0,
  survived: 0,
  wrongKills: 0,
  maskedKills: 0,
  compileOrSetupErrors: 0,
  timedOut: 0,
  unrun: 0,
};

const buildVerdict = (input: {
  readonly totals: TargetedMutationTotals;
  readonly mutations: ReadonlyArray<AppliedMutationResult>;
  readonly attributions: ReadonlyArray<KillAttributionResult>;
  readonly violations: ReadonlyArray<TargetedMutationFinding>;
}): TargetedMutationVerdict => {
  const mutations = kit.sortBy(input.mutations, (m) => m.id);
  const attributions = kit.sortBy(input.attributions, (a) => a.id);
  const violations = Arr.take(
    kit.sortBy(input.violations, findingSortKey),
    MAX_TARGETED_MUTATION_DIAGNOSTICS
  );
  const accepted = violations.length === 0;
  return {
    schemaVersion: TARGETED_MUTATION_SCHEMA_VERSION,
    accepted,
    totals: input.totals,
    mutations,
    attributions,
    violations,
    verdictDigest: digestOf("targeted-mutation-verdict/1", [
      TARGETED_MUTATION_SCHEMA_VERSION,
      accepted,
      canonicalJson({ ...input.totals }),
      Arr.map(mutations, (m) => [
        m.id,
        m.file,
        m.kind,
        m.symbol ?? null,
        m.applied,
        m.language,
        m.mutatedSource ?? null,
        m.replacementSpan === undefined
          ? null
          : [m.replacementSpan.start, m.replacementSpan.end],
        m.errorCode ?? null,
        m.errorMessage ?? null,
      ]),
      Arr.map(attributions, (a) => [
        a.id,
        a.status,
        a.killed,
        a.expectedInvariantId ?? null,
        a.expectedErrorCode ?? null,
        [...a.observedInvariantIds],
        [...a.observedErrorCodes],
        a.reason,
      ]),
      Arr.map(violations, (f) => [f.code, f.target, f.file ?? null, f.message]),
    ]),
  };
};

export const refuseTargetedMutationWithCode = (input: {
  readonly message: string;
  readonly code: TargetedMutationViolationCode;
}): TargetedMutationVerdict =>
  buildVerdict({
    totals: EMPTY_TOTALS,
    mutations: [],
    attributions: [],
    violations: [
      { code: input.code, target: "<input>", message: input.message },
    ],
  });

export const refuseTargetedMutation = (
  message: string
): TargetedMutationVerdict =>
  refuseTargetedMutationWithCode({ message, code: "invalid-input" });

const failureSignature = (obs: MutationKillObservation): string => {
  const bounded = Str.slice(
    0,
    MAX_TARGETED_MUTATION_OUTPUT_CHARS
  )(obs.output ?? "");
  const outDigest = digestOf("targeted-mutation-output/1", [bounded]);
  return `${String(obs.exitCode)}:${outDigest}`;
};

export const killOutputOps = {
  applyRustMutateFnBody,
  buildVerdict,
  failureSignature,
  finalizeRustMutation,
  indexObservations,
  indexSources,
  isCompileError,
  isRuntimeCrash,
  makeUnrunAttribution,
  recordAttributionOutcome,
};
