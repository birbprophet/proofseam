import { parse } from "@babel/parser";
import * as Arr from "effect/Array";
import * as Order from "effect/Order";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as S from "effect/Schema";

import { isPlainRecord, type SeamRec } from "./seam-value.ts";
import { parseStrictJson } from "./strict-json.ts";
import { evalHelpersOps } from "./targeted-mutation/eval-helpers.ts";
import { jsAstOps } from "./targeted-mutation/js-ast.ts";
import { jsEditsOps } from "./targeted-mutation/js-edits.ts";
import {
  killOutputOps,
  refuseTargetedMutation,
  refuseTargetedMutationWithCode,
} from "./targeted-mutation/kill-output.ts";
import {
  type AppliedMutationResult,
  FORBIDDEN_KEYS,
  type KillAttributionResult,
  MAX_TARGETED_MUTATION_JSON_CHARS,
  type MutationKillObservation,
  type NormalizedNumeric,
  type ReplacementEdit,
  schemaOps,
  type TargetedMutationEntry,
  type TargetedMutationFinding,
  TargetedMutationInput,
  type TargetedMutationSource,
  type TargetedMutationVerdict,
  type TargetedMutationViolationCode,
} from "./targeted-mutation/schema.ts";
import { kit, strict } from "./text.ts";

export {
  type ParsedKillOutput,
  parseStructuredKillOutput,
  refuseTargetedMutation,
  refuseTargetedMutationWithCode,
} from "./targeted-mutation/kill-output.ts";
export {
  AppliedMutationResult,
  FindReplaceEntry,
  FlipGuardEntry,
  FlipGuardMode,
  isAttributionToken,
  isValidNumericLiteralString,
  KillAttributionResult,
  MAX_TARGETED_MUTATION_DIAGNOSTICS,
  MAX_TARGETED_MUTATION_ID_LENGTH,
  MAX_TARGETED_MUTATION_JSON_CHARS,
  MAX_TARGETED_MUTATION_MUTANTS,
  MAX_TARGETED_MUTATION_OUTPUT_CHARS,
  MAX_TARGETED_MUTATION_PATH_LENGTH,
  MAX_TARGETED_MUTATION_SOURCE_CHARS,
  MAX_TARGETED_MUTATION_SYMBOL_LENGTH,
  MutateFnBodyEntry,
  MutationAttributionToken,
  MutationId,
  MutationKillObservation,
  MutationKillStatus,
  MutationKind,
  MutationLanguage,
  MutationRepoPath,
  MutationSymbol,
  NumericLiteralInput,
  ReplacementSpan,
  ReplaceNumericLiteralEntry,
  TARGETED_MUTATION_SCHEMA_VERSION,
  TargetedMutationEntry,
  TargetedMutationFinding,
  TargetedMutationInput,
  TargetedMutationSource,
  TargetedMutationTotals,
  TargetedMutationVerdict,
  TargetedMutationViolationCode,
} from "./targeted-mutation/schema.ts";

const collectForbiddenKeys = (
  value: unknown,
  out: Set<string>,
  depth = 0
): void => {
  if (depth > 64 || value === null || typeof value !== "object") return;
  if (Arr.isArray(value)) {
    for (const item of value) {
      collectForbiddenKeys(item, out, depth + 1);
    }
    return;
  }
  if (!isPlainRecord(value)) return;
  const keys = Arr.sort(Rec.keys(value), Order.String);
  for (const key of keys) {
    if (FORBIDDEN_KEYS.has(key)) out.add(key);
    collectForbiddenKeys(value[key], out, depth + 1);
  }
};

const findForbiddenKeysSorted = (value: unknown): ReadonlyArray<string> => {
  const found = new Set<string>();
  collectForbiddenKeys(value, found, 0);
  return schemaOps.sortedUnique(found);
};

const canonicalizeObjectKeys = (value: unknown, depth = 0): unknown => {
  if (depth > 64 || value === null || typeof value !== "object") return value;
  if (Arr.isArray(value))
    return Arr.map(value, (item) => canonicalizeObjectKeys(item, depth + 1));
  if (!isPlainRecord(value)) return value;
  const out: SeamRec = {};
  const keys = Arr.sort(Rec.keys(value), Order.String);
  for (const key of keys) {
    Object.defineProperty(out, key, {
      value: canonicalizeObjectKeys(value[key], depth + 1),
      enumerable: true,
      configurable: true,
      writable: true,
    });
  }
  return out;
};

const numericsMatch = (a: NormalizedNumeric, b: NormalizedNumeric): boolean => {
  if (a.kind === "bigint" || b.kind === "bigint")
    return a.kind === b.kind && a.intValue === b.intValue;
  if (a.kind === "int" && b.kind === "int") return a.intValue === b.intValue;
  const fa = a.kind === "float" ? a.floatValue : Number(a.intValue);
  const fb = b.kind === "float" ? b.floatValue : Number(b.intValue);
  if (fa === undefined || fb === undefined) return false;
  return Object.is(fa, fb) || fa === fb;
};

const literalMatchesFrom = (
  lit: NormalizedNumeric,
  from: NormalizedNumeric
): boolean =>
  (from.suffix === "" || lit.suffix === from.suffix) &&
  numericsMatch(lit, from);

const selectOccurrence = (
  edits: ReadonlyArray<ReplacementEdit>,
  occurrence: number | undefined,
  label: string
): Result.Result<
  ReplacementEdit,
  readonly [TargetedMutationViolationCode, string]
> => {
  if (edits.length === 0)
    return Result.fail(["target-missing", `No matching ${label} found`]);
  if (occurrence === undefined) {
    if (edits.length > 1)
      return Result.fail([
        "target-ambiguous",
        `Ambiguous ${label}: found ${String(edits.length)} matches; specify occurrence index`,
      ]);
    const only = edits[0];
    return only !== undefined
      ? Result.succeed(only)
      : Result.fail(["target-missing", `No matching ${label} found`]);
  }
  if (
    !Number.isSafeInteger(occurrence) ||
    occurrence < 0 ||
    Object.is(occurrence, -0)
  )
    return Result.fail([
      "occurrence-out-of-range",
      `Invalid occurrence index for ${label}`,
    ]);
  if (occurrence >= edits.length)
    return Result.fail([
      "occurrence-out-of-range",
      `Occurrence ${String(occurrence)} out of range for ${label} (found ${String(edits.length)})`,
    ]);
  const chosen = edits[occurrence];
  return chosen !== undefined
    ? Result.succeed(chosen)
    : Result.fail([
        "occurrence-out-of-range",
        `Occurrence ${String(occurrence)} out of range for ${label}`,
      ]);
};

export const applyTargetedMutation = (input: {
  readonly source: string;
  readonly entry: TargetedMutationEntry;
}): AppliedMutationResult => {
  const { source } = input;
  const makeFailedApply = schemaOps.makeFailedApply;
  const findJsTargets = jsAstOps.findJsTargets;
  const validated = jsEditsOps.validateApplyInput(source, input.entry);
  if (Result.isFailure(validated)) return validated.failure;
  const { entry, kind, lang, symbol } = validated.success;

  if (lang === "rust") {
    const prep = evalHelpersOps.prepareRustSource(source, entry, symbol);
    if (Result.isFailure(prep)) return prep.failure;
    const { code, found } = prep.success;
    if (found.matches.length > 1)
      return makeFailedApply(
        entry,
        lang,
        "target-ambiguous",
        `Function symbol ${symbol} is ambiguous (${String(found.matches.length)} definitions) in ${entry.file}`
      );
    const target = found.matches[0];
    if (target === undefined)
      return makeFailedApply(
        entry,
        lang,
        "target-missing",
        `Function symbol ${symbol} not found in ${entry.file}`
      );

    let edit: ReplacementEdit;
    if (entry.kind === "mutateFnBody") {
      const res = killOutputOps.applyRustMutateFnBody(entry, target);
      if (Result.isFailure(res)) return res.failure;
      edit = res.success;
    } else if (entry.kind === "flipGuard") {
      const res = evalHelpersOps.pickRustFlipGuard(
        source,
        code,
        target,
        entry,
        symbol,
        selectOccurrence
      );
      if (Result.isFailure(res)) return res.failure;
      edit = res.success;
    } else {
      const fromNorm = schemaOps.parseNormalizedNumeric(entry.from, "rust");
      const toNorm = schemaOps.parseNormalizedNumeric(entry.to, "rust");
      if (fromNorm === undefined || toNorm === undefined)
        return makeFailedApply(
          entry,
          lang,
          "invalid-input",
          "Invalid numeric literal specification"
        );
      if (numericsMatch(fromNorm, toNorm))
        return makeFailedApply(
          entry,
          lang,
          "noop-mutation",
          `Numeric literal replacement ${fromNorm.raw} -> ${toNorm.raw} is a no-op`
        );
      const res = jsEditsOps.pickRustNumericEdit({
        code,
        target,
        entry,
        symbol,
        fromNorm,
        toNorm,
        literalMatchesFrom,
        select: selectOccurrence,
      });
      if (Result.isFailure(res)) return res.failure;
      edit = res.success;
    }
    return killOutputOps.finalizeRustMutation(
      source,
      entry,
      kind,
      symbol,
      edit
    );
  }

  const prepJs = evalHelpersOps.prepareJsProgram(source, entry, lang);
  if (Result.isFailure(prepJs)) return prepJs.failure;
  const programNode = prepJs.success;
  const found = findJsTargets(programNode, symbol);
  if (found.matches.length === 0)
    return makeFailedApply(
      entry,
      lang,
      found.nonFunctionHits > 0 ? "target-not-function" : "target-missing",
      found.nonFunctionHits > 0
        ? `Symbol ${symbol} in ${entry.file} is not a function`
        : `Function symbol ${symbol} not found in ${entry.file}`
    );
  const resolved = jsEditsOps.resolveJsTargetBody(
    programNode,
    found.matches,
    entry,
    lang,
    symbol
  );
  if (Result.isFailure(resolved)) return resolved.failure;
  const { target, bodySpan, targetBodyPath } = resolved.success;

  let edit: ReplacementEdit;
  if (entry.kind === "mutateFnBody") {
    const built = evalHelpersOps.buildJsBodyProbe(entry, target, lang);
    if (Result.isFailure(built)) return built.failure;
    try {
      const probe = parse(
        built.success.probeSource,
        jsAstOps.jsParserOptions(entry.file, lang)
      );
      const probeBody = probe.program.body;
      if (probe.errors.length > 0 || probeBody.length !== 1)
        return makeFailedApply(
          entry,
          lang,
          "mutation-parse-error",
          `Replacement body for ${entry.id} escapes target function body`
        );
      const probeErr = jsEditsOps.validateJsProbeStmt(
        probeBody[0],
        target.isConciseArrow,
        entry,
        lang
      );
      if (probeErr !== undefined) return probeErr;
    } catch (err) {
      return makeFailedApply(
        entry,
        lang,
        "mutation-parse-error",
        `Replacement body for ${entry.id} failed to parse: ${err instanceof Error ? err.message : String(err)}`
      );
    }
    edit = { span: bodySpan, text: built.success.text };
  } else {
    const picked = evalHelpersOps.pickJsNonBodyEdit({
      source,
      entry,
      target,
      lang,
      symbol,
      select: selectOccurrence,
      numericsMatch,
      literalMatchesFrom,
    });
    if (Result.isFailure(picked)) return picked.failure;
    edit = picked.success;
  }

  return jsEditsOps.finalizeJsMutation({
    source,
    entry,
    kind,
    symbol,
    lang,
    edit,
    programNode,
    targetBodyPath,
  });
};

export const evaluateKillAttribution = (input: {
  readonly id: string;
  readonly expectedInvariantId?: string;
  readonly expectedErrorCode?: string;
  readonly expectCompileError?: boolean;
  readonly observation: MutationKillObservation;
}): KillAttributionResult => {
  const { expectedInvariantId, expectedErrorCode, observation } = input;
  const { parsed, observedInvSet, observedErrSet, meta } =
    jsEditsOps.buildKillContext(input);

  if (observation.timedOut === true) {
    return {
      ...meta,
      status: "TIMED_OUT",
      killed: false,
      reason: "mutant run timed out",
    };
  }
  if (observation.exitCode === 0) {
    return {
      ...meta,
      status: "SURVIVED",
      killed: false,
      reason: "mutant command exited 0",
    };
  }
  const hasExpectation =
    expectedInvariantId !== undefined || expectedErrorCode !== undefined;
  const pre = evalHelpersOps.checkKillPreconditions({
    observation,
    ...(input.expectCompileError === undefined
      ? {}
      : { expectCompileError: input.expectCompileError }),
    parsed,
    meta,
    hasExpectation,
  });
  if (pre !== undefined) return pre;

  const invOk =
    expectedInvariantId === undefined ||
    observedInvSet.has(expectedInvariantId);
  const errOk =
    expectedErrorCode === undefined || observedErrSet.has(expectedErrorCode);
  if (invOk && errOk) {
    return {
      ...meta,
      status: "KILLED",
      killed: true,
      reason: "mutant killed by expected invariant/error attribution",
    };
  }
  return evalHelpersOps.classifyMismatchKill({
    meta,
    parsed,
    ...(expectedInvariantId === undefined ? {} : { expectedInvariantId }),
    ...(expectedErrorCode === undefined ? {} : { expectedErrorCode }),
    invOk,
    errOk,
  });
};

export const targetedMutationSourcePaths = (
  input: TargetedMutationInput
): ReadonlyArray<string> =>
  schemaOps.sortedUnique(Arr.map(input.mutants, (m) => m.file));

const evaluateDecoded = (
  input: TargetedMutationInput,
  sources: ReadonlyArray<TargetedMutationSource>
): TargetedMutationVerdict => {
  const violations: Array<TargetedMutationFinding> = [];
  const mutations: Array<AppliedMutationResult> = [];
  const attributions: Array<KillAttributionResult> = [];

  if (input.mutants.length === 0) {
    violations.push({
      code: "empty-mutants",
      target: "<input>",
      message: "At least one mutant must be declared",
    });
  }
  const capRefusal = evalHelpersOps.checkInputCaps(
    input,
    refuseTargetedMutationWithCode
  );
  if (capRefusal !== undefined) return capRefusal;

  const { duplicateSourcePaths, sourceMap } = killOutputOps.indexSources(
    sources,
    violations
  );
  const duplicateMutantIds = evalHelpersOps.findDuplicateMutantIds(
    input.mutants,
    violations
  );

  const mutantById = new Map<string, TargetedMutationEntry>();
  for (const entry of kit.sortBy(input.mutants, (m) => m.id)) {
    if (duplicateMutantIds.has(entry.id)) continue;
    mutantById.set(entry.id, entry);
    evalHelpersOps.applyMutantForEval({
      entry,
      duplicateSourcePaths,
      sourceMap,
      mutations,
      violations,
      applyFn: applyTargetedMutation,
    });
  }

  const { duplicateObsIds, obsById } = killOutputOps.indexObservations(
    input.observations,
    duplicateMutantIds,
    mutantById,
    violations
  );
  const { counts, sharedCrashBuckets } = evalHelpersOps.evaluateAllAttributions(
    {
      mutantById,
      duplicateObsIds,
      obsById,
      attributions,
      violations,
      evalAttr: evaluateKillAttribution,
    }
  );

  for (const key of schemaOps.sortedUnique(sharedCrashBuckets.keys())) {
    const entries = sharedCrashBuckets.get(key) ?? [];
    const distinctInvs = schemaOps.sortedUnique(
      Arr.map(entries, (e) => e.expectKey)
    );
    if (distinctInvs.length >= 2) {
      const distinctLabels = schemaOps.sortedUnique(
        Arr.map(entries, (e) => e.label)
      );
      const ids = schemaOps.sortedUnique(Arr.map(entries, (e) => e.id));
      violations.push({
        code: "generic-shared-crash",
        target: Arr.join(ids, ","),
        message: `Mutants with distinct expectations (${Arr.join(distinctLabels, ", ")}) failed with shared crash signature: ${key}`,
      });
    }
  }

  const applied = Arr.filter(mutations, (m) => m.applied).length;
  return killOutputOps.buildVerdict({
    totals: { mutants: mutantById.size, applied, ...counts },
    mutations,
    attributions,
    violations,
  });
};

const decodeUnknownInput = S.decodeUnknownResult(TargetedMutationInput);

const decodeChecked = (
  raw: unknown,
  label: string
): Result.Result<TargetedMutationInput, TargetedMutationVerdict> => {
  const forbidden = findForbiddenKeysSorted(raw);
  if (forbidden.length > 0)
    return Result.fail(
      refuseTargetedMutationWithCode({
        message: `Disallowed prototype key(s) in ${label}: ${Arr.join(forbidden, ", ")}`,
        code: "prototype-pollution",
      })
    );
  const decoded = decodeUnknownInput(canonicalizeObjectKeys(raw), strict);
  return Result.isFailure(decoded)
    ? Result.fail(
        refuseTargetedMutation(
          label === "input JSON"
            ? `Invalid targeted-mutation input: ${decoded.failure.message}`
            : decoded.failure.message
        )
      )
    : Result.succeed(decoded.success);
};

export const decodeTargetedMutationInputJson = (
  raw: string
): Result.Result<TargetedMutationInput, string> => {
  if (raw.length > MAX_TARGETED_MUTATION_JSON_CHARS)
    return Result.fail(
      `targeted-mutation input exceeds ${String(MAX_TARGETED_MUTATION_JSON_CHARS)} characters`
    );
  const parsed = parseStrictJson(raw);
  if (Result.isFailure(parsed)) return Result.fail(parsed.failure.message);
  const forbidden = findForbiddenKeysSorted(parsed.success);
  if (forbidden.length > 0)
    return Result.fail(
      `Disallowed prototype key(s) in input JSON: ${Arr.join(forbidden, ", ")}`
    );
  const decoded = decodeUnknownInput(
    canonicalizeObjectKeys(parsed.success),
    strict
  );
  return Result.isFailure(decoded)
    ? Result.fail(`Invalid targeted-mutation input: ${decoded.failure.message}`)
    : Result.succeed(decoded.success);
};

export const evaluateTargetedMutation = (
  raw: TargetedMutationInput
): TargetedMutationVerdict => {
  const checked = decodeChecked(raw, "input");
  return Result.isFailure(checked)
    ? checked.failure
    : evaluateDecoded(checked.success, checked.success.sources ?? []);
};

export const evaluateTargetedMutationWithSources = (input: {
  readonly input: TargetedMutationInput;
  readonly sources: ReadonlyArray<TargetedMutationSource>;
}): TargetedMutationVerdict => {
  const checked = decodeChecked(input.input, "input");
  return Result.isFailure(checked)
    ? checked.failure
    : evaluateDecoded(checked.success, input.sources);
};

export const evaluateTargetedMutationJson = (
  raw: string
): TargetedMutationVerdict => {
  if (raw.length > MAX_TARGETED_MUTATION_JSON_CHARS)
    return refuseTargetedMutationWithCode({
      message: `targeted-mutation input exceeds ${String(MAX_TARGETED_MUTATION_JSON_CHARS)} characters`,
      code: "oversized-input",
    });
  const parsed = parseStrictJson(raw);
  if (Result.isFailure(parsed))
    return refuseTargetedMutation(parsed.failure.message);
  const checked = decodeChecked(parsed.success, "input JSON");
  return Result.isFailure(checked)
    ? checked.failure
    : evaluateDecoded(checked.success, checked.success.sources ?? []);
};
