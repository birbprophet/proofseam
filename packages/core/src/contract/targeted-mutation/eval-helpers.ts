import { parse } from "@babel/parser";
import * as Arr from "effect/Array";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import { type JsAstNode, jsAstOps, type JsFnTarget } from "./js-ast.ts";
import { jsEditsOps } from "./js-edits.ts";
import { killOutputOps, type ParsedKillOutput } from "./kill-output.ts";
import { rustEditsOps } from "./rust-edits.ts";
import {
  type RustFnTarget,
  rustLexerOps,
  type RustToken,
} from "./rust-lexer.ts";
import {
  type AppliedMutationResult,
  type KillAttributionResult,
  MAX_TARGETED_MUTATION_MUTANTS,
  type MutationKillObservation,
  type NormalizedNumeric,
  type ReplacementEdit,
  schemaOps,
  type TargetedMutationEntry,
  type TargetedMutationFinding,
  type TargetedMutationInput,
  type TargetedMutationVerdict,
  type TargetedMutationViolationCode,
} from "./schema.ts";

type SelectFn = (
  edits: ReadonlyArray<ReplacementEdit>,
  occurrence: number | undefined,
  label: string
) => Result.Result<
  ReplacementEdit,
  readonly [TargetedMutationViolationCode, string]
>;

type MatchNumFn = (lit: NormalizedNumeric, from: NormalizedNumeric) => boolean;

const prepareRustSource = (
  source: string,
  entry: TargetedMutationEntry,
  symbol: string
): Result.Result<
  {
    readonly code: ReadonlyArray<RustToken>;
    readonly found: {
      readonly matches: ReadonlyArray<RustFnTarget>;
      readonly nonFunctionHits: number;
    };
  },
  AppliedMutationResult
> => {
  const scanned = rustLexerOps.scanRustTokens(source);
  if (Result.isFailure(scanned))
    return Result.fail(
      schemaOps.makeFailedApply(
        entry,
        "rust",
        "source-parse-error",
        scanned.failure
      )
    );
  const code = rustLexerOps.codeTokensOf(scanned.success);
  if (!rustLexerOps.checkRustBalancedDelims(code))
    return Result.fail(
      schemaOps.makeFailedApply(
        entry,
        "rust",
        "source-parse-error",
        `Unbalanced delimiters in Rust source ${entry.file}`
      )
    );
  const found = rustLexerOps.findRustTargets(code, symbol);
  if (found.matches.length === 0)
    return Result.fail(
      schemaOps.makeFailedApply(
        entry,
        "rust",
        found.nonFunctionHits > 0 ? "target-not-function" : "target-missing",
        found.nonFunctionHits > 0
          ? `Symbol ${symbol} in ${entry.file} is not a function`
          : `Function symbol ${symbol} not found in ${entry.file}`
      )
    );
  return Result.succeed({ code, found });
};

const pickRustFlipGuard = (
  source: string,
  code: ReadonlyArray<RustToken>,
  target: RustFnTarget,
  entry: Extract<TargetedMutationEntry, { readonly kind: "flipGuard" }>,
  symbol: string,
  select: SelectFn
): Result.Result<ReplacementEdit, AppliedMutationResult> => {
  const collected = rustEditsOps.collectRustGuardEdits(
    source,
    code,
    target,
    entry.mode ?? "auto"
  );
  if (Result.isFailure(collected))
    return Result.fail(
      schemaOps.makeFailedApply(
        entry,
        "rust",
        "mutation-parse-error",
        collected.failure
      )
    );
  const picked = select(
    collected.success,
    entry.occurrence,
    `guard in ${symbol}`
  );
  return Result.isFailure(picked)
    ? Result.fail(
        schemaOps.makeFailedApply(
          entry,
          "rust",
          picked.failure[0],
          picked.failure[1]
        )
      )
    : Result.succeed(picked.success);
};

const prepareJsProgram = (
  source: string,
  entry: TargetedMutationEntry,
  lang: "typescript" | "javascript"
): Result.Result<JsAstNode, AppliedMutationResult> => {
  let parsed;
  try {
    parsed = parse(source, jsAstOps.jsParserOptions(entry.file, lang));
  } catch (err) {
    return Result.fail(
      schemaOps.makeFailedApply(
        entry,
        lang,
        "source-parse-error",
        `Failed to parse ${entry.file}: ${err instanceof Error ? err.message : String(err)}`
      )
    );
  }
  if (parsed.errors.length > 0)
    return Result.fail(
      schemaOps.makeFailedApply(
        entry,
        lang,
        "source-parse-error",
        `Source ${entry.file} has syntax errors: ${parsed.errors[0]?.message ?? "parse error"}`
      )
    );
  const programNode: unknown = parsed.program;
  if (!jsAstOps.isJsNode(programNode))
    return Result.fail(
      schemaOps.makeFailedApply(
        entry,
        lang,
        "source-parse-error",
        `Failed to parse AST program for ${entry.file}`
      )
    );
  return Result.succeed(programNode);
};

const buildJsBodyProbe = (
  entry: Extract<TargetedMutationEntry, { readonly kind: "mutateFnBody" }>,
  target: JsFnTarget,
  lang: "typescript" | "javascript"
): Result.Result<
  { readonly text: string; readonly probeSource: string },
  AppliedMutationResult
> => {
  const trimmed = Str.trim(entry.body);
  if (trimmed === "")
    return Result.fail(
      schemaOps.makeFailedApply(
        entry,
        lang,
        "invalid-input",
        "Replacement function body must be non-blank"
      )
    );
  const isBlockText =
    Str.startsWith("{")(trimmed) && Str.endsWith("}")(trimmed);
  const text =
    target.isConciseArrow || isBlockText ? trimmed : `{ ${trimmed} }`;
  const isAsync = target.fnNode["async"] === true;
  const isGenerator = target.fnNode["generator"] === true;
  const probeSource = target.isConciseArrow
    ? `const __proofseam_probe__ = ${isAsync ? "async " : ""}() => ${text};`
    : `${isAsync ? "async " : ""}function${isGenerator ? "*" : ""} __proofseam_probe__() ${text}`;
  return Result.succeed({ text, probeSource });
};

const pickJsNonBodyEdit = (input: {
  readonly source: string;
  readonly entry: Extract<
    TargetedMutationEntry,
    { readonly kind: "flipGuard" | "replaceNumericLiteral" }
  >;
  readonly target: JsFnTarget;
  readonly lang: "typescript" | "javascript";
  readonly symbol: string;
  readonly select: SelectFn;
  readonly numericsMatch: MatchNumFn;
  readonly literalMatchesFrom: MatchNumFn;
}): Result.Result<ReplacementEdit, AppliedMutationResult> => {
  const { source, entry, target, lang, symbol, select } = input;
  if (entry.kind === "flipGuard") {
    const edits = jsEditsOps.collectJsGuardEdits(
      source,
      target.bodyNode,
      entry.mode ?? "auto"
    );
    const picked = select(edits, entry.occurrence, `guard in ${symbol}`);
    return Result.isFailure(picked)
      ? Result.fail(
          schemaOps.makeFailedApply(
            entry,
            lang,
            picked.failure[0],
            picked.failure[1]
          )
        )
      : Result.succeed(picked.success);
  }
  const fromNorm = schemaOps.parseNormalizedNumeric(entry.from, lang);
  const toNorm = schemaOps.parseNormalizedNumeric(entry.to, lang);
  if (fromNorm === undefined || toNorm === undefined)
    return Result.fail(
      schemaOps.makeFailedApply(
        entry,
        lang,
        "invalid-input",
        "Invalid numeric literal specification"
      )
    );
  if (input.numericsMatch(fromNorm, toNorm))
    return Result.fail(
      schemaOps.makeFailedApply(
        entry,
        lang,
        "noop-mutation",
        `Numeric literal replacement ${fromNorm.raw} -> ${toNorm.raw} is a no-op`
      )
    );
  const edits = jsEditsOps.collectJsNumericEdits(
    source,
    target.bodyNode,
    fromNorm,
    toNorm.raw,
    lang,
    input.literalMatchesFrom
  );
  const picked = select(
    edits,
    entry.occurrence,
    `numeric literal ${fromNorm.raw} in ${symbol}`
  );
  return Result.isFailure(picked)
    ? Result.fail(
        schemaOps.makeFailedApply(
          entry,
          lang,
          picked.failure[0],
          picked.failure[1]
        )
      )
    : Result.succeed(picked.success);
};

interface KillMeta {
  readonly id: string;
  readonly expectedInvariantId?: string;
  readonly expectedErrorCode?: string;
  readonly observedInvariantIds: ReadonlyArray<string>;
  readonly observedErrorCodes: ReadonlyArray<string>;
}

const checkKillPreconditions = (input: {
  readonly observation: MutationKillObservation;
  readonly expectCompileError?: boolean;
  readonly parsed: ParsedKillOutput;
  readonly meta: KillMeta;
  readonly hasExpectation: boolean;
}): KillAttributionResult | undefined => {
  const { observation, parsed, meta } = input;
  if (observation.setupError === true)
    return {
      ...meta,
      status: "COMPILE_OR_SETUP_ERROR",
      killed: false,
      reason: "mutant failed due to setup error instead of invariant kill",
    };
  if (observation.compileError === true && input.expectCompileError !== true)
    return {
      ...meta,
      status: "COMPILE_OR_SETUP_ERROR",
      killed: false,
      reason: "mutant failed due to compile error instead of invariant kill",
    };
  const outputText = observation.output ?? "";
  const isAllowedCompileError =
    input.expectCompileError === true &&
    !killOutputOps.isRuntimeCrash(outputText) &&
    (observation.compileError === true ||
      killOutputOps.isCompileError(outputText));
  if (parsed.genericCrash && !isAllowedCompileError)
    return {
      ...meta,
      status: "WRONG_KILL",
      killed: false,
      reason:
        "mutant exited non-zero from unrelated syntax/compile/runtime crash",
    };
  if (!input.hasExpectation)
    return {
      ...meta,
      status: "KILLED",
      killed: true,
      reason: `mutant killed with exit code ${String(observation.exitCode)}`,
    };
  return undefined;
};

const classifyMismatchKill = (input: {
  readonly meta: KillMeta;
  readonly parsed: ParsedKillOutput;
  readonly expectedInvariantId?: string;
  readonly expectedErrorCode?: string;
  readonly invOk: boolean;
  readonly errOk: boolean;
}): KillAttributionResult => {
  const { meta, parsed, expectedInvariantId, expectedErrorCode } = input;
  const otherInvariant = Arr.some(
    meta.observedInvariantIds,
    (x) => x !== expectedInvariantId
  );
  const otherErrorCode = Arr.some(
    meta.observedErrorCodes,
    (x) => x !== expectedErrorCode
  );
  const isMasked =
    !parsed.genericCrash &&
    ((expectedInvariantId !== undefined && !input.invOk && otherInvariant) ||
      (expectedErrorCode !== undefined && !input.errOk && otherErrorCode));
  if (isMasked)
    return {
      ...meta,
      status: "MASKED_KILL",
      killed: false,
      reason: "mutant was masked by a different invariant or error code",
    };
  return {
    ...meta,
    status: "WRONG_KILL",
    killed: false,
    reason: parsed.genericCrash
      ? "mutant exited non-zero from unrelated syntax/compile/setup crash"
      : "mutant exited non-zero without matching expected invariant/error attribution",
  };
};

const checkInputCaps = (
  input: TargetedMutationInput,
  refuse: (input: {
    readonly message: string;
    readonly code: TargetedMutationViolationCode;
  }) => TargetedMutationVerdict
): TargetedMutationVerdict | undefined => {
  if (input.mutants.length > MAX_TARGETED_MUTATION_MUTANTS)
    return refuse({
      message: `Too many mutants: ${String(input.mutants.length)} > ${String(MAX_TARGETED_MUTATION_MUTANTS)}`,
      code: "oversized-input",
    });
  if (
    input.observations !== undefined &&
    input.observations.length > MAX_TARGETED_MUTATION_MUTANTS
  )
    return refuse({
      message: `Too many observations: ${String(input.observations.length)} > ${String(MAX_TARGETED_MUTATION_MUTANTS)}`,
      code: "oversized-input",
    });
  return undefined;
};

const findDuplicateMutantIds = (
  mutants: ReadonlyArray<TargetedMutationEntry>,
  violations: Array<TargetedMutationFinding>
): ReadonlySet<string> => {
  const counts = new Map<string, number>();
  for (const m of mutants) {
    counts.set(m.id, (counts.get(m.id) ?? 0) + 1);
  }
  const dups = new Set<string>();
  for (const [id, count] of counts) {
    if (count > 1) dups.add(id);
  }
  for (const dupId of schemaOps.sortedUnique(dups)) {
    violations.push({
      code: "duplicate-id",
      target: dupId,
      message: `Duplicate mutant id: ${dupId}`,
    });
  }
  return dups;
};

const applyMutantForEval = (input: {
  readonly entry: TargetedMutationEntry;
  readonly duplicateSourcePaths: ReadonlySet<string>;
  readonly sourceMap: ReadonlyMap<string, string | null>;
  readonly mutations: Array<AppliedMutationResult>;
  readonly violations: Array<TargetedMutationFinding>;
  readonly applyFn: (arg: {
    readonly source: string;
    readonly entry: TargetedMutationEntry;
  }) => AppliedMutationResult;
}): void => {
  const { entry, duplicateSourcePaths, sourceMap, mutations, violations } =
    input;
  if (duplicateSourcePaths.has(entry.file)) {
    mutations.push(
      schemaOps.makeFailedApply(
        entry,
        entry.language ?? schemaOps.resolveLanguage(entry.file) ?? "auto",
        "duplicate-source-path",
        `Duplicate source path: ${entry.file}`
      )
    );
    return;
  }
  const content = sourceMap.get(entry.file);
  if (content === undefined || content === null) {
    mutations.push(
      schemaOps.makeFailedApply(
        entry,
        entry.language ?? schemaOps.resolveLanguage(entry.file) ?? "auto",
        "unresolved-source",
        `Source file missing or unreadable: ${entry.file}`
      )
    );
    violations.push({
      code: "unresolved-source",
      target: entry.id,
      file: entry.file,
      message: `Source file missing or unreadable: ${entry.file}`,
    });
    return;
  }
  const applied = input.applyFn({ source: content, entry });
  mutations.push(applied);
  if (!applied.applied) {
    violations.push({
      code: applied.errorCode ?? "invalid-input",
      target: entry.id,
      file: entry.file,
      message: applied.errorMessage ?? `Failed to apply mutation ${entry.id}`,
    });
  }
};

interface SharedCrashEntry {
  readonly id: string;
  readonly expectKey: string;
  readonly label: string;
}

const evaluateAllAttributions = (input: {
  readonly mutantById: ReadonlyMap<string, TargetedMutationEntry>;
  readonly duplicateObsIds: ReadonlySet<string>;
  readonly obsById: ReadonlyMap<string, MutationKillObservation>;
  readonly attributions: Array<KillAttributionResult>;
  readonly violations: Array<TargetedMutationFinding>;
  readonly evalAttr: (arg: {
    readonly id: string;
    readonly expectedInvariantId?: string;
    readonly expectedErrorCode?: string;
    readonly expectCompileError?: boolean;
    readonly observation: MutationKillObservation;
  }) => KillAttributionResult;
}): {
  readonly counts: {
    readonly killed: number;
    readonly survived: number;
    readonly wrongKills: number;
    readonly maskedKills: number;
    readonly compileOrSetupErrors: number;
    readonly timedOut: number;
    readonly unrun: number;
  };
  readonly sharedCrashBuckets: ReadonlyMap<
    string,
    ReadonlyArray<SharedCrashEntry>
  >;
} => {
  const counts = {
    killed: 0,
    survived: 0,
    wrongKills: 0,
    maskedKills: 0,
    compileOrSetupErrors: 0,
    timedOut: 0,
  };
  let unrun = 0;
  const sharedCrashBuckets = new Map<string, Array<SharedCrashEntry>>();
  for (const [id, entry] of input.mutantById) {
    if (input.duplicateObsIds.has(id)) {
      unrun += 1;
      input.attributions.push(
        killOutputOps.makeUnrunAttribution(
          id,
          entry,
          "duplicate kill observations rejected"
        )
      );
      continue;
    }
    const obs = input.obsById.get(id);
    if (obs === undefined) {
      unrun += 1;
      input.attributions.push(
        killOutputOps.makeUnrunAttribution(
          id,
          entry,
          "no kill observation provided"
        )
      );
      input.violations.push({
        code: "mutant-unrun",
        target: id,
        file: entry.file,
        message: `No kill observation provided for mutant ${id}`,
      });
      continue;
    }
    const attr = input.evalAttr({
      id,
      ...(entry.expectedInvariantId === undefined
        ? {}
        : { expectedInvariantId: entry.expectedInvariantId }),
      ...(entry.expectedErrorCode === undefined
        ? {}
        : { expectedErrorCode: entry.expectedErrorCode }),
      ...(entry.expectCompileError === undefined
        ? {}
        : { expectCompileError: entry.expectCompileError }),
      observation: obs,
    });
    input.attributions.push(attr);
    killOutputOps.recordAttributionOutcome(
      attr,
      id,
      entry.file,
      counts,
      input.violations
    );
    if (
      obs.exitCode !== 0 &&
      obs.timedOut !== true &&
      (entry.expectedInvariantId !== undefined ||
        entry.expectedErrorCode !== undefined)
    ) {
      const key = killOutputOps.failureSignature(obs);
      const expectKey = `${entry.expectedInvariantId ?? ""}|${entry.expectedErrorCode ?? ""}`;
      const label = entry.expectedInvariantId ?? entry.expectedErrorCode ?? "";
      const list = sharedCrashBuckets.get(key) ?? [];
      list.push({ id, expectKey, label });
      sharedCrashBuckets.set(key, list);
    }
  }
  return { counts: { ...counts, unrun }, sharedCrashBuckets };
};

export const evalHelpersOps = {
  applyMutantForEval,
  buildJsBodyProbe,
  checkInputCaps,
  checkKillPreconditions,
  classifyMismatchKill,
  evaluateAllAttributions,
  findDuplicateMutantIds,
  pickJsNonBodyEdit,
  pickRustFlipGuard,
  prepareJsProgram,
  prepareRustSource,
};
