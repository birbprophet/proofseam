import * as Arr from "effect/Array";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";

import {
  encodeSeamValue,
  isNonBlankWellFormed,
  isPlainRecord,
  isSafeNat,
  isSafeSeed,
  safeErrorText,
} from "./seam-value.ts";
import { parseStrictJson } from "./strict-json.ts";
import {
  ALLOWED_MAPPED_KEYS,
  ALLOWED_MAPPING_KEYS,
  ALLOWED_REJECTED_KEYS,
  ALLOWED_REJECTION_KEYS,
  buildVerdict,
  type RawFinding,
  TOTALITY_SEAM_SCHEMA_VERSION,
  type TotalitySeamMode,
  totalitySeamOps,
  type TotalitySeamVerdict,
  type VerifyTotalityAdapterInput,
  type WitnessMeta,
} from "./totality-seam-schema.ts";

export {
  decodeTotalitySeamInput,
  TOTALITY_SEAM_SCHEMA_VERSION,
  TotalityItemMapping,
  TotalityRejection,
  TotalitySeamFinding,
  TotalitySeamInput,
  TotalitySeamMode,
  TotalitySeamOutcome,
  TotalitySeamVerdict,
  TotalitySeamViolationCode,
  type TotalityAdapterResult,
  type VerifyTotalityAdapterInput,
} from "./totality-seam-schema.ts";

const { extractAdapterOutcome, refuseInput, validateTopLevel } =
  totalitySeamOps;

const checkRejections = (
  rawRejections: unknown,
  inputCount: number,
  violations: Array<RawFinding>
): { readonly validUniqueIndices: Set<number>; readonly rawCount: number } => {
  const validUniqueIndices = new Set<number>();
  if (!Arr.isArray(rawRejections)) {
    violations.push({
      code: "invalid-input",
      target: "outcome.rejections",
      message: "rejections must be an array",
    });
    return { validUniqueIndices, rawCount: 0 };
  }
  for (let i = 0; i < rawRejections.length; i += 1) {
    const entry: unknown = rawRejections[i];
    const loc = `outcome.rejections[${String(i)}]`;
    if (!isPlainRecord(entry)) {
      violations.push({
        code: "invalid-input",
        target: loc,
        message: "rejection entry must be a plain object",
      });
      continue;
    }
    for (const k of Rec.keys(entry)) {
      if (!ALLOWED_REJECTION_KEYS.has(k))
        violations.push({
          code: "invalid-input",
          target: loc,
          message: `unknown property ${k} on rejection entry`,
        });
    }
    const idx = Rec.has(entry, "inputIndex") ? entry["inputIndex"] : undefined;
    const reason = Rec.has(entry, "reason") ? entry["reason"] : undefined;
    const code = Rec.has(entry, "code") ? entry["code"] : undefined;
    let entryValid = true;
    if (!isNonBlankWellFormed(reason)) {
      violations.push({
        code: "missing-rejection-attribution",
        target: loc,
        message: "rejection entry requires a non-blank well-formed reason",
      });
      entryValid = false;
    }
    if (code !== undefined && !isNonBlankWellFormed(code)) {
      violations.push({
        code: "invalid-input",
        target: loc,
        message: "rejection code must be a non-blank well-formed string",
      });
      entryValid = false;
    }
    if (!isSafeNat(idx) || idx >= inputCount) {
      violations.push({
        code: "invalid-index",
        target: loc,
        message: `rejection inputIndex out of range [0, ${String(Math.max(0, inputCount - 1))}]`,
      });
      continue;
    }
    if (validUniqueIndices.has(idx)) {
      violations.push({
        code: "duplicate-input-index",
        target: loc,
        index: idx,
        message: `duplicate rejected inputIndex ${String(idx)}`,
      });
      continue;
    }
    if (entryValid) validUniqueIndices.add(idx);
  }
  return { validUniqueIndices, rawCount: rawRejections.length };
};

const checkMappings = (
  rawMappings: unknown,
  inputCount: number,
  outputCount: number,
  rejectedInputs: ReadonlySet<number>,
  violations: Array<RawFinding>
): {
  readonly mappedInputs: Set<number>;
  readonly mappedOutputs: Set<number>;
  readonly rawCount: number;
} => {
  const mappedInputs = new Set<number>();
  const mappedOutputs = new Set<number>();
  if (!Arr.isArray(rawMappings)) {
    violations.push({
      code: "invalid-input",
      target: "outcome.itemMappings",
      message: "itemMappings must be an array",
    });
    return { mappedInputs, mappedOutputs, rawCount: 0 };
  }
  for (let i = 0; i < rawMappings.length; i += 1) {
    const entry: unknown = rawMappings[i];
    const loc = `outcome.itemMappings[${String(i)}]`;
    if (!isPlainRecord(entry)) {
      violations.push({
        code: "invalid-input",
        target: loc,
        message: "item mapping entry must be a plain object",
      });
      continue;
    }
    for (const k of Rec.keys(entry)) {
      if (!ALLOWED_MAPPING_KEYS.has(k))
        violations.push({
          code: "invalid-input",
          target: loc,
          message: `unknown property ${k} on item mapping`,
        });
    }
    const inIdx = Rec.has(entry, "inputIndex")
      ? entry["inputIndex"]
      : undefined;
    const outIdx = Rec.has(entry, "outputIndex")
      ? entry["outputIndex"]
      : undefined;
    if (!isSafeNat(inIdx) || inIdx >= inputCount) {
      violations.push({
        code: "invalid-index",
        target: loc,
        message: `mapping inputIndex out of range [0, ${String(Math.max(0, inputCount - 1))}]`,
      });
    } else if (mappedInputs.has(inIdx)) {
      violations.push({
        code: "duplicate-input-index",
        target: loc,
        index: inIdx,
        message: `duplicate mapped inputIndex ${String(inIdx)}`,
      });
    } else if (rejectedInputs.has(inIdx)) {
      violations.push({
        code: "duplicate-input-index",
        target: loc,
        index: inIdx,
        message: `inputIndex ${String(inIdx)} appears in both itemMappings and rejections`,
      });
    } else {
      mappedInputs.add(inIdx);
    }
    if (!isSafeNat(outIdx) || outIdx >= outputCount) {
      violations.push({
        code: "invalid-index",
        target: loc,
        message: `mapping outputIndex out of range [0, ${String(Math.max(0, outputCount - 1))}]`,
      });
    } else if (mappedOutputs.has(outIdx)) {
      violations.push({
        code: "duplicate-output-index",
        target: loc,
        index: outIdx,
        message: `duplicate mapped outputIndex ${String(outIdx)}`,
      });
    } else {
      mappedOutputs.add(outIdx);
    }
  }
  return { mappedInputs, mappedOutputs, rawCount: rawMappings.length };
};

export const evaluateTotalitySeam = (raw: unknown): TotalitySeamVerdict => {
  const top = validateTopLevel(raw);
  if (!top.ok) return top.verdict;
  const { seamId, meta, inputCount, allowEmptyInput, outcome } = top;

  const violations: Array<RawFinding> = [];
  if (inputCount === 0 && !allowEmptyInput) {
    violations.push({
      code: "empty-input",
      target: "inputCount",
      message:
        "degenerate empty input (inputCount === 0) is rejected unless allowEmptyInput is true",
    });
  }

  const tag = Rec.has(outcome, "_tag") ? outcome["_tag"] : undefined;
  if (tag === "rejected") {
    for (const k of Rec.keys(outcome)) {
      if (!ALLOWED_REJECTED_KEYS.has(k))
        violations.push({
          code: "invalid-input",
          target: "outcome",
          message: `unknown property ${k} on rejected outcome`,
        });
    }
    const rawRejections = Rec.has(outcome, "rejections")
      ? outcome["rejections"]
      : undefined;
    const { validUniqueIndices, rawCount } = checkRejections(
      rawRejections,
      inputCount,
      violations
    );
    if (rawCount === 0) {
      violations.push({
        code: "missing-rejection-attribution",
        target: "outcome.rejections",
        message:
          "explicit rejection outcome must identify at least one rejected index and reason",
      });
    }
    return buildVerdict({
      seamId,
      meta,
      candidateMode: "explicit-rejection",
      inputCount,
      outputCount: 0,
      rejectedCount: validUniqueIndices.size,
      silentDropCount: 0,
      violations,
    });
  }

  if (tag !== "mapped") {
    return refuseInput(
      seamId,
      'outcome._tag must be "mapped" or "rejected"',
      "invalid-input",
      meta
    );
  }

  for (const k of Rec.keys(outcome)) {
    if (!ALLOWED_MAPPED_KEYS.has(k))
      violations.push({
        code: "invalid-input",
        target: "outcome",
        message: `unknown property ${k} on mapped outcome`,
      });
  }

  const outputCount = Rec.has(outcome, "outputCount")
    ? outcome["outputCount"]
    : undefined;
  if (!isSafeNat(outputCount)) {
    return refuseInput(
      seamId,
      "outcome.outputCount must be a non-negative safe integer (not NaN, Infinity, -0, or fractional)",
      "invalid-input",
      meta
    );
  }

  const hasRejections =
    Rec.has(outcome, "rejections") && outcome["rejections"] !== undefined;
  const rejectedResult = hasRejections
    ? checkRejections(outcome["rejections"], inputCount, violations)
    : { validUniqueIndices: new Set<number>(), rawCount: 0 };
  const validRejectedCount = rejectedResult.validUniqueIndices.size;

  const hasMappings =
    Rec.has(outcome, "itemMappings") && outcome["itemMappings"] !== undefined;
  const mappingResult = hasMappings
    ? checkMappings(
        outcome["itemMappings"],
        inputCount,
        outputCount,
        rejectedResult.validUniqueIndices,
        violations
      )
    : undefined;

  const accounted = outputCount + validRejectedCount;
  const silentDropCount = accounted < inputCount ? inputCount - accounted : 0;

  if (outputCount > inputCount || accounted > inputCount) {
    violations.push({
      code: "cardinality-overflow",
      target: "outcome.outputCount",
      message: `accounted items (${String(outputCount)} output + ${String(validRejectedCount)} rejected) exceed inputCount (${String(inputCount)})`,
    });
  }

  if (silentDropCount > 0) {
    violations.push({
      code: "silent-drop",
      target: "outcome.outputCount",
      message: `silently dropped ${String(silentDropCount)} of ${String(inputCount)} items without explicit rejection attribution`,
    });
  }

  const isPartial = outputCount > 0 && validRejectedCount > 0;
  if (isPartial && !hasMappings) {
    violations.push({
      code: "unattributed-partial-output",
      target: "outcome.itemMappings",
      message:
        "partial output with rejections requires complete itemMappings attributing every output index",
    });
  }

  if (mappingResult !== undefined) {
    if (
      mappingResult.rawCount !== outputCount ||
      mappingResult.mappedOutputs.size !== outputCount
    ) {
      violations.push({
        code: "unattributed-partial-output",
        target: "outcome.itemMappings",
        message: `itemMappings must bijectively cover all ${String(outputCount)} output indices`,
      });
    }
    if (mappingResult.mappedInputs.size + validRejectedCount < inputCount) {
      violations.push({
        code: "uncovered-input-index",
        target: "outcome.itemMappings",
        message: `itemMappings and rejections cover ${String(mappingResult.mappedInputs.size + validRejectedCount)} of ${String(inputCount)} input indices`,
      });
    }
  }

  const candidateMode: TotalitySeamMode =
    validRejectedCount === 0 ? "cardinality-preserved" : "attributed-partition";

  return buildVerdict({
    seamId,
    meta,
    candidateMode,
    inputCount,
    outputCount,
    rejectedCount: validRejectedCount,
    silentDropCount,
    violations,
  });
};

export const evaluateTotalitySeamJson = (raw: string): TotalitySeamVerdict => {
  const parsed = parseStrictJson(raw);
  if (Result.isFailure(parsed))
    return refuseInput("<input>", parsed.failure.message);
  return evaluateTotalitySeam(parsed.success);
};

export const verifyTotalityAdapter = <I, O>(
  input: VerifyTotalityAdapterInput<I, O>
): TotalitySeamVerdict => {
  if (!isPlainRecord(input))
    return refuseInput(
      "<input>",
      "adapter verification input must be an object"
    );
  const seamId = isNonBlankWellFormed(input.seamId) ? input.seamId : "<input>";
  const meta: WitnessMeta = {
    target: isNonBlankWellFormed(input.target) ? input.target : seamId,
    tick: isSafeNat(input.tick) ? input.tick : 0,
    seed: isSafeSeed(input.seed) ? input.seed : 0,
    caseId: isNonBlankWellFormed(input.caseId) ? input.caseId : seamId,
  };
  const rawItems: unknown = input.items;
  if (!Arr.isArray(rawItems))
    return refuseInput(seamId, "items must be an array", "invalid-input", meta);
  if (typeof input.run !== "function")
    return refuseInput(seamId, "run must be a function", "invalid-input", meta);
  const preCallItems: ReadonlyArray<I> = Arr.copy(input.items);
  const preCallInputCount = preCallItems.length;
  const preCallEncodings = Arr.map(preCallItems, (item) =>
    encodeSeamValue(item)
  );
  if (preCallInputCount === 0 && input.allowEmptyInput !== true) {
    return buildVerdict({
      seamId,
      meta,
      candidateMode: "rejected-invalid",
      inputCount: 0,
      outputCount: 0,
      rejectedCount: 0,
      silentDropCount: 0,
      violations: [
        {
          code: "empty-input",
          target: "items",
          message:
            "degenerate empty input (items.length === 0) is rejected unless allowEmptyInput is true",
        },
      ],
    });
  }
  const frozenInputItems: ReadonlyArray<I> = Object.freeze(
    Arr.copy(preCallItems)
  );
  const executed = Result.try({
    try: () => input.run(frozenInputItems),
    catch: safeErrorText,
  });
  if (Result.isFailure(executed)) {
    return buildVerdict({
      seamId,
      meta,
      candidateMode: "rejected-invalid",
      inputCount: preCallInputCount,
      outputCount: 0,
      rejectedCount: 0,
      silentDropCount: 0,
      violations: [
        {
          code: "runtime-error",
          target: "run",
          message: executed.failure,
        },
      ],
    });
  }
  const extracted = extractAdapterOutcome(executed.success, seamId, meta);
  if (!extracted.ok) return extracted.verdict;
  const metaFields = {
    ...(input.target === undefined ? {} : { target: input.target }),
    ...(input.tick === undefined ? {} : { tick: input.tick }),
    ...(input.seed === undefined ? {} : { seed: input.seed }),
    ...(input.caseId === undefined ? {} : { caseId: input.caseId }),
    ...(input.allowEmptyInput === undefined
      ? {}
      : { allowEmptyInput: input.allowEmptyInput }),
  };
  const verdict = evaluateTotalitySeam({
    schemaVersion: TOTALITY_SEAM_SCHEMA_VERSION,
    seamId: input.seamId,
    inputCount: preCallInputCount,
    ...metaFields,
    outcome: extracted.outcome,
  });
  let mutationReason: string | undefined;
  if (input.items.length !== preCallInputCount) {
    mutationReason = `adapter mutated input items length from ${String(preCallInputCount)} to ${String(input.items.length)}`;
  } else {
    for (let i = 0; i < preCallInputCount; i += 1) {
      if (!Object.is(input.items[i], preCallItems[i])) {
        mutationReason = `adapter mutated input item identity at index ${String(i)}`;
        break;
      }
      if (encodeSeamValue(preCallItems[i]) !== preCallEncodings[i]) {
        mutationReason = `adapter mutated input item value at index ${String(i)}`;
        break;
      }
    }
  }
  if (mutationReason !== undefined) {
    return buildVerdict({
      seamId: verdict.seamId,
      meta,
      candidateMode: "rejected-invalid",
      inputCount: preCallInputCount,
      outputCount: verdict.outputCount,
      rejectedCount: verdict.rejectedCount,
      silentDropCount: verdict.silentDropCount,
      violations: [
        ...Arr.map(verdict.violations, (v): RawFinding => ({
          code: v.code,
          target: v.field,
          ...(v.index === undefined ? {} : { index: v.index }),
          expected: v.expected,
          actual: v.actual,
          message: v.message,
        })),
        {
          code: "input-mutated",
          target: "items",
          expected: `immutable input snapshot (length=${String(preCallInputCount)})`,
          actual: `length=${String(input.items.length)}`,
          message: mutationReason,
        },
      ],
    });
  }
  return verdict;
};
