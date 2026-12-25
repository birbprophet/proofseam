import * as Arr from "effect/Array";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as S from "effect/Schema";

import { canonicalJson } from "./receipt.ts";
import {
  digestSeamValue,
  encodeSeamValue,
  isNonBlankWellFormed,
  isPlainRecord,
  isSafeNat,
  isSafeSeed,
  NonBlankWellFormedString as NB,
  safeErrorText,
  SeamSeed,
} from "./seam-value.ts";
import { parseStrictJson } from "./strict-json.ts";
import { decodeStrict, kit, Nat, Sha256Digest as H } from "./text.ts";

export const TOTALITY_SEAM_SCHEMA_VERSION = "totality-seam/1" as const;

const { Struct: St, Array: A, Literal: L, Literals: Lit, optionalKey: Opt } = S;

const StrictNat = Nat.check(
  S.makeFilter((n: number) => !Object.is(n, -0) || "count cannot be -0")
);

export const TotalityItemMapping = St({
  inputIndex: StrictNat,
  outputIndex: StrictNat,
});
export type TotalityItemMapping = typeof TotalityItemMapping.Type;

export const TotalityRejection = St({
  inputIndex: StrictNat,
  reason: NB,
  code: Opt(NB),
});
export type TotalityRejection = typeof TotalityRejection.Type;

export const TotalitySeamOutcome = S.TaggedUnion({
  mapped: {
    outputCount: StrictNat,
    itemMappings: Opt(A(TotalityItemMapping)),
    rejections: Opt(A(TotalityRejection)),
  },
  rejected: {
    rejections: A(TotalityRejection),
  },
});
export type TotalitySeamOutcome = typeof TotalitySeamOutcome.Type;

export const TotalitySeamInput = St({
  schemaVersion: L(TOTALITY_SEAM_SCHEMA_VERSION),
  seamId: NB,
  target: Opt(NB),
  tick: Opt(StrictNat),
  seed: Opt(SeamSeed),
  caseId: Opt(NB),
  inputCount: StrictNat,
  allowEmptyInput: Opt(S.Boolean),
  outcome: TotalitySeamOutcome,
});
export type TotalitySeamInput = typeof TotalitySeamInput.Type;

export const decodeTotalitySeamInput = decodeStrict(TotalitySeamInput);

export const TotalitySeamViolationCode = Lit([
  "invalid-input",
  "empty-input",
  "silent-drop",
  "cardinality-overflow",
  "unattributed-partial-output",
  "missing-rejection-attribution",
  "invalid-index",
  "duplicate-input-index",
  "duplicate-output-index",
  "uncovered-input-index",
  "input-mutated",
  "runtime-error",
]);
export type TotalitySeamViolationCode = typeof TotalitySeamViolationCode.Type;

export const TotalitySeamFinding = St({
  code: TotalitySeamViolationCode,
  target: NB,
  tick: StrictNat,
  entity: NB,
  field: NB,
  expected: S.String,
  actual: S.String,
  seed: SeamSeed,
  caseId: NB,
  index: Opt(StrictNat),
  message: NB,
});
export type TotalitySeamFinding = typeof TotalitySeamFinding.Type;

interface RawFinding {
  readonly code: TotalitySeamViolationCode;
  readonly target: string;
  readonly index?: number;
  readonly expected?: string;
  readonly actual?: string;
  readonly message: string;
}

export const TotalitySeamMode = Lit([
  "cardinality-preserved",
  "explicit-rejection",
  "attributed-partition",
  "rejected-invalid",
]);
export type TotalitySeamMode = typeof TotalitySeamMode.Type;

export const TotalitySeamVerdict = St({
  schemaVersion: L(TOTALITY_SEAM_SCHEMA_VERSION),
  seamId: NB,
  accepted: S.Boolean,
  mode: TotalitySeamMode,
  inputCount: StrictNat,
  outputCount: StrictNat,
  rejectedCount: StrictNat,
  silentDropCount: StrictNat,
  violations: A(TotalitySeamFinding),
  verdictDigest: H,
}).check(
  S.makeFilter((v) =>
    v.accepted === (v.violations.length === 0) &&
    v.accepted === (v.mode !== "rejected-invalid")
      ? undefined
      : "accepted iff zero violations and valid mode"
  )
);
export type TotalitySeamVerdict = typeof TotalitySeamVerdict.Type;

interface WitnessMeta {
  readonly target: string;
  readonly tick: number;
  readonly seed: SeamSeed;
  readonly caseId: string;
}

const findingSortKey = (f: TotalitySeamFinding): string =>
  canonicalJson([f.code, f.target, f.field, f.index ?? -1, f.message]);

const buildVerdict = (input: {
  readonly seamId: string;
  readonly meta?: WitnessMeta;
  readonly candidateMode: TotalitySeamMode;
  readonly inputCount: number;
  readonly outputCount: number;
  readonly rejectedCount: number;
  readonly silentDropCount: number;
  readonly violations: ReadonlyArray<RawFinding>;
}): TotalitySeamVerdict => {
  const seamId = isNonBlankWellFormed(input.seamId) ? input.seamId : "<input>";
  const inputCount = isSafeNat(input.inputCount) ? input.inputCount : 0;
  const outputCount = isSafeNat(input.outputCount) ? input.outputCount : 0;
  const rejectedCount = isSafeNat(input.rejectedCount)
    ? input.rejectedCount
    : 0;
  const silentDropCount = isSafeNat(input.silentDropCount)
    ? input.silentDropCount
    : 0;
  const metaTarget =
    input.meta !== undefined && isNonBlankWellFormed(input.meta.target)
      ? input.meta.target
      : seamId;
  const metaTick =
    input.meta !== undefined && isSafeNat(input.meta.tick)
      ? input.meta.tick
      : 0;
  const metaSeed: SeamSeed =
    input.meta !== undefined && isSafeSeed(input.meta.seed)
      ? input.meta.seed
      : 0;
  const metaCaseId =
    input.meta !== undefined && isNonBlankWellFormed(input.meta.caseId)
      ? input.meta.caseId
      : seamId;
  const normalized: ReadonlyArray<TotalitySeamFinding> = Arr.map(
    input.violations,
    (f): TotalitySeamFinding => {
      const field = isNonBlankWellFormed(f.target) ? f.target : "<input>";
      const entity =
        f.index !== undefined ? `item[${String(f.index)}]` : "<batch>";
      return {
        code: f.code,
        target: metaTarget,
        tick: metaTick,
        entity,
        field,
        expected: f.expected ?? `inputCount=${String(inputCount)}`,
        actual:
          f.actual ??
          `outputCount=${String(outputCount)},rejectedCount=${String(rejectedCount)}`,
        seed: metaSeed,
        caseId: metaCaseId,
        ...(f.index === undefined ? {} : { index: f.index }),
        message: f.message,
      };
    }
  );
  const violations = kit.sortBy(normalized, findingSortKey);
  const accepted = violations.length === 0;
  const mode: TotalitySeamMode = accepted
    ? input.candidateMode
    : "rejected-invalid";
  return {
    schemaVersion: TOTALITY_SEAM_SCHEMA_VERSION,
    seamId,
    accepted,
    mode,
    inputCount,
    outputCount,
    rejectedCount,
    silentDropCount,
    violations,
    verdictDigest: digestSeamValue("totality-seam-verdict/1", {
      schemaVersion: TOTALITY_SEAM_SCHEMA_VERSION,
      seamId,
      accepted,
      mode,
      inputCount,
      outputCount,
      rejectedCount,
      silentDropCount,
      violations,
    }),
  };
};

const refuseInput = (
  seamId: string,
  message: string,
  code: TotalitySeamViolationCode = "invalid-input",
  meta?: WitnessMeta
): TotalitySeamVerdict =>
  buildVerdict({
    seamId,
    ...(meta === undefined ? {} : { meta }),
    candidateMode: "rejected-invalid",
    inputCount: 0,
    outputCount: 0,
    rejectedCount: 0,
    silentDropCount: 0,
    violations: [{ code, target: "<input>", message }],
  });

const ALLOWED_TOP_KEYS = new Set<string>([
  "schemaVersion",
  "seamId",
  "target",
  "tick",
  "seed",
  "caseId",
  "inputCount",
  "allowEmptyInput",
  "outcome",
]);

const ALLOWED_MAPPED_KEYS = new Set<string>([
  "_tag",
  "outputCount",
  "itemMappings",
  "rejections",
]);

const ALLOWED_REJECTED_KEYS = new Set<string>(["_tag", "rejections"]);

const ALLOWED_MAPPING_KEYS = new Set<string>(["inputIndex", "outputIndex"]);

const ALLOWED_REJECTION_KEYS = new Set<string>([
  "inputIndex",
  "reason",
  "code",
]);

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
  if (!isPlainRecord(raw))
    return refuseInput("<input>", "totality seam input must be a plain object");
  const seamIdRaw = Rec.has(raw, "seamId") ? raw["seamId"] : undefined;
  const seamId = isNonBlankWellFormed(seamIdRaw) ? seamIdRaw : "<input>";
  const targetRaw = Rec.has(raw, "target") ? raw["target"] : undefined;
  const tickRaw = Rec.has(raw, "tick") ? raw["tick"] : undefined;
  const seedRaw = Rec.has(raw, "seed") ? raw["seed"] : undefined;
  const caseIdRaw = Rec.has(raw, "caseId") ? raw["caseId"] : undefined;
  const meta: WitnessMeta = {
    target: isNonBlankWellFormed(targetRaw) ? targetRaw : seamId,
    tick: isSafeNat(tickRaw) ? tickRaw : 0,
    seed: isSafeSeed(seedRaw) ? seedRaw : 0,
    caseId: isNonBlankWellFormed(caseIdRaw) ? caseIdRaw : seamId,
  };
  for (const k of Rec.keys(raw)) {
    if (!ALLOWED_TOP_KEYS.has(k))
      return refuseInput(
        seamId,
        `unknown property ${k} on totality input`,
        "invalid-input",
        meta
      );
  }
  if (
    !Rec.has(raw, "schemaVersion") ||
    raw["schemaVersion"] !== TOTALITY_SEAM_SCHEMA_VERSION
  )
    return refuseInput(
      seamId,
      `schemaVersion must equal ${TOTALITY_SEAM_SCHEMA_VERSION}`,
      "invalid-input",
      meta
    );
  if (!isNonBlankWellFormed(seamIdRaw))
    return refuseInput(
      seamId,
      "seamId must be a non-blank well-formed string",
      "invalid-input",
      meta
    );
  if (targetRaw !== undefined && !isNonBlankWellFormed(targetRaw))
    return refuseInput(
      seamId,
      "target must be a non-blank well-formed string",
      "invalid-input",
      meta
    );
  if (tickRaw !== undefined && !isSafeNat(tickRaw))
    return refuseInput(
      seamId,
      "tick must be a non-negative safe integer",
      "invalid-input",
      meta
    );
  if (seedRaw !== undefined && !isSafeSeed(seedRaw))
    return refuseInput(
      seamId,
      "seed must be a safe integer (not -0) or non-blank string",
      "invalid-input",
      meta
    );
  if (caseIdRaw !== undefined && !isNonBlankWellFormed(caseIdRaw))
    return refuseInput(
      seamId,
      "caseId must be a non-blank well-formed string",
      "invalid-input",
      meta
    );
  const inputCount = Rec.has(raw, "inputCount") ? raw["inputCount"] : undefined;
  if (!isSafeNat(inputCount))
    return refuseInput(
      seamId,
      "inputCount must be a non-negative safe integer (not NaN, Infinity, -0, or fractional)",
      "invalid-input",
      meta
    );
  const allowEmptyRaw = Rec.has(raw, "allowEmptyInput")
    ? raw["allowEmptyInput"]
    : undefined;
  if (allowEmptyRaw !== undefined && typeof allowEmptyRaw !== "boolean")
    return refuseInput(
      seamId,
      "allowEmptyInput must be a boolean",
      "invalid-input",
      meta
    );
  const allowEmptyInput = allowEmptyRaw === true;
  const outcome = Rec.has(raw, "outcome") ? raw["outcome"] : undefined;
  if (!isPlainRecord(outcome))
    return refuseInput(
      seamId,
      "outcome must be a plain object",
      "invalid-input",
      meta
    );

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

export type TotalityAdapterResult<O> =
  | {
      readonly _tag: "ok";
      readonly items: ReadonlyArray<O>;
      readonly mappings?: ReadonlyArray<TotalityItemMapping>;
    }
  | {
      readonly _tag: "partial";
      readonly items: ReadonlyArray<O>;
      readonly mappings: ReadonlyArray<TotalityItemMapping>;
      readonly rejections: ReadonlyArray<TotalityRejection>;
    }
  | {
      readonly _tag: "rejected";
      readonly rejections: ReadonlyArray<TotalityRejection>;
    };

export interface VerifyTotalityAdapterInput<I, O> {
  readonly seamId: string;
  readonly target?: string;
  readonly tick?: number;
  readonly seed?: SeamSeed;
  readonly caseId?: string;
  readonly items: ReadonlyArray<I>;
  readonly allowEmptyInput?: boolean;
  readonly run: (items: ReadonlyArray<I>) => TotalityAdapterResult<O>;
}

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
  const res: unknown = executed.success;
  if (!isPlainRecord(res))
    return refuseInput(
      seamId,
      "adapter result must be a plain object",
      "invalid-input",
      meta
    );
  const tag = Rec.has(res, "_tag") ? res["_tag"] : undefined;
  const metaFields = {
    ...(input.target === undefined ? {} : { target: input.target }),
    ...(input.tick === undefined ? {} : { tick: input.tick }),
    ...(input.seed === undefined ? {} : { seed: input.seed }),
    ...(input.caseId === undefined ? {} : { caseId: input.caseId }),
    ...(input.allowEmptyInput === undefined
      ? {}
      : { allowEmptyInput: input.allowEmptyInput }),
  };
  let outcome:
    | { readonly _tag: "rejected"; readonly rejections: unknown }
    | {
        readonly _tag: "mapped";
        readonly outputCount: number;
        readonly itemMappings?: unknown;
        readonly rejections?: unknown;
      };
  if (tag === "rejected") {
    outcome = {
      _tag: "rejected",
      rejections: Rec.has(res, "rejections") ? res["rejections"] : undefined,
    };
  } else if (tag === "ok") {
    const outItems = Rec.has(res, "items") ? res["items"] : undefined;
    if (!Arr.isArray(outItems))
      return refuseInput(
        seamId,
        "ok adapter result items must be an array",
        "invalid-input",
        meta
      );
    const mappings = Rec.has(res, "mappings") ? res["mappings"] : undefined;
    outcome = {
      _tag: "mapped",
      outputCount: outItems.length,
      ...(mappings === undefined ? {} : { itemMappings: mappings }),
    };
  } else if (tag === "partial") {
    const outItems = Rec.has(res, "items") ? res["items"] : undefined;
    if (!Arr.isArray(outItems))
      return refuseInput(
        seamId,
        "partial adapter result items must be an array",
        "invalid-input",
        meta
      );
    outcome = {
      _tag: "mapped",
      outputCount: outItems.length,
      itemMappings: Rec.has(res, "mappings") ? res["mappings"] : undefined,
      rejections: Rec.has(res, "rejections") ? res["rejections"] : undefined,
    };
  } else {
    return refuseInput(
      seamId,
      'adapter result _tag must be "ok", "partial", or "rejected"',
      "invalid-input",
      meta
    );
  }
  const verdict = evaluateTotalitySeam({
    schemaVersion: TOTALITY_SEAM_SCHEMA_VERSION,
    seamId: input.seamId,
    inputCount: preCallInputCount,
    ...metaFields,
    outcome,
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
