import * as Arr from "effect/Array";
import * as Rec from "effect/Record";
import * as S from "effect/Schema";

import { canonicalJson } from "./receipt.ts";
import {
  digestSeamValue,
  isNonBlankWellFormed,
  isPlainRecord,
  isSafeNat,
  isSafeSeed,
  NonBlankWellFormedString as NB,
  SeamSeed,
} from "./seam-value.ts";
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

export interface RawFinding {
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

export interface WitnessMeta {
  readonly target: string;
  readonly tick: number;
  readonly seed: SeamSeed;
  readonly caseId: string;
}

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

const findingSortKey = (f: TotalitySeamFinding): string =>
  canonicalJson([f.code, f.target, f.field, f.index ?? -1, f.message]);

export const buildVerdict = (input: {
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

export const ALLOWED_MAPPED_KEYS = new Set<string>([
  "_tag",
  "outputCount",
  "itemMappings",
  "rejections",
]);

export const ALLOWED_REJECTED_KEYS = new Set<string>(["_tag", "rejections"]);

export const ALLOWED_MAPPING_KEYS = new Set<string>([
  "inputIndex",
  "outputIndex",
]);

export const ALLOWED_REJECTION_KEYS = new Set<string>([
  "inputIndex",
  "reason",
  "code",
]);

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

type ValidatedTopLevel =
  | {
      readonly ok: true;
      readonly seamId: string;
      readonly meta: WitnessMeta;
      readonly inputCount: number;
      readonly allowEmptyInput: boolean;
      readonly outcome: Record<string, unknown>;
    }
  | { readonly ok: false; readonly verdict: TotalitySeamVerdict };

type ExtractedAdapterOutcome =
  | {
      readonly ok: true;
      readonly outcome:
        | { readonly _tag: "rejected"; readonly rejections: unknown }
        | {
            readonly _tag: "mapped";
            readonly outputCount: number;
            readonly itemMappings?: unknown;
            readonly rejections?: unknown;
          };
    }
  | { readonly ok: false; readonly verdict: TotalitySeamVerdict };

export const totalitySeamOps = {
  refuseInput,
  validateTopLevel: (raw: unknown): ValidatedTopLevel => {
    if (!isPlainRecord(raw))
      return {
        ok: false,
        verdict: refuseInput(
          "<input>",
          "totality seam input must be a plain object"
        ),
      };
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
        return {
          ok: false,
          verdict: refuseInput(
            seamId,
            `unknown property ${k} on totality input`,
            "invalid-input",
            meta
          ),
        };
    }
    if (
      !Rec.has(raw, "schemaVersion") ||
      raw["schemaVersion"] !== TOTALITY_SEAM_SCHEMA_VERSION
    )
      return {
        ok: false,
        verdict: refuseInput(
          seamId,
          `schemaVersion must equal ${TOTALITY_SEAM_SCHEMA_VERSION}`,
          "invalid-input",
          meta
        ),
      };
    if (!isNonBlankWellFormed(seamIdRaw))
      return {
        ok: false,
        verdict: refuseInput(
          seamId,
          "seamId must be a non-blank well-formed string",
          "invalid-input",
          meta
        ),
      };
    if (targetRaw !== undefined && !isNonBlankWellFormed(targetRaw))
      return {
        ok: false,
        verdict: refuseInput(
          seamId,
          "target must be a non-blank well-formed string",
          "invalid-input",
          meta
        ),
      };
    if (tickRaw !== undefined && !isSafeNat(tickRaw))
      return {
        ok: false,
        verdict: refuseInput(
          seamId,
          "tick must be a non-negative safe integer",
          "invalid-input",
          meta
        ),
      };
    if (seedRaw !== undefined && !isSafeSeed(seedRaw))
      return {
        ok: false,
        verdict: refuseInput(
          seamId,
          "seed must be a safe integer (not -0) or non-blank string",
          "invalid-input",
          meta
        ),
      };
    if (caseIdRaw !== undefined && !isNonBlankWellFormed(caseIdRaw))
      return {
        ok: false,
        verdict: refuseInput(
          seamId,
          "caseId must be a non-blank well-formed string",
          "invalid-input",
          meta
        ),
      };
    const inputCount = Rec.has(raw, "inputCount")
      ? raw["inputCount"]
      : undefined;
    if (!isSafeNat(inputCount))
      return {
        ok: false,
        verdict: refuseInput(
          seamId,
          "inputCount must be a non-negative safe integer (not NaN, Infinity, -0, or fractional)",
          "invalid-input",
          meta
        ),
      };
    const allowEmptyRaw = Rec.has(raw, "allowEmptyInput")
      ? raw["allowEmptyInput"]
      : undefined;
    if (allowEmptyRaw !== undefined && typeof allowEmptyRaw !== "boolean")
      return {
        ok: false,
        verdict: refuseInput(
          seamId,
          "allowEmptyInput must be a boolean",
          "invalid-input",
          meta
        ),
      };
    const outcome = Rec.has(raw, "outcome") ? raw["outcome"] : undefined;
    if (!isPlainRecord(outcome))
      return {
        ok: false,
        verdict: refuseInput(
          seamId,
          "outcome must be a plain object",
          "invalid-input",
          meta
        ),
      };
    return {
      ok: true,
      seamId,
      meta,
      inputCount,
      allowEmptyInput: allowEmptyRaw === true,
      outcome,
    };
  },
  extractAdapterOutcome: (
    res: unknown,
    seamId: string,
    meta: WitnessMeta
  ): ExtractedAdapterOutcome => {
    if (!isPlainRecord(res))
      return {
        ok: false,
        verdict: refuseInput(
          seamId,
          "adapter result must be a plain object",
          "invalid-input",
          meta
        ),
      };
    const tag = Rec.has(res, "_tag") ? res["_tag"] : undefined;
    if (tag === "rejected") {
      return {
        ok: true,
        outcome: {
          _tag: "rejected",
          rejections: Rec.has(res, "rejections")
            ? res["rejections"]
            : undefined,
        },
      };
    }
    if (tag === "ok") {
      const outItems = Rec.has(res, "items") ? res["items"] : undefined;
      if (!Arr.isArray(outItems))
        return {
          ok: false,
          verdict: refuseInput(
            seamId,
            "ok adapter result items must be an array",
            "invalid-input",
            meta
          ),
        };
      const mappings = Rec.has(res, "mappings") ? res["mappings"] : undefined;
      return {
        ok: true,
        outcome: {
          _tag: "mapped",
          outputCount: outItems.length,
          ...(mappings === undefined ? {} : { itemMappings: mappings }),
        },
      };
    }
    if (tag === "partial") {
      const outItems = Rec.has(res, "items") ? res["items"] : undefined;
      if (!Arr.isArray(outItems))
        return {
          ok: false,
          verdict: refuseInput(
            seamId,
            "partial adapter result items must be an array",
            "invalid-input",
            meta
          ),
        };
      return {
        ok: true,
        outcome: {
          _tag: "mapped",
          outputCount: outItems.length,
          itemMappings: Rec.has(res, "mappings") ? res["mappings"] : undefined,
          rejections: Rec.has(res, "rejections")
            ? res["rejections"]
            : undefined,
        },
      };
    }
    return {
      ok: false,
      verdict: refuseInput(
        seamId,
        'adapter result _tag must be "ok", "partial", or "rejected"',
        "invalid-input",
        meta
      ),
    };
  },
};
