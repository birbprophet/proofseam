import { assert } from "@effect/vitest";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Result from "effect/Result";
import * as S from "effect/Schema";

import type { Tape } from "../../tape-replay.fake.ts";

export const codesOf = (v: C.TotalitySeamVerdict) =>
  Arr.dedupe(Arr.map(v.violations, (f) => f.code));

export const assertValidVerdict = (v: C.TotalitySeamVerdict) => {
  assert.isTrue(Result.isSuccess(S.decodeResult(C.TotalitySeamVerdict)(v)));
  assert.strictEqual(v.accepted, v.violations.length === 0);
  assert.strictEqual(v.accepted, v.mode !== "rejected-invalid");
  assert.match(v.verdictDigest, /^sha256:[0-9a-f]{64}$/u);
};

const permute = <T>(t: Tape, xs: ReadonlyArray<T>): ReadonlyArray<T> => {
  const out = [...xs];
  for (let i = out.length - 1; i > 0; i -= 1) {
    const j = t.int(0, i);
    const a = out[i];
    const b = out[j];
    if (a !== undefined && b !== undefined) {
      out[i] = b;
      out[j] = a;
    }
  }
  return out;
};

export const totalitySeamOps = { permute };

export const assertMappingFault = ({
  inputCount,
  fault,
}: {
  readonly inputCount: number;
  readonly fault: number;
}): void => {
  if (fault === 0) {
    const v = C.evaluateTotalitySeam({
      schemaVersion: C.TOTALITY_SEAM_SCHEMA_VERSION,
      seamId: "mut/overflow",
      inputCount,
      outcome: { _tag: "mapped", outputCount: inputCount + 1 },
    });
    assertValidVerdict(v);
    assert.isFalse(v.accepted);
    assert.include(codesOf(v), "cardinality-overflow");
    return;
  }
  if (fault === 1) {
    const v = C.evaluateTotalitySeam({
      schemaVersion: C.TOTALITY_SEAM_SCHEMA_VERSION,
      seamId: "mut/dup-input-map",
      inputCount,
      outcome: {
        _tag: "mapped",
        outputCount: inputCount,
        itemMappings: Arr.makeBy(inputCount, (i) => ({
          inputIndex: i === 1 ? 0 : i,
          outputIndex: i,
        })),
      },
    });
    assertValidVerdict(v);
    assert.isFalse(v.accepted);
    assert.include(codesOf(v), "duplicate-input-index");
    assert.include(codesOf(v), "uncovered-input-index");
    return;
  }
  if (fault === 2) {
    const v = C.evaluateTotalitySeam({
      schemaVersion: C.TOTALITY_SEAM_SCHEMA_VERSION,
      seamId: "mut/dup-output-map",
      inputCount,
      outcome: {
        _tag: "mapped",
        outputCount: inputCount,
        itemMappings: Arr.makeBy(inputCount, (i) => ({
          inputIndex: i,
          outputIndex: i === 1 ? 0 : i,
        })),
      },
    });
    assertValidVerdict(v);
    assert.isFalse(v.accepted);
    assert.include(codesOf(v), "duplicate-output-index");
    assert.include(codesOf(v), "unattributed-partial-output");
    return;
  }
  if (fault === 3) {
    const v = C.evaluateTotalitySeam({
      schemaVersion: C.TOTALITY_SEAM_SCHEMA_VERSION,
      seamId: "mut/overlap",
      inputCount,
      outcome: {
        _tag: "mapped",
        outputCount: inputCount - 1,
        itemMappings: Arr.makeBy(inputCount - 1, (i) => ({
          inputIndex: i,
          outputIndex: i,
        })),
        rejections: [{ inputIndex: 0, reason: "collides" }],
      },
    });
    assertValidVerdict(v);
    assert.isFalse(v.accepted);
    assert.include(codesOf(v), "duplicate-input-index");
    return;
  }
  if (fault === 4) {
    const v = C.evaluateTotalitySeam({
      schemaVersion: C.TOTALITY_SEAM_SCHEMA_VERSION,
      seamId: "mut/out-of-range-map",
      inputCount,
      outcome: {
        _tag: "mapped",
        outputCount: inputCount,
        itemMappings: Arr.makeBy(inputCount, (i) => ({
          inputIndex: i === 0 ? inputCount : i,
          outputIndex: i,
        })),
      },
    });
    assertValidVerdict(v);
    assert.isFalse(v.accepted);
    assert.include(codesOf(v), "invalid-index");
    return;
  }
  if (fault === 5) {
    const v = C.evaluateTotalitySeam({
      schemaVersion: C.TOTALITY_SEAM_SCHEMA_VERSION,
      seamId: "mut/dup-reject",
      inputCount,
      outcome: {
        _tag: "rejected",
        rejections: [
          { inputIndex: 0, reason: "bad" },
          { inputIndex: 0, reason: "bad again" },
        ],
      },
    });
    assertValidVerdict(v);
    assert.isFalse(v.accepted);
    assert.include(codesOf(v), "duplicate-input-index");
    return;
  }
  if (fault === 6) {
    const v = C.evaluateTotalitySeam({
      schemaVersion: C.TOTALITY_SEAM_SCHEMA_VERSION,
      seamId: "mut/empty-rejections",
      inputCount,
      outcome: { _tag: "rejected", rejections: [] },
    });
    assertValidVerdict(v);
    assert.isFalse(v.accepted);
    assert.include(codesOf(v), "missing-rejection-attribution");
    return;
  }
  if (fault === 7) {
    const v = C.evaluateTotalitySeam({
      schemaVersion: C.TOTALITY_SEAM_SCHEMA_VERSION,
      seamId: "mut/blank-reason",
      inputCount,
      outcome: {
        _tag: "rejected",
        rejections: [{ inputIndex: 0, reason: "   " }],
      },
    });
    assertValidVerdict(v);
    assert.isFalse(v.accepted);
    assert.include(codesOf(v), "missing-rejection-attribution");

    const partialBlank = C.evaluateTotalitySeam({
      schemaVersion: C.TOTALITY_SEAM_SCHEMA_VERSION,
      seamId: "mut/blank-reason-mapped",
      inputCount,
      outcome: {
        _tag: "mapped",
        outputCount: inputCount - 1,
        itemMappings: Arr.makeBy(inputCount - 1, (i) => ({
          inputIndex: i + 1,
          outputIndex: i,
        })),
        rejections: [{ inputIndex: 0, reason: "   " }],
      },
    });
    assertValidVerdict(partialBlank);
    assert.isFalse(partialBlank.accepted);
    assert.strictEqual(partialBlank.silentDropCount, 1);
    assert.include(codesOf(partialBlank), "silent-drop");
    assert.include(codesOf(partialBlank), "missing-rejection-attribution");
    return;
  }
  const v = C.evaluateTotalitySeam({
    schemaVersion: C.TOTALITY_SEAM_SCHEMA_VERSION,
    seamId: "mut/out-of-range-reject",
    inputCount,
    outcome: {
      _tag: "rejected",
      rejections: [{ inputIndex: inputCount, reason: "oob" }],
    },
  });
  assertValidVerdict(v);
  assert.isFalse(v.accepted);
  assert.include(codesOf(v), "invalid-index");
};

export const assertFailClosedInputs = ({
  badCountIdx,
  allowEmpty,
}: {
  readonly badCountIdx: number;
  readonly allowEmpty: boolean;
}): void => {
  const badCounts = [
    Number.NaN,
    -1,
    -0,
    1.5,
    Number.POSITIVE_INFINITY,
    Number.NEGATIVE_INFINITY,
    Number.MAX_SAFE_INTEGER + 1,
  ];
  const badCount = badCounts[badCountIdx] ?? Number.NaN;
  const badIn = C.evaluateTotalitySeam({
    schemaVersion: C.TOTALITY_SEAM_SCHEMA_VERSION,
    seamId: "edge/bad-in",
    inputCount: badCount,
    outcome: { _tag: "mapped", outputCount: 0 },
  });
  assertValidVerdict(badIn);
  assert.isFalse(badIn.accepted);
  assert.include(codesOf(badIn), "invalid-input");

  const badOut = C.evaluateTotalitySeam({
    schemaVersion: C.TOTALITY_SEAM_SCHEMA_VERSION,
    seamId: "edge/bad-out",
    inputCount: 3,
    outcome: { _tag: "mapped", outputCount: badCount },
  });
  assertValidVerdict(badOut);
  assert.isFalse(badOut.accepted);
  assert.include(codesOf(badOut), "invalid-input");

  const emptyV = C.evaluateTotalitySeam({
    schemaVersion: C.TOTALITY_SEAM_SCHEMA_VERSION,
    seamId: "edge/empty",
    inputCount: 0,
    allowEmptyInput: allowEmpty,
    outcome: { _tag: "mapped", outputCount: 0 },
  });
  assertValidVerdict(emptyV);
  assert.strictEqual(emptyV.accepted, allowEmpty);
  if (!allowEmpty) assert.include(codesOf(emptyV), "empty-input");

  const dupJson =
    '{"schemaVersion":"totality-seam/1","seamId":"dup","inputCount":2,"inputCount":2,"outcome":{"_tag":"mapped","outputCount":2}}';
  const dupV = C.evaluateTotalitySeamJson(dupJson);
  assertValidVerdict(dupV);
  assert.isFalse(dupV.accepted);
  assert.include(codesOf(dupV), "invalid-input");

  const protoObj = {
    schemaVersion: C.TOTALITY_SEAM_SCHEMA_VERSION,
    seamId: "edge/proto",
    inputCount: 1,
    outcome: { _tag: "mapped", outputCount: 1 },
  };
  Object.defineProperty(protoObj, "__proto__", {
    value: { polluted: true },
    enumerable: true,
    configurable: true,
    writable: true,
  });
  const protoV = C.evaluateTotalitySeam(protoObj);
  assertValidVerdict(protoV);
  assert.isFalse(protoV.accepted);
  assert.include(codesOf(protoV), "invalid-input");

  const thrownV = C.verifyTotalityAdapter({
    seamId: "edge/throw",
    items: [1, 2],
    run: () => {
      throw new Error("codec panic");
    },
  });
  assertValidVerdict(thrownV);
  assert.isFalse(thrownV.accepted);
  assert.include(codesOf(thrownV), "runtime-error");

  const emptyAdapter = C.verifyTotalityAdapter({
    seamId: "edge/empty-adapter",
    target: "native-rust",
    tick: 7,
    seed: 9001,
    caseId: "case/empty-adapter",
    items: [],
    run: () => ({ _tag: "ok", items: [] }),
  });
  assertValidVerdict(emptyAdapter);
  assert.isFalse(emptyAdapter.accepted);
  assert.include(codesOf(emptyAdapter), "empty-input");
  const finding = emptyAdapter.violations[0];
  assert.isDefined(finding);
  assert.strictEqual(finding.target, "native-rust");
  assert.strictEqual(finding.tick, 7);
  assert.strictEqual(finding.seed, 9001);
  assert.strictEqual(finding.caseId, "case/empty-adapter");
  assert.isNotEmpty(finding.entity);
  assert.isNotEmpty(finding.field);
  assert.isNotEmpty(finding.expected);
  assert.isNotEmpty(finding.actual);

  const badSeed = C.evaluateTotalitySeam({
    schemaVersion: C.TOTALITY_SEAM_SCHEMA_VERSION,
    seamId: "edge/bad-seed",
    seed: -0,
    inputCount: 2,
    outcome: { _tag: "mapped", outputCount: 2 },
  });
  assertValidVerdict(badSeed);
  assert.isFalse(badSeed.accepted);
  assert.include(codesOf(badSeed), "invalid-input");
};
