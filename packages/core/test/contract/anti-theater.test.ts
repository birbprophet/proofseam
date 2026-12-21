import { assert, describe, it } from "@effect/vitest";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Result from "effect/Result";
import * as S from "effect/Schema";

const surface = {
  productionEntries: [0],
  calls: [[0, 1]] as ReadonlyArray<readonly [number, number]>,
  verifiedFunction: 1,
  verifiedOutputField: 2,
  flows: [[2, 3]] as ReadonlyArray<readonly [number, number]>,
  liveSinks: [3],
};
const base: C.AntiTheaterReceipt = {
  premise: [1, 2],
  witness: 1,
  kind: "universal",
  surface,
  ratio: { mutantsKilled: 95, mutantsTotal: 100, minPct: 95 },
  observed: "proven",
  claimed: "proven",
  ledger: {
    entries: [
      { id: 1, active: true },
      { id: 2, active: false },
    ],
    differentialWitnesses: [1],
    humanSignOffs: [],
  },
  source: "kernel",
  replayDigest: "replay",
  baseHash: "h",
  headHash: "h",
};
const refused = (receipt: C.AntiTheaterReceipt, check: string) => {
  const v = C.acceptAntiTheaterReceipt(receipt);
  assert.isTrue(!v.accepted && Arr.some(v.refusals, (r) => r.check === check));
};

describe("AntiTheaterReceipt gate", () => {
  it("accepts the clean baseline and rejects every single-check violation", () => {
    const v = C.acceptAntiTheaterReceipt(base);
    assert.isTrue(v.accepted && v.refusals.length === 0);
    refused({ ...base, witness: null }, "non-vacuity");
    refused({ ...base, witness: 3 }, "non-vacuity");
    refused({ ...base, kind: "groundRfl" }, "universal-statement");
    refused(
      { ...base, surface: { ...surface, flows: [], liveSinks: [4] } },
      "callgraph-binding"
    );
    refused(
      { ...base, ratio: { mutantsKilled: 90, mutantsTotal: 100, minPct: 95 } },
      "mutant-floor"
    );
    refused(
      { ...base, ledger: { ...base.ledger, differentialWitnesses: [] } },
      "assumptions-closed"
    );
    refused({ ...base, source: "static" }, "kernel-replay");
    refused({ ...base, headHash: "changed" }, "digest-integrity");
  });

  it("decodes strictly and enforces verdict consistency", () => {
    assert.isTrue(
      S.is(C.AntiTheaterReceipt)(base) &&
        Result.isFailure(
          C.decodeAntiTheaterReceipt({ ...base, extra: true })
        ) &&
        !S.is(C.AntiTheaterReceipt)({ ...base, premise: ["\uD800"] }) &&
        !S.is(C.AntiTheaterVerdict)({
          accepted: true,
          refusals: [{ check: "kernel-replay", reason: "no" }],
        }) &&
        S.is(C.AntiTheaterVerdict)({ accepted: true, refusals: [] })
    );
  });
});
