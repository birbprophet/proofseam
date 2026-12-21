import { assert, describe, it } from "@effect/vitest";
import * as C from "@proofseam/core/contract";
import * as Arbitrary from "effect/Arbitrary";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

const intIn = (min: number, max: number) =>
  Arbitrary.schema(S.Int.check(S.isBetween({ minimum: min, maximum: max })));

describe("@proofseam/core/contract CEGIS trajectory/1 MBT", () => {
  it.prop(
    "enforces SeamIrModule, decimals, --compare, CEGIS, and trajectory/1",
    [intIn(2, 20), intIn(1, 20), intIn(0, 10)],
    ([initial, total, killed]) => {
      const clampedKilled = Math.min(killed, total);
      const vac = {
        candidateId: S.decodeSync(C.CandidateId)(`c${String(initial)}`),
        preAndPostSat: true,
        preAndNotPostSat: true,
        mutantsTotal: total,
        mutantsKilled: clampedKilled,
      };
      assert.isTrue(S.is(C.VacuityReport)(vac));
      assert.isFalse(
        S.is(C.VacuityReport)({ ...vac, mutantsKilled: total + 1 })
      );
      const tr = JSON.stringify({
        schemaVersion: "trajectory/1",
        trajectoryId: `t${String(initial)}`,
        runId: "r1",
        moduleName: "A",
        promptHash: "h",
        initialCandidates: initial,
        rounds: [
          {
            round: 1,
            probeId: "p1",
            chosenOutcomeJson: "0",
            candidatesBefore: initial,
            candidatesAfter: 1,
            compilerDiagnostics: [],
          },
        ],
        outcome: "sealed",
        sealedSpecHash: "s1",
        vacuousFiltered: 0,
        tcbLoc: 640,
        recordedAtIso: "2026-12-10T05:00:00Z",
      });
      const decodeTr = (raw: string) =>
        Result.isSuccess(
          S.decodeResult(S.fromJsonString(C.CegisTrajectoryRecord))(raw)
        );
      assert.isTrue(decodeTr(tr));
      assert.isFalse(
        decodeTr(
          Str.replace("2026-12-10T05:00:00Z", "2026-02-30T00:00:00Z")(tr)
        )
      );
      assert.isFalse(decodeTr(Str.replace('"s1"', "null")(tr)));
      assert.isFalse(
        decodeTr(Str.replace('"candidatesAfter":1', '"candidatesAfter":2')(tr))
      );
    }
  );
});
