import { assert, describe, it } from "@effect/vitest";
import { checkTape, exhaustive } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import {
  assertReceiptHmacCase,
  genReceiptHmacCase,
} from "./contract/receipt-hmac.fake.ts";

const candidateId = S.decodeSync(C.CandidateId);

describe("@proofseam/core/contract CEGIS trajectory/1 MBT", () => {
  it.effect(
    "accepts exactly the legal seam-run traces as trajectory/1",
    () =>
      Effect.gen(function* () {
        let completed = 0;
        const decodeTrajectory = S.decodeResult(
          S.fromJsonString(C.CegisTrajectoryRecord)
        );
        const reached = new Set<string>();
        const verdict = yield* checkTape({
          seed: 0x7a_ce01,
          runs: 2000,
          gen: (t) => {
            const rare = () => t.int(0, 11) === 0;
            const faults = new Set<string>();
            const fault = (name: string, bad: boolean) => {
              if (bad) faults.add(name);
            };
            const initial = t.int(0, 20);
            fault("no candidates", initial === 0);
            let left = initial;
            const rounds = Arr.map(Arr.take([0, 1, 2, 3], t.int(0, 4)), (i) => {
              const before = rare() ? t.int(0, 21) : left;
              const next = rare() ? 1 : t.int(1, Math.max(1, left - 1));
              const after = rare() ? left * t.int(0, 1) : next;
              const round = rare() ? i + 2 : i + 1;
              fault("round order", round !== i + 1);
              fault("round cap", i >= 3);
              fault("emptied", after === 0);
              fault("not narrowed", after > 0 && after >= before);
              fault("regrown", before > left);
              left = after;
              return {
                round,
                probeId: "p1",
                chosenOutcomeJson: "0",
                candidatesBefore: before,
                candidatesAfter: after,
                compilerDiagnostics: [],
              };
            });
            const ends = left === 1 ? "sealed" : "exhausted";
            const outcome =
              t.pick([ends, "rejected", "sealed", "exhausted"]) ?? ends;
            const sealed = (outcome === "sealed") !== rare();
            const early =
              left === 2 ? "sealed with 2 left" : `${outcome} early`;
            fault(early, outcome !== "rejected" && outcome !== ends);
            fault(
              sealed ? "stray hash" : "missing hash",
              sealed !== (outcome === "sealed")
            );
            const [year, month] = [t.int(2020, 2030), t.int(1, 12)];
            const day = t.int(27, 31);
            fault(
              "no such day",
              day > new Date(Date.UTC(year, month, 0)).getUTCDate()
            );
            const zone = rare() ? "+00:00" : "Z";
            fault("not UTC", zone !== "Z");
            if (faults.size === 0) {
              reached.add(`legal ${outcome}`);
              reached.add(`legal in ${rounds.length}`);
              reached.add(`legal from ${initial}`);
            } else if (faults.size === 1)
              for (const f of faults) reached.add(f);
            const date = `${year}-${Str.padStart(2, "0")(String(month))}-${day}`;
            const record = JSON.stringify({
              schemaVersion: "trajectory/1",
              trajectoryId: `t${String(initial)}`,
              runId: "r1",
              moduleName: "A",
              promptHash: "h",
              initialCandidates: initial,
              rounds,
              outcome,
              sealedSpecHash: sealed ? "s1" : null,
              vacuousFiltered: 0,
              tcbLoc: 640,
              recordedAtIso: `${date}T05:00:00${zone}`,
            });
            return { record, legal: faults.size === 0 };
          },
          prop: ({ record, legal }) =>
            Effect.sync(() => {
              const decoded = decodeTrajectory(record);
              assert.strictEqual(Result.isSuccess(decoded), legal);
              completed += 1;
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
        assert.strictEqual(completed, 2000);
        assert.sameMembers(
          [...reached],
          [
            ...Arr.makeBy(20, (i) => `legal from ${i + 1}`),
            "legal sealed",
            "legal exhausted",
            "legal rejected",
            "legal in 0",
            "legal in 1",
            "legal in 2",
            "legal in 3",
            "no candidates",
            "round order",
            "round cap",
            "emptied",
            "not narrowed",
            "regrown",
            "sealed early",
            "sealed with 2 left",
            "exhausted early",
            "stray hash",
            "missing hash",
            "no such day",
            "not UTC",
          ]
        );
      }),
    { timeout: 30_000 }
  );

  it.effect(
    "keeps every original trajectory and vacuity example",
    () =>
      Effect.gen(function* () {
        const pending = new Set(
          Arr.flatMap(Arr.range(2, 20), (initial) =>
            Arr.map(Arr.range(1, 20), (total) => ({ initial, total }))
          )
        );
        let completed = 0;
        const verdict = yield* checkTape({
          seed: 0x7a_ce02,
          runs: pending.size,
          gen: (t) => ({ drawn: t.pick([...pending]), killed: t.int(0, 10) }),
          prop: ({ drawn, killed }) =>
            Effect.sync(() => {
              assert.isDefined(drawn);
              const { initial, total } = drawn;
              const clampedKilled = Math.min(killed, total);
              const vac = {
                candidateId: candidateId(`c${String(initial)}`),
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
                  Str.replace(
                    "2026-12-10T05:00:00Z",
                    "2026-02-30T00:00:00Z"
                  )(tr)
                )
              );
              assert.isFalse(decodeTr(Str.replace('"s1"', "null")(tr)));
              assert.isFalse(
                decodeTr(
                  Str.replace('"candidatesAfter":1', '"candidatesAfter":2')(tr)
                )
              );
              for (const mutantsKilled of Arr.range(0, total))
                assert.isTrue(S.is(C.VacuityReport)({ ...vac, mutantsKilled }));
              pending.delete(drawn);
              completed += 1;
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
        assert.strictEqual(completed, 380);
        assert.strictEqual(pending.size, 0);
      }),
    { timeout: 30_000 }
  );
});

describe("VerificationReceipt provenance and HMAC MBT", () => {
  it.effect(
    "binds every receipt field, ignores claim and vacuity order, and fails closed on HMAC verification",
    () =>
      Effect.gen(function* () {
        let completed = 0;
        const verdict = yield* checkTape({
          seed: 0x484d_4143,
          runs: 120,
          gen: genReceiptHmacCase,
          prop: (sample) =>
            Effect.sync(() => {
              assertReceiptHmacCase(sample);
              completed += 1;
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
        assert.strictEqual(completed, 120);
      }),
    { timeout: 30_000 }
  );

  it.effect(
    "maps every gate verdict to its fail-closed exit code",
    () =>
      Effect.gen(function* () {
        const expected = {
          PASS_SEALED: 0,
          INFRA_ERROR: 1,
          IMPL_VIOLATION: 2,
          BOUNDARY_CHANGE: 3,
          VACUOUS_CHECK: 2,
          TRANSLATION_MISMATCH: 4,
        } as const;
        const verdict = yield* exhaustive({
          axes: {
            code: Rec.keys(expected),
          },
          prop: ({ code }) =>
            Effect.sync(() => {
              const actual = C.GATE_EXIT_CODES[code];
              assert.strictEqual(actual, expected[code], code);
              assert.strictEqual(actual === 0, code === "PASS_SEALED", code);
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      }),
    { timeout: 30_000 }
  );
});
