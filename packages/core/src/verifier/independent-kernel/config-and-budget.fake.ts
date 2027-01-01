import { assert, it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as IK from "@proofseam/core/verifier/independent-kernel";
import * as A from "effect/Arbitrary";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as N from "effect/Number";
import * as S from "effect/Schema";

import { kcheckChecker } from "./fixtures.fake.ts";

export const registerConfigAndBudgetTests = (): void => {
  it.effect(
    "rejects quorum configs with duplicate backend kinds or fewer than two checkers",
    () =>
      Effect.gen(function* () {
        const kinds = A.schema(
          S.Literals(["proofseam-kcheck", "nanoda", "con-leche", "con-ron"])
        );
        let completed = 0;
        const verdict = yield* checkTape({
          seed: 0x0c_f9e1,
          runs: 80,
          gen: (t) => ({ seed: t.next(), size: t.int(0, 3) }),
          prop: ({ seed, size }) =>
            Effect.gen(function* () {
              const drawn = yield* A.sampleEffect(kinds, {
                seed,
                count: size,
              });
              const checkers = Arr.map(
                drawn,
                (kind, i): IK.IndependentKernelBinaryChecker => ({
                  kind,
                  kernelId: `${kind}-${String(i)}`,
                  kernelFamily: `${kind}-${String(i)}`,
                  command: `/opt/kernels/${kind}`,
                })
              );
              const distinct = new Set(drawn).size === drawn.length;
              const res = IK.checkCfg({ checkers });
              assert.strictEqual(res.ok, distinct && drawn.length >= 2);
              const kcheck = kcheckChecker("/opt/kernels/proofseam-kcheck");
              for (const kind of ["nanoda", "con-leche", "con-ron"] as const)
                for (const kernelId of ["peer-1", kcheck.kernelId])
                  assert.strictEqual(
                    IK.checkCfg({
                      checkers: [
                        kcheck,
                        { ...kcheck, kind, kernelId, kernelFamily: kind },
                      ],
                    }).ok,
                    kernelId === "peer-1"
                  );
              for (const requireCompare of [false, true])
                assert.strictEqual(
                  IK.checkCfg({
                    compareExportPath: "/opt/export.ndjson",
                    checkers: [
                      { ...kcheck, requireCompare },
                      {
                        ...kcheck,
                        kind: "con-leche",
                        kernelId: "peer-1",
                        kernelFamily: "con-leche",
                      },
                    ],
                  }).ok,
                  !requireCompare
                );
              const withKcheck = IK.checkCfg({
                checkers: [
                  kcheckChecker("/opt/kernels/proofseam-kcheck"),
                  ...Arr.filter(checkers, (c) => c.kind !== "proofseam-kcheck"),
                ],
              });
              const others = Arr.dedupe(
                Arr.filter(drawn, (k) => k !== "proofseam-kcheck")
              );
              assert.strictEqual(
                withKcheck.ok,
                others.length >= 1 &&
                  others.length ===
                    Arr.filter(drawn, (k) => k !== "proofseam-kcheck").length
              );
              assert.isFalse(
                IK.checkCfg({
                  checkers: [
                    {
                      ...kcheckChecker("/opt/kernels/proofseam-kcheck"),
                      requireCompare: true,
                    },
                    ...checkers,
                  ],
                }).ok
              );
              completed += 1;
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
        assert.strictEqual(completed, 80);
      })
  );

  it.effect(
    "binds the de Bruijn budget to measured TCB LOC rather than checker nominal LOC",
    () =>
      Effect.gen(function* () {
        const peerKinds = ["nanoda", "con-leche", "con-ron"] as const;
        let completed = 0;
        const verdict = yield* checkTape({
          seed: 0x0b_1d6e,
          runs: 80,
          gen: (t) => ({
            budget: t.int(-5, 2_600),
            measured: t.int(-5, 4_000),
            nominalA: t.int(0, 4) === 0 ? t.int(-2, 0) : t.int(1, 50_000),
            nominalB: t.int(0, 4) === 0 ? t.int(-2, 0) : t.int(1, 50_000),
            omitA: t.int(0, 2) === 0,
            omitB: t.int(0, 2) === 0,
            kindB: t.pick(peerKinds) ?? "nanoda",
          }),
          prop: ({
            budget,
            measured,
            nominalA,
            nominalB,
            omitA,
            omitB,
            kindB,
          }) =>
            Effect.sync(() => {
              const mk = (
                kind: IK.IndependentKernelBinaryKind,
                kernelId: string,
                nominalLoc: number | undefined
              ): IK.IndependentKernelBinaryChecker => ({
                kind,
                kernelId,
                kernelFamily: kernelId,
                command: `/opt/kernels/${kernelId}`,
                ...(nominalLoc === undefined ? {} : { nominalLoc }),
              });
              const checkers = [
                mk(
                  "proofseam-kcheck",
                  "kcheck-1",
                  omitA ? undefined : nominalA
                ),
                mk(kindB, `${kindB}-1`, omitB ? undefined : nominalB),
              ];
              const nominalOk = Arr.every(
                [...(omitA ? [] : [nominalA]), ...(omitB ? [] : [nominalB])],
                (n) => n > 0
              );
              const budgetOk =
                N.between(budget, {
                  minimum: 1,
                  maximum: C.DEFAULT_DE_BRUIJN_BUDGET_LOC,
                }) && nominalOk;
              assert.strictEqual(
                IK.checkCfg({ checkers, deBruijnBudgetLoc: budget }).ok,
                budgetOk
              );
              assert.strictEqual(
                IK.measuredTcbFits(measured, budget),
                measured >= 0 &&
                  N.between(budget, {
                    minimum: 1,
                    maximum: C.DEFAULT_DE_BRUIJN_BUDGET_LOC,
                  }) &&
                  measured <= budget
              );
              const validCheckers = [
                mk("proofseam-kcheck", "kcheck-1", 50_000),
                mk("nanoda", "nanoda-1", 300),
              ];
              assert.isTrue(IK.checkCfg({ checkers: validCheckers }).ok);
              assert.isTrue(
                IK.checkCfg({
                  checkers: [
                    mk("proofseam-kcheck", "kcheck-1", undefined),
                    mk("nanoda", "nanoda-1", 50_000),
                  ],
                }).ok
              );
              assert.isFalse(
                IK.checkCfg({
                  checkers: validCheckers,
                  deBruijnBudgetLoc: C.DEFAULT_DE_BRUIJN_BUDGET_LOC + 1,
                }).ok
              );
              assert.isFalse(
                IK.checkCfg({
                  checkers: [
                    mk("proofseam-kcheck", "kcheck-1", 0),
                    mk("nanoda", "nanoda-1", 300),
                  ],
                }).ok
              );
              assert.isFalse(
                IK.checkCfg({
                  checkers: [
                    mk("proofseam-kcheck", "kcheck-1", -1),
                    mk("nanoda", "nanoda-1", 300),
                  ],
                }).ok
              );
              assert.isFalse(
                IK.checkCfg({
                  checkers: [
                    mk("proofseam-kcheck", "kcheck-1", 1.5),
                    mk("nanoda", "nanoda-1", 300),
                  ],
                }).ok
              );
              assert.isFalse(IK.measuredTcbFits(-1, 100));
              assert.isFalse(IK.measuredTcbFits(Number.NaN, 100));
              assert.isFalse(IK.measuredTcbFits(10, 2_201));
              assert.isFalse(IK.measuredTcbFits(10, 0));
              assert.isTrue(IK.measuredTcbFits(2_200, 2_200));
              assert.isFalse(IK.measuredTcbFits(2_201, 2_200));
              completed += 1;
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
        assert.strictEqual(completed, 80);
      })
  );
};
