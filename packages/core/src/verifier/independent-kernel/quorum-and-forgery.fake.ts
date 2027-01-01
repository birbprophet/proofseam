import { assert, it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import type * as C from "@proofseam/core/contract";
import * as Q from "@proofseam/core/verifier/nanoda-quorum";
import * as VA from "@proofseam/core/verifier/verdict-axioms";
import * as A from "effect/Arbitrary";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import {
  bind,
  FORBIDDEN_AXIOMS,
  h,
  HDR,
  REQUIRED,
  validExport,
} from "./fixtures.fake.ts";

export const registerQuorumAndForgeryTests = (): void => {
  it.effect(
    "requires one unanimous vote per independent kernel including proofseam-kcheck",
    () =>
      Effect.gen(function* () {
        const required = [
          ...REQUIRED,
          {
            kernelId: "kcheck-1",
            kernelFamily: "proofseam-kcheck",
            toolchain: "lean",
          },
        ];
        const fault = A.schema(S.Literals(["reject", "timeout", "error"]));
        let completed = 0;
        const verdict = yield* checkTape({
          seed: 0x61_05,
          runs: 60,
          gen: (t) => ({ seed: t.next(), index: t.int(0, 2) }),
          prop: ({ seed, index }) =>
            Effect.gen(function* () {
              const [failure] = yield* A.sampleEffect(fault, {
                seed,
                count: 1,
              });
              assert.isDefined(failure);
              const artifact = validExport(`thm_${String(seed)}`);
              const reports = Arr.map(required, ({ kernelId }) => ({
                kernelId,
                verdict: "accept" as const,
                digest: artifact.expectedDigest,
                axioms: [],
              }));
              const evaluate = (
                votes: ReadonlyArray<typeof Q.NanodaReport.Type>,
                specs: ReadonlyArray<C.QuorumKernelSpec> = required
              ) =>
                Q.evaluateKernelQuorum({
                  artifact,
                  required: specs,
                  reports: votes,
                });
              const duplicate = reports[index];
              assert.isDefined(duplicate);
              assert.strictEqual(evaluate(Arr.reverse(reports)), "Proven");
              assert.strictEqual(
                evaluate(
                  Arr.map(reports, (r, i) =>
                    i === index ? { ...r, verdict: failure } : r
                  )
                ),
                failure === "reject" ? "Disagreement" : "Inconclusive"
              );
              assert.strictEqual(
                evaluate([...reports, duplicate]),
                "Inconclusive"
              );
              assert.strictEqual(
                evaluate(
                  Arr.map(reports, (r, i) =>
                    i === (index + 1) % 3 ? duplicate : r
                  )
                ),
                "Inconclusive"
              );
              assert.strictEqual(
                evaluate(reports.slice(0, 1), required.slice(0, 1)),
                "Inconclusive"
              );
              assert.strictEqual(
                evaluate(
                  reports,
                  Arr.map(required, (r, i) =>
                    i === 0 ? { ...r, kernelFamily: "proofseam-kcheck" } : r
                  )
                ),
                "Inconclusive"
              );
              assert.strictEqual(
                evaluate(
                  reports,
                  Arr.map(required, (r, i) =>
                    i === 0 ? { ...r, kernelId: "kcheck-1" } : r
                  )
                ),
                "Inconclusive"
              );
              completed += 1;
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
        assert.strictEqual(completed, 60);
      })
  );

  it.effect(
    "rejects forged exports, prohibited axioms, wildcard approvals, and quorum dissent",
    () =>
      Effect.gen(function* () {
        let completed = 0;
        const verdict = yield* checkTape({
          seed: 0x01ea_2410,
          runs: 120,
          gen: (t) => {
            const name = `thm_${String(t.int(1, 999))}`;
            const badAxiom = t.pick(FORBIDDEN_AXIOMS) ?? "Lean.ofReduceBool";
            const corruption = t.int(0, 6);
            const verdictB =
              t.pick(["reject", "timeout", "error"] as const) ?? "reject";
            return { name, badAxiom, corruption, verdictB };
          },
          prop: ({ name, badAxiom, corruption, verdictB }) =>
            Effect.sync(() => {
              const art = validExport(name);
              assert.isTrue(Q.validateLeanExportArtifact(art));
              const okA = {
                kernelId: "nanoda-1",
                verdict: "accept" as const,
                digest: art.expectedDigest,
                axioms: ["propext"],
              };
              const okB = { ...okA, kernelId: "con-leche-1" };
              assert.strictEqual(
                Q.evaluateNanodaQuorum({
                  artifact: art,
                  required: REQUIRED,
                  reports: [okA, okB],
                }),
                "Proven"
              );
              assert.strictEqual(
                Q.evaluateNanodaQuorum({
                  artifact: art,
                  required: Arr.map(REQUIRED, (k) => ({
                    ...k,
                    kernelFamily: "same",
                  })),
                  reports: [okA, okB],
                }),
                "Inconclusive"
              );
              assert.strictEqual(
                Q.evaluateNanodaQuorum({
                  artifact: art,
                  required: REQUIRED,
                  reports: [okA, { ...okB, axioms: [badAxiom] }],
                }),
                "Rejected"
              );
              assert.strictEqual(
                Q.evaluateNanodaQuorum({
                  artifact: art,
                  required: REQUIRED,
                  reports: [okA, { ...okB, digest: h("forged-digest") }],
                }),
                "Rejected"
              );
              assert.strictEqual(
                Q.evaluateNanodaQuorum({
                  artifact: art,
                  required: REQUIRED,
                  reports: [okA, { ...okB, verdict: verdictB }],
                }),
                verdictB === "reject" ? "Disagreement" : "Inconclusive"
              );
              const forgedPayloads: ReadonlyArray<string> = [
                Str.replace('"3.1.0"', '"9.9.9"')(art.payload),
                Str.replace('"sort":0', '"sort":0,"extra":1')(art.payload),
                `${art.payload}{"axiom":{"isUnsafe":false,"levelParams":[],"name":1,"type":0}}\n`,
                `${HDR}{"in":1,"str":{"pre":0,"str":"${badAxiom}"}}\n{"ie":0,"sort":0}\n{"axiom":{"isUnsafe":false,"levelParams":[],"name":1,"type":0}}\n`,
                Str.slice(0, -10)(art.payload),
                Str.replace('"value":0', '"value":99')(art.payload),
                `${HDR}{"in":1,"str":{"pre":0,"str":"propext"}}\n{"ie":0,"sort":0}\n{"axiom":{"isUnsafe":false,"levelParams":[],"name":1,"type":0}}\n`,
              ];
              const forged = bind(forgedPayloads[corruption] ?? "bad");
              assert.isFalse(Q.validateLeanExportArtifact(forged));
              assert.strictEqual(
                Q.evaluateNanodaQuorum({
                  artifact: forged,
                  required: REQUIRED,
                  reports: [
                    { ...okA, digest: forged.expectedDigest },
                    { ...okB, digest: forged.expectedDigest },
                  ],
                }),
                "Rejected"
              );
              assert.isFalse(
                S.is(VA.VerdictAxiomApproval)({
                  target: name,
                  kind: "axiom",
                  name: "sorryAx",
                  approvedBy: "reviewer",
                  reason: "bypass",
                })
              );
              assert.isFalse(
                S.is(VA.VerdictAxiomApproval)({
                  target: `${name}*`,
                  kind: "extern",
                  name: "ext",
                  approvedBy: "reviewer",
                  reason: "wildcard",
                })
              );
              assert.isTrue(VA.isForbiddenKernelAxiom(`${name}._native.run`));
              completed += 1;
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
        assert.strictEqual(completed, 120);
      })
  );
};
