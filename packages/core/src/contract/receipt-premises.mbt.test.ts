import { assert, it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";
import * as Schema from "effect/Schema";

import {
  referenceDigest,
  referencePremiseTag,
} from "./receipt-reference.fake.ts";

const TIMEOUT = 30_000;
const TEXTS = ["0 < n", "p; premises=0", "a, b", "sorryAx", "α → β", "x\ny"];
const FAULTS = [
  "none",
  "unlisted",
  "untagged",
  "twice",
  "stale",
  "swapped",
  "repeated",
  "unlistedZero",
] as const;
type Fault = (typeof FAULTS)[number];

const tagged = (premises: ReadonlyArray<C.SurvivingPremise>) =>
  `lean4 kernel: axiom-free proof; ${referencePremiseTag(premises)}; mem=systemd; sandbox=bwrap`;

const faulty = (
  fault: Fault,
  premises: ReadonlyArray<C.SurvivingPremise>
): Pick<C.SurfaceClaim, "evidence" | "premises"> => {
  const evidence = tagged(premises);
  const [first, ...rest] = premises;
  switch (fault) {
    case "none":
      return { evidence, premises };
    case "unlisted":
      return { evidence };
    case "unlistedZero":
      return { evidence: tagged([]) };
    case "untagged":
      return { evidence: "lean4 kernel: axiom-free proof", premises };
    case "twice":
      return {
        evidence: `${evidence}; ${referencePremiseTag(premises)}`,
        premises,
      };
    case "stale":
      return { evidence, premises: rest };
    case "swapped":
      return {
        evidence,
        premises: first === undefined ? [] : [{ ...first, statement: "True" }],
      };
    case "repeated": {
      const doubled = [...premises, ...premises];
      return { evidence: tagged(doubled), premises: doubled };
    }
  }
};

it.effect(
  "accepts a premise list only when the claim evidence commits to exactly that list, and digests both",
  () =>
    Effect.gen(function* () {
      const seen = new Set<string>();
      const completedSound = new Set<string>();
      const completedUnsound = new Set<string>();
      const completedNoneSizes = new Set<number>();
      let expectedSoundRuns = 0;
      let expectedUnsoundRuns = 0;
      let completedSoundRuns = 0;
      let completedUnsoundRuns = 0;
      let completedVacuityChecks = 0;
      let completedVacuityConsistent = 0;
      let completedVacuityInconsistent = 0;
      let completedOlderSound = 0;
      let completedFreshSound = 0;
      const verdict = yield* checkTape({
        seed: 0x243_001,
        runs: 1_200,
        gen: (t) => ({
          fault: t.pick(FAULTS) ?? "none",
          size: t.int(0, 3),
          texts: Arr.makeBy(3, () => t.pick(TEXTS) ?? "True"),
          older: t.int(0, 1) === 1,
        }),
        prop: ({ fault, size, texts, older }) =>
          Effect.sync(() => {
            const premises = Arr.map(Arr.take(texts, size), (_, i) => ({
              binder: `h${String(i)}`,
              statement: texts[i] ?? "True",
              digest: C.sha256Digest(`${String(i)}-${texts[i] ?? ""}`),
            }));
            const legacy: C.SurfaceClaim = {
              name: "legacy",
              status: "proven",
              evidence: "lean4 kernel: axiom-free proof",
            };
            const receipt: C.VerificationReceipt = {
              moduleName: "Main",
              specHash: C.sha256Digest("spec"),
              backend: "lean4",
              toolchain: "tc",
              tcbLoc: 1,
              deBruijnBudgetLoc: 2_200,
              theoremCount: older ? 2 : 1,
              vacuity: [
                {
                  name: "main",
                  hypothesisCount: size,
                  status: size > 0 ? "unwitnessed" : "unconditioned",
                },
              ],
              claims: [
                ...(older ? [legacy] : []),
                { name: "main", status: "proven", ...faulty(fault, premises) },
              ],
            };
            const sound =
              fault === "none" ||
              (size === 0 && ["stale", "swapped", "repeated"].includes(fault));
            if (sound) expectedSoundRuns += 1;
            else expectedUnsoundRuns += 1;
            const label = JSON.stringify({ fault, size, texts });
            const decoded = Schema.decodeResult(C.VerificationReceipt)(receipt);
            assert.strictEqual(Result.isSuccess(decoded), sound, label);
            if (sound) {
              assert.strictEqual(
                C.premisesEvidence(premises),
                referencePremiseTag(premises),
                label
              );
              for (const status of ["unconditioned", "unwitnessed"] as const)
                for (const hypothesisCount of [0, 1, size])
                  for (const name of ["main", "legacy"]) {
                    const vacuity = [{ name, status, hypothesisCount }];
                    const consistent =
                      size === 0 ||
                      (name === "main" &&
                        status === "unwitnessed" &&
                        hypothesisCount > 0);
                    assert.strictEqual(
                      Schema.is(C.VerificationReceipt)({ ...receipt, vacuity }),
                      consistent,
                      label
                    );
                    completedVacuityChecks += 1;
                    if (consistent) completedVacuityConsistent += 1;
                    else completedVacuityInconsistent += 1;
                  }
              const digest = C.receiptDigest(receipt);
              assert.strictEqual(digest, referenceDigest(receipt), label);
              const bare: C.VerificationReceipt = {
                ...receipt,
                claims: Arr.map(receipt.claims, (claim) => ({
                  name: claim.name,
                  status: claim.status,
                  evidence: claim.evidence,
                })),
              };
              assert.notStrictEqual(C.receiptDigest(bare), digest, label);
              assert.strictEqual(
                C.receiptDigest(bare),
                referenceDigest(bare),
                label
              );
              completedSound.add(fault);
              if (fault === "none") completedNoneSizes.add(size);
              if (older) completedOlderSound += 1;
              else completedFreshSound += 1;
              completedSoundRuns += 1;
            } else {
              completedUnsound.add(fault);
              completedUnsoundRuns += 1;
            }
            seen.add(`${fault} ${String(sound)}`);
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      for (const fault of FAULTS)
        assert.isTrue(seen.has(`${fault} ${String(fault === "none")}`), fault);
      assert.isTrue(seen.has("repeated true"));
      assert.sameMembers(
        [...completedSound],
        ["none", "stale", "swapped", "repeated"]
      );
      assert.sameMembers(
        [...completedUnsound],
        [
          "unlisted",
          "untagged",
          "twice",
          "stale",
          "swapped",
          "repeated",
          "unlistedZero",
        ]
      );
      assert.sameMembers([...completedNoneSizes], [0, 1, 2, 3]);
      assert.isAtLeast(expectedSoundRuns, 1);
      assert.isAtLeast(expectedUnsoundRuns, 1);
      assert.strictEqual(completedSoundRuns, expectedSoundRuns);
      assert.strictEqual(completedUnsoundRuns, expectedUnsoundRuns);
      assert.strictEqual(completedSoundRuns + completedUnsoundRuns, 1_200);
      assert.strictEqual(completedVacuityChecks, expectedSoundRuns * 12);
      assert.isAtLeast(completedVacuityConsistent, 1);
      assert.isAtLeast(completedVacuityInconsistent, 1);
      assert.isAtLeast(completedOlderSound, 1);
      assert.isAtLeast(completedFreshSound, 1);
    }),
  TIMEOUT
);

it.effect(
  "accepts a forbidden-declaration list only when it is non-empty, sorted, and unique, and digests it without any claim",
  () =>
    Effect.gen(function* () {
      const seen = new Set<string>();
      let expectedSound = 0;
      let expectedUnsound = 0;
      let completedSound = 0;
      let completedUnsound = 0;
      const verdict = yield* checkTape({
        seed: 0x243_008,
        runs: 600,
        gen: (t) =>
          Arr.map(Arr.take([0, 1, 2], t.int(0, 3)), () => t.int(0, 3)),
        prop: (picks) =>
          Effect.sync(() => {
            const names = Arr.map(picks, (i) => `Seam.d${String(i)}`);
            const sound =
              picks.length > 0 &&
              Arr.every(picks, (n, i) => i === 0 || n > (picks[i - 1] ?? 9));
            if (sound) expectedSound += 1;
            else expectedUnsound += 1;
            const empty: C.VerificationReceipt = {
              moduleName: "Main",
              specHash: C.sha256Digest("spec"),
              backend: "lean4",
              toolchain: "tc",
              tcbLoc: 1,
              deBruijnBudgetLoc: 2_200,
              theoremCount: 0,
              claims: [],
            };
            const receipt = { ...empty, forbiddenDecls: names };
            const label = JSON.stringify(names);
            assert.strictEqual(
              Schema.is(C.VerificationReceipt)(receipt),
              sound,
              label
            );
            assert.strictEqual(
              C.receiptDigest(receipt),
              referenceDigest(receipt),
              label
            );
            assert.notStrictEqual(
              C.receiptDigest(receipt),
              C.receiptDigest(empty),
              label
            );
            if (sound) completedSound += 1;
            else completedUnsound += 1;
            seen.add(String(sound));
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      assert.isAtLeast(expectedSound, 1);
      assert.isAtLeast(expectedUnsound, 1);
      assert.strictEqual(completedSound, expectedSound);
      assert.strictEqual(completedUnsound, expectedUnsound);
      assert.strictEqual(completedSound + completedUnsound, 600);
      assert.sameMembers([...seen], ["true", "false"]);
    }),
  TIMEOUT
);
