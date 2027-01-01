import { assert, it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";

import * as C from "../fault-strength-diff.ts";
import { sha256Digest } from "../text.ts";
import {
  codesOf,
  evaluateBoth,
  type Fault,
  faultDiffOps,
  genWorld,
  makeWaiver,
  toManifest,
} from "./fixtures.fake.ts";

const { makeInput, replaceFirstInSuite } = faultDiffOps;

export const registerWaivers = (): void => {
  it.effect(
    "enforces exact pinned waivers and rejects whitespace-padded, forged, wildcard, duplicate, and stale waivers",
    () =>
      Effect.gen(function* () {
        const verdict = yield* checkTape({
          seed: 0x0285_1003,
          runs: 80,
          gen: (t) => genWorld(t),
          prop: (w) =>
            Effect.sync(() => {
              const s0 = Arr.getUnsafe(w.suites, 0);
              const f0 = Arr.getUnsafe(s0.breaks, 0);
              const base = toManifest(w);
              const weakFault: Fault = {
                file: f0.file,
                find: f0.find,
                replace: "if (false) return refuse();",
              };
              const weakHead = toManifest(
                replaceFirstInSuite(w, 0, 0, weakFault)
              );

              const validWaiver = makeWaiver({
                suite: s0.path,
                file: f0.file,
                baseFind: f0.find,
                baseReplace: f0.replace,
                headFind: weakFault.find,
                headReplace: weakFault.replace,
              });
              const accepted = evaluateBoth(
                makeInput(base, weakHead, [validWaiver])
              );
              assert.isTrue(
                accepted.accepted,
                JSON.stringify(accepted.findings)
              );
              assert.strictEqual(accepted.waivedFaultCount, 1);

              const paddedReason = evaluateBoth(
                makeInput(base, weakHead, [
                  makeWaiver({
                    ...validWaiver,
                    reason: "   valid reason padded   ",
                  }),
                ])
              );
              assert.isFalse(paddedReason.accepted);
              assert.isTrue(codesOf(paddedReason).includes("invalid-waiver"));

              const blankReason = evaluateBoth(
                makeInput(base, weakHead, [
                  makeWaiver({ ...validWaiver, reason: "   \t\n  " }),
                ])
              );
              assert.isFalse(blankReason.accepted);
              assert.isTrue(codesOf(blankReason).includes("invalid-waiver"));

              const shortReason = evaluateBoth(
                makeInput(base, weakHead, [
                  makeWaiver({ ...validWaiver, reason: "fix" }),
                ])
              );
              assert.isFalse(shortReason.accepted);
              assert.isTrue(codesOf(shortReason).includes("invalid-waiver"));

              const invisibleReason = evaluateBoth(
                makeInput(base, weakHead, [
                  makeWaiver({
                    ...validWaiver,
                    reason: "\u200b\u200b\u200b\u200b\u200b\u200b\u200b\u200b",
                  }),
                ])
              );
              assert.isFalse(invisibleReason.accepted);
              assert.isTrue(
                codesOf(invisibleReason).includes("invalid-waiver")
              );

              const placeholderSigner = evaluateBoth(
                makeInput(base, weakHead, [
                  makeWaiver({ ...validWaiver, signedOffBy: "TBD" }),
                ])
              );
              assert.isFalse(placeholderSigner.accepted);
              assert.isTrue(
                codesOf(placeholderSigner).includes("invalid-waiver")
              );

              const forgedPin = evaluateBoth(
                makeInput(base, weakHead, [
                  {
                    ...validWaiver,
                    faultPinDigest: sha256Digest("forged-pin"),
                  },
                ])
              );
              assert.isFalse(forgedPin.accepted);
              assert.isTrue(codesOf(forgedPin).includes("forged-waiver"));

              const wildcardWaiver = evaluateBoth(
                makeInput(base, weakHead, [
                  makeWaiver({
                    ...validWaiver,
                    file: "src/*",
                  }),
                ])
              );
              assert.isFalse(wildcardWaiver.accepted);
              assert.isTrue(codesOf(wildcardWaiver).includes("invalid-waiver"));

              const wrongHeadWaiver = evaluateBoth(
                makeInput(base, weakHead, [
                  makeWaiver({
                    suite: s0.path,
                    file: f0.file,
                    baseFind: f0.find,
                    baseReplace: f0.replace,
                    headFind: weakFault.find,
                    headReplace: "",
                  }),
                ])
              );
              assert.isFalse(wrongHeadWaiver.accepted);
              assert.deepStrictEqual(codesOf(wrongHeadWaiver), [
                "fault-weakened",
                "stale-waiver",
              ]);

              const altDupWaiver = makeWaiver({
                ...validWaiver,
                reason: "Alternate reason for the same pinned fault waiver",
              });
              const dupWaiverA = evaluateBoth(
                makeInput(base, weakHead, [validWaiver, altDupWaiver])
              );
              const dupWaiverB = evaluateBoth(
                makeInput(base, weakHead, [altDupWaiver, validWaiver])
              );
              assert.isFalse(dupWaiverA.accepted);
              assert.deepStrictEqual(codesOf(dupWaiverA), ["duplicate-waiver"]);
              assert.strictEqual(
                dupWaiverA.verdictDigest,
                dupWaiverB.verdictDigest
              );

              const stale = evaluateBoth(makeInput(base, base, [validWaiver]));
              assert.isFalse(stale.accepted);
              assert.deepStrictEqual(codesOf(stale), ["stale-waiver"]);

              const fullSuiteWaivers = Arr.map(s0.breaks, (b) =>
                makeWaiver({
                  suite: s0.path,
                  file: b.file,
                  baseFind: b.find,
                  baseReplace: b.replace,
                  headFind: null,
                  headReplace: null,
                })
              );
              const removedSuiteWaived = evaluateBoth(
                makeInput(
                  base,
                  toManifest({ suites: Arr.drop(w.suites, 1) }),
                  fullSuiteWaivers
                )
              );
              assert.isTrue(
                removedSuiteWaived.accepted,
                JSON.stringify(removedSuiteWaived.findings)
              );
              const revWaivers = evaluateBoth(
                makeInput(
                  base,
                  toManifest({ suites: Arr.drop(w.suites, 1) }),
                  Arr.reverse(fullSuiteWaivers)
                )
              );
              assert.strictEqual(
                revWaivers.verdictDigest,
                removedSuiteWaived.verdictDigest
              );

              const compileDowngradedHead = toManifest(
                replaceFirstInSuite(w, 0, 0, {
                  ...f0,
                  expectCompileError: true,
                })
              );
              const missingCompileFlagWaiver = makeWaiver({
                suite: s0.path,
                file: f0.file,
                baseFind: f0.find,
                baseReplace: f0.replace,
                headFind: f0.find,
                headReplace: f0.replace,
              });
              const rejectedMissingFlag = evaluateBoth(
                makeInput(base, compileDowngradedHead, [
                  missingCompileFlagWaiver,
                ])
              );
              assert.isFalse(rejectedMissingFlag.accepted);
              assert.deepStrictEqual(codesOf(rejectedMissingFlag), [
                "fault-weakened",
                "stale-waiver",
              ]);

              const forgedCompileFlagWaiver = makeWaiver({
                suite: s0.path,
                file: f0.file,
                baseFind: f0.find,
                baseReplace: f0.replace,
                headFind: f0.find,
                headReplace: f0.replace,
                headExpectCompileError: true,
                faultPinDigest: C.computeFaultWaiverPin({
                  suite: s0.path,
                  file: f0.file,
                  baseFind: f0.find,
                  baseReplace: f0.replace,
                  headFind: f0.find,
                  headReplace: f0.replace,
                  headExpectCompileError: false,
                }),
              });
              const rejectedForgedFlag = evaluateBoth(
                makeInput(base, compileDowngradedHead, [
                  forgedCompileFlagWaiver,
                ])
              );
              assert.isFalse(rejectedForgedFlag.accepted);
              assert.deepStrictEqual(codesOf(rejectedForgedFlag), [
                "fault-weakened",
                "forged-waiver",
              ]);

              const pinnedCompileFlagWaiver = makeWaiver({
                suite: s0.path,
                file: f0.file,
                baseFind: f0.find,
                baseReplace: f0.replace,
                baseExpectCompileError: false,
                headFind: f0.find,
                headReplace: f0.replace,
                headExpectCompileError: true,
              });
              const acceptedCompileFlag = evaluateBoth(
                makeInput(base, compileDowngradedHead, [
                  pinnedCompileFlagWaiver,
                ])
              );
              assert.isTrue(
                acceptedCompileFlag.accepted,
                JSON.stringify(acceptedCompileFlag.findings)
              );

              const baseCompileFault: Fault = {
                ...f0,
                expectCompileError: true,
              };
              const baseWithCompile = toManifest(
                replaceFirstInSuite(w, 0, 0, baseCompileFault)
              );
              const headWithoutFirst = toManifest({
                suites: Arr.map(w.suites, (s, i) =>
                  i === 0 ? { ...s, breaks: Arr.drop(s.breaks, 1) } : s
                ),
              });
              const unpinnedBaseCompileRemoval = evaluateBoth(
                makeInput(baseWithCompile, headWithoutFirst, [
                  makeWaiver({
                    suite: s0.path,
                    file: f0.file,
                    baseFind: f0.find,
                    baseReplace: f0.replace,
                    headFind: null,
                    headReplace: null,
                  }),
                ])
              );
              assert.isFalse(unpinnedBaseCompileRemoval.accepted);
              assert.deepStrictEqual(codesOf(unpinnedBaseCompileRemoval), [
                "fault-removed",
                "stale-waiver",
              ]);
              const pinnedBaseCompileRemoval = evaluateBoth(
                makeInput(baseWithCompile, headWithoutFirst, [
                  makeWaiver({
                    suite: s0.path,
                    file: f0.file,
                    baseFind: f0.find,
                    baseReplace: f0.replace,
                    baseExpectCompileError: true,
                    headFind: null,
                    headReplace: null,
                  }),
                ])
              );
              assert.isTrue(
                pinnedBaseCompileRemoval.accepted,
                JSON.stringify(pinnedBaseCompileRemoval.findings)
              );

              const badRemovalHeadFlag = evaluateBoth(
                makeInput(baseWithCompile, headWithoutFirst, [
                  makeWaiver({
                    suite: s0.path,
                    file: f0.file,
                    baseFind: f0.find,
                    baseReplace: f0.replace,
                    baseExpectCompileError: true,
                    headFind: null,
                    headReplace: null,
                    headExpectCompileError: true,
                  }),
                ])
              );
              assert.isFalse(badRemovalHeadFlag.accepted);
              assert.isTrue(
                codesOf(badRemovalHeadFlag).includes("invalid-waiver")
              );

              const badModNullFlag = evaluateBoth(
                makeInput(base, weakHead, [
                  makeWaiver({
                    suite: s0.path,
                    file: f0.file,
                    baseFind: f0.find,
                    baseReplace: f0.replace,
                    headFind: weakFault.find,
                    headReplace: weakFault.replace,
                    headExpectCompileError: null,
                  }),
                ])
              );
              assert.isFalse(badModNullFlag.accepted);
              assert.isTrue(codesOf(badModNullFlag).includes("invalid-waiver"));

              const subBase = toManifest(
                replaceFirstInSuite(w, 0, 0, {
                  file: f0.file,
                  find: "items.length < cap",
                  replace: "items.length <= cap",
                })
              );
              const subHead = toManifest(
                replaceFirstInSuite(w, 0, 0, {
                  file: f0.file,
                  find: "items.length < min",
                  replace: "items.length <= min",
                })
              );
              const subModWaived = evaluateBoth(
                makeInput(subBase, subHead, [
                  makeWaiver({
                    suite: s0.path,
                    file: f0.file,
                    baseFind: "items.length < cap",
                    baseReplace: "items.length <= cap",
                    headFind: "items.length < min",
                    headReplace: "items.length <= min",
                  }),
                ])
              );
              assert.isTrue(
                subModWaived.accepted,
                JSON.stringify(subModWaived.findings)
              );
              const subRemWaived = evaluateBoth(
                makeInput(subBase, subHead, [
                  makeWaiver({
                    suite: s0.path,
                    file: f0.file,
                    baseFind: "items.length < cap",
                    baseReplace: "items.length <= cap",
                    headFind: null,
                    headReplace: null,
                  }),
                ])
              );
              assert.isTrue(
                subRemWaived.accepted,
                JSON.stringify(subRemWaived.findings)
              );

              const partialSuiteRemoved = evaluateBoth(
                makeInput(
                  base,
                  toManifest({ suites: Arr.drop(w.suites, 1) }),
                  Arr.drop(fullSuiteWaivers, 1)
                )
              );
              assert.isFalse(partialSuiteRemoved.accepted);
              assert.deepStrictEqual(codesOf(partialSuiteRemoved), [
                "fault-removed",
                "suite-removed",
              ]);
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));

        const narrowProf = C.classifyPlantedFaultStrength({
          find: "a && b",
          replace: "a",
        });
        const tautProf = C.classifyPlantedFaultStrength({
          find: "a && b",
          replace: "a || !a",
        });
        assert.strictEqual(tautProf.kind, "coarse-constant");
        assert.strictEqual(tautProf.preservedConjuncts, 0);
        assert.isBelow(tautProf.tier, narrowProf.tier);
        assert.isBelow(tautProf.score, narrowProf.score);

        const eqReflexProf = C.classifyPlantedFaultStrength({
          find: "lhsVal === rhsVal",
          replace: "(lhsVal) === (lhsVal)",
        });
        const neqReflexProf = C.classifyPlantedFaultStrength({
          find: "lhsVal === rhsVal",
          replace: "lhsVal !== lhsVal",
        });
        assert.strictEqual(eqReflexProf.kind, "coarse-constant");
        assert.strictEqual(neqReflexProf.kind, "coarse-constant");

        for (const nestedExpr of [
          "a || (b || !a)",
          "a && (b && !a)",
          "(a || c) || (b || !a)",
          "a && (b && (c && !a))",
          "a || !(b && a)",
        ]) {
          const prof = C.classifyPlantedFaultStrength({
            find: "a && b",
            replace: nestedExpr,
          });
          assert.strictEqual(prof.kind, "coarse-constant", nestedExpr);
          assert.strictEqual(prof.preservedConjuncts, 0, nestedExpr);
          assert.isBelow(prof.tier, narrowProf.tier, nestedExpr);
          assert.isBelow(prof.score, narrowProf.score, nestedExpr);
        }
        for (const nonTautExpr of [
          "a || (b && !a)",
          "a && (b || !a)",
          "a || (cond ? b || !a : c)",
        ]) {
          const prof = C.classifyPlantedFaultStrength({
            find: "a && b",
            replace: nonTautExpr,
          });
          assert.notStrictEqual(prof.kind, "coarse-constant", nonTautExpr);
        }
      }),
    30_000
  );
};
