import { assert, it } from "@effect/vitest";
import { exhaustive } from "@milkenjoyer/formal/mbt";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";

import {
  evaluateMutationUniqueness,
  MUTATION_UNIQUENESS_SCHEMA_VERSION,
  type OracleKind,
  type SeamMutationObservation,
  type SeamSide,
  verifyOracleBinding,
  verifySeamObservation,
} from "../mutation-uniqueness.ts";
import { encodeTraceJson } from "../transcript.ts";
import { BAD_ORACLE_CASES } from "./suite-seam-bad-oracles.fake.ts";
import {
  BASE_SOURCES,
  CAND_FILE,
  CAND_SRC,
  codesOf,
  killedObs,
  MBT_ORACLE,
  oracleFor,
  REF_FILE,
} from "./suite-seam-fixtures.fake.ts";

export const registerSeamMutationsSuite = (): void => {
  it.live(
    "enforces one-sided seam mutations with mandatory MBT, property, and Spock oracle bindings",
    () =>
      Effect.gen(function* () {
        const validMatrix = yield* exhaustive({
          axes: {
            side: ["reference", "candidate"] as ReadonlyArray<SeamSide>,
            kind: ["mbt", "property", "spock"] as ReadonlyArray<OracleKind>,
          },
          prop: ({ side, kind }) =>
            Effect.sync(() => {
              const oracle = oracleFor(kind);
              const file = side === "reference" ? REF_FILE : CAND_FILE;
              const v = evaluateMutationUniqueness({
                schemaVersion: MUTATION_UNIQUENESS_SCHEMA_VERSION,
                sources: BASE_SOURCES,
                seamMutations: [
                  {
                    id: `mut-${side}-${kind}`,
                    seam: "step_seam",
                    side,
                    file,
                    referenceFile: REF_FILE,
                    candidateFile: CAND_FILE,
                    find: "x + 1",
                    replace: "x + 2",
                    oracle,
                    observation: killedObs(oracle.check),
                  },
                ],
              });
              assert.isTrue(
                v.accepted,
                `${side}/${kind}: ${encodeTraceJson(v)}`
              );
              assert.strictEqual(v.totals.seamMutations, 1);
              assert.strictEqual(v.totals.verifiedOracles, 1);
              assert.strictEqual(v.seamMutations[0]?.oracleVerified, true);
              assert.strictEqual(v.seamMutations[0]?.killed, true);
            }),
        });
        assert.strictEqual(
          validMatrix._tag,
          "Passed",
          encodeTraceJson(validMatrix)
        );

        const nestedActive = evaluateMutationUniqueness({
          schemaVersion: MUTATION_UNIQUENESS_SCHEMA_VERSION,
          sources: [
            { path: CAND_FILE, content: CAND_SRC },
            {
              path: MBT_ORACLE,
              content:
                'describe("outer", () => { it.live("seam step agrees", () => {}); });\n',
            },
          ],
          seamMutations: [
            {
              id: "nested-active",
              seam: "step_seam",
              side: "candidate",
              file: CAND_FILE,
              find: "x + 1",
              replace: "x + 2",
              oracle: oracleFor("mbt"),
              observation: killedObs("seam step agrees"),
            },
          ],
        });
        assert.isTrue(nestedActive.accepted, encodeTraceJson(nestedActive));
        assert.strictEqual(nestedActive.seamMutations[0]?.oracleVerified, true);

        const activeOptionsCases = [
          'test("seam step agrees", { timeout: 5000 }, () => {});\n',
          'test("seam step agrees", { skip: false }, () => {});\n',
          'const fn = () => {}; test("seam step agrees", fn);\n',
          'describe("s", () => { function helper() { return; } test("seam step agrees", () => {}); });\n',
        ] as const;
        for (const [idx, src] of activeOptionsCases.entries()) {
          const ok = evaluateMutationUniqueness({
            schemaVersion: MUTATION_UNIQUENESS_SCHEMA_VERSION,
            sources: [
              { path: CAND_FILE, content: CAND_SRC },
              { path: MBT_ORACLE, content: src },
            ],
            seamMutations: [
              {
                id: `active-opt-${String(idx)}`,
                seam: "step_seam",
                side: "candidate",
                file: CAND_FILE,
                find: "x + 1",
                replace: "x + 2",
                oracle: oracleFor("mbt"),
                observation: killedObs("seam step agrees"),
              },
            ],
          });
          assert.isTrue(ok.accepted, `${src}: ${encodeTraceJson(ok)}`);
          assert.strictEqual(ok.seamMutations[0]?.oracleVerified, true);
        }

        const sharedFile = evaluateMutationUniqueness({
          schemaVersion: MUTATION_UNIQUENESS_SCHEMA_VERSION,
          sources: BASE_SOURCES,
          seamMutations: [
            {
              id: "shared-file",
              seam: "step_seam",
              side: "candidate",
              file: REF_FILE,
              referenceFile: REF_FILE,
              candidateFile: REF_FILE,
              find: "x + 1",
              replace: "x + 2",
              oracle: oracleFor("mbt"),
              observation: killedObs("seam step agrees"),
            },
          ],
        });
        assert.isFalse(sharedFile.accepted);
        assert.include(codesOf(sharedFile), "two-sided-mutation");
        assert.isTrue(
          Arr.some(sharedFile.violations, (f) =>
            f.message.includes("shares file")
          )
        );

        const wrongSideFile = evaluateMutationUniqueness({
          schemaVersion: MUTATION_UNIQUENESS_SCHEMA_VERSION,
          sources: [
            ...BASE_SOURCES,
            { path: "src/other.py", content: CAND_SRC },
          ],
          seamMutations: [
            {
              id: "wrong-side",
              seam: "step_seam",
              side: "candidate",
              file: "src/other.py",
              referenceFile: REF_FILE,
              candidateFile: CAND_FILE,
              find: "x + 1",
              replace: "x + 2",
              oracle: oracleFor("mbt"),
              observation: killedObs("seam step agrees"),
            },
          ],
        });
        assert.isFalse(wrongSideFile.accepted);
        assert.include(codesOf(wrongSideFile), "two-sided-mutation");
        assert.isTrue(
          Arr.some(wrongSideFile.violations, (f) =>
            f.message.includes("instead of candidateFile")
          )
        );

        const mirroredOpposite = evaluateMutationUniqueness({
          schemaVersion: MUTATION_UNIQUENESS_SCHEMA_VERSION,
          sources: BASE_SOURCES,
          seamMutations: [
            {
              id: "mut-ref",
              seam: "step_seam",
              side: "reference",
              file: REF_FILE,
              referenceFile: REF_FILE,
              candidateFile: CAND_FILE,
              find: "x + 1",
              replace: "x + 2",
              oracle: oracleFor("mbt"),
              observation: killedObs("seam step agrees"),
            },
            {
              id: "mut-cand",
              seam: "step_seam",
              side: "candidate",
              file: CAND_FILE,
              referenceFile: REF_FILE,
              candidateFile: CAND_FILE,
              find: "x + 1",
              replace: "x + 2",
              oracle: oracleFor("property"),
              observation: killedObs("step monotonicity"),
            },
          ],
        });
        assert.isFalse(mirroredOpposite.accepted);
        assert.include(codesOf(mirroredOpposite), "two-sided-mutation");

        const crossCollision = evaluateMutationUniqueness({
          schemaVersion: MUTATION_UNIQUENESS_SCHEMA_VERSION,
          sources: BASE_SOURCES,
          faults: [
            {
              id: "plain-fault",
              file: CAND_FILE,
              find: "return x + 1",
              replace: "return x + 2",
            },
          ],
          seamMutations: [
            {
              id: "seam-fault",
              seam: "step_seam",
              side: "candidate",
              file: CAND_FILE,
              referenceFile: REF_FILE,
              candidateFile: CAND_FILE,
              find: "x + 1",
              replace: "x + 2",
              oracle: oracleFor("mbt"),
              observation: killedObs("seam step agrees"),
            },
          ],
        });
        assert.isFalse(crossCollision.accepted);
        assert.include(codesOf(crossCollision), "duplicate-mutated-output");

        const omittedOracleSource = evaluateMutationUniqueness({
          schemaVersion: MUTATION_UNIQUENESS_SCHEMA_VERSION,
          sources: [{ path: CAND_FILE, content: CAND_SRC }],
          seamMutations: [
            {
              id: "omitted-oracle-src",
              seam: "step_seam",
              side: "candidate",
              file: CAND_FILE,
              find: "x + 1",
              replace: "x + 2",
              oracle: oracleFor("mbt"),
              observation: killedObs("seam step agrees"),
            },
          ],
        });
        assert.isFalse(omittedOracleSource.accepted);
        assert.include(codesOf(omittedOracleSource), "oracle-missing");
        assert.strictEqual(
          omittedOracleSource.seamMutations[0]?.oracleVerified,
          false
        );
        assert.strictEqual(omittedOracleSource.totals.verifiedOracles, 0);

        const omittedObs = evaluateMutationUniqueness({
          schemaVersion: MUTATION_UNIQUENESS_SCHEMA_VERSION,
          sources: BASE_SOURCES,
          seamMutations: [
            {
              id: "omitted-obs",
              seam: "step_seam",
              side: "candidate",
              file: CAND_FILE,
              find: "x + 1",
              replace: "x + 2",
              oracle: oracleFor("mbt"),
            },
          ],
        });
        assert.isFalse(omittedObs.accepted);
        assert.include(codesOf(omittedObs), "observation-missing");
        assert.strictEqual(omittedObs.seamMutations[0]?.oracleVerified, false);
        assert.strictEqual(omittedObs.seamMutations[0]?.killed, null);
        assert.strictEqual(omittedObs.totals.verifiedOracles, 0);

        const omittedBoth = evaluateMutationUniqueness({
          schemaVersion: MUTATION_UNIQUENESS_SCHEMA_VERSION,
          sources: [{ path: CAND_FILE, content: CAND_SRC }],
          seamMutations: [
            {
              id: "omitted-both",
              seam: "step_seam",
              side: "candidate",
              file: CAND_FILE,
              find: "x + 1",
              replace: "x + 2",
              oracle: oracleFor("mbt"),
            },
          ],
        });
        assert.isFalse(omittedBoth.accepted);
        assert.include(codesOf(omittedBoth), "oracle-missing");
        assert.include(codesOf(omittedBoth), "observation-missing");
        assert.strictEqual(omittedBoth.seamMutations[0]?.oracleVerified, false);
        assert.strictEqual(omittedBoth.seamMutations[0]?.killed, null);

        const directUndefinedOracle = verifyOracleBinding({
          oracle: oracleFor("mbt"),
          oracleSource: undefined,
        });
        assert.isFalse(directUndefinedOracle.ok);
        assert.strictEqual(directUndefinedOracle.code, "oracle-missing");

        const directUndefinedObs = verifySeamObservation({
          id: "direct-obs",
          oracle: oracleFor("mbt"),
          observation: undefined,
        });
        assert.isFalse(directUndefinedObs.ok);
        assert.strictEqual(directUndefinedObs.code, "observation-missing");

        const oracleMatrix = yield* exhaustive({
          axes: {
            tc: BAD_ORACLE_CASES,
          },
          prop: ({ tc }) =>
            Effect.sync(() => {
              const v = evaluateMutationUniqueness({
                schemaVersion: MUTATION_UNIQUENESS_SCHEMA_VERSION,
                sources: tc.sources,
                seamMutations: [
                  {
                    id: tc.name,
                    seam: "step_seam",
                    side: "candidate",
                    file: CAND_FILE,
                    find: "x + 1",
                    replace: "x + 2",
                    oracle: tc.oracle,
                    observation: killedObs(tc.oracle.check),
                  },
                ],
              });
              assert.isFalse(v.accepted, tc.name);
              assert.include(codesOf(v), tc.expected, tc.name);
              assert.strictEqual(
                v.seamMutations[0]?.oracleVerified,
                false,
                tc.name
              );
              if (tc.skippedMsg) {
                assert.isTrue(
                  Arr.some(v.violations, (f) =>
                    f.message.includes("skipped or todo")
                  ),
                  tc.name
                );
              }
            }),
        });
        assert.strictEqual(
          oracleMatrix._tag,
          "Passed",
          encodeTraceJson(oracleMatrix)
        );

        const obsMatrix = yield* exhaustive({
          axes: {
            kind: ["survived", "exitZero", "timedOut", "wrongCheck"] as const,
          },
          prop: ({ kind }) =>
            Effect.sync(() => {
              const oracle = oracleFor("mbt");
              let observation: SeamMutationObservation;
              let expected: string;
              if (kind === "survived") {
                observation = { killed: false, exitCode: 1 };
                expected = "mutant-survived";
              } else if (kind === "exitZero") {
                observation = { killed: true, exitCode: 0 };
                expected = "mutant-survived";
              } else if (kind === "timedOut") {
                observation = { killed: false, exitCode: 1, timedOut: true };
                expected = "oracle-timed-out";
              } else {
                observation = {
                  killed: true,
                  exitCode: 1,
                  killedBy: "unrelated check",
                };
                expected = "oracle-attribution-mismatch";
              }
              const v = evaluateMutationUniqueness({
                schemaVersion: MUTATION_UNIQUENESS_SCHEMA_VERSION,
                sources: BASE_SOURCES,
                seamMutations: [
                  {
                    id: `obs-${kind}`,
                    seam: "step_seam",
                    side: "candidate",
                    file: CAND_FILE,
                    find: "x + 1",
                    replace: "x + 2",
                    oracle,
                    observation,
                  },
                ],
              });
              assert.isFalse(v.accepted, kind);
              assert.include(codesOf(v), expected, kind);
              assert.strictEqual(v.seamMutations[0]?.oracleVerified, false);
              assert.strictEqual(v.seamMutations[0]?.killed, false);
            }),
        });
        assert.strictEqual(
          obsMatrix._tag,
          "Passed",
          encodeTraceJson(obsMatrix)
        );
      })
  );
};
