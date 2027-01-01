import { assert } from "@effect/vitest";
import { exhaustive } from "@milkenjoyer/formal/mbt";
import * as A from "effect/Array";
import * as Effect from "effect/Effect";
import * as O from "effect/Option";
import * as R from "effect/Result";

import {
  COVERAGE_SCHEMA_VERSION,
  type CoverageConfig,
  type CoverageSeamRef,
  decodeCoverageConfigJson,
  evaluateCoverage,
  extractSeamsFromManifestJson,
  extractSeamsFromSpecsJson,
  matchesSymbolPattern,
  renderCoverageReport,
} from "../coverage.ts";

export const testInvalidConfigRejection = () =>
  Effect.gen(function* () {
    const verdict = yield* exhaustive({
      axes: {
        kind: [
          "empty",
          "duplicate-key",
          "proto-key",
          "constructor-boundary",
          "prototype-nested",
          "excess-prop",
          "escape-glob",
          "zero-min-seams",
          "empty-include",
          "valid",
        ] as const,
      },
      prop: ({ kind }) =>
        Effect.sync(() => {
          const payloads: Record<typeof kind, string> = {
            empty: JSON.stringify({ boundaries: {} }),
            "duplicate-key":
              '{"boundaries":{"a":{"include":["src/*.ts"]},"a":{"include":["src/*.js"]}}}',
            "proto-key":
              '{"boundaries":{"__proto__":{"include":["src/*.ts"]}}}',
            "constructor-boundary":
              '{"boundaries":{"constructor":{"include":["src/*.ts"]}}}',
            "prototype-nested":
              '{"boundaries":{"a":{"include":["src/*.ts"]}},"prototype":1}',
            "excess-prop":
              '{"boundaries":{"a":{"include":["src/*.ts"],"unknown":true}}}',
            "escape-glob":
              '{"boundaries":{"a":{"include":["../outside/*.ts"]}}}',
            "zero-min-seams":
              '{"boundaries":{"a":{"include":["src/*.ts"],"minSeams":0}}}',
            "empty-include": '{"boundaries":{"a":{"include":[]}}}',
            valid: JSON.stringify({
              boundaries: {
                rewardFunctions: {
                  include: ["src/rewards/**/*.ts"],
                  exclude: ["src/rewards/**/*.test.ts"],
                  symbolPatterns: ["compute*"],
                  minSeams: 2,
                  requiredSeamKinds: ["mbt", "seam-manifest"],
                  seamMatch: "symbol-only",
                },
              },
              seams: [
                {
                  id: "reward-seam",
                  kind: "seam-manifest",
                  boundary: "rewardFunctions",
                  file: "src/rewards/payout.ts",
                  symbol: "computeReward",
                },
              ],
            }),
          };
          const res = decodeCoverageConfigJson(payloads[kind]);
          assert.strictEqual(R.isSuccess(res), kind === "valid", kind);
          if (
            (kind === "proto-key" ||
              kind === "constructor-boundary" ||
              kind === "prototype-nested") &&
            R.isFailure(res)
          ) {
            assert.include(res.failure, "Forbidden prototype-pollution key");
          }
        }),
    });
    assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
  });

export const testDeterministicCoverageEvaluation = () =>
  Effect.sync(() => {
    assert.isTrue(
      matchesSymbolPattern({ pattern: "commit*", symbol: "commitAction" })
    );
    assert.isTrue(matchesSymbolPattern({ pattern: "step_?", symbol: "step_1" }));
    assert.isFalse(
      matchesSymbolPattern({ pattern: "step_?", symbol: "step_12" })
    );

    const specs = extractSeamsFromSpecsJson(
      JSON.stringify({
        mbt: {
          "a.mbt.test.ts": { covers: ["src/a.ts", "src/b.ts"] },
          "dup.mbt.test.ts": { covers: ["src/b.ts"] },
        },
        specs: {
          "formal/sim.spock": { covers: ["src/a.ts"] },
        },
      })
    );
    assert.isTrue(R.isSuccess(specs));
    assert.isTrue(
      R.isFailure(
        extractSeamsFromSpecsJson(
          '{"mbt":{"constructor":{"covers":["src/a.ts"]}}}'
        )
      )
    );

    const manifest = extractSeamsFromManifestJson(
      JSON.stringify({
        manifest: {
          seams: [
            {
              id: "state-commit",
              entrypoints: [
                {
                  file: "src/b.ts",
                  symbol: "commit",
                  exercisedBy: ["src/b.test.ts"],
                },
              ],
              parity: [
                {
                  stream: "ticks",
                  minVectors: 10,
                  rustFile: "rust/lib.rs",
                  tsFile: "src/a.ts",
                },
              ],
            },
          ],
        },
      })
    );
    assert.isTrue(R.isSuccess(manifest));
    assert.isTrue(
      R.isFailure(extractSeamsFromManifestJson('{"__proto__":{},"seams":[]}'))
    );

    const seams: ReadonlyArray<CoverageSeamRef> = [
      ...(R.isSuccess(specs) ? specs.success : []),
      ...(R.isSuccess(manifest) ? manifest.success : []),
      { id: "a.mbt.test.ts", kind: "mbt", file: "src/a.ts" },
    ];
    const bGroup = {
      include: ["src/b.ts"],
      minSeams: 2,
      requiredSeamKinds: ["mbt", "seam-manifest"],
      seamMatch: "file-or-symbol",
    } as const;
    const aGroup = {
      include: ["src/a.ts"],
      minSeams: 1,
    } as const;
    const emptyAllowed = {
      include: ["missing/**/*.ts"],
      allowEmptyFiles: true,
      allowEmptySymbols: true,
    } as const;
    const emptyRefused = {
      include: ["none/**/*.ts"],
    } as const;
    const config: CoverageConfig = {
      boundaries: { bGroup, aGroup, emptyAllowed, emptyRefused },
    };
    const files = new Map([
      ["src/b.ts", "export function commit() { return 1; }\n"],
      ["src/a.ts", "export function step() { return 2; }\n"],
    ]);
    const r1 = evaluateCoverage({
      config,
      configPath: "proofseam.json",
      specsPath: "specs.json",
      seamManifestPath: "seam.json",
      files,
      seams,
    });
    const r2 = evaluateCoverage({
      config: {
        boundaries: { emptyRefused, emptyAllowed, aGroup, bGroup },
      },
      configPath: "proofseam.json",
      specsPath: "specs.json",
      seamManifestPath: "seam.json",
      files: new Map(A.reverse([...files.entries()])),
      seams: A.reverse(seams),
    });
    assert.strictEqual(r1.schemaVersion, COVERAGE_SCHEMA_VERSION);
    assert.strictEqual(r1.verdictDigest, r2.verdictDigest);
    assert.deepStrictEqual(r1.boundaries, r2.boundaries);
    assert.deepStrictEqual(r1.issues, r2.issues);
    assert.isFalse(r1.ok);
    assert.strictEqual(r1.coveredBoundaries, 2);
    assert.strictEqual(r1.uncoveredBoundaries, 0);
    assert.isTrue(
      A.some(
        r1.issues,
        (i) => i.code === "empty-glob" && i.boundary === "emptyRefused"
      )
    );
    assert.isTrue(
      A.some(
        r1.issues,
        (i) => i.code === "empty-boundary" && i.boundary === "emptyRefused"
      )
    );
    const aEntry = O.getOrUndefined(
      A.findFirst(r1.boundaries, (b) => b.symbol === "step")
    );
    assert.strictEqual(aEntry?.seamCount, 3);
    const rendered = renderCoverageReport(r1);
    assert.include(rendered, "proofseam coverage: FAIL");
    assert.include(rendered, r1.verdictDigest);

    const strictConfig: CoverageConfig = {
      boundaries: {
        onlySymbol: {
          include: ["src/a.ts"],
          seamMatch: "symbol-only",
          requiredSeamKinds: ["seam-manifest"],
        },
      },
    };
    const strictRep = evaluateCoverage({
      config: strictConfig,
      configPath: "proofseam.json",
      specsPath: "specs.json",
      seamManifestPath: null,
      files,
      seams,
    });
    assert.isFalse(strictRep.ok);
    assert.strictEqual(strictRep.blindSpots.length, 1);
    assert.notStrictEqual(strictRep.verdictDigest, r1.verdictDigest);
    assert.deepStrictEqual(strictRep.blindSpots[0]?.missingSeamKinds, [
      "seam-manifest",
    ]);
    assert.include(renderCoverageReport(strictRep), "BLIND_SPOT [onlySymbol]");

    const dupOnly = evaluateCoverage({
      config: {
        boundaries: {
          dupCheck: { include: ["src/a.ts"], minSeams: 2 },
        },
      },
      configPath: "proofseam.json",
      specsPath: null,
      seamManifestPath: null,
      files,
      seams: [
        { id: "same", kind: "mbt", file: "src/a.ts" },
        { id: "same", kind: "mbt", file: "src/a.ts" },
      ],
    });
    assert.isFalse(dupOnly.ok);
    assert.strictEqual(dupOnly.blindSpots[0]?.seamCount, 1);

    const parseErrRep = evaluateCoverage({
      config: {
        boundaries: {
          broken: { include: ["src/bad.ts"] },
        },
      },
      configPath: "proofseam.json",
      specsPath: null,
      seamManifestPath: null,
      files: new Map([["src/bad.ts", "export const = ;"]]),
      seams: [],
    });
    assert.isFalse(parseErrRep.ok);
    assert.isTrue(A.some(parseErrRep.issues, (i) => i.code === "parse-error"));
  });
