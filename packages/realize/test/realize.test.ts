import { execFileSync } from "node:child_process";
import { createHash } from "node:crypto";
import { existsSync, mkdirSync, readFileSync, writeFileSync } from "node:fs";
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";

import { assert, describe, it } from "@effect/vitest";
import * as C from "@proofseam/contract";
import {
  assuranceArtifact,
  makeSchemaVectorsRealizationLayer,
  RealizationBackend,
  sealRealizationAssurance,
  type SchemaVectorsManifest,
} from "@proofseam/realize";
import * as Cause from "effect/Cause";
import * as Effect from "effect/Effect";
import * as Exit from "effect/Exit";
import * as Result from "effect/Result";
import * as Schema from "effect/Schema";
import * as Str from "effect/String";

const decodeCaseId = Schema.decodeSync(C.CaseId);
const [tc, h] = ["leanprover/lean4:v4.36.0", C.sha256Digest];
const ax = Schema.decodeSync(Schema.fromJsonString(C.AssumptionEntry))(
  '{"id":"a","kind":"axiom","scope":"V","statement":"l","evidence":"l"}'
);
const must = <A, E>(r: Result.Result<A, E>): A =>
  Result.isSuccess(r) ? r.success : assert.fail("expected success");
const led = C.makeAssumptionsLedger({
  status: "verified",
  sealed: true,
  entries: [ax],
});

const vectorManifest: SchemaVectorsManifest = {
  sourcePath: "packages/realize/test/fixtures/vector-spec.lean",
  evaluator: "VectorFixture.evaluateVector",
  payloadName: "VectorPayload",
  fields: [{ name: "amount", type: "integer" }],
  constants: [{ name: "minimumAmount", value: 1 }],
  errors: ["VectorDecodeError", "VectorInvariantError"],
};

const vector = (caseId: string, amount: number) => ({
  caseId: decodeCaseId(caseId),
  inputJson: `{"amount":${String(amount)}}`,
  expectedJson: `{"amount":${String(amount)}}`,
});
const vectorA = vector("a", 1);
const vectorB = vector("b", 2);
const negativeVector = {
  caseId: decodeCaseId("neg"),
  inputJson: '{"amount":"1"}',
  expectedJson: '{"amount":"1"}',
};
const staleManifest: SchemaVectorsManifest = {
  ...vectorManifest,
  fields: [{ name: "amount", type: "string" }],
};
const sealOf = (
  artifact: Parameters<typeof sealRealizationAssurance>[0]["artifact"],
  status?: "verified",
  expectedSpecHash?: string,
  manifest?: SchemaVectorsManifest,
  expectedContentHash?: string
) =>
  Result.flatMap(led, (assumptions) =>
    sealRealizationAssurance({
      artifact,
      manifest: manifest ?? vectorManifest,
      expectedSpecHash: expectedSpecHash ?? artifact.specHash,
      ...(expectedContentHash === undefined ? {} : { expectedContentHash }),
      specSources: [{ path: "v.lean", digest: h("s") }],
      theorems: [{ name: "V", digest: h("t") }],
      receiptDigest: h("r"),
      toolchain: { toolchain: tc, backend: "lean4", kernelVersion: tc },
      assumptions,
      intent: must(C.makeIntentLedger([])),
      ...(status === undefined ? {} : { status }),
    })
  );

const realizeRequest = (relativePath: string) => ({
  moduleName: "VectorCore",
  specHash: "sha256:vector-spec-v1",
  relativePath,
  vectors: [vectorB, vectorA],
  manifest: vectorManifest,
});

const testRoot = fileURLToPath(new URL("../../..", import.meta.url));
const tscFlags = Str.split(" ")(
  "--ignoreConfig --noEmit --strict --target ES2023 --module ESNext --moduleResolution bundler"
);
const lakeLayer = makeSchemaVectorsRealizationLayer({
  workspaceRoot: testRoot,
  lakeDirectory: "lean",
});
const directLayer = makeSchemaVectorsRealizationLayer({
  workspaceRoot: testRoot,
});

const validateGeneratedScript =
  'import * as Schema from "effect/Schema"; import { VectorPayload } from "./vector_payload.ts"; const decoded = Schema.decodeUnknownSync(VectorPayload)({ amount: 1 }); if (decoded.amount !== 1) throw new Error("valid payload mismatch"); let rejected = false; try { Schema.decodeUnknownSync(VectorPayload)({ amount: "1" }); } catch { rejected = true; } if (!rejected) throw new Error("invalid payload accepted");';

describe("@proofseam/realize", () => {
  it("refuses non-digest pins", () => {
    const artifact = {
      moduleName: "AccountingCore",
      specHash: "sha256:spec-v1",
      kind: "schema-vectors" as const,
      relativePath: "dist/accounting.schema.ts",
      contentHash: "schema-vectors:sha256:spec-v1:2",
      vectors: [vectorA, vectorB],
    };
    assert.isTrue(Result.isFailure(assuranceArtifact(artifact)));
  });

  it.effect(
    "evaluates vectors through lake-managed Lean 4.36.0 and emits bit-identical typechecking TypeScript",
    () =>
      Effect.gen(function* () {
        const relativePath =
          ".cache/proofseam-realize-test/first/vector_payload.ts";
        const secondRelativePath =
          ".cache/proofseam-realize-test/second/vector_payload.ts";
        const outputPath = join(testRoot, relativePath);
        const backend = yield* RealizationBackend;
        const [first, second] = yield* Effect.all(
          [
            backend.realize({
              ...realizeRequest(relativePath),
              vectors: [vectorB, negativeVector, vectorA],
              rejectCaseIds: [decodeCaseId("neg")],
            }),
            backend.realize({
              ...realizeRequest(secondRelativePath),
              vectors: [vectorA, negativeVector, vectorB],
              rejectCaseIds: [decodeCaseId("neg")],
            }),
          ],
          { concurrency: 2 }
        );
        const firstBytes = readFileSync(outputPath, "utf8");
        const secondBytes = readFileSync(
          join(testRoot, secondRelativePath),
          "utf8"
        );
        const digest = createHash("sha256")
          .update(firstBytes, "utf8")
          .digest("hex");
        assert.strictEqual(secondBytes, firstBytes);
        assert.strictEqual(second.contentHash, first.contentHash);
        assert.strictEqual(first.contentHash, `sha256:${digest}`);
        assert.deepStrictEqual(
          assuranceArtifact(first),
          Result.succeed({
            path: relativePath,
            role: "realized" as const,
            digest: `sha256:${digest}`,
          })
        );
        const s = sealOf(first);
        if (Result.isFailure(s)) assert.fail("seal");
        const c = Schema.fromJsonString(C.AssuranceManifest);
        const raw = yield* Schema.encodeEffect(c)(s.success);
        const bad = `${Str.slice(0, 10)(raw)}${raw[10] === "0" ? "1" : "0"}${Str.slice(11)(raw)}`;
        const noVec = { ...first, vectors: [] };
        assert.isTrue(
          s.success.status === "verified" &&
            s.success.vectorCount === 3 &&
            Result.isFailure(Schema.decodeResult(c)(bad)) &&
            Result.isFailure(sealOf(noVec)) &&
            Result.isFailure(sealOf(noVec, "verified")) &&
            Result.isFailure(
              sealOf({ ...first, specHash: "sha256:tampered-spec" })
            ) &&
            Result.isFailure(
              sealOf(first, undefined, "sha256:tampered-spec")
            ) &&
            Result.isFailure(
              sealOf(first, undefined, undefined, staleManifest)
            ) &&
            Result.isFailure(sealOf({ ...first })) &&
            Result.isFailure(
              sealOf(
                first,
                undefined,
                undefined,
                vectorManifest,
                `sha256:${Str.repeat(64)("0")}`
              )
            )
        );
        assert.strictEqual(first.vectors[0]?.caseId, "a");
        assert.strictEqual(first.vectors[1]?.caseId, "b");
        assert.strictEqual(first.vectors[2]?.caseId, "neg");
        execFileSync(
          process.execPath,
          [
            join(testRoot, "node_modules/typescript/bin/tsc"),
            ...tscFlags,
            outputPath,
          ],
          { cwd: testRoot, stdio: "pipe" }
        );
        execFileSync("bun", ["-e", validateGeneratedScript], {
          cwd: dirname(outputPath),
          stdio: "pipe",
        });
      }).pipe(Effect.provide(lakeLayer))
  );

  it.effect(
    "rejects conformance vectors falsified by direct lean evaluation",
    () =>
      Effect.gen(function* () {
        const backend = yield* RealizationBackend;
        const exit = yield* Effect.exit(
          backend.realize({
            ...realizeRequest(".cache/proofseam-realize-test/rejected.ts"),
            vectors: [
              {
                caseId: decodeCaseId("bad"),
                inputJson: '{"amount":3}',
                expectedJson: '{"amount":3}',
              },
            ],
          })
        );
        assert.isTrue(Exit.isFailure(exit));
        if (Exit.isFailure(exit)) {
          assert.include(
            Cause.pretty(exit.cause),
            "Lean conformance vector mismatch"
          );
        }
        assert.isFalse(
          existsSync(
            join(testRoot, ".cache/proofseam-realize-test/rejected.ts")
          )
        );
      }).pipe(Effect.provide(directLayer))
  );

  it.effect(
    "fails closed on stale string amount and preserves prior valid output",
    () =>
      Effect.gen(function* () {
        const backend = yield* RealizationBackend;
        const request = {
          ...realizeRequest(
            ".cache/proofseam-realize-test/stale/vector_payload.ts"
          ),
          vectors: [vectorA, vectorB, negativeVector],
          rejectCaseIds: [decodeCaseId("neg")],
          manifest: staleManifest,
        };
        const outputPath = join(testRoot, request.relativePath);
        const before = "previous valid output\n";
        yield* Effect.sync(() => {
          mkdirSync(dirname(outputPath), { recursive: true });
          writeFileSync(outputPath, before, "utf8");
        });
        const exit = yield* Effect.exit(backend.realize(request));
        assert.isTrue(Exit.isFailure(exit));
        if (Exit.isFailure(exit)) {
          assert.include(
            Cause.pretty(exit.cause),
            "Emitted decoder replay failed"
          );
        }
        assert.strictEqual(readFileSync(outputPath, "utf8"), before);
        const malformedPath =
          ".cache/proofseam-realize-test/malformed/vector_payload.ts";
        const malformed = yield* Effect.exit(
          backend.realize({
            ...realizeRequest(malformedPath),
            vectors: [
              {
                caseId: decodeCaseId("bad"),
                inputJson: "not-json",
                expectedJson: "{}",
              },
            ],
          })
        );
        assert.isTrue(Exit.isFailure(malformed));
        if (Exit.isFailure(malformed)) {
          assert.include(
            Cause.pretty(malformed.cause),
            "Malformed JSON payload"
          );
        }
        assert.isFalse(existsSync(join(testRoot, malformedPath)));
      }).pipe(Effect.provide(directLayer))
  );
});
