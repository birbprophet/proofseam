import {
  existsSync,
  mkdirSync,
  readFileSync,
  rmSync,
  writeFileSync,
} from "node:fs";
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";

import { assert, describe, it } from "@effect/vitest";
import * as C from "@proofseam/contract";
import {
  computeNoStdRustSpecHash,
  makeNoStdRustRealizationLayer,
  RealizationBackend,
  realizeNoStdRust,
  type RealizeRustRequest,
  type RustKernelManifest,
  sealRustRealizationAssurance,
  verifyRustSourceAgainstSpec,
} from "@proofseam/realize";
import * as Cause from "effect/Cause";
import * as Effect from "effect/Effect";
import * as Exit from "effect/Exit";
import * as Result from "effect/Result";
import * as Schema from "effect/Schema";

const root = fileURLToPath(new URL("../../..", import.meta.url));
const caseId = Schema.decodeSync(C.CaseId);
const U64_MAX = "18446744073709551615";
const outDir = ".cache/proofseam-rust-layer-test";
const cfg = { workspaceRoot: root, lakeDirectory: "lean" };

const failMsg = <A, E>(exit: Exit.Exit<A, E>): string => {
  if (Exit.isSuccess(exit)) return assert.fail("expected failure");
  const err = Cause.squash(exit.cause);
  return err instanceof Error ? err.message : String(err);
};

const assertRFail = <A>(res: Result.Result<A, string>, sub: string): void => {
  assert.isTrue(Result.isFailure(res));
  if (Result.isFailure(res)) assert.include(res.failure, sub);
};

const manifest = (assuranceRelativePath?: string): RustKernelManifest => ({
  ops: ["checkedAddU64", "saturatingAddU64"],
  crateName: "arith_kernel",
  aeneasModuleName: "ArithKernel",
  equivalenceProofPath: "packages/realize/test/fixtures/arith-equiv.lean",
  requiredTheorems: [
    { op: "checkedAddU64", name: "checked_add_u64_equiv" },
    { op: "saturatingAddU64", name: "saturating_add_u64_equiv" },
  ],
  ...(assuranceRelativePath === undefined ? {} : { assuranceRelativePath }),
  checkWasm32: true,
});

const vectors = [
  {
    caseId: caseId("add-zero"),
    inputJson: '{"op":"checkedAddU64","a":"0","b":"0"}',
    expectedJson: '"0"',
  },
  {
    caseId: caseId("sat-overflow"),
    inputJson: `{"op":"saturatingAddU64","a":"${U64_MAX}","b":"7"}`,
    expectedJson: `"${U64_MAX}"`,
  },
] as const;

const mkReq = (rel: string, asRel?: string): RealizeRustRequest => ({
  moduleName: "Proofseam.Arith",
  relativePath: rel,
  vectors: [vectors[0], vectors[1]],
  manifest: manifest(asRel),
});

describe("no_std Rust RealizationBackend layer and anti-forgery guards", () => {
  const rsRel = `${outDir}/layer/lib.rs`;
  const asRel = `${outDir}/layer/assurance.json`;
  const rsAbs = join(root, rsRel);
  const layer = makeNoStdRustRealizationLayer({
    config: cfg,
    manifest: manifest(asRel),
  });
  const runLayer = (specHash: string) =>
    Effect.gen(function* () {
      const backend = yield* RealizationBackend;
      return yield* backend.realize({
        moduleName: "Proofseam.Arith",
        specHash,
        relativePath: rsRel,
        vectors: [vectors[0], vectors[1]],
      });
    }).pipe(Effect.provide(layer));
  const cleanOut = () =>
    Effect.sync(() =>
      rmSync(join(root, outDir), { recursive: true, force: true })
    );

  it.effect(
    "rejects wrong specHash, caller proof flags, non-root paths, and duplicate vectors with exact reasons",
    () =>
      Effect.gen(function* () {
        yield* cleanOut();
        assert.include(
          failMsg(yield* Effect.exit(runLayer(C.sha256Digest("wrong")))),
          "Expected specHash mismatch"
        );
        assert.isFalse(existsSync(rsAbs));

        const baseReq = mkReq(rsRel, asRel);
        for (const f of [
          { status: "verified" },
          { proven: true },
          { verified: true },
          { skipExtraction: true },
          { skipProof: true },
        ]) {
          assert.include(
            failMsg(
              yield* Effect.exit(
                realizeNoStdRust({ config: cfg, request: { ...baseReq, ...f } })
              )
            ),
            "Invalid request or forbidden caller proof flag"
          );
        }
        assert.include(
          failMsg(
            yield* Effect.exit(
              realizeNoStdRust({
                config: cfg,
                request: mkReq(`${outDir}/layer/not_root.rs`),
              })
            )
          ),
          "Rust output path must be a crate root lib.rs"
        );
        assert.include(
          failMsg(
            yield* Effect.exit(
              realizeNoStdRust({
                config: cfg,
                request: { ...baseReq, vectors: [vectors[0], vectors[0]] },
              })
            )
          ),
          "Duplicate conformance vector case IDs"
        );
      }).pipe(Effect.ensuring(cleanOut()))
  );

  it.effect(
    "binds live realization to specHash and rejects forged receipts with exact reasons",
    () =>
      Effect.gen(function* () {
        yield* cleanOut();
        const specRes = computeNoStdRustSpecHash({
          workspaceRoot: root,
          lakeDirectory: "lean",
          equivalenceProofPath:
            "packages/realize/test/fixtures/arith-equiv.lean",
        });
        assert.isTrue(Result.isSuccess(specRes));
        const expectedHash = Result.isSuccess(specRes)
          ? specRes.success
          : C.sha256Digest("unreachable");
        const realized = yield* runLayer(expectedHash);
        assert.strictEqual(realized.kind, "no-std-rust");
        assert.strictEqual(realized.specHash, expectedHash);
        const validBytes = readFileSync(rsAbs, "utf8");

        const forgedArt: C.RealizedArtifact = {
          moduleName: "Proofseam.Arith",
          specHash: C.sha256Digest("forged"),
          kind: "no-std-rust",
          relativePath: rsRel,
          contentHash: C.sha256Digest(validBytes),
          vectors: [vectors[0], vectors[1]],
        };
        const thmDigest = C.sha256Digest("forged-thm");
        const artD = yield* Schema.decodeEffect(C.Sha256Digest)(
          forgedArt.contentHash
        );
        const spD = yield* Schema.decodeEffect(C.Sha256Digest)(
          forgedArt.specHash
        );
        const evB = {
          schemaVersion: "rust-equiv-evidence/1" as const,
          moduleName: forgedArt.moduleName,
          kind: "no-std-rust" as const,
          artifactDigest: artD,
          extractionDigest: C.sha256Digest("forged-ext"),
          theoremDigest: thmDigest,
          vectorsDigest: C.differentialVectorsDigest(forgedArt.vectors),
          specHash: spD,
          toolchain: "leanprover/lean4:v4.36.0",
          wasmChecked: true,
          axioms: ["propext"] as const,
        };
        const evD = C.sha256Digest(
          JSON.stringify([
            "proofseam:rust-equiv-evidence/1",
            evB.schemaVersion,
            evB.moduleName,
            evB.kind,
            evB.artifactDigest,
            evB.extractionDigest,
            evB.theoremDigest,
            evB.vectorsDigest,
            evB.specHash,
            evB.toolchain,
            evB.wasmChecked,
            evB.axioms,
          ])
        );
        const forgedRec: C.VerificationReceipt = {
          moduleName: forgedArt.moduleName,
          specHash: forgedArt.specHash,
          backend: "lean4",
          toolchain: "leanprover/lean4:v4.36.0",
          tcbLoc: 50,
          deBruijnBudgetLoc: C.DEFAULT_DE_BRUIJN_BUDGET_LOC,
          theoremCount: 1,
          claims: [
            {
              name: "checked_add_u64_equiv",
              status: "proven",
              evidence: `proofseam:rust-equiv/1:${JSON.stringify({ ...evB, evidenceDigest: evD })}`,
            },
          ],
        };
        assert.isTrue(
          Result.isSuccess(
            C.checkReceiptEvidenceStructure({
              moduleName: forgedArt.moduleName,
              kind: "no-std-rust",
              specHash: spD,
              backend: "lean4",
              toolchain: evB.toolchain,
              artifactDigest: artD,
              extractionDigest: evB.extractionDigest,
              vectorsDigest: evB.vectorsDigest,
              theorems: [{ name: "checked_add_u64_equiv", digest: thmDigest }],
              receipt: forgedRec,
              expectedReceiptDigest: C.receiptDigest(forgedRec),
            })
          )
        );
        assertRFail(
          sealRustRealizationAssurance({
            workspaceRoot: root,
            artifact: forgedArt,
            receipt: forgedRec,
          }),
          "Unproven or caller-minted artifact/receipt rejected"
        );
        const flaggedSeal = { status: "verified" as const };
        assertRFail(
          sealRustRealizationAssurance({
            workspaceRoot: root,
            artifact: forgedArt,
            receipt: forgedRec,
            ...flaggedSeal,
          }),
          "Invalid seal input or forbidden caller proof flag"
        );
      }).pipe(Effect.ensuring(cleanOut()))
  );

  it.effect(
    "rejects module escapes and missing extractors with exact reasons without overwriting prior files",
    () =>
      Effect.gen(function* () {
        yield* cleanOut();
        const baseReq = mkReq(rsRel, asRel);
        const modFile = join(root, outDir, "layer", "mod_escape", "lib.rs");
        mkdirSync(dirname(modFile), { recursive: true });
        writeFileSync(
          modFile,
          "#![no_std]\n#![forbid(unsafe_code)]\nmod hidden;\n",
          "utf8"
        );
        assert.include(
          failMsg(
            yield* Effect.exit(
              verifyRustSourceAgainstSpec({
                config: cfg,
                request: baseReq,
                rustRelativePath: `${outDir}/layer/mod_escape/lib.rs`,
              })
            )
          ),
          "Forbidden Rust unsafe, cfg, macro, or module escape"
        );
        const missingFile = join(root, outDir, "layer", "missing", "lib.rs");
        mkdirSync(dirname(missingFile), { recursive: true });
        writeFileSync(missingFile, "prior-valid\n", "utf8");
        assert.include(
          failMsg(
            yield* Effect.exit(
              realizeNoStdRust({
                config: {
                  ...cfg,
                  charonBinary: "/nonexistent/charon",
                  aeneasBinary: "/nonexistent/aeneas",
                },
                request: mkReq(`${outDir}/layer/missing/lib.rs`),
              })
            )
          ),
          "Charon/Aeneas toolchain unavailable"
        );
        assert.strictEqual(readFileSync(missingFile, "utf8"), "prior-valid\n");
      }).pipe(Effect.ensuring(cleanOut()))
  );
});
