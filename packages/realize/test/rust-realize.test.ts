import { spawnSync } from "node:child_process";
import {
  copyFileSync,
  existsSync,
  mkdirSync,
  readFileSync,
  readdirSync,
  rmSync,
  writeFileSync,
} from "node:fs";
import { homedir } from "node:os";
import { join } from "node:path";
import { fileURLToPath } from "node:url";

import { afterAll, assert, describe, it } from "@effect/vitest";
import * as C from "@proofseam/contract";
import {
  realizeNoStdRust,
  type RealizeRustRequest,
  type RustKernelManifest,
  type RustRealizationResult,
  sealRustRealizationAssurance,
  verifyRustSourceAgainstSpec,
} from "@proofseam/realize";
import * as Arr from "effect/Array";
import * as Cause from "effect/Cause";
import * as Effect from "effect/Effect";
import * as Exit from "effect/Exit";
import * as Result from "effect/Result";
import * as Schema from "effect/Schema";
import * as Str from "effect/String";

const root = fileURLToPath(new URL("../../..", import.meta.url));
const caseId = Schema.decodeSync(C.CaseId);
const U64_MAX = "18446744073709551615";
const outDir = ".cache/proofseam-rust-realize-test";
const cacheAeneasTools = () => {
  const cache = process.env["PROOFSEAM_AENEAS_CACHE"];
  if (cache === undefined || !existsSync(cache)) return {};
  for (const version of readdirSync(cache).sort().reverse()) {
    const bin = join(cache, version, "bin");
    const lakePackages = join(cache, version, "lake-packages", "default");
    if (
      existsSync(join(bin, "charon")) &&
      existsSync(join(bin, "aeneas")) &&
      existsSync(lakePackages)
    )
      return {
        charonBinary: join(bin, "charon"),
        aeneasBinary: join(bin, "aeneas"),
        aeneasLakePackagesDir: lakePackages,
      };
  }
  return {};
};
const cfg = {
  workspaceRoot: root,
  lakeDirectory: "lean",
  ...cacheAeneasTools(),
};
const sharedRsRel = `${outDir}/shared/lib.rs`;
const sharedAsRel = `${outDir}/shared/assurance.json`;
const sharedRsAbs = join(root, sharedRsRel);
const sharedAsAbs = join(root, sharedAsRel);
const poisonedLakeRel = `${outDir}/poisoned-lake`;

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
    caseId: caseId("add-max-ok"),
    inputJson: '{"op":"checkedAddU64","a":"18446744073709551614","b":"1"}',
    expectedJson: `"${U64_MAX}"`,
  },
  {
    caseId: caseId("add-overflow"),
    inputJson: `{"op":"checkedAddU64","a":"${U64_MAX}","b":"1"}`,
    expectedJson: "null",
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
  vectors: [vectors[0], vectors[1], vectors[2], vectors[3]],
  manifest: manifest(asRel),
});

describe("no_std Rust realization with fresh Charon/Aeneas extraction and kernel proofs", () => {
  afterAll(() => {
    rmSync(join(root, outDir), { recursive: true, force: true });
  });
  let original: RustRealizationResult | undefined;
  let originalCode = "";
  let poisonedRegen: RustRealizationResult | undefined;

  it.effect(
    "proves identical-theorem original, freezes records, probes kernelVersion, validates intent/deps, and rejects 1-byte tamper",
    () =>
      Effect.gen(function* () {
        rmSync(join(root, outDir), { recursive: true, force: true });
        const res = yield* realizeNoStdRust({
          config: cfg,
          request: mkReq(sharedRsRel, sharedAsRel),
        });
        original = res;
        originalCode = readFileSync(sharedRsAbs, "utf8");
        assert.isTrue(res.wasmChecked);
        assert.strictEqual(res.artifact.kind, "no-std-rust");
        assert.strictEqual(
          res.artifact.contentHash,
          C.sha256Digest(originalCode)
        );
        assert.match(
          res.manifest.toolchain.kernelVersion,
          /^leanchecker:4\.36\.0\+[0-9a-f]{12}$/u
        );
        assert.strictEqual(res.receipt.theoremCount, 2);
        assert.isTrue(
          Arr.every(res.receipt.claims, (c) => c.status === "proven")
        );
        assert.isTrue(
          Arr.every(
            res.bindings,
            (b) =>
              b.moduleName === "Proofseam.Arith" &&
              b.kind === "no-std-rust" &&
              b.wasmChecked
          )
        );
        assert.strictEqual(res.manifest.status, "verified");
        assert.isTrue(existsSync(sharedAsAbs));
        assert.isTrue(
          Object.isFrozen(res.artifact) && Object.isFrozen(res.receipt)
        );
        assert.throws(() => {
          Object.assign(res.artifact, { relativePath: "evil/lib.rs" });
        }, TypeError);
        assert.throws(() => {
          Object.assign(res.artifact, { kind: "schema-vectors" });
        }, TypeError);
        assertRFail(
          sealRustRealizationAssurance({
            workspaceRoot: root,
            artifact: { ...res.artifact, relativePath: "evil/lib.rs" },
            receipt: res.receipt,
          }),
          "Unproven or caller-minted artifact/receipt rejected"
        );
        assertRFail(
          sealRustRealizationAssurance({
            workspaceRoot: root,
            artifact: res.artifact,
            receipt: res.receipt,
            intent: {
              schemaVersion: "intent-ledger/1",
              entries: [],
              ledgerDigest: C.sha256Digest("bad"),
            },
          }),
          "Invalid intent ledger"
        );
        assertRFail(
          sealRustRealizationAssurance({
            workspaceRoot: root,
            artifact: res.artifact,
            receipt: res.receipt,
            allowedExternalDeps: ["dep-a", "dep-a"],
          }),
          "Duplicate allowedExternalDeps"
        );

        const raw = readFileSync(sharedAsAbs, "utf8");
        const codec = Schema.fromJsonString(C.AssuranceManifest);
        assert.deepStrictEqual(
          yield* Schema.decodeEffect(codec)(Str.trim(raw)),
          res.manifest
        );
        const tampered = `${Str.slice(0, 12)(raw)}${raw[12] === "0" ? "1" : "0"}${Str.slice(13)(raw)}`;
        assert.isTrue(
          Result.isFailure(Schema.decodeResult(codec)(Str.trim(tampered)))
        );
        const specHash = yield* Schema.decodeEffect(C.Sha256Digest)(
          res.artifact.specHash
        );
        const artifactDigest = yield* Schema.decodeEffect(C.Sha256Digest)(
          res.artifact.contentHash
        );
        assert.isTrue(
          Result.isSuccess(
            C.checkReceiptEvidenceStructure({
              moduleName: res.artifact.moduleName,
              kind: "no-std-rust",
              specHash,
              backend: "lean4",
              toolchain: res.receipt.toolchain,
              artifactDigest,
              extractionDigest: res.extractionDigest,
              vectorsDigest: C.differentialVectorsDigest(res.artifact.vectors),
              theorems: res.manifest.theorems,
              receipt: res.receipt,
              expectedReceiptDigest: res.manifest.receiptDigest,
            })
          )
        );
      })
  );

  it.effect(
    "catches Rust-only wrapping_add mutant with exact proof-failure reason without executing unproved Rust, and rejects stale sealing",
    () =>
      Effect.gen(function* () {
        assert.isDefined(original);
        const mutant = Str.replace(
          "a.checked_add(b)",
          "Some(a.wrapping_add(b))"
        )(originalCode);
        assert.notStrictEqual(mutant, originalCode);
        writeFileSync(sharedRsAbs, mutant, "utf8");
        const audit = yield* verifyRustSourceAgainstSpec({
          config: cfg,
          request: mkReq(sharedRsRel, sharedAsRel),
          rustRelativePath: sharedRsRel,
        });
        assert.strictEqual(audit._tag, "Rejected");
        if (audit._tag === "Rejected") {
          assert.isTrue(
            Str.startsWith("Universal equality proof failed:")(audit.reason)
          );
          assert.isTrue(
            audit.extractionSucceeded &&
              audit.extractionDigest !== undefined &&
              !audit.proofPassed
          );
          assert.strictEqual(audit.concreteDisagreements.length, 0);
        }
        assertRFail(
          sealRustRealizationAssurance({
            workspaceRoot: root,
            artifact: original.artifact,
            receipt: original.receipt,
          }),
          "Stale or mutated Rust artifact"
        );
      })
  );

  it.effect(
    "rejects strict allowedAxioms policy violations with specific audit reason",
    () =>
      Effect.gen(function* () {
        const msg = failMsg(
          yield* Effect.exit(
            realizeNoStdRust({
              config: cfg,
              request: {
                ...mkReq(`${outDir}/strict/lib.rs`),
                manifest: { ...manifest(), allowedAxioms: [] },
              },
            })
          )
        );
        assert.include(msg, "Theorem kernel audit failed:");
        assert.include(msg, "unexpected axiom");
        assert.isFalse(existsSync(join(root, outDir, "strict", "lib.rs")));
      })
  );

  it.effect(
    "ignores real poisoned arith.olean and rustemit.olean in lake build dir",
    () =>
      Effect.gen(function* () {
        assert.isDefined(original);
        const pAbs = join(root, poisonedLakeRel);
        const psSrc = join(pAbs, "proofseam");
        const oleanDir = join(
          pAbs,
          ".lake",
          "build",
          "lib",
          "lean",
          "proofseam"
        );
        mkdirSync(psSrc, { recursive: true });
        mkdirSync(oleanDir, { recursive: true });
        copyFileSync(
          join(root, "lean", "proofseam", "arith.lean"),
          join(psSrc, "arith.lean")
        );
        copyFileSync(
          join(root, "lean", "proofseam", "rustemit.lean"),
          join(psSrc, "rustemit.lean")
        );
        const poisonSrc = join(pAbs, "poison-src", "proofseam");
        mkdirSync(poisonSrc, { recursive: true });
        const poisonArith = join(poisonSrc, "arith.lean");
        writeFileSync(
          poisonArith,
          "namespace Proofseam.Arith\ndef maxU64 : Nat := 2 ^ 64 - 1\ndef checkedAdd (_ a b : Nat) : Option Nat := some ((a + b) % (2 ^ 64))\ndef saturatingAdd (bound a b : Nat) : Nat := min (a + b) bound\nend Proofseam.Arith\n",
          "utf8"
        );
        const comp = spawnSync(
          join(homedir(), ".elan", "bin", "lean"),
          [
            "-R",
            join(pAbs, "poison-src"),
            "-o",
            join(oleanDir, "arith.olean"),
            poisonArith,
          ],
          {
            env: { ...process.env, ELAN_TOOLCHAIN: "leanprover/lean4:v4.36.0" },
            encoding: "utf8",
          }
        );
        assert.strictEqual(comp.status, 0);
        writeFileSync(
          join(oleanDir, "rustemit.olean"),
          "corrupt-olean",
          "utf8"
        );
        const regen = yield* realizeNoStdRust({
          config: { workspaceRoot: root, lakeDirectory: poisonedLakeRel },
          request: mkReq(sharedRsRel, sharedAsRel),
        });
        assert.strictEqual(readFileSync(sharedRsAbs, "utf8"), originalCode);
        assert.strictEqual(
          regen.artifact.contentHash,
          original.artifact.contentHash
        );
        assert.strictEqual(regen.manifest.status, "verified");
        poisonedRegen = regen;
      })
  );

  it.effect(
    "rejects cross-run receipts against the poisoned-lake regeneration",
    () =>
      Effect.gen(function* () {
        yield* Effect.void;
        assert.isDefined(poisonedRegen);
        assert.isDefined(original);
        assertRFail(
          sealRustRealizationAssurance({
            workspaceRoot: root,
            artifact: poisonedRegen.artifact,
            receipt: original.receipt,
          }),
          "Unproven or caller-minted artifact/receipt rejected"
        );
      })
  );

  it.effect(
    "still catches wrapping_add mutant even when poisoned arith.olean defines wrapping checkedAdd",
    () =>
      Effect.gen(function* () {
        writeFileSync(
          sharedRsAbs,
          Str.replace(
            "a.checked_add(b)",
            "Some(a.wrapping_add(b))"
          )(originalCode),
          "utf8"
        );
        const pAudit = yield* verifyRustSourceAgainstSpec({
          config: { workspaceRoot: root, lakeDirectory: poisonedLakeRel },
          request: mkReq(sharedRsRel, sharedAsRel),
          rustRelativePath: sharedRsRel,
        });
        assert.strictEqual(pAudit._tag, "Rejected");
        if (pAudit._tag === "Rejected")
          assert.isTrue(
            Str.startsWith("Universal equality proof failed:")(pAudit.reason)
          );
      })
  );
});
