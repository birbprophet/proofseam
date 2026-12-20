import * as fs from "node:fs";
import { join } from "node:path";

import { assert, describe, it } from "@effect/vitest";
import {
  cacheEntryPath,
  computeKey,
  computeMerkleCacheEntryHash,
  getCachedReceipt,
  MERKLE_CACHE_ENTRY_SCHEMA_VERSION,
  putCachedReceipt,
  verifyCachedReceipt,
} from "@proofseam/cli";
import * as C from "@proofseam/contract";
import * as A from "effect/Array";
import * as Result from "effect/Result";
import * as S from "effect/Schema";

import {
  depId,
  diamondNodes,
  must,
  PIN,
  workdir,
} from "./merkle-cache-test-helpers.ts";

const node = (
  id: string,
  body: string,
  deps: ReadonlyArray<string> = [],
  kind: C.DepNodeKind = "module"
): C.DepNode => ({
  id: depId(id),
  kind,
  contentHash: C.sha256Digest(body),
  deps: A.map(deps, depId),
});
const sampleReceipt = (
  key: C.MerkleCacheKey,
  overrides: Partial<C.VerificationReceipt> = {}
): C.VerificationReceipt => ({
  moduleName: "Top",
  specHash: key.closureHash,
  backend: key.pin.backend,
  toolchain: key.pin.toolchain,
  tcbLoc: 420,
  deBruijnBudgetLoc: C.DEFAULT_DE_BRUIJN_BUDGET_LOC,
  theoremCount: 4,
  claims: [
    { name: "Top.invariant", status: "proven", evidence: "leanchecker" },
  ],
  ...overrides,
});

const failOf = <A, E>(r: Result.Result<A, E>): E =>
  Result.isFailure(r) ? r.failure : assert.fail("expected failure");
const encodeAny = S.encodeSync(S.fromJsonString(S.Unknown));

describe("merkle receipt cache store", () => {
  it("derives deterministic keys for diamond DAGs independent of dep and node ordering", () => {
    const k1 = must(
      computeKey({
        nodes: diamondNodes(),
        targetId: depId("Top.invariant"),
        pin: PIN,
      })
    );
    const reordered: ReadonlyArray<C.DepNode> = [
      node("Unrelated", "noise-v2"),
      node("Top.invariant", "top-thm-v1", ["Top"], "theorem"),
      node("Top", "top-mod-v1", ["Right", "Left"], "module"),
      node("Right", "right-v1", ["Base"]),
      node("Base", "base-v1"),
      node("Left", "left-v1", ["Base"]),
    ];
    const k2 = must(
      computeKey({
        nodes: reordered,
        targetId: depId("Top.invariant"),
        pin: PIN,
      })
    );
    assert.deepStrictEqual(k2, k1);

    const changedLeaf = must(
      computeKey({
        nodes: [
          node("Base", "base-v2"),
          node("Left", "left-v1", ["Base"]),
          node("Right", "right-v1", ["Base"]),
          node("Top", "top-mod-v1", ["Left", "Right"], "module"),
          node("Top.invariant", "top-thm-v1", ["Top"], "theorem"),
        ],
        targetId: depId("Top.invariant"),
        pin: PIN,
      })
    );
    assert.notStrictEqual(changedLeaf.closureHash, k1.closureHash);
    assert.notStrictEqual(changedLeaf.cacheKey, k1.cacheKey);

    const changedToolchain = must(
      computeKey({
        nodes: diamondNodes(),
        targetId: depId("Top.invariant"),
        pin: { ...PIN, toolchain: "leanprover/lean4:v4.37.0" },
      })
    );
    assert.strictEqual(changedToolchain.closureHash, k1.closureHash);
    assert.notStrictEqual(changedToolchain.cacheKey, k1.cacheKey);

    const changedKernel = must(
      computeKey({
        nodes: diamondNodes(),
        targetId: depId("Top.invariant"),
        pin: { ...PIN, kernelVersion: "leanchecker:v4.37.0" },
      })
    );
    assert.strictEqual(changedKernel.closureHash, k1.closureHash);
    assert.notStrictEqual(changedKernel.cacheKey, k1.cacheKey);
  });

  it("rejects cycles, missing nodes, and duplicate nodes", () => {
    const cyc = failOf(
      computeKey({
        nodes: [node("A", "a", ["B"]), node("B", "b", ["A"])],
        targetId: depId("A"),
        pin: PIN,
      })
    );
    assert.strictEqual(cyc._tag, "CycleDetected");

    const selfCyc = failOf(
      computeKey({
        nodes: [node("A", "a", ["A"])],
        targetId: depId("A"),
        pin: PIN,
      })
    );
    assert.strictEqual(selfCyc._tag, "CycleDetected");

    const missingDep = failOf(
      computeKey({
        nodes: [node("A", "a", ["Ghost"])],
        targetId: depId("A"),
        pin: PIN,
      })
    );
    assert.strictEqual(missingDep._tag, "MissingNode");

    const missingTarget = failOf(
      computeKey({
        nodes: [node("A", "a")],
        targetId: depId("Absent"),
        pin: PIN,
      })
    );
    assert.strictEqual(missingTarget._tag, "MissingNode");

    const dup = failOf(
      computeKey({
        nodes: [node("A", "a1"), node("A", "a2")],
        targetId: depId("A"),
        pin: PIN,
      })
    );
    assert.strictEqual(dup._tag, "DuplicateNode");
  });

  it("roundtrips module and theorem keys atomically and reports miss on absent entries", () => {
    const root = workdir();
    const cacheDir = join(root, "merkle-cache");
    const modKey = must(
      computeKey({ nodes: diamondNodes(), targetId: depId("Top"), pin: PIN })
    );
    const thmKey = must(
      computeKey({
        nodes: diamondNodes(),
        targetId: depId("Top.invariant"),
        pin: PIN,
      })
    );

    for (const key of [modKey, thmKey]) {
      const receipt = sampleReceipt(key);
      const before = must(getCachedReceipt({ cacheDir, key }));
      assert.strictEqual(before._tag, "Miss");
      const verifyMiss = must(verifyCachedReceipt({ cacheDir, key }));
      assert.isFalse(verifyMiss.ok);
      assert.strictEqual(verifyMiss.status, "miss");

      const stored = must(putCachedReceipt({ cacheDir, key, receipt }));
      assert.isFalse(stored.alreadyCached);
      assert.strictEqual(
        stored.entry.schemaVersion,
        MERKLE_CACHE_ENTRY_SCHEMA_VERSION
      );
      assert.strictEqual(
        stored.entry.entryHash,
        computeMerkleCacheEntryHash(key, receipt)
      );
      assert.strictEqual(
        stored.entryPath,
        must(cacheEntryPath(cacheDir, key.cacheKey))
      );

      const hit = must(getCachedReceipt({ cacheDir, key }));
      assert.strictEqual(hit._tag, "Hit");
      if (hit._tag === "Hit") assert.deepStrictEqual(hit.entry, stored.entry);

      const hitByDigest = must(
        getCachedReceipt({ cacheDir, cacheKey: key.cacheKey })
      );
      assert.strictEqual(hitByDigest._tag, "Hit");

      const verified = must(verifyCachedReceipt({ cacheDir, key }));
      assert.isTrue(verified.ok);
      assert.strictEqual(verified.status, "hit");
      assert.deepStrictEqual(verified.entry, stored.entry);
    }

    assert.strictEqual(fs.readdirSync(cacheDir).length, 2);
  });

  it("binds receipts to module/theorem targets and specHash on both put and get/verify", () => {
    const root = workdir();
    const modKey = must(
      computeKey({ nodes: diamondNodes(), targetId: depId("Top"), pin: PIN })
    );
    const thmKey = must(
      computeKey({
        nodes: diamondNodes(),
        targetId: depId("Top.invariant"),
        pin: PIN,
      })
    );

    const cases: ReadonlyArray<
      readonly [string, C.MerkleCacheKey, C.VerificationReceipt]
    > = [
      ["module-other", modKey, sampleReceipt(modKey, { moduleName: "Other" })],
      [
        "module-unrelated-spec-hash",
        modKey,
        sampleReceipt(modKey, { specHash: C.sha256Digest("unrelated-spec") }),
      ],
      [
        "theorem-wrong-module-prefix",
        thmKey,
        sampleReceipt(thmKey, { moduleName: "Other" }),
      ],
      [
        "theorem-missing-claim",
        thmKey,
        sampleReceipt(thmKey, {
          claims: [
            { name: "Top.other", status: "proven", evidence: "leanchecker" },
          ],
        }),
      ],
      [
        "theorem-unproven-claim",
        thmKey,
        sampleReceipt(thmKey, {
          claims: [
            { name: "Top.invariant", status: "assumed", evidence: "tcb" },
          ],
        }),
      ],
      [
        "theorem-unrelated-spec-hash",
        thmKey,
        sampleReceipt(thmKey, { specHash: C.sha256Digest("unrelated-spec") }),
      ],
    ];

    for (const [name, key, badReceipt] of cases) {
      const cacheDir = join(root, name);
      const putErr = failOf(
        putCachedReceipt({ cacheDir, key, receipt: badReceipt })
      );
      assert.strictEqual(putErr.code, "schema", name);

      fs.mkdirSync(cacheDir, { recursive: true });
      const entryPath = must(cacheEntryPath(cacheDir, key.cacheKey));
      const forged = {
        schemaVersion: MERKLE_CACHE_ENTRY_SCHEMA_VERSION,
        key,
        receipt: badReceipt,
        entryHash: computeMerkleCacheEntryHash(key, badReceipt),
      };
      fs.writeFileSync(entryPath, encodeAny(forged));

      const got = must(getCachedReceipt({ cacheDir, key }));
      assert.strictEqual(got._tag, "Invalid", name);
      if (got._tag === "Invalid")
        assert.strictEqual(got.reason, "key-mismatch", name);

      const verified = must(verifyCachedReceipt({ cacheDir, key }));
      assert.isFalse(verified.ok, name);
      assert.strictEqual(verified.status, "tampered", name);
    }
  });

  it("computes claim-order-independent canonical entryHash via receiptDigest", () => {
    const root = workdir();
    const cacheDir = join(root, "canonical-claims");
    const key = must(
      computeKey({
        nodes: diamondNodes(),
        targetId: depId("Top.invariant"),
        pin: PIN,
      })
    );
    const claimA: C.SurfaceClaim = {
      name: "Top.invariant",
      status: "proven",
      evidence: "leanchecker",
    };
    const claimB: C.SurfaceClaim = {
      name: "Top.helper",
      status: "proven",
      evidence: "leanchecker",
    };
    const r1 = sampleReceipt(key, { claims: [claimA, claimB] });
    const r2 = sampleReceipt(key, { claims: [claimB, claimA] });

    assert.strictEqual(C.receiptDigest(r1), C.receiptDigest(r2));
    assert.strictEqual(
      computeMerkleCacheEntryHash(key, r1),
      computeMerkleCacheEntryHash(key, r2)
    );

    const first = must(putCachedReceipt({ cacheDir, key, receipt: r1 }));
    assert.isFalse(first.alreadyCached);
    const second = must(putCachedReceipt({ cacheDir, key, receipt: r2 }));
    assert.isTrue(second.alreadyCached);
    assert.strictEqual(second.entry.entryHash, first.entry.entryHash);
  });

  it("enforces immutable write-once cache entries and rejects conflicting overwrites", () => {
    const root = workdir();
    const cacheDir = join(root, "immutable");
    const key = must(
      computeKey({ nodes: diamondNodes(), targetId: depId("Top"), pin: PIN })
    );
    const original = sampleReceipt(key, { theoremCount: 4 });
    const conflicting = sampleReceipt(key, { theoremCount: 99 });

    const first = must(putCachedReceipt({ cacheDir, key, receipt: original }));
    assert.isFalse(first.alreadyCached);
    const rawBefore = fs.readFileSync(first.entryPath, "utf8");

    const idempotent = must(
      putCachedReceipt({ cacheDir, key, receipt: original })
    );
    assert.isTrue(idempotent.alreadyCached);
    assert.deepStrictEqual(idempotent.entry, first.entry);
    assert.strictEqual(fs.readFileSync(first.entryPath, "utf8"), rawBefore);

    const conflict = failOf(
      putCachedReceipt({ cacheDir, key, receipt: conflicting })
    );
    assert.strictEqual(conflict.code, "conflict");
    assert.strictEqual(fs.readFileSync(first.entryPath, "utf8"), rawBefore);
    const stillOriginal = must(getCachedReceipt({ cacheDir, key }));
    assert.strictEqual(stillOriginal._tag, "Hit");
    if (stillOriginal._tag === "Hit")
      assert.strictEqual(stillOriginal.entry.receipt.theoremCount, 4);

    const tamperedDir = join(root, "tampered-no-overwrite");
    const storedTampered = must(
      putCachedReceipt({ cacheDir: tamperedDir, key, receipt: original })
    );
    fs.writeFileSync(storedTampered.entryPath, "{ corrupted");
    const tamperConflict = failOf(
      putCachedReceipt({ cacheDir: tamperedDir, key, receipt: original })
    );
    assert.strictEqual(tamperConflict.code, "conflict");
    assert.strictEqual(
      fs.readFileSync(storedTampered.entryPath, "utf8"),
      "{ corrupted"
    );
  });

  it("rejects raw '..' segments, intermediate symlink ancestors, path traversal, and mismatched pins", () => {
    const root = workdir();
    const cacheDir = join(root, "cache");
    const key = must(
      computeKey({
        nodes: diamondNodes(),
        targetId: depId("Top.invariant"),
        pin: PIN,
      })
    );

    for (const badDir of [
      "../escape",
      "a/../b",
      `${root}/sub/../escape`,
      "sub\\..\\escape",
    ]) {
      const pathErr = failOf(cacheEntryPath(badDir, key.cacheKey));
      assert.strictEqual(pathErr.code, "unsafe-path", badDir);
      const putErr = failOf(
        putCachedReceipt({
          cacheDir: badDir,
          key,
          receipt: sampleReceipt(key),
        })
      );
      assert.strictEqual(putErr.code, "unsafe-path", badDir);
      const getErr = failOf(getCachedReceipt({ cacheDir: badDir, key }));
      assert.strictEqual(getErr.code, "unsafe-path", badDir);
    }

    for (const badKey of [
      "../escape",
      "sha256:../escape",
      "sha256:ZZZZ",
      "sha256:0123456789abcdef",
      "sha256:0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdeF",
    ]) {
      const err = failOf(cacheEntryPath(cacheDir, badKey));
      assert.strictEqual(err.code, "unsafe-path", badKey);
      const getErr = failOf(getCachedReceipt({ cacheDir, cacheKey: badKey }));
      assert.strictEqual(getErr.code, "unsafe-path", badKey);
    }

    const wrongToolchain = failOf(
      putCachedReceipt({
        cacheDir,
        key,
        receipt: sampleReceipt(key, { toolchain: "leanprover/lean4:v4.99.0" }),
      })
    );
    assert.strictEqual(wrongToolchain.code, "schema");

    const wrongBackend = failOf(
      putCachedReceipt({
        cacheDir,
        key,
        receipt: sampleReceipt(key, { backend: "independent-kernel" }),
      })
    );
    assert.strictEqual(wrongBackend.code, "schema");

    const realTarget = join(root, "real-dir");
    fs.mkdirSync(realTarget, { recursive: true });
    const symlinkParent = join(root, "symlink-parent");
    fs.symlinkSync(realTarget, symlinkParent, "dir");

    for (const symDir of [
      symlinkParent,
      join(symlinkParent, "cache"),
      join(symlinkParent, "deep", "nested", "cache"),
    ]) {
      const putSym = failOf(
        putCachedReceipt({
          cacheDir: symDir,
          key,
          receipt: sampleReceipt(key),
        })
      );
      assert.strictEqual(putSym.code, "unsafe-path", symDir);
      const getSym = must(getCachedReceipt({ cacheDir: symDir, key }));
      assert.strictEqual(getSym._tag, "Invalid", symDir);
      if (getSym._tag === "Invalid")
        assert.strictEqual(getSym.reason, "unsafe-path", symDir);
      const verifySym = must(verifyCachedReceipt({ cacheDir: symDir, key }));
      assert.isFalse(verifySym.ok, symDir);
      assert.strictEqual(verifySym.status, "tampered", symDir);
    }

    const entryPath = must(cacheEntryPath(cacheDir, key.cacheKey));
    fs.mkdirSync(cacheDir, { recursive: true });
    const outsideFile = join(root, "outside.json");
    fs.writeFileSync(outsideFile, "{}");
    fs.symlinkSync(outsideFile, entryPath);
    const putSymFile = failOf(
      putCachedReceipt({ cacheDir, key, receipt: sampleReceipt(key) })
    );
    assert.strictEqual(putSymFile.code, "unsafe-path");
    const getSymFile = must(getCachedReceipt({ cacheDir, key }));
    assert.strictEqual(getSymFile._tag, "Invalid");
    if (getSymFile._tag === "Invalid")
      assert.strictEqual(getSymFile.reason, "unsafe-path");
  });

  it("fails closed on every tamper vector", () => {
    const root = workdir();
    const key = must(
      computeKey({
        nodes: diamondNodes(),
        targetId: depId("Top.invariant"),
        pin: PIN,
      })
    );
    const altKey = must(
      computeKey({
        nodes: diamondNodes(),
        targetId: depId("Top.invariant"),
        pin: { ...PIN, kernelVersion: "leanchecker:v4.99.0" },
      })
    );
    const receipt = sampleReceipt(key);

    const setup = (
      name: string,
      mutate: (entryPath: string, raw: string) => void
    ) => {
      const cacheDir = join(root, name);
      const stored = must(putCachedReceipt({ cacheDir, key, receipt }));
      const raw = fs.readFileSync(stored.entryPath, "utf8");
      mutate(stored.entryPath, raw);
      const looked = must(getCachedReceipt({ cacheDir, key }));
      assert.strictEqual(looked._tag, "Invalid", name);
      const verified = must(verifyCachedReceipt({ cacheDir, key }));
      assert.isFalse(verified.ok, name);
      assert.strictEqual(verified.status, "tampered", name);
      return looked._tag === "Invalid" ? looked.reason : assert.fail(name);
    };

    const parseStored = (raw: string) =>
      S.decodeSync(S.fromJsonString(S.Record(S.String, S.Unknown)))(raw);

    assert.strictEqual(
      setup("modified-receipt", (p, raw) => {
        const obj = parseStored(raw);
        fs.writeFileSync(
          p,
          encodeAny({
            ...obj,
            receipt: sampleReceipt(key, { theoremCount: 999 }),
          })
        );
      }),
      "entry-hash-mismatch"
    );

    assert.strictEqual(
      setup("modified-closure-hash", (p, raw) => {
        const obj = parseStored(raw);
        fs.writeFileSync(
          p,
          encodeAny({
            ...obj,
            key: { ...key, closureHash: C.sha256Digest("forged-closure") },
          })
        );
      }),
      "key-mismatch"
    );

    assert.strictEqual(
      setup("modified-toolchain", (p, raw) => {
        const obj = parseStored(raw);
        fs.writeFileSync(
          p,
          encodeAny({
            ...obj,
            key: {
              ...key,
              pin: { ...PIN, toolchain: "leanprover/lean4:v0.0.0" },
            },
          })
        );
      }),
      "key-mismatch"
    );

    assert.strictEqual(
      setup("modified-kernel-version", (p, raw) => {
        const obj = parseStored(raw);
        fs.writeFileSync(
          p,
          encodeAny({
            ...obj,
            key: {
              ...key,
              pin: { ...PIN, kernelVersion: "leanchecker:forged" },
            },
          })
        );
      }),
      "key-mismatch"
    );

    assert.strictEqual(
      setup("swapped-signed-entry", (p) => {
        const altReceipt = sampleReceipt(altKey);
        const forgedEntry = {
          schemaVersion: MERKLE_CACHE_ENTRY_SCHEMA_VERSION,
          key: altKey,
          receipt: altReceipt,
          entryHash: computeMerkleCacheEntryHash(altKey, altReceipt),
        };
        fs.writeFileSync(p, encodeAny(forgedEntry));
      }),
      "key-mismatch"
    );

    assert.strictEqual(
      setup("wrong-entry-hash", (p, raw) => {
        const obj = parseStored(raw);
        fs.writeFileSync(
          p,
          encodeAny({ ...obj, entryHash: C.sha256Digest("wrong-entry-hash") })
        );
      }),
      "entry-hash-mismatch"
    );

    assert.strictEqual(
      setup("corrupted-json", (p) => {
        fs.writeFileSync(p, "{ corrupted");
      }),
      "corrupt-json"
    );

    assert.strictEqual(
      setup("invalid-receipt-schema", (p, raw) => {
        const obj = parseStored(raw);
        fs.writeFileSync(
          p,
          encodeAny({
            ...obj,
            receipt: { ...receipt, theoremCount: -1 },
          })
        );
      }),
      "invalid-entry"
    );
  });
});
