import * as fs from "node:fs";
import { dirname, join } from "node:path";

import { assert, describe, it } from "@effect/vitest";
import {
  CACHE_USAGE,
  CacheReport,
  cacheEntryPath,
  computeKey,
  getCachedReceipt,
  main,
  putCachedReceipt,
  verifyCachedReceipt,
} from "@proofseam/cli";
import * as C from "@proofseam/core/contract";
import * as A from "effect/Array";
import * as E from "effect/Effect";
import * as Result from "effect/Result";
import * as S from "effect/Schema";

import { errCode, run, tree } from "./cli-test-helpers.ts";

const depId = (raw: string) => S.decodeSync(C.DepNodeId)(raw);
const must = <T, E>(r: Result.Result<T, E>): T =>
  Result.isSuccess(r) ? r.success : assert.fail(String(r.failure));
const failOf = <T, E>(r: Result.Result<T, E>): E =>
  Result.isFailure(r) ? r.failure : assert.fail("expected failure");
const PIN: C.ToolchainPin = {
  toolchain: "leanprover/lean4:v4.36.0",
  backend: "lean4",
  kernelVersion: "leanchecker:v4.36.0",
};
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
const diamond = (): ReadonlyArray<C.DepNode> => [
  node("Base", "base-v1"),
  node("Left", "left-v1", ["Base"]),
  node("Right", "right-v1", ["Base"]),
  node("Top", "top-mod-v1", ["Left", "Right"], "module"),
  node("Top.invariant", "top-thm-v1", ["Top"], "theorem"),
];
const receipt = (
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
const encodeAny = S.encodeSync(S.fromJsonString(S.Unknown));
const writeJson = (root: string, rel: string, value: unknown) => {
  const file = join(root, rel);
  fs.mkdirSync(dirname(file), { recursive: true });
  fs.writeFileSync(file, encodeAny(value));
  return file;
};
const parseReport = (raw: string) =>
  S.decodeSync(S.fromJsonString(CacheReport))(raw);

describe("cache store", () => {
  it("computes keys and rejects malformed or tampered entries", () => {
    const key = must(
      computeKey({
        nodes: diamond(),
        targetId: depId("Top.invariant"),
        pin: PIN,
      })
    );
    for (const [nodes, targetId, tag] of [
      [[node("A", "a", ["B"]), node("B", "b", ["A"])], "A", "CycleDetected"],
      [[node("A", "a", ["Ghost"])], "A", "MissingNode"],
      [[node("A", "a1"), node("A", "a2")], "A", "DuplicateNode"],
    ] as const) {
      const bad = computeKey({ nodes, targetId: depId(targetId), pin: PIN });
      assert.strictEqual(failOf(bad)._tag, tag);
    }
    const root = tree({});
    const cacheDir = join(root, "cache");
    const modKey = must(
      computeKey({ nodes: diamond(), targetId: depId("Top"), pin: PIN })
    );
    assert.strictEqual(
      failOf(cacheEntryPath("../escape", key.cacheKey)).code,
      "unsafe-path"
    );
    const link = join(root, "link");
    fs.mkdirSync(join(root, "real"));
    fs.symlinkSync(join(root, "real"), link, "dir");
    const linked = putCachedReceipt({
      cacheDir: link,
      key,
      receipt: receipt(key),
    });
    assert.strictEqual(failOf(linked).code, "unsafe-path");
    for (const k of [modKey, key]) {
      const r = receipt(k);
      assert.strictEqual(
        must(verifyCachedReceipt({ cacheDir, key: k })).status,
        "miss"
      );
      must(putCachedReceipt({ cacheDir, key: k, receipt: r }));
    }
    const modReceipt = receipt(modKey);
    must(putCachedReceipt({ cacheDir, key: modKey, receipt: modReceipt }));
    const duplicate = must(
      putCachedReceipt({ cacheDir, key: modKey, receipt: modReceipt })
    );
    assert.isTrue(duplicate.alreadyCached);
    const conflict = putCachedReceipt({
      cacheDir,
      key: modKey,
      receipt: receipt(modKey, { theoremCount: 99 }),
    });
    assert.strictEqual(failOf(conflict).code, "conflict");
    const tamperDir = join(root, "tamper");
    const item = must(
      putCachedReceipt({
        cacheDir: tamperDir,
        key: modKey,
        receipt: modReceipt,
      })
    );
    fs.writeFileSync(item.entryPath, "{bad");
    const got = must(getCachedReceipt({ cacheDir: tamperDir, key: modKey }));
    assert.strictEqual(got._tag, "Invalid");
    assert.strictEqual(
      must(verifyCachedReceipt({ cacheDir: tamperDir, key: modKey })).status,
      "tampered"
    );
  });
});

describe("cache CLI", () => {
  it.effect("runs key, put, get, verify and reports errors", () =>
    E.gen(function* () {
      const help = yield* run(["cache", "--help"]);
      assert.strictEqual(help.output, CACHE_USAGE);
      const root = tree({});
      const cacheDir = join(root, "cache");
      const dag = writeJson(root, "dag.json", {
        nodes: diamond(),
        targetId: "Top.invariant",
        pin: PIN,
      });
      const keyRun = yield* run(["cache", "key", dag, "--json"]);
      assert.strictEqual(keyRun.exitCode, 0);
      const keyReport = parseReport(keyRun.output);
      if (keyReport.key === null) assert.fail("missing key");
      const receiptFile = writeJson(
        root,
        "receipt.json",
        receipt(keyReport.key)
      );
      const keyFile = writeJson(root, "key.json", keyReport.key);
      const miss = yield* run([
        "cache",
        "get",
        "--key",
        keyFile,
        "--cache-dir",
        cacheDir,
        "--json",
      ]);
      assert.strictEqual(miss.exitCode, 2);
      assert.strictEqual(parseReport(miss.output).status, "miss");
      const put = yield* run([
        "cache",
        "put",
        "--dag",
        dag,
        "--receipt",
        receiptFile,
        "--cache-dir",
        cacheDir,
        "--json",
      ]);
      assert.strictEqual(put.exitCode, 0);
      const hit = yield* run([
        "cache",
        "verify",
        "--dag",
        dag,
        "--cache-dir",
        cacheDir,
        "--json",
      ]);
      assert.strictEqual(hit.exitCode, 0);
      assert.strictEqual(parseReport(hit.output).status, "hit");
      assert.strictEqual(yield* errCode(["cache", "bogus"]), "usage");
    })
  );

  it("returns exit codes through main()", async () => {
    const root = tree({});
    const cacheDir = join(root, "cache");
    const dag = writeJson(root, "dag.json", {
      nodes: diamond(),
      targetId: "Top.invariant",
      pin: PIN,
    });
    const captured = async (args: ReadonlyArray<string>) => {
      const out: Array<string> = [];
      const origOut = process.stdout.write.bind(process.stdout);
      const origErr = process.stderr.write.bind(process.stderr);
      process.stdout.write = (c: string | Uint8Array) => {
        out.push(String(c));
        return true;
      };
      process.stderr.write = () => true;
      try {
        return { exitCode: await main(args), stdout: A.join(out, "") };
      } finally {
        process.stdout.write = origOut;
        process.stderr.write = origErr;
      }
    };
    const miss = await captured([
      "cache",
      "get",
      "--dag",
      dag,
      "--cache-dir",
      cacheDir,
      "--json",
    ]);
    assert.strictEqual(miss.exitCode, 2);
    assert.strictEqual(parseReport(miss.stdout).status, "miss");
    assert.strictEqual((await captured(["cache", "bogus"])).exitCode, 1);
  });
});
