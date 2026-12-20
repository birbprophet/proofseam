import * as fs from "node:fs";
import { dirname, join } from "node:path";

import { NodeServices } from "@effect/platform-node";
import { assert, describe, it } from "@effect/vitest";
import {
  CACHE_USAGE,
  CacheReport,
  computeKey,
  main,
  runCli,
  USAGE,
} from "@proofseam/cli";
import * as C from "@proofseam/contract";
import * as A from "effect/Array";
import * as E from "effect/Effect";
import * as S from "effect/Schema";
import * as Str from "effect/String";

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

const writeJson = (root: string, rel: string, value: unknown): string => {
  const file = join(root, rel);
  fs.mkdirSync(dirname(file), { recursive: true });
  fs.writeFileSync(file, S.encodeSync(S.fromJsonString(S.Unknown))(value));
  return file;
};
const parseCacheReport = (raw: string) =>
  S.decodeSync(S.fromJsonString(CacheReport))(raw);

const runMainCaptured = async (args: ReadonlyArray<string>) => {
  const stdoutChunks: Array<string> = [];
  const stderrChunks: Array<string> = [];
  const origOut = process.stdout.write.bind(process.stdout);
  const origErr = process.stderr.write.bind(process.stderr);
  process.stdout.write = (chunk: string | Uint8Array) => {
    stdoutChunks.push(String(chunk));
    return true;
  };
  process.stderr.write = (chunk: string | Uint8Array) => {
    stderrChunks.push(String(chunk));
    return true;
  };
  try {
    const exitCode = await main(args);
    return {
      exitCode,
      stdout: A.join(stdoutChunks, ""),
      stderr: A.join(stderrChunks, ""),
    };
  } finally {
    process.stdout.write = origOut;
    process.stderr.write = origErr;
  }
};

describe("proofseam cache CLI", () => {
  it.effect(
    "runs key, put, get, verify end-to-end with deterministic JSON and exit codes",
    () =>
      E.gen(function* () {
        assert.isTrue(Str.includes("cache key|put|get|verify")(USAGE));
        const help = yield* runCli(["cache", "--help"]);
        assert.strictEqual(help.exitCode, 0);
        assert.strictEqual(help.output, CACHE_USAGE);
        const subHelp = yield* runCli(["cache", "get", "--help"]);
        assert.strictEqual(subHelp.exitCode, 0);
        assert.strictEqual(subHelp.output, CACHE_USAGE);

        const root = workdir();
        const cacheDir = join(root, "merkle-cache");
        const dagFile = writeJson(root, "dag.json", {
          nodes: diamondNodes(),
          targetId: "Top.invariant",
          pin: PIN,
        });

        const keyRun = yield* runCli(["cache", "key", dagFile, "--json"]);
        assert.strictEqual(keyRun.exitCode, 0);
        const keyReport = parseCacheReport(keyRun.output);
        assert.strictEqual(keyReport.action, "key");
        assert.isTrue(keyReport.ok);
        assert.isNotNull(keyReport.key);
        const keyRun2 = yield* runCli([
          "cache",
          "key",
          "--input",
          dagFile,
          "--json",
        ]);
        assert.strictEqual(keyRun2.output, keyRun.output);
        const keyText = yield* runCli(["cache", "key", dagFile]);
        assert.strictEqual(keyText.exitCode, 0);
        assert.isTrue(Str.startsWith("cache key: sha256:")(keyText.output));

        const receipt = sampleReceipt(keyReport.key);
        const receiptFile = writeJson(root, "receipt.json", receipt);
        const conflictingReceiptFile = writeJson(
          root,
          "receipt-conflict.json",
          sampleReceipt(keyReport.key, { theoremCount: 99 })
        );
        const keyFile = writeJson(root, "key.json", keyReport.key);
        const keyReportFile = join(root, "key-report.json");
        fs.writeFileSync(keyReportFile, keyRun.output);

        const missGet = yield* runCli([
          "cache",
          "get",
          "--key",
          keyFile,
          "--cache-dir",
          cacheDir,
          "--json",
        ]);
        assert.strictEqual(missGet.exitCode, 2);
        const missReport = parseCacheReport(missGet.output);
        assert.isFalse(missReport.ok);
        assert.strictEqual(missReport.hit, false);
        assert.strictEqual(missReport.status, "miss");

        const missVerify = yield* runCli([
          "cache",
          "verify",
          "--dag",
          dagFile,
          "--cache-dir",
          cacheDir,
        ]);
        assert.strictEqual(missVerify.exitCode, 2);
        assert.isTrue(Str.includes("MISS")(missVerify.output));

        const putRun = yield* runCli([
          "cache",
          "put",
          "--key",
          keyReportFile,
          "--receipt",
          receiptFile,
          "--cache-dir",
          cacheDir,
          "--json",
        ]);
        assert.strictEqual(putRun.exitCode, 0);
        const putReport = parseCacheReport(putRun.output);
        assert.isTrue(putReport.ok);
        assert.isNotNull(putReport.entry);

        const reputSame = yield* runCli([
          "cache",
          "put",
          "--key",
          keyFile,
          "--receipt",
          receiptFile,
          "--cache-dir",
          cacheDir,
          "--json",
        ]);
        assert.strictEqual(reputSame.exitCode, 0);

        const reputConflict = yield* E.flip(
          runCli([
            "cache",
            "put",
            "--key",
            keyFile,
            "--receipt",
            conflictingReceiptFile,
            "--cache-dir",
            cacheDir,
          ])
        );
        assert.strictEqual(reputConflict.code, "conflict");

        const hitGet = yield* runCli([
          "cache",
          "get",
          "--key",
          keyFile,
          "--cache-dir",
          cacheDir,
          "--json",
        ]);
        assert.strictEqual(hitGet.exitCode, 0);
        const hitReport = parseCacheReport(hitGet.output);
        assert.isTrue(hitReport.ok);
        assert.strictEqual(hitReport.hit, true);
        assert.strictEqual(hitReport.status, "hit");
        assert.deepStrictEqual(hitReport.entry?.receipt, receipt);

        const hitVerifyDag = yield* runCli([
          "cache",
          "verify",
          "--dag",
          dagFile,
          "--cache-dir",
          cacheDir,
          "--json",
        ]);
        assert.strictEqual(hitVerifyDag.exitCode, 0);
        assert.strictEqual(parseCacheReport(hitVerifyDag.output).status, "hit");

        const hitVerifyKey = yield* runCli([
          "cache",
          "verify",
          "--cache-key",
          keyReport.key.cacheKey,
          "--cache-dir",
          cacheDir,
        ]);
        assert.strictEqual(hitVerifyKey.exitCode, 0);
        assert.isTrue(Str.includes("HIT")(hitVerifyKey.output));

        const entryPath = putReport.entryPath ?? assert.fail("entryPath");
        fs.writeFileSync(entryPath, "{ tampered");
        const tamperedGet = yield* runCli([
          "cache",
          "get",
          "--key",
          keyFile,
          "--cache-dir",
          cacheDir,
          "--json",
        ]);
        assert.strictEqual(tamperedGet.exitCode, 2);
        const tamperedReport = parseCacheReport(tamperedGet.output);
        assert.isFalse(tamperedReport.ok);
        assert.strictEqual(tamperedReport.status, "tampered");

        const tamperedVerify = yield* runCli([
          "cache",
          "verify",
          "--key",
          keyFile,
          "--cache-dir",
          cacheDir,
          "--json",
        ]);
        assert.strictEqual(tamperedVerify.exitCode, 2);
        assert.strictEqual(
          parseCacheReport(tamperedVerify.output).status,
          "tampered"
        );
      }).pipe(E.provide(NodeServices.layer))
  );

  it.effect(
    "exits with code 1 errors on usage, IO, schema, and DAG failures",
    () =>
      E.gen(function* () {
        const root = workdir();
        const cacheDir = join(root, "cache");
        const cycleFile = writeJson(root, "cycle.json", {
          nodes: [node("A", "a", ["B"]), node("B", "b", ["A"])],
          targetId: "A",
          pin: PIN,
        });
        const badJsonFile = join(root, "bad.json");
        fs.writeFileSync(badJsonFile, "{");
        const validDag = writeJson(root, "dag.json", {
          nodes: diamondNodes(),
          targetId: "Top.invariant",
          pin: PIN,
        });

        const cycleErr = yield* E.flip(runCli(["cache", "key", cycleFile]));
        assert.strictEqual(cycleErr.code, "dag");

        const badJsonErr = yield* E.flip(runCli(["cache", "key", badJsonFile]));
        assert.strictEqual(badJsonErr.code, "schema");

        const missingErr = yield* E.flip(
          runCli(["cache", "key", join(root, "nope.json")])
        );
        assert.strictEqual(missingErr.code, "io");

        for (const args of [
          ["cache"],
          ["cache", "bogus"],
          ["cache", "key", validDag, "--input", validDag],
          ["cache", "put", "--dag", validDag],
          [
            "cache",
            "put",
            "--key",
            validDag,
            "--dag",
            validDag,
            "--receipt",
            validDag,
          ],
          ["cache", "get", "--cache-dir", cacheDir],
          ["cache", "get", "--cache-key", "../escape", "--cache-dir", cacheDir],
          [
            "cache",
            "get",
            "--dag",
            validDag,
            "--cache-dir",
            `${root}/sub/../escape`,
          ],
          ["cache", "verify", "--key", validDag, "--dag", validDag],
        ]) {
          const err = yield* E.flip(runCli(args));
          assert.strictEqual(err.code, "usage", A.join(args, " "));
        }
      }).pipe(E.provide(NodeServices.layer))
  );

  it("returns exit codes 0, 1, and 2 through main()", async () => {
    const root = workdir();
    const cacheDir = join(root, "cache");
    const key = must(
      computeKey({
        nodes: diamondNodes(),
        targetId: depId("Top.invariant"),
        pin: PIN,
      })
    );
    const dagFile = writeJson(root, "dag.json", {
      nodes: diamondNodes(),
      targetId: "Top.invariant",
      pin: PIN,
    });
    const receiptFile = writeJson(root, "receipt.json", sampleReceipt(key));

    const miss = await runMainCaptured([
      "cache",
      "get",
      "--dag",
      dagFile,
      "--cache-dir",
      cacheDir,
      "--json",
    ]);
    assert.strictEqual(miss.exitCode, 2);
    assert.strictEqual(parseCacheReport(miss.stdout).status, "miss");

    const put = await runMainCaptured([
      "cache",
      "put",
      "--dag",
      dagFile,
      "--receipt",
      receiptFile,
      "--cache-dir",
      cacheDir,
      "--json",
    ]);
    assert.strictEqual(put.exitCode, 0);

    const hit = await runMainCaptured([
      "cache",
      "verify",
      "--dag",
      dagFile,
      "--cache-dir",
      cacheDir,
      "--json",
    ]);
    assert.strictEqual(hit.exitCode, 0);
    assert.strictEqual(parseCacheReport(hit.stdout).status, "hit");

    const bad = await runMainCaptured(["cache", "bogus"]);
    assert.strictEqual(bad.exitCode, 1);
    assert.strictEqual(bad.stdout, "");
    assert.isTrue(Str.startsWith("proofseam: ")(bad.stderr));

    const diagReceiptFile = writeJson(root, "diag-receipt.json", {
      ...sampleReceipt(key),
      mode: "diagnostic",
    });
    const diagPut = await runMainCaptured([
      "cache",
      "put",
      "--dag",
      dagFile,
      "--receipt",
      diagReceiptFile,
      "--cache-dir",
      cacheDir,
      "--json",
    ]);
    assert.notStrictEqual(diagPut.exitCode, 0);
  });
});
