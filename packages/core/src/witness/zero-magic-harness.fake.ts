import { Worker } from "node:worker_threads";

import { assert } from "@effect/vitest";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";
import * as S from "effect/Schema";

import * as C from "../contract/zero-magic-constant.ts";

export const RS_FILE = "programs/vault/math/case.rs";

const decodeVerdict = S.decodeResult(C.ZeroMagicConstantVerdict);

export const assertValidVerdict = (verdict: C.ZeroMagicConstantVerdict) => {
  const decoded = decodeVerdict(verdict);
  assert.isTrue(
    Result.isSuccess(decoded),
    Result.isFailure(decoded) ? decoded.failure.message : ""
  );
  assert.strictEqual(verdict.accepted, verdict.violations.length === 0);
  for (const finding of verdict.violations) {
    if (finding.span !== undefined) {
      assert.strictEqual(finding.line, finding.span.line);
      assert.strictEqual(finding.column, finding.span.column);
      assert.isAtLeast(finding.span.end, finding.span.start);
      assert.isAtLeast(finding.span.line, 1);
      assert.isAtLeast(finding.span.column, 1);
    }
  }
};

const IMPORT_PROBE = `
const { parentPort, workerData } = require("node:worker_threads");
const fs = require("node:fs");
const real = fs.existsSync;
fs.existsSync = (p) => !String(p).includes("tree-sitter-rust.wasm") && real(p);
require("node:module").syncBuiltinESMExports();
const probe = async () => {
  const W = await import(workerData.url);
  const results = [];
  for (const file of workerData.files) {
    const verdict = await W.runZeroMagicConstantGateJson(JSON.stringify({
      schemaVersion: "zero-magic-constant/1", policy: { mathPaths: [file.path] }, files: [file],
    }));
    results.push([verdict.accepted, ...verdict.violations.map((v) => v.code)]);
  }
  return results;
};
probe().then((x) => parentPort.postMessage(x), (e) => parentPort.postMessage(String(e)));
`;

const probeImport = (files: ReadonlyArray<C.ZeroMagicConstantSource>) =>
  new Promise<unknown>((resolve, reject) => {
    const worker = new Worker(IMPORT_PROBE, {
      eval: true,
      workerData: {
        url: new URL("./index.ts", import.meta.url).href,
        files,
      },
    });
    worker.once("message", resolve);
    worker.once("error", reject);
  });

type Language = "rs" | "ts";

const SOURCES = { rs: "fn f() {}", ts: "export const one = 1;" } as const;

export const checkImport = (order: ReadonlyArray<Language>) =>
  Effect.gen(function* () {
    const imported = yield* Effect.promise(() =>
      probeImport(
        Arr.map(order, (language) => ({
          path: `m/a.${language}`,
          source: SOURCES[language],
        }))
      )
    );
    assert.deepStrictEqual(
      imported,
      Arr.map(order, (language) =>
        language === "rs" ? [false, "analyzer-unavailable"] : [true]
      )
    );
  });
