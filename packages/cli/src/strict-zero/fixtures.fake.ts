import fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";

import { expect } from "@effect/vitest";
import * as C from "@proofseam/core/contract";
import * as W from "@proofseam/core/witness";
import * as A from "effect/Array";
import * as Schema from "effect/Schema";

import { main } from "../index.ts";

export const parseOkJson = Schema.decodeUnknownSync(
  Schema.fromJsonString(Schema.Struct({ ok: Schema.Boolean }))
);

export const makeTempDir = (prefix: string) =>
  fs.mkdtempSync(path.join(os.tmpdir(), prefix));

const writeText = (root: string, rel: string, content: string) => {
  const full = path.join(root, rel);
  fs.mkdirSync(path.dirname(full), { recursive: true });
  fs.writeFileSync(full, content, "utf8");
  return full;
};

export const captureMain = async (args: ReadonlyArray<string>) => {
  const out: Array<string> = [];
  const err: Array<string> = [];
  const origOut = process.stdout.write.bind(process.stdout);
  const origErr = process.stderr.write.bind(process.stderr);
  process.stdout.write = (chunk: string | Uint8Array) => {
    out.push(String(chunk));
    return true;
  };
  process.stderr.write = (chunk: string | Uint8Array) => {
    err.push(String(chunk));
    return true;
  };
  try {
    const code = await main(args);
    return { code, stdout: A.join(out, ""), stderr: A.join(err, "") };
  } finally {
    process.stdout.write = origOut;
    process.stderr.write = origErr;
  }
};

export const cleanConfig = JSON.stringify({
  version: 1,
  mode: "gate",
  witness: {},
});

export const commands = [["analyze"], ["check"], ["witness", "analyze"]];
export const gate = { version: 1, mode: "gate", witness: {} };
export const boundary = { include: ["src/**"] };
export const crate = { path: "crates/a" };

const finding = Schema.Struct({
  file: Schema.String,
  code: Schema.String,
  line: Schema.optionalKey(Schema.Number),
});
const scan = Schema.Struct({
  scannedFiles: Schema.Number,
  findings: Schema.Array(finding),
});

export const decodeEvidence = Schema.decodeSync(
  Schema.fromJsonString(
    Schema.Struct({
      configDigest: C.Sha256Digest,
      configMode: Schema.Literal("gate"),
      tiers: Schema.Array(
        Schema.Struct({
          tier: Schema.String,
          ok: Schema.Boolean,
          report: Schema.optionalKey(Schema.Unknown),
        })
      ),
      formula: Schema.optionalKey(scan),
      coverage: Schema.optionalKey(W.CoverageReport),
      checks: Schema.optionalKey(
        Schema.Array(Schema.Struct({ kind: Schema.String, ok: Schema.Boolean }))
      ),
    })
  )
);

export const witnessScan = (record: ReturnType<typeof decodeEvidence>) => {
  const [w] = A.filter(record.tiers, (t) => t.tier === "witness");
  expect(w).toBeDefined();
  const result = Schema.decodeUnknownSync(scan)(w?.report);
  expect(result.scannedFiles).toBeGreaterThan(0);
  return result;
};

export const strictZeroOps = { writeText };
