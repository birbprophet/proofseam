import * as fs from "node:fs";
import { join } from "node:path";

import { assert, describe, it } from "@effect/vitest";
import * as C from "@proofseam/core/contract";
import * as A from "effect/Array";
import * as Result from "effect/Result";
import * as S from "effect/Schema";

import { bin, tree } from "./cli-test-helpers.ts";

const parse = (text: string): unknown =>
  S.decodeSync(S.fromJsonString(S.Unknown))(text);
const isRec = (v: unknown): v is Record<string, unknown> =>
  typeof v === "object" && v !== null && !A.isArray(v);
const obj = (v: unknown) => (isRec(v) ? v : assert.fail("expected object"));
const str = (v: unknown) => (typeof v === "string" ? v : assert.fail("string"));
const manifestIn = (dir: string, entries: ReadonlyArray<unknown>) => {
  const file = join(dir, "known-violations.json");
  fs.writeFileSync(file, JSON.stringify({ entries }));
  return file;
};
const pin = (seamId: string, witnessHash: string) => ({
  seamId,
  witnessHash,
  owner: "@team",
  reason: "issue",
});
const stateful = (offset?: number) => ({
  kind: "migration",
  seamId: "balance",
  base: { balance: { min: 0, max: 100 } },
  head: { balance: { min: 0, max: 100 } },
  ...(offset === undefined ? {} : { offset: { balance: offset } }),
});
const runStateful = (offset: number | undefined, manifest: string) =>
  bin({
    args: ["gate", "stateful-drift", "--known-violations", manifest, "--json"],
    input: JSON.stringify(stateful(offset)),
  });
const statefulHash = () => {
  const made = C.makeWitnessEnvelope({
    seamId: "balance",
    property: "meaning-changed",
    kind: "counterexample",
    input: { balance: 0 },
    observed: { balance: 1 },
  });
  return Result.isSuccess(made)
    ? made.success.witnessDigest
    : assert.fail("bad witness");
};

describe("known violation ratchet CLI", () => {
  it("pins active stateful drift and rejects stale pins", () => {
    const root = tree({});
    const manifest = manifestIn(root, [pin("balance", statefulHash())]);
    const active = runStateful(1, manifest);
    assert.strictEqual(active.status, 0, active.stderr + active.stdout);
    const activeGate = obj(parse(active.stdout));
    assert.strictEqual(activeGate.ok, true);
    const annotations = A.isArray(activeGate.knownViolations)
      ? activeGate.knownViolations
      : [];
    assert.strictEqual(obj(annotations[0]).status, "known-violation");
    const stale = runStateful(undefined, manifest);
    assert.strictEqual(stale.status, 2, stale.stderr + stale.stdout);
    assert.include(stale.stdout, "STALE_KNOWN_VIOLATION");
  });

  it("ratchets trace-diff active, stale, changed, and unpinned findings", () => {
    const root = tree({
      "ref.jsonl": `${JSON.stringify({ tick: 0, state: { n: 0 }, actions: [{ x: 0 }] })}\n`,
      "port.jsonl": `${JSON.stringify({ tick: 0, state: { n: 1 }, actions: [{ x: 0 }] })}\n`,
      "changed.jsonl": `${JSON.stringify({ tick: 0, state: { n: 2 }, actions: [{ x: 0 }] })}\n`,
    });
    const trace = (port: string, manifest?: string) =>
      bin({
        args: [
          "trace-diff",
          "--cwd",
          root,
          "--seam",
          "loop",
          "--ref-trace",
          "ref.jsonl",
          "--port-trace",
          port,
          "--min-ticks",
          "1",
          ...(manifest === undefined ? [] : ["--known-violations", manifest]),
          "--json",
        ],
      });
    const baseline = trace("port.jsonl");
    assert.strictEqual(baseline.status, 1, baseline.stderr + baseline.stdout);
    const manifest = manifestIn(root, [
      pin("loop", str(obj(parse(baseline.stdout)).receiptDigest)),
    ]);
    const active = trace("port.jsonl", manifest);
    assert.strictEqual(active.status, 0, active.stderr + active.stdout);
    assert.include(active.stdout, "known-violation");
    const stale = trace("ref.jsonl", manifest);
    assert.strictEqual(stale.status, 2, stale.stderr + stale.stdout);
    assert.include(stale.stdout, "STALE_KNOWN_VIOLATION");
    const changedRun = trace("changed.jsonl", manifest);
    assert.strictEqual(
      changedRun.status,
      2,
      changedRun.stderr + changedRun.stdout
    );
    assert.include(changedRun.stdout, "CHANGED_WITNESS");
    const unpinned = trace("port.jsonl", manifestIn(root, []));
    assert.strictEqual(unpinned.status, 2, unpinned.stderr + unpinned.stdout);
    assert.include(unpinned.stdout, "NEW_VIOLATION");
  });
});
