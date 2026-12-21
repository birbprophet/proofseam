import { assert, describe, it } from "@effect/vitest";
import * as C from "@proofseam/core/contract";
import * as A from "effect/Array";

import * as H from "./cli-test-helpers.ts";

const obj = (v: unknown) => (H.isRec(v) ? v : assert.fail("expected object"));
const str = (v: unknown) => (typeof v === "string" ? v : assert.fail("string"));
const pin = (seamId: string, witnessHash: string) => ({
  seamId,
  witnessHash,
  owner: "@team",
  reason: "issue",
});
const sf = (offset?: number) => ({
  kind: "migration",
  seamId: "balance",
  base: { balance: { min: 0, max: 100 } },
  head: { balance: { min: 0, max: 100 } },
  ...(offset === undefined ? {} : { offset: { balance: offset } }),
});
const sfHash = () =>
  H.must(
    C.makeWitnessEnvelope({
      seamId: "balance",
      property: "meaning-changed",
      kind: "counterexample",
      input: { balance: 0 },
      observed: { balance: 1 },
    })
  ).witnessDigest;

describe("known violation ratchet CLI", () => {
  it("pins active stateful drift and rejects stale pins", () => {
    const kv = H.writeJson({
      root: H.tree({}),
      rel: "kv.json",
      value: { entries: [pin("balance", sfHash())] },
    });
    const runS = (off?: number) =>
      H.bin({
        args: ["gate", "stateful-drift", "--known-violations", kv, "--json"],
        input: JSON.stringify(sf(off)),
      });
    const act = runS(1);
    H.eq(act.status, 0, act.stderr + act.stdout);
    const g = obj(H.parseJson(act.stdout));
    H.eq(g.ok, true);
    H.eq(
      obj((A.isArray(g.knownViolations) ? g.knownViolations : [])[0]).status,
      "known-violation"
    );
    const stale = runS();
    H.eq(stale.status, 2, stale.stderr + stale.stdout);
    assert.include(stale.stdout, "STALE_KNOWN_VIOLATION");
  });

  it("ratchets trace-diff active, stale, changed, and unpinned findings", () => {
    const ln = (n: number) =>
      `${JSON.stringify({ tick: 0, state: { n }, actions: [{ x: 0 }] })}\n`;
    const root = H.tree({
      "ref.jsonl": ln(0),
      "port.jsonl": ln(1),
      "changed.jsonl": ln(2),
    });
    const tr = (port: string, kv?: string) =>
      H.bin({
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
          ...(kv ? ["--known-violations", kv] : []),
          "--json",
        ],
      });
    const b = tr("port.jsonl");
    H.eq(b.status, 1, b.stderr + b.stdout);
    const kv = H.writeJson({
      root,
      rel: "kv.json",
      value: {
        entries: [pin("loop", str(obj(H.parseJson(b.stdout)).receiptDigest))],
      },
    });
    const empty = H.writeJson({
      root,
      rel: "empty.json",
      value: { entries: [] },
    });
    for (const [port, f, code, sub] of [
      ["port.jsonl", kv, 0, "known-violation"],
      ["ref.jsonl", kv, 2, "STALE_KNOWN_VIOLATION"],
      ["changed.jsonl", kv, 2, "CHANGED_WITNESS"],
      ["port.jsonl", empty, 2, "NEW_VIOLATION"],
    ] as const) {
      const r = tr(port, f);
      H.eq(r.status, code, r.stderr + r.stdout);
      assert.include(r.stdout, sub);
    }
  });
});
