import * as fs from "node:fs";
import { join } from "node:path";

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
import * as S from "effect/Schema";

import * as H from "./cli-test-helpers.ts";

const id = (s: string) => S.decodeSync(C.DepNodeId)(s);
const PIN: C.ToolchainPin = {
  toolchain: "leanprover/lean4:v4.36.0",
  backend: "lean4",
  kernelVersion: "leanchecker:v4.36.0",
};
const nd = (
  x: string,
  body: string,
  deps: ReadonlyArray<string> = [],
  kind: C.DepNodeKind = "module"
): C.DepNode => ({
  id: id(x),
  kind,
  contentHash: C.sha256Digest(body),
  deps: A.map(deps, id),
});
const diamond = () => [
  nd("Base", "base-v1"),
  nd("Left", "left-v1", ["Base"]),
  nd("Right", "right-v1", ["Base"]),
  nd("Top", "top-mod-v1", ["Left", "Right"], "module"),
  nd("Top.invariant", "top-thm-v1", ["Top"], "theorem"),
];
const rec = (
  k: C.MerkleCacheKey,
  o: Partial<C.VerificationReceipt> = {}
): C.VerificationReceipt => ({
  moduleName: "Top",
  specHash: k.closureHash,
  backend: k.pin.backend,
  toolchain: k.pin.toolchain,
  tcbLoc: 420,
  deBruijnBudgetLoc: C.DEFAULT_DE_BRUIJN_BUDGET_LOC,
  theoremCount: 4,
  claims: [
    { name: "Top.invariant", status: "proven", evidence: "leanchecker" },
  ],
  ...o,
});
const pRep = H.decJson(CacheReport);

describe("cache store", () => {
  it("computes keys and rejects malformed or tampered entries", () => {
    const key = H.must(
      computeKey({ nodes: diamond(), targetId: id("Top.invariant"), pin: PIN })
    );
    for (const [nodes, target, tag] of [
      [[nd("A", "a", ["B"]), nd("B", "b", ["A"])], "A", "CycleDetected"],
      [[nd("A", "a", ["Ghost"])], "A", "MissingNode"],
      [[nd("A", "a1"), nd("A", "a2")], "A", "DuplicateNode"],
    ] as const)
      H.eq(
        H.failOf(computeKey({ nodes, targetId: id(target), pin: PIN }))._tag,
        tag
      );
    const root = H.tree({});
    const cd = join(root, "cache");
    const mk = H.must(
      computeKey({ nodes: diamond(), targetId: id("Top"), pin: PIN })
    );
    H.eq(
      H.failOf(cacheEntryPath("../escape", key.cacheKey)).code,
      "unsafe-path"
    );
    const lnk = join(root, "link");
    fs.mkdirSync(join(root, "real"));
    fs.symlinkSync(join(root, "real"), lnk, "dir");
    H.eq(
      H.failOf(putCachedReceipt({ cacheDir: lnk, key, receipt: rec(key) }))
        .code,
      "unsafe-path"
    );
    for (const k of [mk, key]) {
      H.eq(
        H.must(verifyCachedReceipt({ cacheDir: cd, key: k })).status,
        "miss"
      );
      H.must(putCachedReceipt({ cacheDir: cd, key: k, receipt: rec(k) }));
    }
    const mr = rec(mk);
    H.must(putCachedReceipt({ cacheDir: cd, key: mk, receipt: mr }));
    H.ok(
      H.must(putCachedReceipt({ cacheDir: cd, key: mk, receipt: mr }))
        .alreadyCached
    );
    H.eq(
      H.failOf(
        putCachedReceipt({
          cacheDir: cd,
          key: mk,
          receipt: rec(mk, { theoremCount: 99 }),
        })
      ).code,
      "conflict"
    );
    const td = join(root, "tamper");
    fs.writeFileSync(
      H.must(putCachedReceipt({ cacheDir: td, key: mk, receipt: mr }))
        .entryPath,
      "{bad"
    );
    H.eq(H.must(getCachedReceipt({ cacheDir: td, key: mk }))._tag, "Invalid");
    H.eq(
      H.must(verifyCachedReceipt({ cacheDir: td, key: mk })).status,
      "tampered"
    );
  });
});

describe("cache CLI", () => {
  it.effect("runs key, put, get, verify and reports errors", () =>
    E.gen(function* () {
      H.eq((yield* H.run(["cache", "--help"])).output, CACHE_USAGE);
      const root = H.tree({});
      const cd = join(root, "cache");
      const dag = H.writeJson({
        root,
        rel: "dag.json",
        value: { nodes: diamond(), targetId: "Top.invariant", pin: PIN },
      });
      const kr = yield* H.run(["cache", "key", dag, "--json"]);
      const k = pRep(kr.output).key ?? assert.fail("missing key");
      H.eq(kr.exitCode, 0);
      const rf = H.writeJson({ root, rel: "r.json", value: rec(k) });
      const kf = H.writeJson({ root, rel: "k.json", value: k });
      const m = yield* H.run([
        "cache",
        "get",
        "--key",
        kf,
        "--cache-dir",
        cd,
        "--json",
      ]);
      H.ok(m.exitCode === 2 && pRep(m.output).status === "miss");
      H.eq(
        (yield* H.run([
          "cache",
          "put",
          "--dag",
          dag,
          "--receipt",
          rf,
          "--cache-dir",
          cd,
          "--json",
        ])).exitCode,
        0
      );
      const h = yield* H.run([
        "cache",
        "verify",
        "--dag",
        dag,
        "--cache-dir",
        cd,
        "--json",
      ]);
      H.ok(h.exitCode === 0 && pRep(h.output).status === "hit");
      H.eq(yield* H.errCode(["cache", "bogus"]), "usage");
    })
  );

  it("returns exit codes through main()", async () => {
    const root = H.tree({});
    const dag = H.writeJson({
      root,
      rel: "dag.json",
      value: { nodes: diamond(), targetId: "Top.invariant", pin: PIN },
    });
    const m = await H.captureOut(() =>
      main([
        "cache",
        "get",
        "--dag",
        dag,
        "--cache-dir",
        join(root, "cache"),
        "--json",
      ])
    );
    H.ok(m.value === 2 && pRep(m.stdout).status === "miss");
    assert.strictEqual(
      (await H.captureOut(() => main(["cache", "bogus"]))).value,
      1
    );
  });
});
