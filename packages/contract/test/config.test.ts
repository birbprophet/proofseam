import { assert, describe, it } from "@effect/vitest";
import * as C from "@proofseam/contract";
import * as Arr from "effect/Array";
import * as Result from "effect/Result";
import * as S from "effect/Schema";

const dec = C.decodeProofseamConfig;
const enc = S.encodeSync(C.ProofseamConfigJson);
const crate = (c: Record<string, unknown>) =>
  JSON.stringify({ version: 1, realize: { crates: [c] } });
const ok = (raw: string) => Result.isSuccess(dec(raw));

describe("proofseam.json config", () => {
  it("defaults mode to advisory and round-trips a full manifest", () => {
    const min = dec('{"version":1}');
    assert.deepStrictEqual(Result.getOrUndefined(min), {
      version: 1,
      mode: "advisory",
    });
    const full = {
      version: 1,
      mode: "gate",
      witness: {
        specRoots: ["Spec", "Core.Model"],
        baseline: ".proofseam/baseline.json",
        immutability: true,
        theorems: ["Spec.t1"],
      },
      realize: {
        crates: [
          { path: "." },
          {
            path: "rust/core",
            trimWorkspace: true,
            excludeCfgTest: true,
            maxFileBytes: C.MAX_CRATE_FILE_BYTES,
          },
        ],
      },
    };
    const raw = JSON.stringify(full);
    const got = dec(raw);
    assert.isTrue(Result.isSuccess(got));
    if (Result.isSuccess(got)) {
      assert.deepStrictEqual<unknown>(got.success, full);
      assert.deepStrictEqual(dec(enc(got.success)), got);
      assert.strictEqual(enc(got.success), raw);
    }
  });

  it("rejects invalid versions, modes, and unknown keys", () => {
    const bad = [
      "{}",
      '{"version":2}',
      '{"version":"1"}',
      '{"version":1,"mode":"strict"}',
      '{"version":1,"mode":""}',
      '{"version":1,"extra":true}',
      '{"version":1,"witness":{"specroots":["X"]}}',
      '{"version":1,"realize":{}}',
      "not json",
    ];
    assert.deepStrictEqual(Arr.filter(bad, ok), []);
  });

  it("rejects empty and repo-escaping crate paths", () => {
    const paths = [
      "",
      "..",
      "../x",
      "a/../../b",
      "a/..",
      "/abs",
      "C:/x",
      "a\\b",
      "a\0b",
      "\uD800",
    ];
    assert.deepStrictEqual(
      Arr.filter(paths, (path) => ok(crate({ path }))),
      []
    );
    const good = [".", "rust", "rust/core", "a/./b", "..a/b", "a..b"];
    assert.deepStrictEqual(
      Arr.filter(good, (path) => !ok(crate({ path }))),
      []
    );
    assert.isFalse(
      ok('{"version":1,"witness":{"baseline":"../outside.json"}}')
    );
    assert.deepStrictEqual(
      Arr.filter(paths, (root) =>
        ok(JSON.stringify({ version: 1, witness: { specRoots: [root] } }))
      ),
      []
    );
  });

  it("bounds maxFileBytes and rejects unknown crate keys", () => {
    const sizes = [0, -1, 1.5, C.MAX_CRATE_FILE_BYTES + 1];
    assert.deepStrictEqual(
      Arr.filter(sizes, (maxFileBytes) =>
        ok(crate({ path: "a", maxFileBytes }))
      ),
      []
    );
    assert.isTrue(ok(crate({ path: "a", maxFileBytes: 1 })));
    assert.isFalse(ok(crate({ path: "a", trimWorkspce: true })));
    assert.isFalse(ok(crate({ path: "a", trimWorkspace: "yes" })));
  });
});
