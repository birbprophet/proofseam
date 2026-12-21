import { assert, describe, it } from "@effect/vitest";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

const dec = C.decodeProofseamConfig;
const enc = S.encodeSync(C.ProofseamConfigJson);
const ok = (raw: string) => Result.isSuccess(dec(raw));
const crate = (c: Record<string, unknown>) =>
  JSON.stringify({ version: 1, realize: { crates: [c] } });

describe("proofseam.json config", () => {
  it("defaults mode to advisory and round-trips a full manifest", () => {
    assert.deepStrictEqual(Result.getOrUndefined(dec('{"version":1}')), {
      version: 1,
      mode: "advisory",
    });
    const full = `{"version":1,"mode":"gate","witness":{"specRoots":["Spec","Core.Model"],"baseline":".proofseam/baseline.json","immutability":true,"theorems":["Spec.t1"]},"realize":{"crates":[{"path":"."},{"path":"rust/core","trimWorkspace":true,"excludeCfgTest":true,"maxFileBytes":${String(C.MAX_CRATE_FILE_BYTES)}}]}}`;
    const got = dec(full);
    assert.isTrue(Result.isSuccess(got));
    if (Result.isSuccess(got)) assert.strictEqual(enc(got.success), full);
  });

  it("rejects invalid versions, modes, unknown keys, and escaping paths", () => {
    const bad = Str.split("|")(
      '{}|{"version":2}|{"version":1,"mode":"strict"}|{"version":1,"extra":true}|{"version":1,"witness":{"specroots":["X"]}}|{"version":1,"realize":{}}|not json'
    );
    const paths = Str.split("|")(`..|../x|a/../../b|/abs|C:/x|a\\b|\0|\uD800`);
    assert.isTrue(
      Arr.every(bad, (raw) => !ok(raw)) &&
        Arr.every(paths, (path) => !ok(crate({ path }))) &&
        Arr.every([".", "rust", "rust/core", "a/./b", "..a/b"], (path) =>
          ok(crate({ path }))
        ) &&
        !ok('{"version":1,"witness":{"baseline":"../outside.json"}}') &&
        !ok(crate({ path: "a", maxFileBytes: 0 })) &&
        !ok(crate({ path: "a", maxFileBytes: C.MAX_CRATE_FILE_BYTES + 1 })) &&
        ok(crate({ path: "a", maxFileBytes: 1 }))
    );
  });
});
