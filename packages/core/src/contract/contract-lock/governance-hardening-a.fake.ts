import { assert } from "@effect/vitest";
import * as C from "@proofseam/core/contract";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import type { GovernanceEvalContext } from "./fixtures.fake.ts";

export const assertGovernanceHardeningA = (ctx: GovernanceEvalContext) =>
  Effect.gen(function* () {
    const { agentsSha, secSha, driftedSha, wfPath, wfYaml, wfRule, m1 } = ctx;
    const m2 = yield* Effect.fromResult(
      C.makeContractLockManifest({
        workflows: [wfRule],
        governanceFiles: [
          { path: "SECURITY.md", sha256: secSha },
          { path: "AGENTS.md", sha256: agentsSha },
        ],
      })
    );
    assert.strictEqual(m1.manifestDigest, m2.manifestDigest);
    const v1 = C.evaluateContractLock({
      manifest: m1,
      workflows: { [wfPath]: wfYaml },
      governanceFileContents: { "AGENTS.md": "# drifted\n" },
    });
    const v2 = C.evaluateContractLock({
      manifest: m2,
      workflows: { [wfPath]: wfYaml },
      governanceFileContents: { "AGENTS.md": "# drifted\n" },
    });
    assert.deepStrictEqual(v1.violations, v2.violations);
    assert.strictEqual(v1.verdictDigest, v2.verdictDigest);

    const dupA = C.evaluateContractLock({
      manifest: {
        ...m1,
        governanceFiles: [
          { path: "AGENTS.md", sha256: agentsSha },
          { path: "SECURITY.md", sha256: secSha },
          { path: "AGENTS.md", sha256: driftedSha },
        ],
      },
    });
    const dupB = C.evaluateContractLock({
      manifest: {
        ...m1,
        governanceFiles: [
          { path: "AGENTS.md", sha256: driftedSha },
          { path: "SECURITY.md", sha256: secSha },
          { path: "AGENTS.md", sha256: agentsSha },
        ],
      },
    });
    assert.deepStrictEqual(dupA.violations, dupB.violations);
    assert.strictEqual(dupA.verdictDigest, dupB.verdictDigest);

    const c1Manifest = {
      ...m1,
      governanceFiles: [{ path: "a\u0085b", sha256: agentsSha }],
    };
    assert.isTrue(
      Result.isFailure(
        C.makeContractLockManifest({
          governanceFiles: c1Manifest.governanceFiles,
        })
      )
    );
    assert.isTrue(Result.isFailure(C.decodeContractLockManifest(c1Manifest)));

    const hugeDesc = Str.repeat(C.MAX_CONTRACT_LOCK_MANIFEST_BYTES)("x");
    const oversizedInv = {
      ...m1,
      invariants: [
        {
          id: "inv-big",
          category: "security" as const,
          oracleDigest: agentsSha,
          sourcePath: "AGENTS.md",
          minAssertions: 1,
          description: hugeDesc,
        },
      ],
    };
    const oversizedJson = JSON.stringify(oversizedInv);
    const decOversizedObj = C.decodeContractLockManifest(oversizedInv);
    assert.isTrue(Result.isFailure(decOversizedObj));
    if (Result.isFailure(decOversizedObj))
      assert.include(decOversizedObj.failure.message, "maximum size");
    const decOversizedJson = C.decodeContractLockManifestJson(oversizedJson);
    assert.isTrue(Result.isFailure(decOversizedJson));
    if (Result.isFailure(decOversizedJson))
      assert.include(decOversizedJson.failure, "maximum size");
    const diffOversizedBase = C.diffContractLockManifests({
      base: oversizedInv,
      head: m1,
    });
    assert.isFalse(diffOversizedBase.accepted);
    assert.include(
      diffOversizedBase.violations[0]?.message ?? "",
      "maximum size"
    );
    const diffOversizedHead = C.diffContractLockManifests({
      base: m1,
      head: oversizedInv,
    });
    assert.isFalse(diffOversizedHead.accepted);
    assert.include(
      diffOversizedHead.violations[0]?.message ?? "",
      "maximum size"
    );
    const evalOversizedHead = C.evaluateContractLock({
      manifest: oversizedInv,
    });
    assert.isFalse(evalOversizedHead.accepted);
    assert.include(
      evalOversizedHead.violations[0]?.message ?? "",
      "maximum size"
    );
    const evalOversizedBase = C.evaluateContractLock({
      manifest: m1,
      baseManifest: oversizedInv,
    });
    assert.isFalse(evalOversizedBase.accepted);
    assert.include(
      evalOversizedBase.violations[0]?.message ?? "",
      "maximum size"
    );
    const evalJsonOversizedHead = C.evaluateContractLockJson(
      JSON.stringify({ manifest: oversizedInv })
    );
    assert.isFalse(evalJsonOversizedHead.accepted);
    assert.include(
      evalJsonOversizedHead.violations[0]?.message ?? "",
      "maximum size"
    );
    const evalJsonOversizedBase = C.evaluateContractLockJson(
      JSON.stringify({ manifest: m1, baseManifest: oversizedInv })
    );
    assert.isFalse(evalJsonOversizedBase.accepted);
    assert.include(
      evalJsonOversizedBase.violations[0]?.message ?? "",
      "maximum size"
    );

    const excessA = { ...m1, z: 1, a: 2 } as C.ContractLockManifest;
    const excessB = { ...m1, a: 2, z: 1 } as C.ContractLockManifest;
    const decExcessA = C.decodeContractLockManifest(excessA);
    const decExcessB = C.decodeContractLockManifest(excessB);
    assert.isTrue(Result.isFailure(decExcessA));
    assert.isTrue(Result.isFailure(decExcessB));
    if (Result.isFailure(decExcessA) && Result.isFailure(decExcessB))
      assert.strictEqual(
        decExcessA.failure.message,
        decExcessB.failure.message
      );
    const evalExcessA = C.evaluateContractLock({ manifest: excessA });
    const evalExcessB = C.evaluateContractLock({ manifest: excessB });
    assert.isFalse(evalExcessA.accepted);
    assert.deepStrictEqual(evalExcessA.violations, evalExcessB.violations);
    assert.strictEqual(evalExcessA.verdictDigest, evalExcessB.verdictDigest);
    const diffExcessA = C.diffContractLockManifests({
      base: excessA,
      head: m1,
    });
    const diffExcessB = C.diffContractLockManifests({
      base: excessB,
      head: m1,
    });
    assert.deepStrictEqual(diffExcessA.violations, diffExcessB.violations);
    assert.strictEqual(diffExcessA.verdictDigest, diffExcessB.verdictDigest);
    const jsonExcessA = C.evaluateContractLockJson(
      JSON.stringify({ manifest: excessA })
    );
    const jsonExcessB = C.evaluateContractLockJson(
      JSON.stringify({ manifest: excessB })
    );
    assert.deepStrictEqual(jsonExcessA.violations, jsonExcessB.violations);
    assert.strictEqual(jsonExcessA.verdictDigest, jsonExcessB.verdictDigest);

    const badGovEntry1 = { path: "", sha256: Str.repeat(64)("a") };
    const badGovEntry2 = { path: "b", sha256: "bad" };
    const badGovA = {
      ...m1,
      governanceFiles: [badGovEntry1, badGovEntry2],
    } as C.ContractLockManifest;
    const badGovB = {
      ...m1,
      governanceFiles: [badGovEntry2, badGovEntry1],
    } as C.ContractLockManifest;
    const evalBadGovA = C.evaluateContractLock({ manifest: badGovA });
    const evalBadGovB = C.evaluateContractLock({ manifest: badGovB });
    assert.isFalse(evalBadGovA.accepted);
    assert.strictEqual(evalBadGovA.violations.length, 2);
    assert.deepStrictEqual(evalBadGovA.violations, evalBadGovB.violations);
    assert.strictEqual(evalBadGovA.verdictDigest, evalBadGovB.verdictDigest);
    const diffBadGovA = C.diffContractLockManifests({
      base: badGovA,
      head: m1,
    });
    const diffBadGovB = C.diffContractLockManifests({
      base: badGovB,
      head: m1,
    });
    assert.strictEqual(diffBadGovA.violations.length, 2);
    assert.deepStrictEqual(diffBadGovA.violations, diffBadGovB.violations);
    assert.strictEqual(diffBadGovA.verdictDigest, diffBadGovB.verdictDigest);
    const jsonBadGovA = C.evaluateContractLockJson(
      JSON.stringify({ manifest: badGovA })
    );
    const jsonBadGovB = C.evaluateContractLockJson(
      JSON.stringify({ manifest: badGovB })
    );
    assert.strictEqual(jsonBadGovA.violations.length, 2);
    assert.deepStrictEqual(jsonBadGovA.violations, jsonBadGovB.violations);
    assert.strictEqual(jsonBadGovA.verdictDigest, jsonBadGovB.verdictDigest);

    const decBadGovA = C.decodeContractLockManifest(badGovA);
    const decBadGovB = C.decodeContractLockManifest(badGovB);
    assert.isTrue(Result.isFailure(decBadGovA));
    assert.isTrue(Result.isFailure(decBadGovB));
    if (Result.isFailure(decBadGovA) && Result.isFailure(decBadGovB))
      assert.strictEqual(
        decBadGovA.failure.message,
        decBadGovB.failure.message
      );

    const decJsonBadGovA = C.decodeContractLockManifestJson(
      JSON.stringify(badGovA)
    );
    const decJsonBadGovB = C.decodeContractLockManifestJson(
      JSON.stringify(badGovB)
    );
    assert.isTrue(Result.isFailure(decJsonBadGovA));
    assert.isTrue(Result.isFailure(decJsonBadGovB));
    if (Result.isFailure(decJsonBadGovA) && Result.isFailure(decJsonBadGovB))
      assert.strictEqual(decJsonBadGovA.failure, decJsonBadGovB.failure);
  });
