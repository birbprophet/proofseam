import { assert } from "@effect/vitest";
import * as C from "@proofseam/core/contract";
import * as Effect from "effect/Effect";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import type { GovernanceEvalContext } from "./fixtures.fake.ts";

export const assertGovernanceHardeningB = (ctx: GovernanceEvalContext) =>
  Effect.gen(function* () {
    const { agentsSha, wfPath, wfYaml, wfRule, m1 } = ctx;
    interface CyclicObj {
      self?: unknown;
    }
    const circular: CyclicObj = {};
    circular.self = circular;
    const circularManifest = {
      ...m1,
      extra: circular,
    } as C.ContractLockManifest;
    const decCircular = C.decodeContractLockManifest(circularManifest);
    assert.isTrue(Result.isFailure(decCircular));
    if (Result.isFailure(decCircular))
      assert.include(decCircular.failure.message, "circular");
    const evalCircular = C.evaluateContractLock({
      manifest: circularManifest,
    });
    assert.isFalse(evalCircular.accepted);
    assert.strictEqual(evalCircular.violations[0]?.code, "invalid-manifest");
    assert.include(evalCircular.violations[0]?.message ?? "", "circular");
    const evalCircularBase = C.evaluateContractLock({
      manifest: m1,
      baseManifest: circularManifest,
    });
    assert.isFalse(evalCircularBase.accepted);
    assert.strictEqual(
      evalCircularBase.violations[0]?.code,
      "invalid-manifest"
    );
    assert.include(evalCircularBase.violations[0]?.message ?? "", "circular");
    const diffCircularBase = C.diffContractLockManifests({
      base: circularManifest,
      head: m1,
    });
    assert.isFalse(diffCircularBase.accepted);
    assert.strictEqual(
      diffCircularBase.violations[0]?.code,
      "invalid-manifest"
    );
    assert.include(diffCircularBase.violations[0]?.message ?? "", "circular");
    const diffCircularHead = C.diffContractLockManifests({
      base: m1,
      head: circularManifest,
    });
    assert.isFalse(diffCircularHead.accepted);
    assert.strictEqual(
      diffCircularHead.violations[0]?.code,
      "invalid-manifest"
    );
    assert.include(diffCircularHead.violations[0]?.message ?? "", "circular");

    type DeepNode = number | readonly [DeepNode];
    let deepArray: DeepNode = 1;
    for (let i = 0; i < 15_000; i += 1) deepArray = [deepArray];
    const deepManifest = {
      ...m1,
      extra: deepArray,
    } as C.ContractLockManifest;
    const decDeep = C.decodeContractLockManifest(deepManifest);
    assert.isTrue(Result.isFailure(decDeep));
    if (Result.isFailure(decDeep))
      assert.include(decDeep.failure.message, "depth");
    const evalDeep = C.evaluateContractLock({ manifest: deepManifest });
    assert.isFalse(evalDeep.accepted);
    assert.strictEqual(evalDeep.violations[0]?.code, "invalid-manifest");
    assert.include(evalDeep.violations[0]?.message ?? "", "depth");
    const evalDeepBase = C.evaluateContractLock({
      manifest: m1,
      baseManifest: deepManifest,
    });
    assert.isFalse(evalDeepBase.accepted);
    assert.strictEqual(evalDeepBase.violations[0]?.code, "invalid-manifest");
    assert.include(evalDeepBase.violations[0]?.message ?? "", "depth");
    const diffDeepBase = C.diffContractLockManifests({
      base: deepManifest,
      head: m1,
    });
    assert.isFalse(diffDeepBase.accepted);
    assert.strictEqual(diffDeepBase.violations[0]?.code, "invalid-manifest");
    assert.include(diffDeepBase.violations[0]?.message ?? "", "depth");
    const diffDeepHead = C.diffContractLockManifests({
      base: m1,
      head: deepManifest,
    });
    assert.isFalse(diffDeepHead.accepted);
    assert.strictEqual(diffDeepHead.violations[0]?.code, "invalid-manifest");
    assert.include(diffDeepHead.violations[0]?.message ?? "", "depth");
    const decDeepJson = C.decodeContractLockManifestJson(
      `${Str.repeat(15_000)("[")}1${Str.repeat(15_000)("]")}`
    );
    assert.isTrue(Result.isFailure(decDeepJson));
    if (Result.isFailure(decDeepJson))
      assert.include(decDeepJson.failure, "depth");

    const extraSymbol = Symbol("extra");
    const symbolManifest = {
      ...m1,
      [extraSymbol]: 1,
    } as C.ContractLockManifest;
    const symbolEntry: C.GovernanceFileLock = {
      path: "AGENTS.md",
      sha256: agentsSha,
    };
    Object.defineProperty(symbolEntry, extraSymbol, {
      value: 1,
      enumerable: true,
      writable: true,
      configurable: true,
    });
    const symbolEntryManifest: C.ContractLockManifest = {
      ...m1,
      governanceFiles: [symbolEntry],
    };
    for (const candidate of [symbolManifest, symbolEntryManifest]) {
      const decSym = C.decodeContractLockManifest(candidate);
      assert.isTrue(Result.isFailure(decSym));
      if (Result.isFailure(decSym))
        assert.include(decSym.failure.message, "symbol");
      const evalSym = C.evaluateContractLock({ manifest: candidate });
      assert.isFalse(evalSym.accepted);
      assert.strictEqual(evalSym.violations[0]?.code, "invalid-manifest");
      assert.include(evalSym.violations[0]?.message ?? "", "symbol");
      const evalSymBase = C.evaluateContractLock({
        manifest: m1,
        baseManifest: candidate,
      });
      assert.isFalse(evalSymBase.accepted);
      assert.strictEqual(evalSymBase.violations[0]?.code, "invalid-manifest");
      assert.include(evalSymBase.violations[0]?.message ?? "", "symbol");
      const diffSymBase = C.diffContractLockManifests({
        base: candidate,
        head: m1,
      });
      assert.isFalse(diffSymBase.accepted);
      assert.strictEqual(diffSymBase.violations[0]?.code, "invalid-manifest");
      assert.include(diffSymBase.violations[0]?.message ?? "", "symbol");
      const diffSymHead = C.diffContractLockManifests({
        base: m1,
        head: candidate,
      });
      assert.isFalse(diffSymHead.accepted);
      assert.strictEqual(diffSymHead.violations[0]?.code, "invalid-manifest");
      assert.include(diffSymHead.violations[0]?.message ?? "", "symbol");
    }

    const legacyConstructorRule: C.WorkflowContractRule = {
      ...wfRule,
      jobMaxPermissions: Rec.fromEntries([
        ["constructor", { contents: "read" as const }],
      ]),
    };
    const legacyConstructor = yield* Effect.fromResult(
      C.makeContractLockManifest({ workflows: [legacyConstructorRule] })
    );
    const legacyConstructorJson = JSON.stringify(legacyConstructor);
    const decLegacyCtor = C.decodeContractLockManifest(legacyConstructor);
    assert.isTrue(Result.isSuccess(decLegacyCtor));
    const decLegacyCtorJson = C.decodeContractLockManifestJson(
      legacyConstructorJson
    );
    assert.isTrue(Result.isSuccess(decLegacyCtorJson));
    const evalLegacyCtor = C.evaluateContractLock({
      manifest: legacyConstructor,
      workflows: { [wfPath]: wfYaml },
    });
    assert.isTrue(evalLegacyCtor.accepted);
    assert.isUndefined(evalLegacyCtor.checkedGovernanceFiles);
    const evalLegacyCtorJson = C.evaluateContractLockJson(
      JSON.stringify({
        manifest: legacyConstructor,
        workflows: { [wfPath]: wfYaml },
      })
    );
    assert.isTrue(evalLegacyCtorJson.accepted);
    const diffLegacyCtor = C.diffContractLockManifests({
      base: legacyConstructor,
      head: legacyConstructor,
    });
    assert.isTrue(diffLegacyCtor.accepted);

    const emptyGov = yield* Effect.fromResult(
      C.makeContractLockManifest({ workflows: [wfRule], governanceFiles: [] })
    );
    const omittedGov = yield* Effect.fromResult(
      C.makeContractLockManifest({ workflows: [wfRule] })
    );
    assert.notStrictEqual(emptyGov.manifestDigest, omittedGov.manifestDigest);
    assert.deepStrictEqual(
      C.evaluateContractLock({
        manifest: emptyGov,
        workflows: { [wfPath]: wfYaml },
      }).checkedGovernanceFiles,
      []
    );
    assert.isUndefined(
      C.evaluateContractLock({
        manifest: omittedGov,
        workflows: { [wfPath]: wfYaml },
      }).checkedGovernanceFiles
    );
    const emptyGovCtor = {
      ...emptyGov,
      workflows: [legacyConstructorRule],
    };
    assert.isTrue(Result.isFailure(C.decodeContractLockManifest(emptyGovCtor)));
    const govEntryPollution = {
      ...m1,
      governanceFiles: [
        { path: "AGENTS.md", sha256: agentsSha, constructor: { bad: 1 } },
      ],
    };
    assert.isTrue(
      Result.isFailure(C.decodeContractLockManifest(govEntryPollution))
    );
    const evalGovEntryPollution = C.evaluateContractLock({
      manifest: govEntryPollution,
    });
    assert.isFalse(evalGovEntryPollution.accepted);
    assert.include(
      evalGovEntryPollution.violations[0]?.message ?? "",
      "forbidden"
    );
    const govEntryProtoRes = C.parseStrictJson(
      `{"__proto__":{"polluted":true},"path":"AGENTS.md","sha256":"${agentsSha}"}`
    );
    assert(Result.isSuccess(govEntryProtoRes));
    const protoInGov = {
      ...m1,
      governanceFiles: [govEntryProtoRes.success],
    };
    assert.isTrue(
      Result.isFailure(
        C.decodeContractLockManifestJson(
          `{"schemaVersion":"contract-lock/1","workflows":[],"invariants":[],"governanceFiles":[{"__proto__":{"polluted":true},"path":"AGENTS.md","sha256":"${agentsSha}"}],"manifestDigest":"${m1.manifestDigest}"}`
        )
      )
    );
    assert.isTrue(Result.isFailure(C.decodeContractLockManifest(protoInGov)));
  });
