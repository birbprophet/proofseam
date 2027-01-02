import { assert } from "@effect/vitest";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import { exhaustive } from "../../exhaustive.fake.ts";
import {
  ARTIFACT_CACHE_SCHEMA_VERSION,
  type BuildArtifactKind,
  computeArtifactCacheManifestDigest,
  computeSeamArtifactCacheKey,
  signArtifactCacheEntry,
  validateArtifactCacheEntry,
  validateArtifactMagicBytes,
  verifyArtifactCacheEntryHmac,
} from "../seam-runner.ts";
import { sha256Digest } from "../text.ts";
import { settled } from "./test-support.fake.ts";

export const testCacheContractValidation = () =>
  Effect.gen(function* () {
    const baseKeyInput = {
      seamId: "seam-wasm",
      kind: "wasm" as const,
      toolchain: { rustc: "1.85.0", wasm: "0.2" },
      flags: ["--release", "--target=wasm32"],
      argv: ["node", "check.js"],
      inputs: [
        { path: "src/a.rs", sha256: sha256Digest("a") },
        { path: "src/b.rs", sha256: sha256Digest("b") },
      ],
      dependencyArtifactDigests: [
        { seamId: "dep-1", sha256: sha256Digest("d1") },
        { seamId: "dep-2", sha256: sha256Digest("d2") },
      ],
      artifactPaths: ["out/mod.wasm", "out/mod.olean"],
    };
    const baseKey = computeSeamArtifactCacheKey(baseKeyInput);
    const reorderedKey = computeSeamArtifactCacheKey({
      ...baseKeyInput,
      toolchain: { wasm: "0.2", rustc: "1.85.0" },
      inputs: Arr.reverse(baseKeyInput.inputs),
      dependencyArtifactDigests: Arr.reverse(
        baseKeyInput.dependencyArtifactDigests
      ),
      artifactPaths: Arr.reverse(baseKeyInput.artifactPaths),
    });
    assert.strictEqual(reorderedKey.cacheKey, baseKey.cacheKey);
    assert.strictEqual(reorderedKey.inputDigest, baseKey.inputDigest);

    const perturbations = [
      { ...baseKeyInput, seamId: "seam-other" },
      { ...baseKeyInput, kind: "lean-olean" as const },
      { ...baseKeyInput, toolchain: { rustc: "1.86.0", wasm: "0.2" } },
      { ...baseKeyInput, flags: ["--release"] },
      { ...baseKeyInput, argv: ["node", "other.js"] },
      {
        ...baseKeyInput,
        flags: ["--release", "--target=wasm32", "node"],
        argv: ["check.js"],
      },
      {
        ...baseKeyInput,
        flags: ["--release"],
        argv: ["--target=wasm32", "node", "check.js"],
      },
      {
        ...baseKeyInput,
        inputs: [
          { path: "src/a.rs", sha256: sha256Digest("a-mod") },
          { path: "src/b.rs", sha256: sha256Digest("b") },
        ],
      },
      {
        ...baseKeyInput,
        dependencyArtifactDigests: [
          { seamId: "dep-1", sha256: sha256Digest("d1-mod") },
          { seamId: "dep-2", sha256: sha256Digest("d2") },
        ],
      },
      { ...baseKeyInput, artifactPaths: ["out/mod.wasm"] },
    ];
    for (const p of perturbations) {
      const next = computeSeamArtifactCacheKey(p);
      assert.notStrictEqual(next.cacheKey, baseKey.cacheKey);
    }

    const boundarySplits: ReadonlyArray<{
      readonly flags: ReadonlyArray<string>;
      readonly argv: ReadonlyArray<string>;
    }> = [
      { flags: [], argv: ["node", "check.js"] },
      { flags: ["node"], argv: ["check.js"] },
      { flags: ["node", "check.js"], argv: [] },
    ];
    const boundaryKeys = Arr.map(
      boundarySplits,
      (split) =>
        computeSeamArtifactCacheKey({
          ...baseKeyInput,
          flags: split.flags,
          argv: split.argv,
        }).cacheKey
    );
    assert.strictEqual(new Set(boundaryKeys).size, boundarySplits.length);

    const validBytes: Readonly<Record<BuildArtifactKind, Uint8Array>> = {
      wasm: new Uint8Array([0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00]),
      olean: new Uint8Array([0x6f, 0x6c, 0x65, 0x61, 0x6e, 0x00, 0x01]),
      native: new Uint8Array([0x7f, 0x45, 0x4c, 0x46, 0x02, 0x01]),
      file: new Uint8Array([0x41, 0x42]),
    };
    const magicVerdict = yield* exhaustive({
      axes: {
        kind: ["wasm", "olean", "native", "file"] as const,
        shape: ["valid", "empty", "bad-header"] as const,
      },
      prop: ({ kind, shape }) =>
        Effect.sync(() => {
          let bytes: Uint8Array;
          if (shape === "valid") bytes = validBytes[kind];
          else if (shape === "empty") bytes = new Uint8Array([]);
          else
            bytes = new Uint8Array([
              0xde, 0xad, 0xbe, 0xef, 0x00, 0x00, 0x00, 0x00,
            ]);
          const res = validateArtifactMagicBytes({ kind, bytes });
          const expectOk =
            shape === "valid" || (kind === "file" && shape === "bad-header");
          assert.strictEqual(
            Result.isSuccess(res),
            expectOk,
            `${kind}/${shape}`
          );
        }),
    });
    assert.strictEqual(magicVerdict._tag, "Passed");

    const baseManifestBody = {
      schemaVersion: ARTIFACT_CACHE_SCHEMA_VERSION,
      seamId: baseKeyInput.seamId,
      kind: baseKeyInput.kind,
      cacheKey: baseKey.cacheKey,
      inputDigest: baseKey.inputDigest,
      artifacts: [
        {
          relPath: "out/mod.wasm",
          kind: "wasm" as const,
          sizeBytes: 8,
          sha256: sha256Digest(validBytes.wasm),
        },
      ],
    };
    const manifestDigest = computeArtifactCacheManifestDigest(baseManifestBody);
    const signed = settled(
      signArtifactCacheEntry({
        entry: { ...baseManifestBody, manifestDigest },
        hmacKey: "secret-key",
      })
    );
    assert.isTrue(
      Result.isSuccess(
        verifyArtifactCacheEntryHmac({
          entry: signed,
          hmacKey: "secret-key",
        })
      )
    );
    assert.isTrue(
      Result.isFailure(
        verifyArtifactCacheEntryHmac({
          entry: signed,
          hmacKey: "wrong-key",
        })
      )
    );
    const flippedDigest = `${Str.slice(0, -1)(manifestDigest)}${Str.endsWith("0")(manifestDigest) ? "1" : "0"}`;
    const tamperCases = [
      {
        label: "valid",
        raw: signed,
        expectReason: null,
      },
      {
        label: "manifest-digest-mismatch",
        raw: { ...signed, manifestDigest: flippedDigest },
        expectReason: "manifest-digest-mismatch" as const,
      },
      {
        label: "seam-id-mismatch",
        raw: { ...signed, seamId: "other-seam" },
        expectReason: "seam-id-mismatch" as const,
      },
      {
        label: "key-mismatch",
        raw: { ...signed, cacheKey: sha256Digest("wrong-key") },
        expectReason: "key-mismatch" as const,
      },
      {
        label: "input-digest-mismatch",
        raw: { ...signed, inputDigest: sha256Digest("wrong-input") },
        expectReason: "input-digest-mismatch" as const,
      },
      {
        label: "hmac-rejected",
        raw: { ...signed, hmacSha256: sha256Digest("forged-hmac") },
        expectReason: "hmac-rejected" as const,
      },
      {
        label: "artifact-list-mismatch",
        raw: {
          ...baseManifestBody,
          artifacts: [],
          manifestDigest: computeArtifactCacheManifestDigest({
            ...baseManifestBody,
            artifacts: [],
          }),
          hmacSha256: settled(
            signArtifactCacheEntry({
              entry: {
                ...baseManifestBody,
                artifacts: [],
                manifestDigest: computeArtifactCacheManifestDigest({
                  ...baseManifestBody,
                  artifacts: [],
                }),
              },
              hmacKey: "secret-key",
            })
          ).hmacSha256,
        },
        expectReason: "artifact-list-mismatch" as const,
      },
    ] as const;
    for (const tc of tamperCases) {
      const res = validateArtifactCacheEntry({
        raw: tc.raw,
        expectedCacheKey: baseKey.cacheKey,
        expectedInputDigest: baseKey.inputDigest,
        expectedSeamId: baseKeyInput.seamId,
        expectedArtifactPaths: ["out/mod.wasm"],
        hmacKey: "secret-key",
      });
      if (tc.expectReason === null) {
        assert.isTrue(Result.isSuccess(res), tc.label);
      } else {
        assert.isTrue(Result.isFailure(res), tc.label);
        if (Result.isFailure(res))
          assert.strictEqual(res.failure.reason, tc.expectReason, tc.label);
      }
    }
  });
