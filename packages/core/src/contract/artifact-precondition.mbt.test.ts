import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";

import { assert, it } from "@effect/vitest";
import { checkTape, exhaustive } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

const WASM_V1 = new Uint8Array([
  0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00, 0x01, 0x04, 0x01, 0x60, 0x00,
  0x00,
]);

const WASM_V1_ALT = new Uint8Array([
  0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00, 0x01, 0x04, 0x01, 0x60, 0x00,
  0x01,
]);

const ELF_BYTES = new Uint8Array([
  0x7f, 0x45, 0x4c, 0x46, 0x02, 0x01, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
  0x00, 0x00, 0x00,
]);

const MACHO_BYTES = new Uint8Array([
  0xcf, 0xfa, 0xed, 0xfe, 0x0c, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x00, 0x02,
  0x00, 0x00, 0x00,
]);

const makePeBytes = (): Uint8Array => {
  const buf = new Uint8Array(72);
  buf[0] = 0x4d;
  buf[1] = 0x5a;
  new DataView(buf.buffer).setUint32(0x3c, 0x40, true);
  buf[0x40] = 0x50;
  buf[0x41] = 0x45;
  buf[0x42] = 0x00;
  buf[0x43] = 0x00;
  return buf;
};

const OLEAN_BYTES = new Uint8Array([0x6f, 0x6c, 0x65, 0x61, 0x6e, 0x02, 0x00]);
const SCRIPT_BYTES = new TextEncoder().encode("#!/bin/sh\nexit 0\n");

const toHex = (bytes: Uint8Array): string => {
  let out = "";
  for (const b of bytes) out += Str.padStart(2, "0")(b.toString(16));
  return out;
};

const mustCacheKey = (spec: C.BuildCacheKeyInput): C.Sha256Digest => {
  const res = C.tryComputeBuildCacheKey(spec);
  if (Result.isFailure(res)) {
    throw new Error(`Unexpected invalid cache key input: ${res.failure}`);
  }
  return res.success;
};

const makeFixture = () => {
  const srcA = "pub fn add(a: u32, b: u32) -> u32 { a + b }";
  const srcB = "pub const SCALE: u32 = 2;";
  const digA = C.sha256Digest(srcA);
  const digB = C.sha256Digest(srcB);
  const recipe: C.BuildCacheKeyInput = {
    artifactKind: "wasm",
    inputs: [
      { path: "src/a.rs", contentDigest: digA },
      { path: "src/b.rs", contentDigest: digB },
    ],
    toolVersions: [{ name: "rustc", version: "1.80.0" }],
    command: "cargo build",
    flags: ["--release", "--target=wasm32-unknown-unknown"],
    target: "wasm32-unknown-unknown",
    env: [{ name: "CARGO_TARGET_DIR", value: "target" }],
    formatVersion: "1",
  };
  const inputsDigest = C.computeInputsDigest(recipe.inputs);
  const cacheKey = mustCacheKey(recipe);
  const artifactDigest = C.sha256Digest(WASM_V1);
  const declaration: C.ArtifactDeclaration = {
    id: "kernel-wasm",
    path: "build/kernel.wasm",
    kind: "wasm",
    buildCommand: "cargo build --release --target=wasm32-unknown-unknown",
    recipe,
  };
  const observation: C.ArtifactObservation = {
    artifactId: "kernel-wasm",
    file: {
      _tag: "file",
      path: "build/kernel.wasm",
      sizeBytes: WASM_V1.length,
      sha256: artifactDigest,
      headerHex: toHex(WASM_V1),
    },
    buildRecord: {
      cacheKey,
      inputsDigest,
      artifactDigest,
      formatVersion: "1",
    },
  };
  const inputs: ReadonlyArray<C.InputObservation> = [
    {
      path: "src/a.rs",
      file: {
        _tag: "file",
        path: "src/a.rs",
        sizeBytes: srcA.length,
        sha256: digA,
        headerHex: toHex(new TextEncoder().encode(srcA)),
      },
    },
    {
      path: "src/b.rs",
      file: {
        _tag: "file",
        path: "src/b.rs",
        sizeBytes: srcB.length,
        sha256: digB,
        headerHex: toHex(new TextEncoder().encode(srcB)),
      },
    },
  ];
  const meta: C.CacheEntryMetadata = {
    schemaVersion: C.ARTIFACT_CACHE_ENTRY_SCHEMA_VERSION,
    entryKind: "build-artifact",
    cacheKey,
    formatVersion: "1",
    artifactKind: "wasm",
    inputsDigest,
    artifactDigest,
    sizeBytes: WASM_V1.length,
    complete: true,
  };
  const cacheObs: C.CacheEntryObservation = {
    entryId: "kernel-wasm-v1",
    expectedKey: cacheKey,
    expectedKind: "wasm",
    expectedFormatVersion: "1",
    expectedInputsDigest: inputsDigest,
    metadataJson: JSON.stringify(meta),
    file: {
      _tag: "file",
      path: "cache/kernel-wasm-v1.bin",
      sizeBytes: WASM_V1.length,
      sha256: artifactDigest,
      headerHex: toHex(WASM_V1),
    },
  };
  const timeObs: C.TimeLimitObservation = {
    checkId: "check-wasm",
    runStartNs: "0",
    checkStartNs: "0",
    checkEndNs: "100000000",
    rawOutcome: "passed",
    cleanupProof: null,
  };
  const seamInput: C.ArtifactPreconditionInput = {
    schemaVersion: C.ARTIFACT_PRECONDITION_SCHEMA_VERSION,
    seamId: "build-precondition",
    timePolicy: {
      totalLimitMs: 1000,
      overcommitPolicy: "reject-sum-exceeding-total",
    },
    checks: [
      {
        checkId: "check-wasm",
        limitMs: 500,
        artifacts: [declaration],
      },
    ],
    artifactObservations: [observation],
    inputObservations: inputs,
    cacheObservations: [cacheObs],
    timeObservations: [timeObs],
    controls: [...C.defaultPlantedControls()],
  };
  return {
    srcA,
    srcB,
    digA,
    digB,
    recipe,
    inputsDigest,
    cacheKey,
    artifactDigest,
    declaration,
    observation,
    inputs,
    meta,
    cacheObs,
    timeObs,
    seamInput,
  };
};

const VALID_CLEANUP: C.RunnerCleanupProof = {
  spawnedInOwnProcessGroup: true,
  pgid: 101,
  termSent: true,
  termSentAtNs: "500000000",
  killSent: true,
  killSentAtNs: "500000001",
  groupExited: true,
  reapedRootPid: true,
  remainingGroupPids: [],
  stdoutClosed: true,
  stderrClosed: true,
  probeMethod: "pgid-esrch",
  observedAtNs: "500000002",
};

const LIFECYCLE_ACTIONS = [
  "build",
  "change-input",
  "revert-input",
  "touch-time",
  "delete",
  "damage-bytes",
  "damage-magic",
  "truncate-empty",
  "replace-symlink",
  "upgrade-tool",
  "revert-tool",
  "cache-put",
  "cache-corrupt",
  "cache-partial",
  "cache-foreign",
  "restore-from-cache",
] as const;

type LifecycleAction = (typeof LIFECYCLE_ACTIONS)[number];

const actionByOp = (op: number): LifecycleAction =>
  LIFECYCLE_ACTIONS[Math.abs(op) % LIFECYCLE_ACTIONS.length] ?? "build";

const withTempDir = <A>(fn: (dir: string) => A): A => {
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), "proofseam-art-"));
  try {
    return fn(dir);
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
};

it.effect(
  "models full artifact lifecycle over action histories and real disk state without using file times",
  () =>
    Effect.gen(function* () {
      const base = makeFixture();
      const altInputA =
        "pub fn add(a: u32, b: u32) -> u32 { a.wrapping_add(b) }";
      const altDigestA = C.sha256Digest(altInputA);
      const origTool = "1.80.0";
      const upgradedTool = "1.81.0";

      const result = yield* checkTape({
        seed: 20261230,
        runs: 24,
        gen: (t) => {
          const ops: Array<number> = [];
          for (let i = 0; i < 14; i += 1) {
            ops.push(t.int(0, LIFECYCLE_ACTIONS.length - 1));
          }
          return { ops };
        },
        prop: ({ ops }) =>
          Effect.sync(() => {
            const init = () => ({
              exists: false,
              isSymlink: false,
              empty: false,
              badMagic: false,
              damagedBytes: false,
              inputModified: false,
              toolUpgraded: false,
              buildRecord: null as C.ArtifactBuildRecord | null,
              cacheState: "absent" as
                | "absent"
                | "valid"
                | "corrupt"
                | "partial"
                | "foreign",
              cacheBuildRecord: null as C.ArtifactBuildRecord | null,
              cacheBytes: null as Uint8Array | null,
              touchEpoch: 1700000000,
            });
            const step = (
              s: ReturnType<typeof init>,
              op: number
            ): ReturnType<typeof init> => {
              const action = actionByOp(op);
              switch (action) {
                case "build": {
                  const activeDigA = s.inputModified ? altDigestA : base.digA;
                  const activeInputs: C.BuildCacheKeyInput["inputs"] = [
                    { path: "src/a.rs", contentDigest: activeDigA },
                    { path: "src/b.rs", contentDigest: base.digB },
                  ];
                  const activeTool = s.toolUpgraded ? upgradedTool : origTool;
                  const activeRecipe: C.BuildCacheKeyInput = {
                    ...base.recipe,
                    inputs: activeInputs,
                    toolVersions: [{ name: "rustc", version: activeTool }],
                  };
                  const record: C.ArtifactBuildRecord = {
                    cacheKey: mustCacheKey(activeRecipe),
                    inputsDigest: C.computeInputsDigest(activeInputs),
                    artifactDigest: C.sha256Digest(WASM_V1),
                    formatVersion: "1",
                  };
                  return {
                    ...s,
                    exists: true,
                    isSymlink: false,
                    empty: false,
                    badMagic: false,
                    damagedBytes: false,
                    buildRecord: record,
                  };
                }
                case "change-input":
                  return { ...s, inputModified: true };
                case "revert-input":
                  return { ...s, inputModified: false };
                case "touch-time":
                  return { ...s, touchEpoch: s.touchEpoch + 3600 };
                case "delete":
                  return {
                    ...s,
                    exists: false,
                    isSymlink: false,
                    empty: false,
                    badMagic: false,
                    damagedBytes: false,
                    buildRecord: null,
                  };
                case "damage-bytes":
                  return s.exists && !s.isSymlink
                    ? {
                        ...s,
                        empty: false,
                        badMagic: false,
                        damagedBytes: true,
                      }
                    : s;
                case "damage-magic":
                  return s.exists && !s.isSymlink
                    ? {
                        ...s,
                        empty: false,
                        badMagic: true,
                        damagedBytes: false,
                      }
                    : s;
                case "truncate-empty":
                  return s.exists && !s.isSymlink
                    ? {
                        ...s,
                        empty: true,
                        badMagic: false,
                        damagedBytes: false,
                      }
                    : s;
                case "replace-symlink":
                  return { ...s, exists: true, isSymlink: true };
                case "upgrade-tool":
                  return { ...s, toolUpgraded: true };
                case "revert-tool":
                  return { ...s, toolUpgraded: false };
                case "cache-put": {
                  if (
                    !s.exists ||
                    s.isSymlink ||
                    s.empty ||
                    s.badMagic ||
                    s.damagedBytes ||
                    s.buildRecord === null
                  ) {
                    return s;
                  }
                  return {
                    ...s,
                    cacheState: "valid",
                    cacheBuildRecord: s.buildRecord,
                    cacheBytes: WASM_V1,
                  };
                }
                case "cache-corrupt":
                  return s.cacheState === "absent"
                    ? s
                    : { ...s, cacheState: "corrupt" };
                case "cache-partial":
                  return s.cacheState === "absent"
                    ? s
                    : { ...s, cacheState: "partial" };
                case "cache-foreign":
                  return s.cacheState === "absent"
                    ? s
                    : { ...s, cacheState: "foreign" };
                case "restore-from-cache": {
                  const activeDigA = s.inputModified ? altDigestA : base.digA;
                  const activeInputs: C.BuildCacheKeyInput["inputs"] = [
                    { path: "src/a.rs", contentDigest: activeDigA },
                    { path: "src/b.rs", contentDigest: base.digB },
                  ];
                  const activeTool = s.toolUpgraded ? upgradedTool : origTool;
                  const activeRecipe: C.BuildCacheKeyInput = {
                    ...base.recipe,
                    inputs: activeInputs,
                    toolVersions: [{ name: "rustc", version: activeTool }],
                  };
                  const expectedKey = mustCacheKey(activeRecipe);
                  const canHit =
                    s.cacheState === "valid" &&
                    s.cacheBuildRecord !== null &&
                    s.cacheBuildRecord.cacheKey === expectedKey &&
                    s.cacheBytes !== null;
                  if (!canHit) return s;
                  return {
                    ...s,
                    exists: true,
                    isSymlink: false,
                    empty: false,
                    badMagic: false,
                    damagedBytes: false,
                    buildRecord: s.cacheBuildRecord,
                  };
                }
              }
            };
            const check = (s: ReturnType<typeof init>) => {
              const activeSrcA = s.inputModified ? altInputA : base.srcA;
              const activeDigA = s.inputModified ? altDigestA : base.digA;
              const activeInputs: C.BuildCacheKeyInput["inputs"] = [
                { path: "src/a.rs", contentDigest: activeDigA },
                { path: "src/b.rs", contentDigest: base.digB },
              ];
              const activeTool = s.toolUpgraded ? upgradedTool : origTool;
              const activeRecipe: C.BuildCacheKeyInput = {
                ...base.recipe,
                inputs: activeInputs,
                toolVersions: [{ name: "rustc", version: activeTool }],
              };
              const activeInputsDigest = C.computeInputsDigest(activeInputs);
              const activeKey = mustCacheKey(activeRecipe);

              const expectedStatus = (() => {
                if (!s.exists) return "missing";
                if (s.isSymlink) return "not-regular-file";
                if (s.empty) return "empty";
                if (s.badMagic) return "wrong-kind";
                if (s.buildRecord === null) return "unknown";
                if (s.damagedBytes) return "stale";
                if (s.buildRecord.inputsDigest !== activeInputsDigest)
                  return "stale";
                if (s.buildRecord.cacheKey !== activeKey) return "stale";
                return "ready";
              })();

              withTempDir((dir) => {
                const srcDir = path.join(dir, "src");
                const buildDir = path.join(dir, "build");
                const cacheDir = path.join(dir, "cache");
                fs.mkdirSync(srcDir, { recursive: true });
                fs.mkdirSync(buildDir, { recursive: true });
                fs.mkdirSync(cacheDir, { recursive: true });
                const fileA = path.join(srcDir, "a.rs");
                const fileB = path.join(srcDir, "b.rs");
                fs.writeFileSync(fileA, activeSrcA);
                fs.writeFileSync(fileB, base.srcB);
                fs.utimesSync(fileA, s.touchEpoch, s.touchEpoch);
                fs.utimesSync(fileB, s.touchEpoch, s.touchEpoch);

                const artPath = path.join(buildDir, "kernel.wasm");
                if (s.exists) {
                  if (s.isSymlink) {
                    const target = path.join(dir, "real.wasm");
                    fs.writeFileSync(target, WASM_V1);
                    fs.symlinkSync(target, artPath);
                  } else if (s.empty) {
                    fs.writeFileSync(artPath, new Uint8Array(0));
                  } else if (s.badMagic) {
                    fs.writeFileSync(
                      artPath,
                      new TextEncoder().encode("<html>not wasm</html>")
                    );
                  } else if (s.damagedBytes) {
                    fs.writeFileSync(artPath, WASM_V1_ALT);
                  } else {
                    fs.writeFileSync(artPath, WASM_V1);
                  }
                  if (!s.isSymlink) {
                    fs.utimesSync(artPath, s.touchEpoch, s.touchEpoch);
                  }
                }

                const diskArt = C.readArtifactFileFromDisk({
                  rootDir: dir,
                  relativePath: "build/kernel.wasm",
                });
                const diskInputA = C.readArtifactFileFromDisk({
                  rootDir: dir,
                  relativePath: "src/a.rs",
                });
                const diskInputB = C.readArtifactFileFromDisk({
                  rootDir: dir,
                  relativePath: "src/b.rs",
                });
                const evaluated = C.evaluateSingleArtifact({
                  checkId: "check-wasm",
                  declaration: { ...base.declaration, recipe: activeRecipe },
                  observation: {
                    artifactId: "kernel-wasm",
                    file: diskArt,
                    buildRecord: s.buildRecord,
                  },
                  currentInputs: new Map<string, C.InputObservation>([
                    ["src/a.rs", { path: "src/a.rs", file: diskInputA }],
                    ["src/b.rs", { path: "src/b.rs", file: diskInputB }],
                  ]),
                });

                assert.strictEqual(
                  evaluated.result.status,
                  expectedStatus,
                  evaluated.result.message
                );
                if (expectedStatus !== "ready") {
                  assert.isDefined(evaluated.violation);
                  assert.isTrue(
                    Str.includes("kernel-wasm")(evaluated.result.message)
                  );
                  assert.isTrue(
                    Str.includes(expectedStatus)(evaluated.result.message)
                  );
                  assert.isTrue(
                    Str.includes(base.declaration.buildCommand)(
                      evaluated.result.message
                    )
                  );
                } else {
                  assert.isUndefined(evaluated.violation);
                }

                if (s.cacheState !== "absent" && s.cacheBuildRecord !== null) {
                  const metaPath = path.join(cacheDir, "entry.meta.json");
                  const binPath = path.join(cacheDir, "entry.bin");
                  const cacheMeta: C.CacheEntryMetadata = {
                    schemaVersion: C.ARTIFACT_CACHE_ENTRY_SCHEMA_VERSION,
                    entryKind: "build-artifact",
                    cacheKey:
                      s.cacheState === "foreign"
                        ? C.sha256Digest("foreign-key")
                        : s.cacheBuildRecord.cacheKey,
                    formatVersion: s.cacheBuildRecord.formatVersion,
                    artifactKind: "wasm",
                    inputsDigest: s.cacheBuildRecord.inputsDigest,
                    artifactDigest: s.cacheBuildRecord.artifactDigest,
                    sizeBytes: WASM_V1.length,
                    complete: true,
                  };
                  fs.writeFileSync(
                    metaPath,
                    JSON.stringify(
                      s.cacheState === "partial"
                        ? { ...cacheMeta, complete: false }
                        : cacheMeta
                    )
                  );
                  fs.writeFileSync(
                    binPath,
                    s.cacheState === "corrupt" ? WASM_V1_ALT : WASM_V1
                  );
                  const lookup = C.readCacheEntryFromDisk({
                    cacheDir,
                    entryId: "entry",
                    expectedKey: activeKey,
                    expectedKind: "wasm",
                    expectedFormatVersion: "1",
                    expectedInputsDigest: activeInputsDigest,
                  });
                  const shouldHit =
                    s.cacheState === "valid" &&
                    s.cacheBuildRecord.cacheKey === activeKey;
                  assert.strictEqual(lookup._tag, shouldHit ? "hit" : "miss");
                  if (lookup._tag === "miss") {
                    assert.isTrue(lookup.message.length > 0);
                  }
                }
              });
            };
            let state = init();
            for (const op of ops) {
              state = step(state, op);
              check(state);
            }
          }),
      });
      assert.strictEqual(result._tag, "Passed", JSON.stringify(result));
    })
);

it.effect(
  "reports all failing artifacts together, checks file kinds, and refuses empty or unread declarations",
  () =>
    Effect.sync(() => {
      const base = makeFixture();
      const validVerdict = C.evaluateArtifactPreconditionSeam(base.seamInput);
      assert.isTrue(S.is(C.ArtifactPreconditionVerdict)(validVerdict));
      assert.isFalse(
        S.is(C.ArtifactPreconditionVerdict)({
          ...validVerdict,
          accepted: false,
          ready: false,
        })
      );
      assert.isFalse(
        S.is(C.ArtifactPreconditionVerdict)({
          ...validVerdict,
          ready: false,
        })
      );
      const noRecord = C.evaluateSingleArtifact({
        checkId: "check-wasm",
        declaration: base.declaration,
        observation: {
          ...base.observation,
          buildRecord: null,
        },
        currentInputs: new Map(
          Arr.map(base.inputs, (i) => [i.path, i] as const)
        ),
      });
      assert.strictEqual(noRecord.result.status, "unknown");
      assert.isDefined(noRecord.violation);
      assert.isTrue(validVerdict.accepted, JSON.stringify(validVerdict));
      assert.isTrue(validVerdict.ready);
      assert.strictEqual(validVerdict.totals.checks, 1);
      assert.strictEqual(validVerdict.totals.artifacts, 1);
      assert.strictEqual(validVerdict.totals.inputs, 2);
      assert.strictEqual(validVerdict.totals.cacheEntries, 1);
      assert.strictEqual(validVerdict.totals.timeLimitsChecked, 1);
      assert.strictEqual(
        validVerdict.totals.controlsPassed,
        C.PRECONDITION_RULES.length
      );
      assert.strictEqual(validVerdict.totals.unreadSources, 0);
      assert.strictEqual(
        validVerdict.uncapturedInputs.length,
        C.UNCAPTURED_CACHE_INPUTS.length
      );

      for (const blindSpot of C.UNCAPTURED_CACHE_INPUTS) {
        assert.isTrue(blindSpot.blindSpot.length > 0);
        assert.isTrue(blindSpot.runnerObligation.length > 0);
      }

      const peBytes = makePeBytes();
      const kinds: ReadonlyArray<readonly [C.ArtifactKind, Uint8Array]> = [
        ["wasm", WASM_V1],
        ["native-elf", ELF_BYTES],
        ["native-macho", MACHO_BYTES],
        ["native-pe", peBytes],
        ["native", ELF_BYTES],
        ["native", MACHO_BYTES],
        ["native", peBytes],
        ["olean", OLEAN_BYTES],
        ["script", SCRIPT_BYTES],
        ["data", new Uint8Array([0x01])],
      ];
      for (const [kind, bytes] of kinds) {
        assert.isTrue(C.matchesArtifactKind(kind, bytes), kind);
      }
      assert.isFalse(C.matchesArtifactKind("wasm", ELF_BYTES));
      assert.isFalse(C.matchesArtifactKind("native", SCRIPT_BYTES));
      assert.isFalse(C.matchesArtifactKind("native-pe", WASM_V1));
      assert.isFalse(
        C.matchesArtifactKind("olean", new TextEncoder().encode("olean"))
      );
      assert.isFalse(C.matchesArtifactKind("data", new Uint8Array(0)));

      withTempDir((dir) => {
        const sub = path.join(dir, "real-sub");
        fs.mkdirSync(sub, { recursive: true });
        fs.writeFileSync(path.join(sub, "tool.wasm"), WASM_V1);
        fs.symlinkSync(sub, path.join(dir, "link-sub"));
        const parentLinkObs = C.readArtifactFileFromDisk({
          rootDir: dir,
          relativePath: "link-sub/tool.wasm",
        });
        assert.strictEqual(parentLinkObs._tag, "not-regular-file");
        if (parentLinkObs._tag === "not-regular-file") {
          assert.strictEqual(parentLinkObs.detail, "symlink-parent");
        }

        const dirObs = C.readArtifactFileFromDisk({
          rootDir: dir,
          relativePath: "real-sub",
        });
        assert.strictEqual(dirObs._tag, "not-regular-file");
        if (dirObs._tag === "not-regular-file") {
          assert.strictEqual(dirObs.detail, "directory");
        }

        const escaped = C.readArtifactFileFromDisk({
          rootDir: dir,
          relativePath: "../escape.wasm",
        });
        assert.strictEqual(escaped._tag, "unreadable");
      });

      const art2: C.ArtifactDeclaration = {
        ...base.declaration,
        id: "runner-bin",
        path: "build/runner",
        kind: "native-elf",
        buildCommand: "cargo build --bin runner",
      };
      const art3: C.ArtifactDeclaration = {
        ...base.declaration,
        id: "helper-lib",
        path: "build/helper.wasm",
        kind: "wasm",
        buildCommand: "make helper",
      };
      const art4: C.ArtifactDeclaration = {
        ...base.declaration,
        id: "missing-obs",
        path: "build/missing-obs.wasm",
        kind: "wasm",
        buildCommand: "make missing-obs",
      };
      const multi = C.evaluateArtifactPreconditionSeam({
        ...base.seamInput,
        timePolicy: {
          totalLimitMs: 1500,
          overcommitPolicy: "reject-sum-exceeding-total",
        },
        checks: [
          {
            checkId: "check-a",
            limitMs: 500,
            artifacts: [base.declaration, art2],
          },
          { checkId: "check-b", limitMs: 500, artifacts: [art3, art4] },
        ],
        artifactObservations: [
          {
            artifactId: "kernel-wasm",
            file: { _tag: "missing", path: "build/kernel.wasm" },
            buildRecord: null,
          },
          {
            artifactId: "runner-bin",
            file: {
              _tag: "file",
              path: "build/runner",
              sizeBytes: 0,
              sha256: C.sha256Digest(""),
              headerHex: "",
            },
            buildRecord: null,
          },
          {
            artifactId: "helper-lib",
            file: {
              _tag: "not-regular-file",
              path: "build/helper.wasm",
              detail: "symlink",
            },
            buildRecord: null,
          },
        ],
        timeObservations: [],
      });
      assert.isFalse(multi.accepted);
      assert.isFalse(multi.ready);
      assert.strictEqual(multi.artifactResults.length, 4);
      const statuses = new Map(
        Arr.map(multi.artifactResults, (r) => [r.artifactId, r.status] as const)
      );
      assert.strictEqual(statuses.get("kernel-wasm"), "missing");
      assert.strictEqual(statuses.get("runner-bin"), "empty");
      assert.strictEqual(statuses.get("helper-lib"), "not-regular-file");
      assert.strictEqual(statuses.get("missing-obs"), "unknown");
      assert.isTrue(multi.totals.unreadSources >= 1);
      for (const r of multi.artifactResults) {
        assert.isTrue(Str.includes(r.buildCommand)(r.message));
        assert.isTrue(Str.includes(r.artifactId)(r.message));
      }

      const emptyVerdict = C.evaluateArtifactPreconditionSeam({
        ...base.seamInput,
        checks: [],
        artifactObservations: [],
        timeObservations: [],
      });
      assert.isFalse(emptyVerdict.accepted);
      assert.isTrue(
        Arr.some(emptyVerdict.violations, (v) => v.code === "empty-declaration")
      );

      const unreadInputVerdict = C.evaluateArtifactPreconditionSeam({
        ...base.seamInput,
        inputObservations: base.inputs.slice(0, 1),
      });
      assert.isFalse(unreadInputVerdict.accepted);
      assert.isTrue(unreadInputVerdict.totals.unreadSources >= 1);
      assert.isTrue(
        Arr.contains(unreadInputVerdict.uncheckedItems, "src/b.rs")
      );

      const dupJson = C.evaluateArtifactPreconditionSeamJson(
        '{"schemaVersion":"artifact-precondition-seam/1","schemaVersion":"artifact-precondition-seam/1"}'
      );
      assert.isFalse(dupJson.accepted);
      assert.strictEqual(dupJson.violations[0]?.code, "invalid-input");
    })
);

it.effect(
  "enforces monotonic time limits, overcommit rules, boundary outcomes, and runner cleanup proofs",
  () =>
    Effect.gen(function* () {
      const outcomes: ReadonlyArray<C.RawCheckOutcome> = [
        "passed",
        "failed",
        "skipped",
        "cached",
      ];
      const offsets = ["-1", "0", "1", "5000000"] as const;

      const checkSweep = yield* exhaustive({
        axes: { rawOutcome: outcomes, offset: offsets },
        prop: ({ rawOutcome, offset }) =>
          Effect.sync(() => {
            const checkStartNs = 1_000_000_000n;
            const limitMs = 200;
            const endNs = checkStartNs + C.msToNs(limitMs) + BigInt(offset);
            const ev = C.evaluateCheckTimeLimit({
              policy: {
                totalLimitMs: 2000,
                overcommitPolicy: "reject-sum-exceeding-total",
              },
              checkLimitMs: limitMs,
              observation: {
                checkId: "c1",
                runStartNs: "0",
                checkStartNs: checkStartNs.toString(),
                checkEndNs: endNs.toString(),
                rawOutcome,
                cleanupProof: {
                  ...VALID_CLEANUP,
                  termSentAtNs: endNs.toString(),
                  killSentAtNs: (endNs + 1n).toString(),
                  observedAtNs: (endNs + 2n).toString(),
                },
              },
            });
            const hitLimit = BigInt(offset) >= 0n;
            if (hitLimit) {
              assert.strictEqual(ev.status, "failed", JSON.stringify(ev));
              assert.strictEqual(ev.reason, "timeout");
            } else if (rawOutcome === "failed") {
              assert.strictEqual(ev.status, "failed");
              assert.strictEqual(ev.reason, "check-failed");
            } else {
              assert.strictEqual(ev.status, "completed");
              assert.strictEqual(ev.reason, "ok");
            }
          }),
      });
      assert.strictEqual(checkSweep._tag, "Passed", JSON.stringify(checkSweep));

      const runBoundary = C.evaluateCheckTimeLimit({
        policy: {
          totalLimitMs: 500,
          overcommitPolicy: "cap-by-remaining",
        },
        checkLimitMs: 400,
        observation: {
          checkId: "c2",
          runStartNs: "0",
          checkStartNs: C.msToNs(300).toString(),
          checkEndNs: C.msToNs(500).toString(),
          rawOutcome: "passed",
          cleanupProof: VALID_CLEANUP,
        },
      });
      assert.strictEqual(runBoundary.status, "failed");
      assert.strictEqual(runBoundary.reason, "run-timeout");

      const underRemaining = C.evaluateCheckTimeLimit({
        policy: {
          totalLimitMs: 500,
          overcommitPolicy: "cap-by-remaining",
        },
        checkLimitMs: 400,
        observation: {
          checkId: "c2",
          runStartNs: "0",
          checkStartNs: C.msToNs(300).toString(),
          checkEndNs: (C.msToNs(500) - 1n).toString(),
          rawOutcome: "passed",
          cleanupProof: null,
        },
      });
      assert.strictEqual(underRemaining.status, "completed");

      const ticks = [100n, 150n, 140n];
      let cursor = 0;
      const clock: C.MonotonicClock = {
        nowNs: () => ticks[cursor++] ?? 0n,
      };
      assert.strictEqual(
        Result.getOrUndefined(
          C.readMonotonicElapsedNs({ clock, startNs: 50n })
        ),
        50n
      );
      assert.strictEqual(
        Result.getOrUndefined(
          C.readMonotonicElapsedNs({ clock, startNs: 100n })
        ),
        50n
      );
      const regressed = C.readMonotonicElapsedNs({ clock, startNs: 150n });
      assert.isTrue(Result.isFailure(regressed));
      if (Result.isFailure(regressed)) {
        assert.strictEqual(regressed.failure, "non-monotonic-clock");
      }

      const backClock = C.evaluateCheckTimeLimit({
        policy: { totalLimitMs: 1000 },
        checkLimitMs: 200,
        observation: {
          checkId: "c3",
          runStartNs: "100",
          checkStartNs: "200",
          checkEndNs: "199",
          rawOutcome: "passed",
          cleanupProof: null,
        },
      });
      assert.strictEqual(backClock.status, "failed");
      assert.strictEqual(backClock.reason, "non-monotonic-clock");

      for (const badLimit of [
        -1,
        0,
        -0,
        1.5,
        Number.NaN,
        Number.POSITIVE_INFINITY,
      ]) {
        const res = C.evaluateCheckTimeLimit({
          policy: { totalLimitMs: 1000 },
          checkLimitMs: badLimit,
          observation: {
            checkId: "bad",
            runStartNs: "0",
            checkStartNs: "0",
            checkEndNs: "10",
            rawOutcome: "passed",
            cleanupProof: null,
          },
        });
        assert.strictEqual(res.status, "failed");
        assert.strictEqual(res.reason, "invalid-limit");
      }

      const strictSum = C.evaluateTimeLimitPolicy({
        policy: {
          totalLimitMs: 1000,
          overcommitPolicy: "reject-sum-exceeding-total",
        },
        checks: [
          { checkId: "a", limitMs: 600 },
          { checkId: "b", limitMs: 500 },
        ],
      });
      assert.strictEqual(strictSum.length, 1);
      assert.isTrue(
        Str.includes("reject-sum-exceeding-total")(strictSum[0]?.message ?? "")
      );

      const capRemaining = C.evaluateTimeLimitPolicy({
        policy: {
          totalLimitMs: 1000,
          overcommitPolicy: "cap-by-remaining",
        },
        checks: [
          { checkId: "a", limitMs: 600 },
          { checkId: "b", limitMs: 500 },
        ],
      });
      assert.strictEqual(capRemaining.length, 0);

      const singleOverTotal = C.evaluateTimeLimitPolicy({
        policy: {
          totalLimitMs: 500,
          overcommitPolicy: "cap-by-remaining",
        },
        checks: [{ checkId: "a", limitMs: 600 }],
      });
      assert.strictEqual(singleOverTotal.length, 1);

      const badProofs: ReadonlyArray<C.RunnerCleanupProof | null> = [
        null,
        { ...VALID_CLEANUP, spawnedInOwnProcessGroup: false },
        { ...VALID_CLEANUP, termSent: false, killSent: false },
        { ...VALID_CLEANUP, groupExited: false },
        { ...VALID_CLEANUP, reapedRootPid: false },
        { ...VALID_CLEANUP, remainingGroupPids: [202] },
        { ...VALID_CLEANUP, stdoutClosed: false },
        { ...VALID_CLEANUP, stderrClosed: false },
        {
          ...VALID_CLEANUP,
          termSentAtNs: "500000005",
          killSentAtNs: "500000001",
        },
      ];
      for (const badProof of badProofs) {
        const res = C.evaluateCheckTimeLimit({
          policy: { totalLimitMs: 1000 },
          checkLimitMs: 200,
          observation: {
            checkId: "cleanup",
            runStartNs: "0",
            checkStartNs: "0",
            checkEndNs: C.msToNs(200).toString(),
            rawOutcome: "passed",
            cleanupProof: badProof,
          },
        });
        assert.strictEqual(res.status, "failed");
        assert.strictEqual(res.reason, "cleanup-unproved");
        assert.isTrue(res.cleanupIssues.length > 0);
      }
    })
);

it.effect(
  "computes injective build cache keys and refuses check-result, partial, foreign, and damaged entries",
  () =>
    Effect.sync(() => {
      const base = makeFixture();
      const d1 = C.sha256Digest("1");
      const d2 = C.sha256Digest("2");

      const variants: ReadonlyArray<C.BuildCacheKeyInput> = [
        base.recipe,
        {
          ...base.recipe,
          command: "cargo",
          flags: ["build", "--release", "--target=wasm32-unknown-unknown"],
        },
        {
          ...base.recipe,
          command: "cargo build --release",
          flags: ["--target=wasm32-unknown-unknown"],
        },
        {
          ...base.recipe,
          flags: ["--target=wasm32-unknown-unknown", "--release"],
        },
        {
          ...base.recipe,
          flags: ["--release", "--target=wasm32-unknown-unknown", ""],
        },
        {
          ...base.recipe,
          env: [
            { name: "CARGO_TARGET_DIR", value: "target" },
            { name: "EMPTY_VAR", value: "" },
          ],
        },
        {
          ...base.recipe,
          env: [{ name: "CARGO_TARGET_DIR", value: "target,EMPTY_VAR=" }],
        },
        {
          ...base.recipe,
          env: [
            { name: "CARGO_TARGET_DIR", value: "target" },
            { name: "EXTRA", value: "1:2" },
          ],
        },
        {
          ...base.recipe,
          env: [
            { name: "CARGO_TARGET_DIR", value: "target" },
            { name: "EXTRA", value: "1" },
            { name: "2", value: "" },
          ],
        },
        {
          ...base.recipe,
          inputs: [
            { path: "src/a:b.rs", contentDigest: d1 },
            { path: "src/c.rs", contentDigest: d2 },
          ],
        },
        {
          ...base.recipe,
          inputs: [
            { path: "src/a.rs", contentDigest: d1 },
            { path: "src/b.rs", contentDigest: d2 },
            { path: "src/c.rs", contentDigest: d2 },
          ],
        },
        { ...base.recipe, artifactKind: "native" },
        { ...base.recipe, target: "x86_64-unknown-linux-gnu" },
        { ...base.recipe, formatVersion: "2" },
        {
          ...base.recipe,
          toolVersions: [{ name: "rustc", version: "1.81.0" }],
        },
      ];

      const preimages = Arr.map(variants, (v) =>
        C.encodeBuildCacheKeyPreimage(v)
      );
      const digests = Arr.map(variants, mustCacheKey);
      assert.strictEqual(new Set(preimages).size, variants.length);
      assert.strictEqual(new Set(digests).size, variants.length);

      const [firstInput, ...otherInputs] = base.recipe.inputs;
      const permuted: C.BuildCacheKeyInput = {
        ...base.recipe,
        inputs: [otherInputs[0] ?? firstInput, firstInput],
        toolVersions: [
          { name: "wasm-opt", version: "118" },
          { name: "rustc", version: "1.80.0" },
        ],
        env: [
          { name: "Z_VAR", value: "z" },
          { name: "A_VAR", value: "a" },
        ],
      };
      const originalWithMulti: C.BuildCacheKeyInput = {
        ...base.recipe,
        toolVersions: [
          { name: "rustc", version: "1.80.0" },
          { name: "wasm-opt", version: "118" },
        ],
        env: [
          { name: "A_VAR", value: "a" },
          { name: "Z_VAR", value: "z" },
        ],
      };
      assert.strictEqual(
        mustCacheKey(permuted),
        mustCacheKey(originalWithMulti)
      );

      assert.isTrue(
        Result.isFailure(
          C.tryComputeBuildCacheKey({
            ...base.recipe,
            inputs: [
              { path: "src/a.rs", contentDigest: d1 },
              { path: "src/a.rs", contentDigest: d2 },
            ],
          })
        )
      );
      assert.isTrue(
        Result.isFailure(
          C.tryComputeBuildCacheKey({ ...base.recipe, inputs: [] })
        )
      );

      const hit = C.evaluateCacheEntryLookup(base.cacheObs);
      assert.strictEqual(hit._tag, "hit");

      const checkResultMiss = C.evaluateCacheEntryLookup({
        ...base.cacheObs,
        metadataJson: JSON.stringify({
          ...base.meta,
          entryKind: "check-result",
        }),
      });
      assert.strictEqual(checkResultMiss._tag, "miss");
      if (checkResultMiss._tag === "miss") {
        assert.strictEqual(
          checkResultMiss.reason,
          "check-result-not-cacheable"
        );
      }

      const partialMiss = C.evaluateCacheEntryLookup({
        ...base.cacheObs,
        metadataJson: JSON.stringify({ ...base.meta, complete: false }),
      });
      assert.strictEqual(partialMiss._tag, "miss");
      if (partialMiss._tag === "miss") {
        assert.strictEqual(partialMiss.reason, "partial-entry");
      }

      const truncatedMiss = C.evaluateCacheEntryLookup({
        ...base.cacheObs,
        file: {
          _tag: "file",
          path: "cache/kernel-wasm-v1.bin",
          sizeBytes: WASM_V1.length - 1,
          sha256: C.sha256Digest(WASM_V1.subarray(0, WASM_V1.length - 1)),
          headerHex: toHex(WASM_V1.subarray(0, WASM_V1.length - 1)),
        },
      });
      assert.strictEqual(truncatedMiss._tag, "miss");
      if (truncatedMiss._tag === "miss") {
        assert.strictEqual(truncatedMiss.reason, "partial-entry");
      }

      const foreignMiss = C.evaluateCacheEntryLookup({
        ...base.cacheObs,
        metadataJson: JSON.stringify({
          ...base.meta,
          cacheKey: C.sha256Digest("other"),
        }),
      });
      assert.strictEqual(foreignMiss._tag, "miss");
      if (foreignMiss._tag === "miss") {
        assert.strictEqual(foreignMiss.reason, "foreign-entry");
      }

      const damagedMiss = C.evaluateCacheEntryLookup({
        ...base.cacheObs,
        file: {
          _tag: "file",
          path: "cache/kernel-wasm-v1.bin",
          sizeBytes: WASM_V1_ALT.length,
          sha256: C.sha256Digest(WASM_V1_ALT),
          headerHex: toHex(WASM_V1_ALT),
        },
      });
      assert.strictEqual(damagedMiss._tag, "miss");
      if (damagedMiss._tag === "miss") {
        assert.strictEqual(damagedMiss.reason, "damaged-entry");
      }

      const dupMetaKeyMiss = C.evaluateCacheEntryLookup({
        ...base.cacheObs,
        metadataJson:
          '{"schemaVersion":"artifact-cache-entry/1","entryKind":"build-artifact","entryKind":"build-artifact"}',
      });
      assert.strictEqual(dupMetaKeyMiss._tag, "miss");
      if (dupMetaKeyMiss._tag === "miss") {
        assert.strictEqual(dupMetaKeyMiss.reason, "malformed-metadata");
      }

      withTempDir((cacheDir) => {
        const badEntry = C.readCacheEntryFromDisk({
          cacheDir,
          entryId: "../escape",
          expectedKey: base.cacheKey,
          expectedKind: "wasm",
          expectedFormatVersion: "1",
          expectedInputsDigest: base.inputsDigest,
        });
        assert.strictEqual(badEntry._tag, "miss");
        if (badEntry._tag === "miss") {
          assert.strictEqual(badEntry.reason, "malformed-metadata");
        }
      });
    })
);

it.effect(
  "requires unique non-noop rule-isolated planted controls for every precondition rule",
  () =>
    Effect.gen(function* () {
      const base = makeFixture();
      const defaults = C.defaultPlantedControls();
      assert.strictEqual(defaults.length, C.PRECONDITION_RULES.length);

      const dropSweep = yield* exhaustive({
        axes: { rule: C.PRECONDITION_RULES },
        prop: ({ rule }) =>
          Effect.sync(() => {
            const without = Arr.filter(defaults, (c) => c.rule !== rule);
            const verdict = C.evaluateArtifactPreconditionSeam({
              ...base.seamInput,
              controls: without,
            });
            assert.isFalse(verdict.accepted);
            assert.isTrue(
              Arr.some(
                verdict.violations,
                (v) => v.code === "missing-control" && v.rule === rule
              ),
              JSON.stringify(verdict.violations)
            );
          }),
      });
      assert.strictEqual(dropSweep._tag, "Passed", JSON.stringify(dropSweep));

      const dupVerdict = C.evaluateArtifactPreconditionSeam({
        ...base.seamInput,
        controls: [...defaults, ...defaults.slice(0, 1)],
      });
      assert.isFalse(dupVerdict.accepted);
      assert.isTrue(
        Arr.some(dupVerdict.violations, (v) => v.code === "duplicate-control")
      );

      const noopVerdict = C.evaluateArtifactPreconditionSeam({
        ...base.seamInput,
        controls: Arr.map(defaults, (c) =>
          c.rule === "tool-and-recipe-key"
            ? {
                ...c,
                mutation: { _tag: "upgrade-tool", newVersion: "1.80.0" },
              }
            : c
        ),
      });
      assert.isFalse(noopVerdict.accepted);
      assert.isTrue(
        Arr.some(noopVerdict.violations, (v) => v.code === "noop-control")
      );

      const unnoticedVerdict = C.evaluateArtifactPreconditionSeam({
        ...base.seamInput,
        controls: Arr.map(defaults, (c) =>
          c.rule === "time-limit-enforcement"
            ? { ...c, mutation: { _tag: "hit-time-limit", deltaNs: "-1" } }
            : c
        ),
      });
      assert.isFalse(unnoticedVerdict.accepted);
      assert.isTrue(
        Arr.some(
          unnoticedVerdict.violations,
          (v) => v.code === "unnoticed-control"
        )
      );

      const wrongRuleVerdict = C.evaluateArtifactPreconditionSeam({
        ...base.seamInput,
        controls: Arr.map(defaults, (c) =>
          c.rule === "empty-artifact"
            ? { ...c, mutation: { _tag: "delete-artifact" } }
            : c
        ),
      });
      assert.isFalse(wrongRuleVerdict.accepted);
      assert.isTrue(
        Arr.some(
          wrongRuleVerdict.violations,
          (v) => v.code === "unnoticed-control" && v.rule === "empty-artifact"
        )
      );
    })
);
