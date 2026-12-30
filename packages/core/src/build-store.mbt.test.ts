import {
  chmodSync,
  linkSync,
  mkdtempSync,
  readFileSync,
  rmSync,
  symlinkSync,
  writeFileSync,
} from "node:fs";
import * as os from "node:os";
import * as path from "node:path";

import { assert, it } from "@effect/vitest";
import { checkTape, exhaustive } from "@milkenjoyer/formal/mbt";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Option from "effect/Option";
import * as Order from "effect/Order";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import {
  acquireBuildLease,
  type BuildArtifactKind,
  BuildStoreEntryMeta,
  createNodeStoreFs,
  entryRelativeDir,
  evictBuildStore,
  putBuildArtifact,
  putBuildArtifactFromFile,
  readBuildArtifact,
  releaseBuildLease,
  resolveConfinedStorePath,
  statStorePath,
  type StoreFs,
  type StoreLease,
  type StoreStat,
  validateStoreKey,
} from "./build-store.ts";
import { type Sha256Digest, sha256Digest } from "./contract/text.ts";

interface FakeNode {
  kind: "file" | "dir" | "symlink";
  bytes: Uint8Array;
  mode: number;
  nlink: number;
  ino: number;
  target?: string;
}

const fakeError = (code: string, message: string): Error =>
  Object.assign(new Error(message), { code });

const encodeUnknownJson = S.encodeSync(S.fromJsonString(S.Unknown));
const decodeMetaJson = S.decodeUnknownSync(
  S.fromJsonString(BuildStoreEntryMeta)
);
const encodeMetaJson = S.encodeSync(S.fromJsonString(BuildStoreEntryMeta));

interface FakeFsController {
  readonly fs: StoreFs;
  readonly nodes: Map<string, FakeNode>;
  readonly externalFiles: Map<string, Uint8Array>;
  failOnOp:
    | { readonly kind: "ENOSPC" | "CRASH"; readonly atWriteCount: number }
    | undefined;
  writeCount: number;
  realpathOverride: ((relPath: string) => string | undefined) | undefined;
}

const normRel = (p: string): string => {
  const parts = Arr.filter(Str.split("/")(p), (s) => s !== "" && s !== ".");
  return Arr.join(parts, "/");
};

const createFakeStoreFs = (cowSupported: boolean): FakeFsController => {
  const nodes = new Map<string, FakeNode>();
  const externalFiles = new Map<string, Uint8Array>();
  let nextIno = 1;
  let idSeq = 0;
  nodes.set("", {
    kind: "dir",
    bytes: new Uint8Array(0),
    mode: 0o700,
    nlink: 1,
    ino: nextIno++,
  });

  const controller: FakeFsController = {
    nodes,
    externalFiles,
    failOnOp: undefined,
    writeCount: 0,
    realpathOverride: undefined,
    fs: {
      mkdirp: (relPath) => {
        const clean = normRel(relPath);
        if (clean === "") return;
        const parts = Str.split("/")(clean);
        let cur = "";
        for (const part of parts) {
          cur = cur === "" ? part : `${cur}/${part}`;
          if (!nodes.has(cur)) {
            nodes.set(cur, {
              kind: "dir",
              bytes: new Uint8Array(0),
              mode: 0o700,
              nlink: 1,
              ino: nextIno++,
            });
          }
        }
      },
      readdir: (relPath) => {
        const clean = normRel(relPath);
        const dir = nodes.get(clean);
        if (dir === undefined || dir.kind !== "dir") {
          throw fakeError("ENOENT", `Not a dir: ${clean}`);
        }
        const prefix = clean === "" ? "" : `${clean}/`;
        const children = new Set<string>();
        for (const key of nodes.keys()) {
          if (key === clean || !Str.startsWith(prefix)(key)) continue;
          const rest = Str.slice(prefix.length)(key);
          const slash = Str.indexOf("/")(rest);
          children.add(
            Option.isNone(slash) ? rest : Str.slice(0, slash.value)(rest)
          );
        }
        return Arr.sort([...children], Order.String);
      },
      lstat: (relPath): StoreStat | undefined => {
        const node = nodes.get(normRel(relPath));
        if (node === undefined) return undefined;
        return {
          kind: node.kind,
          size: node.bytes.byteLength,
          mode: node.mode,
          nlink: node.nlink,
          ino: node.ino,
        };
      },
      realpath: (relPath) => {
        const clean = normRel(relPath);
        const override = controller.realpathOverride?.(clean);
        if (override !== undefined) return override;
        const node = nodes.get(clean);
        if (node === undefined) {
          throw fakeError("ENOENT", `Missing: ${clean}`);
        }
        if (node.kind === "symlink" && node.target !== undefined) {
          return node.target;
        }
        return clean === "" ? "/store" : `/store/${clean}`;
      },
      readFile: (relPath) => {
        const node = nodes.get(normRel(relPath));
        if (node === undefined || node.kind !== "file") {
          throw fakeError("ENOENT", `Missing file: ${relPath}`);
        }
        return new Uint8Array(node.bytes);
      },
      writeFileAtomic: (relPath, bytes, mode) => {
        controller.writeCount += 1;
        if (
          controller.failOnOp !== undefined &&
          controller.writeCount === controller.failOnOp.atWriteCount
        ) {
          const code = controller.failOnOp.kind === "ENOSPC" ? "ENOSPC" : "EIO";
          throw fakeError(
            code,
            `Injected ${controller.failOnOp.kind} at write ${String(controller.writeCount)}`
          );
        }
        const clean = normRel(relPath);
        nodes.set(clean, {
          kind: "file",
          bytes: new Uint8Array(bytes),
          mode,
          nlink: 1,
          ino: nextIno++,
        });
      },
      copyArtifact: (src, dst, opts) => {
        const srcNode = nodes.get(normRel(src));
        if (srcNode === undefined || srcNode.kind !== "file") {
          throw fakeError("ENOENT", `Missing source: ${src}`);
        }
        if (!opts.srcIsExternal) {
          externalFiles.set(dst, new Uint8Array(srcNode.bytes));
          return opts.allowCow && cowSupported ? "cow" : "copy";
        }
        nodes.set(normRel(dst), {
          kind: "file",
          bytes: new Uint8Array(srcNode.bytes),
          mode: 0o444,
          nlink: 1,
          ino: nextIno++,
        });
        return opts.allowCow && cowSupported ? "cow" : "copy";
      },
      chmod: (relPath, mode) => {
        const node = nodes.get(normRel(relPath));
        if (node === undefined) {
          throw fakeError("ENOENT", `Missing: ${relPath}`);
        }
        node.mode = mode;
      },
      rename: (fromRel, toRel) => {
        controller.writeCount += 1;
        if (
          controller.failOnOp !== undefined &&
          controller.writeCount === controller.failOnOp.atWriteCount
        ) {
          const code = controller.failOnOp.kind === "ENOSPC" ? "ENOSPC" : "EIO";
          throw fakeError(
            code,
            `Injected ${controller.failOnOp.kind} at rename ${String(controller.writeCount)}`
          );
        }
        const from = normRel(fromRel);
        const to = normRel(toRel);
        if (nodes.has(to)) {
          throw fakeError("EEXIST", `Target exists: ${to}`);
        }
        const moves: Array<readonly [string, FakeNode]> = [];
        for (const [k, v] of nodes) {
          if (k === from || Str.startsWith(`${from}/`)(k)) {
            moves.push([k, v]);
          }
        }
        for (const [k, v] of moves) {
          nodes.delete(k);
          const nextKey = k === from ? to : `${to}${Str.slice(from.length)(k)}`;
          nodes.set(nextKey, v);
        }
      },
      rmrf: (relPath) => {
        const clean = normRel(relPath);
        if (clean === "") return;
        for (const k of nodes.keys()) {
          if (k === clean || Str.startsWith(`${clean}/`)(k)) {
            nodes.delete(k);
          }
        }
      },
      fsyncDir: () => {},
      nextId: () => {
        idSeq += 1;
        return `w${String(idSeq)}`;
      },
    },
  };
  return controller;
};

const samplePayload = (id: number, size: number): Uint8Array => {
  const out = new Uint8Array(size);
  for (let i = 0; i < size; i += 1) {
    out[i] = (id * 31 + i * 17) & 0xff;
  }
  return out;
};

it.effect(
  "model-based store preserves atomicity across concurrent writers, readers, crashes, full disk, damage, and eviction",
  () =>
    Effect.gen(function* () {
      const verdict = yield* checkTape({
        seed: 66302,
        runs: 60,
        gen: (t) => ({
          cowSupported: t.int(0, 1) === 0,
          actions: Arr.makeBy(12, () => ({
            op: t.int(0, 6),
            slot: t.int(0, 3),
            crashAt: 1 + t.int(0, 2),
            crashKind:
              t.int(0, 1) === 0 ? ("CRASH" as const) : ("ENOSPC" as const),
            leasePick: t.int(0, 15),
          })),
        }),
        prop: ({ cowSupported, actions }) =>
          Effect.sync(() => {
            const ctrl = createFakeStoreFs(cowSupported);
            const maxBytes = 64;
            const model = new Map<
              Sha256Digest,
              {
                readonly kind: BuildArtifactKind;
                readonly bytes: Uint8Array;
              }
            >();
            const leases: Array<StoreLease> = [];
            let seq = 0;

            for (let step = 0; step < actions.length; step += 1) {
              const action = actions[step];
              if (action === undefined) continue;
              seq += 1;
              const { op, slot, crashAt, crashKind, leasePick } = action;
              const kind: BuildArtifactKind = slot % 2 === 0 ? "wasm" : "olean";
              const bytes = samplePayload(slot + 1, 16 + (slot % 3) * 8);
              const key = sha256Digest(`artifact-key-${String(slot)}`);

              if (op === 0 || op === 1) {
                const inUse = new Set(Arr.map(leases, (l) => l.key));
                const putRes = putBuildArtifact({
                  fs: ctrl.fs,
                  key,
                  kind,
                  bytes,
                  seq,
                  maxBytes,
                  inUseKeys: inUse,
                });
                if (putRes.status === "refused") {
                  assert.isTrue(
                    putRes.reason === "store-full" ||
                      putRes.reason === "conflict" ||
                      putRes.reason === "damaged-existing"
                  );
                } else {
                  model.set(key, { kind, bytes });
                  for (const evicted of putRes.evictedKeys) {
                    assert.isFalse(
                      inUse.has(evicted),
                      `evicted leased key ${evicted}`
                    );
                    model.delete(evicted);
                  }
                }
              } else if (op === 2) {
                const readRes = readBuildArtifact({
                  fs: ctrl.fs,
                  key,
                  kind,
                  destPath: `out/${String(slot)}.${kind}`,
                  acquireLease: true,
                  allowCow: true,
                });
                if (readRes.status === "hit") {
                  const expected = model.get(key);
                  assert.isDefined(expected);
                  assert.deepStrictEqual(readRes.bytes, expected.bytes);
                  const copied = ctrl.externalFiles.get(
                    `out/${String(slot)}.${kind}`
                  );
                  assert.isDefined(copied);
                  const firstByte = copied[0];
                  if (firstByte !== undefined) copied[0] = firstByte ^ 0xff;
                  if (readRes.lease !== undefined) leases.push(readRes.lease);
                }
              } else if (op === 3) {
                const beforeCount = ctrl.writeCount;
                ctrl.failOnOp = {
                  kind: crashKind,
                  atWriteCount: beforeCount + crashAt,
                };
                const crashKey = sha256Digest(`crash-key-${String(step)}`);
                const crashRes = putBuildArtifact({
                  fs: ctrl.fs,
                  key: crashKey,
                  kind,
                  bytes,
                  seq,
                });
                ctrl.failOnOp = undefined;
                assert.strictEqual(crashRes.status, "refused");
                const afterRead = readBuildArtifact({
                  fs: ctrl.fs,
                  key: crashKey,
                  kind,
                });
                assert.strictEqual(afterRead.status, "miss");
                if (afterRead.status === "miss") {
                  assert.strictEqual(afterRead.issue, "missing");
                }
              } else if (op === 4) {
                if (leases.length > 0) {
                  const idx = leasePick % leases.length;
                  const lease = leases.splice(idx, 1)[0];
                  if (lease !== undefined) {
                    releaseBuildLease({ fs: ctrl.fs, lease });
                  }
                }
              } else if (op === 5) {
                const inUse = new Set(Arr.map(leases, (l) => l.key));
                const ev = evictBuildStore({
                  fs: ctrl.fs,
                  maxBytes: 32,
                  inUseKeys: inUse,
                });
                for (const evicted of ev.evictedKeys) {
                  assert.isFalse(inUse.has(evicted));
                  model.delete(evicted);
                }
              } else {
                const altBytes = samplePayload(slot + 99, bytes.byteLength);
                const conflictRes = putBuildArtifact({
                  fs: ctrl.fs,
                  key,
                  kind,
                  bytes: altBytes,
                  seq,
                });
                const existing = model.get(key);
                if (existing !== undefined) {
                  const same =
                    sha256Digest(existing.bytes) === sha256Digest(altBytes);
                  if (same) {
                    assert.strictEqual(conflictRes.status, "already-present");
                  } else {
                    assert.strictEqual(conflictRes.status, "refused");
                    if (conflictRes.status === "refused") {
                      assert.strictEqual(conflictRes.reason, "conflict");
                    }
                  }
                } else if (conflictRes.status === "stored") {
                  model.set(key, { kind, bytes: altBytes });
                }
              }
            }

            for (const [key, expected] of model) {
              const r = readBuildArtifact({
                fs: ctrl.fs,
                key,
                kind: expected.kind,
              });
              assert.strictEqual(r.status, "hit", `lost entry ${key}`);
              if (r.status === "hit") {
                assert.deepStrictEqual(r.bytes, expected.bytes);
              }
            }
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", encodeUnknownJson(verdict));
    })
);

it.effect(
  "reports every kind of corruption, partial entry, foreign file, hard link, writable mode, and symlink as a miss",
  () =>
    Effect.gen(function* () {
      const modes = [
        "bit-flip",
        "truncate",
        "corrupt-meta-json",
        "wrong-key-meta",
        "wrong-kind-meta",
        "traversal-artifact-file",
        "extra-foreign-file",
        "missing-meta",
        "missing-artifact",
        "writable-artifact",
        "hardlink-artifact",
        "symlink-artifact",
        "symlink-dir",
        "escape-realpath",
      ] as const;
      const verdict = yield* exhaustive({
        axes: { tamper: modes },
        prop: ({ tamper }) =>
          Effect.sync(() => {
            const ctrl = createFakeStoreFs(false);
            const key = sha256Digest("tamper-test-key");
            const payload = samplePayload(7, 24);
            const stored = putBuildArtifact({
              fs: ctrl.fs,
              key,
              kind: "wasm",
              bytes: payload,
              seq: 1,
            });
            assert.strictEqual(stored.status, "stored");
            const dirRes = entryRelativeDir(key);
            assert.isTrue(Result.isSuccess(dirRes));
            if (Result.isFailure(dirRes)) return;
            const dirRel = dirRes.success;
            const artRel = `${dirRel}/artifact.wasm`;
            const metaRel = `${dirRel}/meta.json`;
            const artNode = ctrl.nodes.get(artRel);
            const metaNode = ctrl.nodes.get(metaRel);
            const dirNode = ctrl.nodes.get(dirRel);
            assert.isDefined(artNode);
            assert.isDefined(metaNode);
            assert.isDefined(dirNode);

            if (tamper === "bit-flip") {
              const firstByte = artNode.bytes[0];
              if (firstByte !== undefined) artNode.bytes[0] = firstByte ^ 0x01;
            } else if (tamper === "truncate") {
              artNode.bytes = artNode.bytes.slice(0, 4);
            } else if (tamper === "corrupt-meta-json") {
              metaNode.bytes = new TextEncoder().encode("{bad");
            } else if (tamper === "wrong-key-meta") {
              const other = sha256Digest("other-key");
              const m = decodeMetaJson(
                new TextDecoder().decode(metaNode.bytes)
              );
              metaNode.bytes = new TextEncoder().encode(
                encodeMetaJson({ ...m, key: other })
              );
            } else if (tamper === "wrong-kind-meta") {
              const m = decodeMetaJson(
                new TextDecoder().decode(metaNode.bytes)
              );
              metaNode.bytes = new TextEncoder().encode(
                encodeMetaJson({ ...m, kind: "olean" })
              );
            } else if (tamper === "traversal-artifact-file") {
              const m = decodeMetaJson(
                new TextDecoder().decode(metaNode.bytes)
              );
              metaNode.bytes = new TextEncoder().encode(
                encodeMetaJson({ ...m, artifactFile: "../escape.wasm" })
              );
            } else if (tamper === "extra-foreign-file") {
              ctrl.nodes.set(`${dirRel}/extra.bin`, {
                kind: "file",
                bytes: new Uint8Array([1]),
                mode: 0o444,
                nlink: 1,
                ino: 999,
              });
            } else if (tamper === "missing-meta") {
              ctrl.nodes.delete(metaRel);
            } else if (tamper === "missing-artifact") {
              ctrl.nodes.delete(artRel);
            } else if (tamper === "writable-artifact") {
              artNode.mode = 0o644;
            } else if (tamper === "hardlink-artifact") {
              artNode.nlink = 2;
            } else if (tamper === "symlink-artifact") {
              artNode.kind = "symlink";
              artNode.target = "/outside/a.wasm";
            } else if (tamper === "symlink-dir") {
              dirNode.kind = "symlink";
              dirNode.target = "/outside/dir";
            } else {
              dirNode.target = "/outside/dir";
              ctrl.realpathOverride = (p) =>
                p === dirRel ? "/outside/dir" : undefined;
            }

            const readRes = readBuildArtifact({
              fs: ctrl.fs,
              key,
              kind: "wasm",
            });
            assert.strictEqual(readRes.status, "miss", tamper);
            if (tamper === "truncate" && readRes.status === "miss") {
              assert.isTrue(
                Str.includes("size mismatch")(readRes.message),
                readRes.message
              );
            }
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", encodeUnknownJson(verdict));
    })
);

it.effect(
  "rejects every key or relative path that could leave the store and guarantees CoW vs copy parity",
  () =>
    Effect.gen(function* () {
      const badKeys = [
        "",
        "../etc/passwd",
        "sha256:../etc/passwd",
        `sha256:${Str.repeat(64)("A")}`,
        `sha256:${Str.repeat(63)("0")}`,
        `sha256:${Str.repeat(64)("0")}/x`,
        `sha256:${Str.repeat(64)("0")}\0`,
        `md5:${Str.repeat(32)("0")}`,
      ] as const;
      const keyVerdict = yield* exhaustive({
        axes: { badKey: badKeys },
        prop: ({ badKey }) =>
          Effect.sync(() => {
            assert.isTrue(Result.isFailure(validateStoreKey(badKey)), badKey);
          }),
      });
      assert.strictEqual(
        keyVerdict._tag,
        "Passed",
        encodeUnknownJson(keyVerdict)
      );

      const badPaths = [
        "../x",
        "a/../../x",
        "/etc/passwd",
        "a\\b",
        "a\0b",
        "C:/x",
        "a//b",
        "a/./b",
      ] as const;
      const pathVerdict = yield* exhaustive({
        axes: { badPath: badPaths },
        prop: ({ badPath }) =>
          Effect.sync(() => {
            assert.isTrue(
              Result.isFailure(
                resolveConfinedStorePath({
                  storeRoot: "/tmp/store",
                  relPath: badPath,
                })
              ),
              badPath
            );
          }),
      });
      assert.strictEqual(
        pathVerdict._tag,
        "Passed",
        encodeUnknownJson(pathVerdict)
      );

      const cow = createFakeStoreFs(true);
      const plain = createFakeStoreFs(false);
      const key = sha256Digest("cow-parity-key");
      const bytes = samplePayload(12, 32);
      putBuildArtifact({ fs: cow.fs, key, kind: "olean", bytes, seq: 1 });
      putBuildArtifact({ fs: plain.fs, key, kind: "olean", bytes, seq: 1 });
      const cowRead = readBuildArtifact({
        fs: cow.fs,
        key,
        kind: "olean",
        destPath: "work/out.olean",
        allowCow: true,
      });
      const plainRead = readBuildArtifact({
        fs: plain.fs,
        key,
        kind: "olean",
        destPath: "work/out.olean",
        allowCow: true,
      });
      assert.strictEqual(cowRead.status, "hit");
      assert.strictEqual(plainRead.status, "hit");
      if (cowRead.status === "hit" && plainRead.status === "hit") {
        assert.strictEqual(cowRead.copyMode, "cow");
        assert.strictEqual(plainRead.copyMode, "copy");
        assert.deepStrictEqual(cowRead.bytes, plainRead.bytes);
      }
    })
);

it.effect(
  "enforces real POSIX read-only files, no links, lease-protected eviction, and tamper detection on disk",
  () =>
    Effect.sync(() => {
      const storeRoot = mkdtempSync(path.join(os.tmpdir(), "proofseam-store-"));
      const workDir = mkdtempSync(path.join(os.tmpdir(), "proofseam-work-"));
      try {
        const fsRes = createNodeStoreFs({ storeRoot, writerPrefix: "t1" });
        assert.isTrue(Result.isSuccess(fsRes));
        if (Result.isFailure(fsRes)) return;
        const fs = fsRes.success;

        const srcWasm = path.join(workDir, "mod.wasm");
        const srcLink = path.join(workDir, "link.wasm");
        const outWasm = path.join(workDir, "out.wasm");
        const hardAlias = path.join(workDir, "alias.wasm");
        const bytes = new Uint8Array([
          0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00,
        ]);
        writeFileSync(srcWasm, bytes);
        symlinkSync(srcWasm, srcLink);

        const key = sha256Digest("real-disk-wasm-key");
        const linkRefused = putBuildArtifactFromFile({
          fs,
          key,
          kind: "wasm",
          sourcePath: srcLink,
          seq: 1,
        });
        assert.strictEqual(linkRefused.status, "refused");
        if (linkRefused.status === "refused") {
          assert.strictEqual(linkRefused.reason, "symlink-refused");
        }

        const stored = putBuildArtifactFromFile({
          fs,
          key,
          kind: "wasm",
          sourcePath: srcWasm,
          seq: 1,
        });
        assert.strictEqual(stored.status, "stored");

        const entryDir = entryRelativeDir(key);
        assert.isTrue(Result.isSuccess(entryDir));
        if (Result.isFailure(entryDir)) return;
        const artAbs = path.join(storeRoot, entryDir.success, "artifact.wasm");
        const st = statStorePath(artAbs);
        assert.isDefined(st);
        assert.strictEqual(st.mode & 0o222, 0);
        assert.strictEqual(st.nlink, 1);

        const readIntoStore = readBuildArtifact({
          fs,
          key,
          kind: "wasm",
          destPath: path.join(storeRoot, "inside.wasm"),
        });
        assert.strictEqual(readIntoStore.status, "miss");

        const leaseRes = acquireBuildLease({ fs, key });
        assert.isTrue(Result.isSuccess(leaseRes));
        if (Result.isFailure(leaseRes)) return;
        const readOut = readBuildArtifact({
          fs,
          key,
          kind: "wasm",
          destPath: outWasm,
        });
        assert.strictEqual(readOut.status, "hit");
        const outStat = statStorePath(outWasm);
        assert.isDefined(outStat);
        assert.notStrictEqual(outStat.ino, st.ino);
        writeFileSync(outWasm, new Uint8Array([9, 9, 9]));
        assert.deepStrictEqual(new Uint8Array(readFileSync(artAbs)), bytes);

        const blocked = evictBuildStore({ fs, maxBytes: 0 });
        assert.strictEqual(blocked.evictedKeys.length, 0);
        assert.isFalse(blocked.fits);

        linkSync(artAbs, hardAlias);
        const hardMiss = readBuildArtifact({ fs, key, kind: "wasm" });
        assert.strictEqual(hardMiss.status, "miss");
        if (hardMiss.status === "miss") {
          assert.strictEqual(hardMiss.issue, "damaged-entry");
        }
        rmSync(hardAlias, { force: true });

        chmodSync(artAbs, 0o644);
        const writableMiss = readBuildArtifact({ fs, key, kind: "wasm" });
        assert.strictEqual(writableMiss.status, "miss");
        if (writableMiss.status === "miss") {
          assert.strictEqual(writableMiss.issue, "damaged-entry");
        }
        chmodSync(artAbs, 0o444);

        releaseBuildLease({ fs, lease: leaseRes.success });
        const evicted = evictBuildStore({ fs, maxBytes: 0 });
        assert.deepStrictEqual(evicted.evictedKeys, [key]);
        assert.isTrue(evicted.fits);
      } finally {
        rmSync(storeRoot, { recursive: true, force: true });
        rmSync(workDir, { recursive: true, force: true });
      }
    })
);

it.effect(
  "handles concurrent writer races on rename without exposing partial entries",
  () =>
    Effect.gen(function* () {
      const modes = ["same-bytes", "different-bytes"] as const;
      const verdict = yield* exhaustive({
        axes: { mode: modes },
        prop: ({ mode }) =>
          Effect.sync(() => {
            const ctrl = createFakeStoreFs(false);
            const key = sha256Digest("race-key");
            const payloadA = samplePayload(1, 20);
            const payloadB =
              mode === "same-bytes" ? payloadA : samplePayload(2, 20);
            const origRename = ctrl.fs.rename;
            let raceInjected = false;
            const racedFs: StoreFs = {
              ...ctrl.fs,
              rename: (fromRel, toRel) => {
                if (!raceInjected) {
                  raceInjected = true;
                  const midRead = readBuildArtifact({
                    fs: ctrl.fs,
                    key,
                    kind: "wasm",
                  });
                  assert.strictEqual(midRead.status, "miss");
                  if (midRead.status === "miss") {
                    assert.strictEqual(midRead.issue, "missing");
                  }
                  const winRes = putBuildArtifact({
                    fs: { ...ctrl.fs, rename: origRename },
                    key,
                    kind: "wasm",
                    bytes: payloadA,
                    seq: 1,
                  });
                  assert.strictEqual(winRes.status, "stored");
                }
                origRename(fromRel, toRel);
              },
            };
            const loserRes = putBuildArtifact({
              fs: racedFs,
              key,
              kind: "wasm",
              bytes: payloadB,
              seq: 2,
            });
            if (mode === "same-bytes") {
              assert.strictEqual(loserRes.status, "already-present");
            } else {
              assert.strictEqual(loserRes.status, "refused");
              if (loserRes.status === "refused") {
                assert.strictEqual(loserRes.reason, "conflict");
              }
            }
            const finalRead = readBuildArtifact({
              fs: ctrl.fs,
              key,
              kind: "wasm",
            });
            assert.strictEqual(finalRead.status, "hit");
            if (finalRead.status === "hit") {
              assert.deepStrictEqual(finalRead.bytes, payloadA);
            }
            const staging = ctrl.fs.readdir("staging");
            assert.strictEqual(staging.length, 0);
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", encodeUnknownJson(verdict));
    })
);
