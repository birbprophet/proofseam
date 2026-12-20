import fs from "node:fs";
import fsPromises from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";

import { afterEach, describe, expect, it, vi } from "@effect/vitest";
import {
  auditRustCrate,
  stageEphemeralFiles,
  writeStagedFile,
} from "@proofseam/realize";
import * as A from "effect/Array";
import * as Effect from "effect/Effect";

const tempDirs: Array<string> = [];

const makeTempDir = (prefix: string) => {
  const dir = fs.mkdtempSync(join(tmpdir(), prefix));
  tempDirs.push(dir);
  return dir;
};

const spyFsyncSync = () => vi.spyOn(fs, "fsyncSync");

afterEach(() => {
  vi.restoreAllMocks();
  for (const dir of tempDirs.splice(0)) {
    fs.rmSync(dir, { recursive: true, force: true });
  }
});

describe("ephemeral staging helper", () => {
  it.live("deduplicates parent mkdir calls and avoids fsyncSync", () =>
    Effect.gen(function* () {
      const fsyncSpy = spyFsyncSync();
      const mkdirSpy = vi.spyOn(fsPromises, "mkdir");
      const root = makeTempDir("ps-ephemeral-stage-");
      const files = A.flatten([
        A.makeBy(8, (i) => ({
          path: join(root, "src", "alpha", `mod_${String(i)}.rs`),
          data: `pub fn a_${String(i)}(x: u64) -> u64 { x.wrapping_add(${String(i)}) }\n`,
        })),
        A.makeBy(8, (i) => ({
          path: join(root, "src", "beta", `mod_${String(i)}.rs`),
          data: `pub fn b_${String(i)}(x: u64) -> u64 { x.wrapping_add(${String(i)}) }\n`,
        })),
        A.makeBy(8, (i) => ({
          path: join(root, "lean", `Spec_${String(i)}.lean`),
          data: `def s_${String(i)} (x : Nat) : Nat := x + ${String(i)}\n`,
        })),
      ]);

      const ok = yield* stageEphemeralFiles({ files, concurrency: 8 });
      expect(ok).toBe(true);
      expect(fsyncSpy).not.toHaveBeenCalled();
      expect(mkdirSpy).toHaveBeenCalledTimes(3);

      for (const f of files) {
        expect(fs.readFileSync(f.path, "utf8")).toBe(f.data);
      }
    })
  );

  it.live(
    "handles empty batches and single-file writes without fsyncSync",
    () =>
      Effect.gen(function* () {
        const fsyncSpy = spyFsyncSync();
        const mkdirSpy = vi.spyOn(fsPromises, "mkdir");

        const emptyOk = yield* stageEphemeralFiles({ files: [] });
        expect(emptyOk).toBe(true);
        expect(mkdirSpy).not.toHaveBeenCalled();

        const root = makeTempDir("ps-ephemeral-single-");
        const textPath = join(root, "nested", "a.txt");
        const binPath = join(root, "nested", "b.bin");
        const bytes = new Uint8Array([1, 2, 3, 4]);

        expect(yield* writeStagedFile({ path: textPath, data: "hello" })).toBe(
          true
        );
        expect(yield* writeStagedFile({ path: binPath, data: bytes })).toBe(
          true
        );
        expect(fs.readFileSync(textPath, "utf8")).toBe("hello");
        expect(Array.from(fs.readFileSync(binPath))).toStrictEqual([
          1, 2, 3, 4,
        ]);
        expect(fsyncSpy).not.toHaveBeenCalled();
      })
  );

  it.live("rejects duplicate staged paths before writing anything", () =>
    Effect.gen(function* () {
      const root = makeTempDir("ps-ephemeral-dupe-");
      const target = join(root, "src", "duplicate.rs");
      const mkdirSpy = vi.spyOn(fsPromises, "mkdir");

      const ok = yield* stageEphemeralFiles({
        files: [
          { path: target, data: "pub fn first() {}\n" },
          { path: target, data: "pub fn second() {}\n" },
        ],
      });

      expect(ok).toBe(false);
      expect(mkdirSpy).not.toHaveBeenCalled();
      expect(fs.existsSync(target)).toBe(false);
    })
  );

  it.live("refuses to overwrite an existing staged target", () =>
    Effect.gen(function* () {
      const root = makeTempDir("ps-ephemeral-existing-");
      const target = join(root, "src", "existing.rs");
      fs.mkdirSync(join(root, "src"), { recursive: true });
      fs.writeFileSync(target, "pub fn original() {}\n", "utf8");

      const singleOk = yield* writeStagedFile({
        path: target,
        data: "pub fn replacement() {}\n",
      });
      const batchOk = yield* stageEphemeralFiles({
        files: [{ path: target, data: "pub fn replacement() {}\n" }],
      });

      expect(singleOk).toBe(false);
      expect(batchOk).toBe(false);
      expect(fs.readFileSync(target, "utf8")).toBe("pub fn original() {}\n");
    })
  );

  it.live("returns false when staging into a blocked path", () =>
    Effect.gen(function* () {
      const fsyncSpy = spyFsyncSync();
      const root = makeTempDir("ps-ephemeral-fail-");
      const blocker = join(root, "not-a-dir");
      fs.writeFileSync(blocker, "file", "utf8");

      const batchOk = yield* stageEphemeralFiles({
        files: [{ path: join(blocker, "child.rs"), data: "pub fn x() {}\n" }],
      });
      const singleOk = yield* writeStagedFile({
        path: join(blocker, "child2.rs"),
        data: "pub fn y() {}\n",
      });

      expect(batchOk).toBe(false);
      expect(singleOk).toBe(false);
      expect(fsyncSpy).not.toHaveBeenCalled();
    })
  );

  it.live(
    "audits a multi-file crate without fsyncSync and preserves deterministic crateSourceHash",
    () =>
      Effect.gen(function* () {
        const root = makeTempDir("ps-audit-nofsync-");
        const moduleCount = 24;
        fs.mkdirSync(join(root, "src", "ops"), { recursive: true });
        fs.writeFileSync(
          join(root, "Cargo.toml"),
          '[package]\nname = "multi_mod"\nedition = "2024"\n',
          "utf8"
        );
        const modDecls = A.join(
          A.makeBy(moduleCount, (i) => `pub mod m_${String(i)};`),
          "\n"
        );
        fs.writeFileSync(
          join(root, "src", "lib.rs"),
          "#![no_std]\n#![forbid(unsafe_code)]\npub mod ops;\n",
          "utf8"
        );
        fs.writeFileSync(
          join(root, "src", "ops", "mod.rs"),
          `${modDecls}\n`,
          "utf8"
        );
        for (let i = 0; i < moduleCount; i += 1) {
          fs.writeFileSync(
            join(root, "src", "ops", `m_${String(i)}.rs`),
            `pub fn step_${String(i)}(x: u64) -> u64 { x.saturating_add(${String(i)}) }\n`,
            "utf8"
          );
        }

        const fsyncSpy = spyFsyncSync();
        const mkdirSpy = vi.spyOn(fsPromises, "mkdir");

        const reportA = yield* auditRustCrate({ cwd: root, crateDir: "." });
        const mkdirCallsAfterFirst = mkdirSpy.mock.calls.length;

        expect(reportA.verdict).toBe("pass");
        expect(reportA.crateName).toBe("multi_mod");
        expect(reportA.fileCount).toBe(moduleCount + 3);
        expect(reportA.crateSourceHash).not.toBeNull();
        expect(reportA.targetFunctions.length).toBe(moduleCount);
        expect(fsyncSpy).not.toHaveBeenCalled();
        expect(mkdirCallsAfterFirst).toBeGreaterThan(0);
        expect(mkdirCallsAfterFirst).toBeLessThan(moduleCount);

        const reportB = yield* auditRustCrate({ cwd: root, crateDir: "." });
        expect(reportB).toStrictEqual(reportA);
        expect(fsyncSpy).not.toHaveBeenCalled();
      })
  );
});
