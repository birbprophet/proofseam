import { spawnSync } from "node:child_process";
import { createHash } from "node:crypto";
import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";

import { assert, it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import { resolveExecutableIdentity } from "@proofseam/core/verifier";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import { exhaustive } from "../exhaustive.fake.ts";
import { resolveBins } from "./sandbox.ts";

const sha256Of = (buf: Buffer | string) =>
  `sha256:${createHash("sha256").update(buf).digest("hex")}`;

const withTempRoot = <A>(fn: (root: string) => A): A => {
  const raw = fs.mkdtempSync(path.join(os.tmpdir(), "exec-id-mbt-"));
  const root = fs.realpathSync(raw);
  const original = process.env;
  try {
    process.env = {
      ...original,
      HOME: root,
      ELAN_HOME: root,
      CARGO_HOME: root,
    };
    return fn(root);
  } finally {
    process.env = original;
    fs.rmSync(root, { recursive: true, force: true });
  }
};

const FAULTS = [
  "regular",
  "symlink",
  "non-exec",
  "directory",
  "missing",
  "dangling-symlink",
  "relative-path",
  "bare-no-search-path",
  "empty",
  "dot",
  "dotdot",
  "nul",
  "newline",
  "large-regular",
] as const;

it.effect(
  "resolves executable identity fail-closed across every fault mode",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: {
          fault: FAULTS,
          withEmptySearchPath: [false, true] as const,
        },
        prop: ({ fault, withEmptySearchPath }) =>
          Effect.sync(() => {
            withTempRoot((root) => {
              const realBin = path.join(root, "real-tool");
              const realBody = "#!/bin/sh\necho real-ok\n";
              fs.writeFileSync(realBin, realBody, { mode: 0o755 });

              const linkBin = path.join(root, "link-tool");
              fs.symlinkSync(realBin, linkBin);

              const nonExec = path.join(root, "non-exec");
              fs.writeFileSync(nonExec, realBody, { mode: 0o644 });

              const dir = path.join(root, "dir-tool");
              fs.mkdirSync(dir);

              const dangling = path.join(root, "dangling");
              fs.symlinkSync(path.join(root, "does-not-exist"), dangling);

              const largeBin = path.join(root, "large-tool");
              const largeBody = Buffer.concat([
                Buffer.from("#!/bin/sh\necho large\nexit 0\n"),
                Buffer.alloc(140_000, 0x23),
              ]);
              fs.writeFileSync(largeBin, largeBody, { mode: 0o755 });

              const searchPath = withEmptySearchPath ? "" : undefined;

              if (fault === "regular") {
                const res = resolveExecutableIdentity({
                  command: realBin,
                  searchPath,
                });
                assert.isTrue(Result.isSuccess(res), fault);
                if (Result.isSuccess(res)) {
                  assert.strictEqual(res.success.path, realBin);
                  assert.strictEqual(res.success.sha256, sha256Of(realBody));
                  assert.isTrue(Object.isFrozen(res.success));
                }
              } else if (fault === "symlink") {
                const res = resolveExecutableIdentity({
                  command: linkBin,
                  searchPath,
                });
                assert.isTrue(Result.isSuccess(res), fault);
                if (Result.isSuccess(res)) {
                  assert.strictEqual(res.success.path, realBin);
                  assert.strictEqual(res.success.sha256, sha256Of(realBody));
                }
              } else if (fault === "large-regular") {
                const res = resolveExecutableIdentity({
                  command: largeBin,
                  searchPath,
                });
                assert.isTrue(Result.isSuccess(res), fault);
                if (Result.isSuccess(res)) {
                  assert.strictEqual(res.success.path, largeBin);
                  assert.strictEqual(res.success.sha256, sha256Of(largeBody));
                }
              } else {
                const faultCommands = {
                  "non-exec": nonExec,
                  directory: dir,
                  missing: path.join(root, "missing"),
                  "dangling-symlink": dangling,
                  "relative-path": "./real-tool",
                  "bare-no-search-path": "sh",
                  empty: "",
                  dot: ".",
                  dotdot: "..",
                  nul: `${realBin}\0`,
                  newline: `${realBin}\n`,
                };
                const res = resolveExecutableIdentity({
                  command: faultCommands[fault],
                  searchPath,
                });
                assert.isTrue(Result.isFailure(res), fault);
              }
            });
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    })
);

it.effect(
  "spawns exact resolved path independent of poisoned PATH and rejects missing resolveBins",
  () =>
    Effect.gen(function* () {
      const verdict = yield* checkTape({
        seed: 0x3ec_1d42,
        runs: 12,
        gen: (t) => ({
          useSymlink: t.int(0, 1) === 1,
          tag: `run-${String(t.int(100, 999))}`,
        }),
        prop: ({ useSymlink, tag }) =>
          Effect.sync(() => {
            withTempRoot((root) => {
              const decoyDir = path.join(root, "decoy");
              const realDir = path.join(root, "real");
              const linkDir = path.join(root, "link");
              fs.mkdirSync(decoyDir);
              fs.mkdirSync(realDir);
              fs.mkdirSync(linkDir);

              const decoyBin = path.join(decoyDir, "tool");
              fs.writeFileSync(decoyBin, "#!/bin/sh\necho POISONED\n", {
                mode: 0o755,
              });

              const realBin = path.join(realDir, "tool");
              const realBody = `#!/bin/sh\necho ${tag}\n`;
              fs.writeFileSync(realBin, realBody, { mode: 0o755 });

              const nonExecFirst = path.join(root, "bad-dir");
              fs.mkdirSync(nonExecFirst);
              fs.writeFileSync(path.join(nonExecFirst, "tool"), "nope\n", {
                mode: 0o644,
              });

              const target = useSymlink ? path.join(linkDir, "tool") : realBin;
              if (useSymlink) fs.symlinkSync(realBin, target);

              const searchPath = Arr.join(
                [
                  "",
                  "relative/dir",
                  nonExecFirst,
                  path.dirname(target),
                  decoyDir,
                ],
                path.delimiter
              );

              const ident = resolveExecutableIdentity({
                command: "tool",
                searchPath,
              });
              assert.isTrue(Result.isSuccess(ident));
              if (Result.isFailure(ident)) return;
              assert.strictEqual(ident.success.path, realBin);
              assert.strictEqual(ident.success.sha256, sha256Of(realBody));

              const proc = spawnSync(ident.success.path, [], {
                encoding: "utf8",
                env: { PATH: decoyDir },
              });
              assert.strictEqual(proc.status, 0);
              assert.strictEqual(Str.trim(proc.stdout), tag);

              assert.throws(() =>
                resolveBins({
                  c: {},
                  eh: path.join(root, "empty-elan"),
                  ep: "",
                })
              );
              assert.throws(() =>
                resolveBins({
                  c: {},
                  eh: path.join(root, "empty-elan"),
                  ep: decoyDir,
                })
              );

              const elanBin = path.join(root, "elan", "bin");
              fs.mkdirSync(elanBin, { recursive: true });
              const realLean = path.join(realDir, "lean");
              const realChk = path.join(realDir, "leanchecker");
              fs.writeFileSync(realLean, "#!/bin/sh\nexit 0\n", {
                mode: 0o755,
              });
              fs.writeFileSync(realChk, "#!/bin/sh\nexit 0\n", {
                mode: 0o755,
              });
              fs.symlinkSync(realLean, path.join(elanBin, "lean"));
              fs.symlinkSync(realChk, path.join(elanBin, "leanchecker"));
              const [leanPath, chkPath] = resolveBins({
                c: {},
                eh: path.join(root, "elan"),
                ep: decoyDir,
              });
              assert.strictEqual(leanPath, realLean);
              assert.strictEqual(chkPath, realChk);
            });
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    })
);
