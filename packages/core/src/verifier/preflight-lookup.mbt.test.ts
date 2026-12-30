import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";

import * as NodeServices from "@effect/platform-node/NodeServices";
import { assert, describe, it } from "@effect/vitest";
import * as Clock from "effect/Clock";
import * as Effect from "effect/Effect";
import * as Exit from "effect/Exit";
import * as CPS from "effect/process/ChildProcessSpawner";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import { sanitizedEnv } from "../realize/proc.ts";
import { appendFallbackToolPath, fallbackToolDirs } from "../staged-exec.ts";
import {
  BWRAP_APPARMOR_PROFILE,
  classifyBwrapPreflightFailure,
  formatSandboxPreflightFailure,
  resolveBins,
  resolveSb,
} from "./sandbox.ts";

const withTempDir = <A>(fn: (dir: string) => Promise<A> | A): Promise<A> => {
  const dir = fs.realpathSync(fs.mkdtempSync(path.join(os.tmpdir(), "ps-pf-")));
  const cleanup = () => {
    fs.rmSync(dir, { recursive: true, force: true });
  };
  return Promise.resolve()
    .then(() => fn(dir))
    .finally(cleanup);
};

const writeExec = (file: string, body: string): string => {
  fs.mkdirSync(path.dirname(file), { recursive: true });
  fs.writeFileSync(file, body, { mode: 0o755 });
  return file;
};

const LIVE_CLOCK = Clock.Clock.defaultValue();

describe("sandbox preflight and fallback tool lookup", () => {
  it("classifies missing bwrap, userns blocked, AppArmor profile, timeout, and other failures using fake executables", async () => {
    await withTempDir(async (dir) => {
      const runWith = (
        sandboxCommand: string,
        appArmorRestricted: () => boolean
      ) =>
        Effect.runPromise(
          Effect.gen(function* () {
            const s = yield* CPS.ChildProcessSpawner;
            const started = LIVE_CLOCK.currentTimeNanosUnsafe();
            const ex = yield* Effect.exit(
              resolveSb({
                s,
                c: {
                  projectDir: dir,
                  workspaceDir: dir,
                  sandboxMode: "strict",
                  sandboxCommand,
                },
                appArmorRestricted,
              })
            );
            return {
              ex,
              elapsedMs: Number(
                (LIVE_CLOCK.currentTimeNanosUnsafe() - started) / 1_000_000n
              ),
            };
          }).pipe(Effect.provide(NodeServices.layer))
        );

      const missing = await runWith(
        path.join(dir, "missing-bwrap"),
        () => false
      );
      assert.isTrue(Exit.isFailure(missing.ex));
      if (Exit.isFailure(missing.ex)) {
        const msg = String(missing.ex.cause);
        assert.include(msg, "bwrap missing");
        assert.notInclude(msg, BWRAP_APPARMOR_PROFILE);
      }

      const okBin = writeExec(
        path.join(dir, "bwrap-ok"),
        "#!/bin/sh\nexit 0\n"
      );
      const ok = await runWith(okBin, () => false);
      assert.isTrue(Exit.isSuccess(ok.ex));
      assert.isBelow(ok.elapsedMs, 1000);
      if (Exit.isSuccess(ok.ex)) {
        assert.strictEqual(ok.ex.value[0], true);
        assert.strictEqual(ok.ex.value[1], okBin);
      }

      const usernsBin = writeExec(
        path.join(dir, "bwrap-userns"),
        "#!/bin/sh\necho 'bwrap: creating new namespace failed: Operation not permitted' >&2\nexit 1\n"
      );
      const blockedNoAa = await runWith(usernsBin, () => false);
      assert.isTrue(Exit.isFailure(blockedNoAa.ex));
      if (Exit.isFailure(blockedNoAa.ex)) {
        const msg = String(blockedNoAa.ex.cause);
        assert.include(msg, "user namespaces are blocked");
        assert.notInclude(msg, BWRAP_APPARMOR_PROFILE);
      }

      const blockedAa = await runWith(usernsBin, () => true);
      assert.isTrue(Exit.isFailure(blockedAa.ex));
      if (Exit.isFailure(blockedAa.ex)) {
        const msg = String(blockedAa.ex.cause);
        assert.include(msg, "AppArmor");
        assert.include(msg, "/usr/bin/bwrap");
        assert.include(msg, BWRAP_APPARMOR_PROFILE);
      }

      const explicitAaBin = writeExec(
        path.join(dir, "bwrap-aa"),
        "#!/bin/sh\necho 'apparmor denied unprivileged user namespace' >&2\nexit 1\n"
      );
      const explicitAa = await runWith(explicitAaBin, () => false);
      assert.isTrue(Exit.isFailure(explicitAa.ex));
      if (Exit.isFailure(explicitAa.ex)) {
        const msg = String(explicitAa.ex.cause);
        assert.include(msg, "AppArmor");
        assert.include(msg, "/usr/bin/bwrap");
        assert.include(msg, "userns,");
      }

      const slowBin = writeExec(
        path.join(dir, "bwrap-slow"),
        "#!/bin/sh\nsleep 2\nexit 0\n"
      );
      const timedOut = await runWith(slowBin, () => false);
      assert.isTrue(Exit.isFailure(timedOut.ex));
      assert.isBelow(timedOut.elapsedMs, 1900);
      if (Exit.isFailure(timedOut.ex)) {
        const msg = String(timedOut.ex.cause);
        assert.include(msg, "timed out");
      }

      const otherBin = writeExec(
        path.join(dir, "bwrap-other"),
        "#!/bin/sh\necho 'bwrap: unknown flag --bogus' >&2\nexit 1\n"
      );
      const other = await runWith(otherBin, () => true);
      assert.isTrue(Exit.isFailure(other.ex));
      if (Exit.isFailure(other.ex)) {
        const msg = String(other.ex.cause);
        assert.include(msg, "OS sandbox preflight failed (strict)");
        assert.notInclude(msg, BWRAP_APPARMOR_PROFILE);
      }

      assert.strictEqual(
        classifyBwrapPreflightFailure({
          detail: "setting up uid map: Permission denied",
          appArmorRestricted: true,
        }),
        "userns-apparmor"
      );
      assert.strictEqual(
        classifyBwrapPreflightFailure({
          detail: "setting up uid map: Permission denied",
          appArmorRestricted: false,
        }),
        "userns-blocked"
      );
      assert.include(
        formatSandboxPreflightFailure({
          kind: "userns-apparmor",
          command: "/usr/bin/bwrap",
          detail: "Permission denied",
        }),
        "/etc/apparmor.d/bwrap"
      );
    });
  });

  it("searches existing PATH before absolute HOME fallback tool dirs and ignores missing, empty, or relative HOME", async () => {
    await withTempDir((dir) => {
      const pathDir = path.join(dir, "path-bin");
      const homeDir = path.join(dir, "home");
      const emptyElan = path.join(dir, "empty-elan");
      const cargoBin = path.join(homeDir, ".cargo", "bin");
      const elanBin = path.join(homeDir, ".elan", "bin");
      fs.mkdirSync(pathDir, { recursive: true });
      fs.mkdirSync(emptyElan, { recursive: true });

      const fbLean = writeExec(
        path.join(elanBin, "lean"),
        "#!/bin/sh\nexit 0\n"
      );
      const fbChk = writeExec(
        path.join(elanBin, "leanchecker"),
        "#!/bin/sh\nexit 0\n"
      );
      writeExec(path.join(cargoBin, "cargo"), "#!/bin/sh\nexit 0\n");

      const [foundLean, foundChk] = resolveBins({
        c: {},
        eh: emptyElan,
        ep: pathDir,
        home: homeDir,
      });
      assert.strictEqual(foundLean, fbLean);
      assert.strictEqual(foundChk, fbChk);

      const pathLean = writeExec(
        path.join(pathDir, "lean"),
        "#!/bin/sh\nexit 0\n"
      );
      const [prefLean, prefChk] = resolveBins({
        c: {},
        eh: emptyElan,
        ep: pathDir,
        home: homeDir,
      });
      assert.strictEqual(prefLean, pathLean);
      assert.strictEqual(prefChk, fbChk);

      const badHomes: ReadonlyArray<string | undefined> = [
        undefined,
        "",
        "relative/home",
        "./home",
        path.join(dir, "bad\nhome"),
      ];
      for (const badHome of badHomes) {
        assert.deepStrictEqual(fallbackToolDirs(badHome), []);
        const resolved = appendFallbackToolPath({
          pathEnv: pathDir,
          home: badHome,
        });
        assert.strictEqual(resolved, pathDir);
      }

      const valid = appendFallbackToolPath({ pathEnv: pathDir, home: homeDir });
      const parts = Str.split(path.delimiter)(valid);
      assert.deepStrictEqual(parts, [pathDir, cargoBin, elanBin]);

      const nonExecHome = path.join(dir, "nonexec-home");
      const badLean = path.join(nonExecHome, ".elan", "bin", "lean");
      const badChk = path.join(nonExecHome, ".elan", "bin", "leanchecker");
      fs.mkdirSync(path.dirname(badLean), { recursive: true });
      fs.writeFileSync(badLean, "not exec", { mode: 0o644 });
      fs.writeFileSync(badChk, "not exec", { mode: 0o644 });
      const thrown = Result.try(() =>
        resolveBins({
          c: {},
          eh: emptyElan,
          ep: "",
          home: nonExecHome,
        })
      );
      assert.isTrue(Result.isFailure(thrown));

      const origHome = process.env["HOME"];
      const origPath = process.env["PATH"];
      try {
        process.env["HOME"] = homeDir;
        process.env["PATH"] = pathDir;
        const env = sanitizedEnv();
        assert.strictEqual(env["PATH"], pathDir);
        assert.notInclude(env["PATH"] ?? "", cargoBin);
        assert.notInclude(env["PATH"] ?? "", elanBin);
      } finally {
        if (origHome === undefined) delete process.env["HOME"];
        else process.env["HOME"] = origHome;
        if (origPath === undefined) delete process.env["PATH"];
        else process.env["PATH"] = origPath;
      }
    });
  });
});
