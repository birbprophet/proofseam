import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";

import * as NodeServices from "@effect/platform-node/NodeServices";
import { assert, describe, it } from "@effect/vitest";
import * as A from "effect/Array";
import * as Clock from "effect/Clock";
import * as Effect from "effect/Effect";
import * as Exit from "effect/Exit";
import * as Logger from "effect/Logger";
import * as CPS from "effect/process/ChildProcessSpawner";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import { sanitizedEnv } from "../realize/proc.ts";
import { resolveExecutable } from "../realize/rust-guard.ts";
import {
  BWRAP_APPARMOR_PROFILE,
  classifyBwrapPreflightFailure,
  formatSandboxPreflightFailure,
} from "../sandbox-diagnostics.ts";
import { toolDirs } from "../tool-path.ts";
import { resolveBins, resolveSb } from "./sandbox.ts";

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
      const warnings: Array<string> = [];
      const capture = Logger.layer([
        Logger.make(({ message }) => {
          warnings.push(String(message));
        }),
      ]);
      const runWith = (sandboxCommand: string) =>
        Effect.runPromise(
          Effect.gen(function* () {
            const s = yield* CPS.ChildProcessSpawner;
            const started = LIVE_CLOCK.monotonicTimeNanosUnsafe();
            const ex = yield* Effect.exit(
              resolveSb({
                s,
                c: {
                  projectDir: dir,
                  workspaceDir: dir,
                  sandboxMode: "strict",
                  sandboxCommand,
                },
              })
            );
            return {
              ex,
              elapsedMs: Number(
                (LIVE_CLOCK.monotonicTimeNanosUnsafe() - started) / 1_000_000n
              ),
            };
          }).pipe(Effect.provide([NodeServices.layer, capture]))
        );

      const missing = await runWith(path.join(dir, "missing-bwrap"));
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
      const ok = await runWith(okBin);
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
      const blockedNoAa = await runWith(usernsBin);
      assert.isTrue(Exit.isFailure(blockedNoAa.ex));
      if (Exit.isFailure(blockedNoAa.ex)) {
        const msg = String(blockedNoAa.ex.cause);
        assert.match(
          msg,
          /user namespaces are possibly blocked|possible AppArmor/u
        );
        assert.notInclude(msg, "/etc/apparmor.d");
      }

      const explicitAaBin = writeExec(
        path.join(dir, "bwrap-aa"),
        "#!/bin/sh\necho 'apparmor denied unprivileged user namespace' >&2\nexit 1\n"
      );
      const explicitAa = await runWith(explicitAaBin);
      assert.isTrue(Exit.isFailure(explicitAa.ex));
      if (Exit.isFailure(explicitAa.ex)) {
        const msg = String(explicitAa.ex.cause);
        assert.include(msg, "possible AppArmor");
        assert.notInclude(msg, "/etc/apparmor.d");
      }
      warnings.length = 0;
      const slow = await runWith(
        writeExec(path.join(dir, "slow"), "#!/bin/sh\nexec /bin/sleep 0.95\n")
      );
      assert.isTrue(Exit.isSuccess(slow.ex));
      assert.isAtLeast(slow.elapsedMs, 900);
      assert.isTrue(
        A.some(warnings, Str.includes("OS sandbox preflight still waiting"))
      );
      const timedOut = await runWith(
        writeExec(path.join(dir, "timeout"), "#!/bin/sh\nexec /bin/sleep 7\n")
      );
      assert.isTrue(Exit.isFailure(timedOut.ex));
      assert.isAtLeast(timedOut.elapsedMs, 4900);
      if (Exit.isFailure(timedOut.ex))
        assert.include(
          String(timedOut.ex.cause),
          "OS sandbox preflight timed out:"
        );

      const otherBin = writeExec(
        path.join(dir, "bwrap-other"),
        "#!/bin/sh\necho 'bwrap: unknown flag --bogus' >&2\nexit 1\n"
      );
      const other = await runWith(otherBin);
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
      for (const appArmorRestricted of [false, true])
        assert.strictEqual(
          classifyBwrapPreflightFailure({
            detail: "AppArmor denied access",
            appArmorRestricted,
          }),
          "userns-apparmor"
        );
      const advice = formatSandboxPreflightFailure({
        kind: "userns-apparmor",
        command: "/usr/bin/bwrap",
        detail: "Permission denied",
      });
      assert.include(advice, "exception at /etc/apparmor.d/bwrap and reload");
      assert.include(
        advice,
        "(sudo apparmor_parser -r /etc/apparmor.d/bwrap):"
      );
      assert.deepStrictEqual(Str.split("\n")(advice).slice(2), [
        "abi <abi/4.0>,",
        "include <tunables/global>",
        "",
        "profile bwrap /usr/bin/bwrap flags=(unconfined) {",
        "  userns,",
        "  include if exists <local/bwrap>",
        "}",
      ]);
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

      const original = process.env;
      try {
        process.env = {
          ...original,
          HOME: homeDir,
          PATH: pathDir,
          ELAN_HOME: path.join(dir, "elan"),
          CARGO_HOME: path.join(dir, "cargo"),
        };
        const [foundLean, foundChk] = resolveBins({
          c: {},
          eh: emptyElan,
          ep: pathDir,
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
        });
        assert.strictEqual(prefLean, pathLean);
        assert.strictEqual(prefChk, fbChk);

        const badHomes: ReadonlyArray<string | undefined> = [
          undefined,
          "",
          "relative/home",
          "./home",
          path.join(dir, "bad\nhome"),
          path.join(dir, `bad${path.delimiter}home`),
        ];
        for (const badHome of badHomes)
          assert.deepStrictEqual(toolDirs({ PATH: pathDir, HOME: badHome }), [
            pathDir,
          ]);
        const customCargo = path.join(dir, "cargo", "bin");
        const customElan = path.join(dir, "elan", "bin");
        assert.deepStrictEqual(toolDirs(process.env), [
          pathDir,
          customCargo,
          customElan,
          cargoBin,
          elanBin,
        ]);
        for (const [root, name] of [
          [customCargo, "cargo"],
          [customElan, "lake"],
        ] as const) {
          fs.mkdirSync(root, { recursive: true });
          const binary = path.join(root, name);
          fs.copyFileSync("/usr/bin/true", binary);
          assert.strictEqual(resolveExecutable(name), binary);
          fs.copyFileSync("/usr/bin/true", path.join(pathDir, name));
          assert.strictEqual(resolveExecutable(name), binary);
        }
        assert.strictEqual(
          sanitizedEnv()["PATH"],
          A.join([customElan, customCargo, pathDir], path.delimiter)
        );
        const nonExecHome = path.join(dir, "nonexec-home");
        const badLean = path.join(nonExecHome, ".elan", "bin", "lean");
        const badChk = path.join(nonExecHome, ".elan", "bin", "leanchecker");
        fs.mkdirSync(path.dirname(badLean), { recursive: true });
        fs.writeFileSync(badLean, "not exec", { mode: 0o644 });
        fs.writeFileSync(badChk, "not exec", { mode: 0o644 });
        process.env["HOME"] = nonExecHome;
        const thrown = Result.try(() =>
          resolveBins({
            c: {},
            eh: emptyElan,
            ep: "",
          })
        );
        assert.isTrue(Result.isFailure(thrown));
      } finally {
        process.env = original;
      }
    });
  });
});
