import { mkdtempSync, readFileSync, rmSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";

import { describe, expect, it } from "@effect/vitest";
import { runProcAsync } from "@proofseam/realize/rust-toolchain";
import * as Effect from "effect/Effect";
import * as Str from "effect/String";

const node = process.execPath;
const cwd = tmpdir();

const isPidAlive = (pid: number): boolean => {
  try {
    process.kill(pid, 0);
    return true;
  } catch {
    return false;
  }
};

const failure = (i: Parameters<typeof runProcAsync>[0]) =>
  Effect.flip(runProcAsync(i));

describe("runProcAsync", () => {
  it.live("maps a synchronous spawn throw to a typed ProcExecError", () =>
    Effect.gen(function* () {
      const error = yield* failure({ cmd: "no\0such", args: [], cwd });
      expect(error._tag).toBe("ProcExecError");
      expect(error.message).toContain("Command failed to spawn");
    })
  );

  it.live("maps a missing executable to a typed ProcExecError", () =>
    Effect.gen(function* () {
      const error = yield* failure({
        cmd: "proofseam-missing-executable-for-proc-test",
        args: [],
        cwd,
      });
      expect(error._tag).toBe("ProcExecError");
      expect(error.message).toContain("ENOENT");
    })
  );

  it.live.skipIf(process.platform === "win32")(
    "fails on stdout overflow and reaps the child",
    () =>
      Effect.gen(function* () {
        const dir = mkdtempSync(join(tmpdir(), "proofseam-proc-"));
        const pidFile = join(dir, "pid");
        try {
          const script = `require("node:fs").writeFileSync(${JSON.stringify(pidFile)},String(process.pid));const b=Buffer.alloc(1<<20,97);const w=()=>{while(process.stdout.write(b));process.stdout.once("drain",w);};w();`;
          const error = yield* failure({
            cmd: node,
            args: ["-e", script],
            cwd,
          });
          expect(error.message).toContain("stdout maxBuffer length exceeded");
          const pid = Number.parseInt(
            Str.trim(readFileSync(pidFile, "utf8")),
            10
          );
          expect(pid).toBeGreaterThan(0);
          expect(isPidAlive(pid)).toBe(false);
        } finally {
          rmSync(dir, { recursive: true, force: true });
        }
      })
  );

  it.live.skipIf(process.platform === "win32")(
    "maps signal termination to a typed ProcExecError",
    () =>
      Effect.gen(function* () {
        const error = yield* failure({
          cmd: node,
          args: ["-e", 'process.kill(process.pid,"SIGKILL")'],
          cwd,
        });
        expect(error.message).toContain("terminated by signal SIGKILL");
      })
  );

  it.live("decodes multibyte UTF-8 split across chunks", () =>
    Effect.gen(function* () {
      const result = yield* runProcAsync({
        cmd: node,
        args: [
          "-e",
          'const b=Buffer.from("é€😀");let i=0;const n=()=>{if(i<b.length){process.stdout.write(b.subarray(i,i+1));i+=1;setTimeout(n,5);}};n();',
        ],
        cwd,
      });
      expect(result.code).toBe(0);
      expect(result.stdout).toBe("é€😀");
    })
  );
});
