import * as fs from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";

import { afterEach, describe, expect, it } from "@effect/vitest";
import { stageEphemeralFiles, writeStagedFile } from "@proofseam/core/realize";
import { runProcAsync } from "@proofseam/core/realize/rust-toolchain";
import * as Effect from "effect/Effect";

const node = process.execPath;
const roots: Array<string> = [];

const mkRoot = () => {
  const root = fs.mkdtempSync(join(tmpdir(), "proofseam-proc-"));
  roots.push(root);
  return root;
};

afterEach(() => {
  for (const root of roots.splice(0))
    fs.rmSync(root, { recursive: true, force: true });
});

const failure = (i: Parameters<typeof runProcAsync>[0]) =>
  Effect.flip(runProcAsync(i));

const isPidAlive = (pid: number): boolean => {
  try {
    process.kill(pid, 0);
    return true;
  } catch {
    return false;
  }
};

describe("runProcAsync", () => {
  it.live("maps spawn failures and signal termination to typed errors", () =>
    Effect.gen(function* () {
      const missing = yield* failure({
        cmd: "proofseam-missing-executable-for-proc-test",
        args: [],
        cwd: tmpdir(),
      });
      expect(missing._tag).toBe("ProcExecError");
      expect(missing.message).toContain("ENOENT");
      const signaled = yield* failure({
        cmd: node,
        args: ["-e", 'process.kill(process.pid,"SIGKILL")'],
        cwd: tmpdir(),
      });
      expect(signaled.message).toContain("terminated by signal SIGKILL");
    })
  );

  it.live.skipIf(process.platform === "win32")(
    "bounds stdout, reaps overflowing children, and kills grandchildren on timeout",
    () =>
      Effect.gen(function* () {
        const root = mkRoot();
        const pidFile = join(root, "pid");
        const overflow = yield* failure({
          cmd: node,
          args: [
            "-e",
            `require("node:fs").writeFileSync(${JSON.stringify(pidFile)},String(process.pid));const b=Buffer.alloc(1<<20,97);const w=()=>{while(process.stdout.write(b));process.stdout.once("drain",w);};w();`,
          ],
          cwd: root,
        });
        expect(overflow.message).toContain("stdout maxBuffer length exceeded");
        expect(
          isPidAlive(Number.parseInt(fs.readFileSync(pidFile, "utf8"), 10))
        ).toBe(false);
        const gcFile = join(root, "gc.pid");
        const gcScript = `const fs=require("node:fs");const {spawn}=require("node:child_process");const gc=spawn(process.execPath,["-e","process.on('SIGTERM',()=>{});setInterval(()=>{},60000)"],{stdio:"ignore"});const tmp=${JSON.stringify(`${gcFile}.tmp`)};fs.writeFileSync(tmp,String(gc.pid));fs.renameSync(tmp,${JSON.stringify(gcFile)});setInterval(()=>{},60000);`;
        const timed = yield* failure({
          cmd: node,
          args: ["-e", gcScript],
          cwd: root,
          timeoutMs: 1_200,
        });
        expect(timed.message).toContain("timed out");
        const gcPid = Number.parseInt(fs.readFileSync(gcFile, "utf8"), 10);
        expect(gcPid).toBeGreaterThan(0);
        expect(isPidAlive(gcPid)).toBe(false);
      })
  );

  it.live(
    "round-trips stdin/stdout, decodes split UTF-8, and honors env mode",
    () =>
      Effect.gen(function* () {
        const root = mkRoot();
        const echo = yield* runProcAsync({
          cmd: node,
          args: [
            "-e",
            "let d='';process.stdin.on('data',c=>d+=c);process.stdin.on('end',()=>process.stdout.write(d))",
          ],
          cwd: root,
          input: "hello\n",
        });
        expect([echo.code, echo.stdout]).toStrictEqual([0, "hello\n"]);
        const utf8 = yield* runProcAsync({
          cmd: node,
          args: [
            "-e",
            'const b=Buffer.from("é€😀");let i=0;const n=()=>{if(i<b.length){process.stdout.write(b.subarray(i,i+1));i+=1;setTimeout(n,5);}};n();',
          ],
          cwd: root,
        });
        expect(utf8.stdout).toBe("é€😀");
        const key = "PROOFSEAM_ENV_MODE_TEST";
        process.env[key] = "present-value";
        try {
          const script = `process.stdout.write(process.env[${JSON.stringify(key)}] ?? "missing")`;
          const inherited = yield* runProcAsync({
            cmd: node,
            args: ["-e", script],
            cwd: root,
            envMode: "inherit",
          });
          const sanitized = yield* runProcAsync({
            cmd: node,
            args: ["-e", script],
            cwd: root,
          });
          expect(inherited.stdout).toBe("present-value");
          expect(sanitized.stdout).toBe("missing");
        } finally {
          delete process.env[key];
        }
      })
  );
});

describe("ephemeral staging", () => {
  it.live(
    "stages unique files exclusively and reports duplicate or blocked paths",
    () =>
      Effect.gen(function* () {
        const root = mkRoot();
        const a = join(root, "one", "a.txt");
        const b = join(root, "two", "b.bin");
        expect(
          yield* stageEphemeralFiles({
            files: [
              { path: a, data: "hello" },
              { path: b, data: new Uint8Array([1, 2, 3]) },
            ],
          })
        ).toBe(true);
        expect(fs.readFileSync(a, "utf8")).toBe("hello");
        expect([...fs.readFileSync(b)]).toStrictEqual([1, 2, 3]);
        expect(yield* stageEphemeralFiles({ files: [] })).toBe(true);
        expect(
          yield* stageEphemeralFiles({
            files: [
              { path: a, data: "x" },
              { path: a, data: "y" },
            ],
          })
        ).toBe(false);
        expect(
          yield* stageEphemeralFiles({
            files: [
              { path: a, data: "x" },
              { path: b, data: "y" },
            ],
          })
        ).toBe(false);
        expect(yield* writeStagedFile({ path: a, data: "overwrite" })).toBe(
          false
        );
        const blocked = join(root, "one", "a.txt", "child");
        expect(yield* writeStagedFile({ path: blocked, data: "x" })).toBe(
          false
        );
      })
  );
});
