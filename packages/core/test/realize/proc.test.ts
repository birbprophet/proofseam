import * as fs from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";

import { describe, expect, it } from "@effect/vitest";
import { stageEphemeralFiles, writeStagedFile } from "@proofseam/core/realize";
import { runProcAsync } from "@proofseam/core/realize/rust-toolchain";
import * as E from "effect/Effect";

import { withTempTreeEffect as tmp } from "./rust-crate-exec-test-helpers.ts";

const node = process.execPath;
const eq = <X>(a: X, b: X) => expect(a).toStrictEqual(b);
const is = (a: unknown, b: unknown) => expect(a).toBe(b);
const alive = (pid: number) => {
  try {
    process.kill(pid, 0);
    return true;
  } catch {
    return false;
  }
};
const run = (cwd: string, script: string, extra = {}) =>
  runProcAsync({ cmd: node, args: ["-e", script], cwd, ...extra });
const rdPid = (f: string) => Number.parseInt(fs.readFileSync(f, "utf8"), 10);

describe("runProcAsync", () => {
  it.live("maps spawn failures and signal termination to typed errors", () =>
    E.gen(function* () {
      const miss = yield* E.flip(
        runProcAsync({
          cmd: "proofseam-missing-executable-for-proc-test",
          args: [],
          cwd: tmpdir(),
        })
      );
      expect(miss._tag).toBe("ProcExecError");
      expect(miss.message).toContain("ENOENT");
      const sig = yield* E.flip(
        run(tmpdir(), 'process.kill(process.pid,"SIGKILL")')
      );
      expect(sig.message).toContain("terminated by signal SIGKILL");
    })
  );

  it.live.skipIf(process.platform === "win32")(
    "bounds stdout, reaps overflowing children, and kills grandchildren on timeout",
    () =>
      tmp({
        prefix: "proofseam-proc-",
        fn: (root) =>
          E.gen(function* () {
            const pf = join(root, "pid");
            const ov = yield* E.flip(
              run(
                root,
                `require("node:fs").writeFileSync(${JSON.stringify(pf)},String(process.pid));const b=Buffer.alloc(1<<20,97);const w=()=>{while(process.stdout.write(b));process.stdout.once("drain",w);};w();`
              )
            );
            expect(ov.message).toContain("stdout maxBuffer length exceeded");
            is(alive(rdPid(pf)), false);
            const gf = join(root, "gc.pid");
            const gs = `const fs=require("node:fs");const {spawn}=require("node:child_process");const gc=spawn(process.execPath,["-e","process.on('SIGTERM',()=>{});setInterval(()=>{},60000)"],{stdio:"ignore"});const tmp=${JSON.stringify(`${gf}.tmp`)};fs.writeFileSync(tmp,String(gc.pid));fs.renameSync(tmp,${JSON.stringify(gf)});setInterval(()=>{},60000);`;
            const timed = yield* E.flip(run(root, gs, { timeoutMs: 1_200 }));
            expect(timed.message).toContain("timed out");
            const gcPid = rdPid(gf);
            expect(gcPid).toBeGreaterThan(0);
            is(alive(gcPid), false);
          }),
      })
  );

  it.live(
    "round-trips stdin/stdout, decodes split UTF-8, and honors env mode",
    () =>
      tmp({
        prefix: "proofseam-proc-",
        fn: (root) =>
          E.gen(function* () {
            const echo = yield* run(
              root,
              "let d='';process.stdin.on('data',c=>d+=c);process.stdin.on('end',()=>process.stdout.write(d))",
              { input: "hello\n" }
            );
            eq([echo.code, echo.stdout], [0, "hello\n"]);
            const utf8 = yield* run(
              root,
              'const b=Buffer.from("é€😀");let i=0;const n=()=>{if(i<b.length){process.stdout.write(b.subarray(i,i+1));i+=1;setTimeout(n,5);}};n();'
            );
            expect(utf8.stdout).toBe("é€😀");
            const key = "PROOFSEAM_ENV_MODE_TEST";
            process.env[key] = "present-value";
            try {
              const sc = `process.stdout.write(process.env[${JSON.stringify(key)}] ?? "missing")`;
              is(
                (yield* run(root, sc, { envMode: "inherit" })).stdout,
                "present-value"
              );
              is((yield* run(root, sc)).stdout, "missing");
            } finally {
              delete process.env[key];
            }
          }),
      })
  );
});

describe("ephemeral staging", () => {
  it.live(
    "stages unique files exclusively and reports duplicate or blocked paths",
    () =>
      tmp({
        prefix: "proofseam-proc-",
        fn: (root) =>
          E.gen(function* () {
            const [a, b] = [
              join(root, "one", "a.txt"),
              join(root, "two", "b.bin"),
            ];
            const st = (
              files: ReadonlyArray<{
                readonly path: string;
                readonly data: string | Uint8Array;
              }>
            ) => stageEphemeralFiles({ files });
            expect(
              yield* st([
                { path: a, data: "hello" },
                { path: b, data: new Uint8Array([1, 2, 3]) },
              ])
            ).toBe(true);
            eq(
              [fs.readFileSync(a, "utf8"), [...fs.readFileSync(b)]],
              ["hello", [1, 2, 3]]
            );
            is(yield* st([]), true);
            is(
              yield* st([
                { path: a, data: "x" },
                { path: a, data: "y" },
              ]),
              false
            );
            is(
              yield* st([
                { path: a, data: "x" },
                { path: b, data: "y" },
              ]),
              false
            );
            is(yield* writeStagedFile({ path: a, data: "overwrite" }), false);
            is(
              yield* writeStagedFile({ path: join(a, "child"), data: "x" }),
              false
            );
          }),
      })
  );
});
