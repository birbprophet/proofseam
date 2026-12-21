import { existsSync, readFileSync } from "node:fs";

import { NodeServices } from "@effect/platform-node";
import { assert, describe, it } from "@effect/vitest";
import * as V from "@proofseam/core/verifier";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Exit from "effect/Exit";
import { ChildProcess } from "effect/process";
import * as CPS from "effect/process/ChildProcessSpawner";
import * as Stream from "effect/Stream";

type Env = Readonly<Record<string, string>>;
type Call = readonly [string, ReadonlyArray<string>, Env];
const SD = "/usr/bin/systemd-run";
const host = (o: Partial<V.ProbeHost> = {}): V.ProbeHost => ({
  platform: "linux",
  env: { XDG_RUNTIME_DIR: "/run/user/1", SECRET_TOKEN: "s" },
  probeBin: "/opt/node",
  isExec: (p) => p === SD || p === "/usr/bin/true",
  ...o,
});
const probe = (results: ReadonlyArray<V.RunOutcome>, h = host()) => {
  const calls: Array<Call> = [];
  const run: V.RunOk = (cmd, args, env) =>
    Effect.sync(() => {
      calls.push([cmd, args, env]);
      return results[calls.length - 1] ?? "failed";
    });
  const g = V.probeMemGuard({ run, host: h, maxMiB: 4096 });
  return Effect.map(g, (x) => [x, calls] as const);
};
const WD: V.MemGuard = { kind: "watchdog", maxMiB: 4096 };

describe("@proofseam/core/verifier memory-cap probe #241", () => {
  it.effect("never probes off Linux and falls back to the watchdog", () =>
    Effect.map(
      probe(["ok", "ok", "killed"], host({ platform: "darwin" })),
      (r) => assert.deepStrictEqual(r, [WD, []])
    )
  );
  it.effect("falls back without a systemd-run binary", () =>
    Effect.map(
      probe(["ok", "ok", "killed"], host({ isExec: () => false })),
      (r) => assert.deepStrictEqual(r, [WD, []])
    )
  );
  it.effect("falls back at the first failed probe step", () =>
    Effect.gen(function* () {
      const cases = [
        ["failed"],
        ["ok", "killed"],
        ["ok", "ok", "ok"],
        ["ok", "ok", "failed"],
      ] as const;
      for (const [i, rs] of Arr.map(cases, (c, k) => [k, c] as const)) {
        const [g, calls] = yield* probe(rs);
        assert.deepStrictEqual(g, WD);
        assert.strictEqual(calls.length, Math.min(i + 1, 3));
      }
    })
  );
  it.effect("claims a hard cap only after the 32 MiB no-swap probe dies", () =>
    Effect.map(probe(["ok", "ok", "killed"]), ([g, calls]) => {
      const env = { XDG_RUNTIME_DIR: "/run/user/1" };
      assert.deepStrictEqual(g, {
        kind: "systemd",
        bin: SD,
        maxMiB: 4096,
        env,
      });
      const [ctl, free, capped] = calls;
      assert.strictEqual(ctl?.[0], SD);
      assert.includeMembers(
        [...(ctl?.[1] ?? [])],
        ["--scope", "/usr/bin/true"]
      );
      assert.strictEqual(free?.[0], "/opt/node");
      assert.strictEqual(capped?.[0], SD);
      const mib = `MemoryMax=${String(V.PROBE_MIB)}M`;
      const want = [mib, "MemorySwapMax=0", "--user", "/opt/node"];
      assert.includeMembers([...(capped?.[1] ?? [])], want);
      for (const [, , e] of calls) assert.notProperty(e, "SECRET_TOKEN");
    })
  );
  it("wraps commands in a systemd scope only for the systemd guard", () => {
    const sd: V.MemGuard = {
      kind: "systemd",
      bin: SD,
      maxMiB: 512,
      env: { X: "1" },
    };
    const call = { cmd: "/l/lean", args: ["-j", "2"], env: { P: "p" } };
    const [cmd, args, env] = V.guardCommand({ guard: sd, ...call });
    assert.strictEqual(cmd, SD);
    assert.deepStrictEqual(args.slice(-4), ["--", "/l/lean", "-j", "2"]);
    assert.includeMembers(
      [...args],
      ["MemoryMax=512M", "MemorySwapMax=0", "OOMPolicy=kill"]
    );
    assert.deepStrictEqual(env, { P: "p", X: "1" });
    const wd = V.guardCommand({
      guard: { kind: "watchdog", maxMiB: 512 },
      ...call,
    });
    assert.deepStrictEqual(wd, [call.cmd, call.args, call.env]);
  });
  it("sums RSS over the process tree only", () => {
    const rows: ReadonlyArray<V.ProcRow> = [
      [10, 1, 100],
      [11, 10, 200],
      [12, 11, 300],
      [20, 1, 9999],
      [13, 12, 50],
      [12, 13, 300],
    ];
    assert.strictEqual(V.treeRssKiB({ rows, root: 10 }), 650);
    assert.strictEqual(V.treeRssKiB({ rows, root: 20 }), 9999);
    assert.strictEqual(V.treeRssKiB({ rows, root: 99 }), 0);
  });
  it("parses ps and /proc status rows", () => {
    const out = "  10     1  2048\n'x' noise\n  11    10   512\n";
    assert.deepStrictEqual(V.parsePsRows(out), [
      [10, 1, 2048],
      [11, 10, 512],
    ]);
    const st = "Name:\tlean\nPid:\t11\nPPid:\t10\nVmRSS:\t  4096 kB\n";
    assert.deepStrictEqual(V.parseProcStatus(st), [11, 10, 4096]);
    assert.deepStrictEqual(V.parseProcStatus("Pid:\t3\nPPid:\t2\n"), [3, 2, 0]);
    assert.isUndefined(V.parseProcStatus("Name:\tx\nPid:\t4\n"));
  });
  it.live("kills a process tree that allocates past the watchdog cap", () =>
    Effect.gen(function* () {
      const s = yield* CPS.ChildProcessSpawner;
      const js =
        "const b = Buffer.alloc(256 * 1048576, 1); setTimeout(() => b, 20000)";
      const cmd = ChildProcess.make(process.execPath, ["-e", js], {
        stdin: "ignore",
      });
      const h = yield* s.spawn(cmd);
      const watch = V.watchTree({
        spawner: s,
        platform: process.platform,
        pid: Number(h.pid),
        maxMiB: 64,
      });
      const ex = yield* Effect.exit(Effect.raceFirst(h.exitCode, watch));
      assert.isTrue(Exit.isFailure(ex));
      if (Exit.isFailure(ex))
        assert.match(String(ex.cause), /memory cap 64 MiB exceeded/);
    }).pipe(Effect.scoped, Effect.provide(NodeServices.layer))
  );
  it.live("kills descendants that left the root process group", () =>
    Effect.gen(function* () {
      const s = yield* CPS.ChildProcessSpawner;
      const kid =
        "const b = Buffer.alloc(160 * 1048576, 1); setTimeout(() => b, 30000)";
      const js = `const c = require("node:child_process").spawn(process.execPath, ["-e", ${JSON.stringify(kid)}], { detached: true, stdio: ["ignore", "inherit", "ignore"] }); setTimeout(() => c, 30000)`;
      const h = yield* s.spawn(
        ChildProcess.make(process.execPath, ["-e", js], { stdin: "ignore" })
      );
      const watch = V.watchTree({
        spawner: s,
        platform: process.platform,
        pid: Number(h.pid),
        maxMiB: 96,
      });
      const ex = yield* Effect.exit(Effect.raceFirst(h.exitCode, watch));
      assert.isTrue(Exit.isFailure(ex));
      const eof = yield* Effect.exit(
        Effect.timeout(Stream.runDrain(h.stdout), "10 seconds")
      );
      assert.isTrue(Exit.isSuccess(eof));
    }).pipe(Effect.scoped, Effect.provide(NodeServices.layer))
  );
  it.live("kills sampled processes when interrupted mid-rescan", () =>
    Effect.gen(function* () {
      const real = yield* CPS.ChildProcessSpawner;
      const idle = ["-e", "setTimeout(() => 0, 30000)"];
      const victim = yield* real.spawn(
        ChildProcess.make(process.execPath, idle, { stdin: "ignore" })
      );
      const vp = String(victim.pid);
      let ps = 0;
      const s = CPS.make((c) => {
        if (c._tag !== "StandardCommand" || c.command !== "/bin/ps")
          return real.spawn(c);
        ps += 1;
        const row = `printf '%s\\n' '${vp} 1 999999'`;
        return real.spawn(
          ps === 1
            ? ChildProcess.make("/bin/sh", ["-c", row])
            : ChildProcess.make("/bin/sleep", ["30"])
        );
      });
      const watch = V.watchTree({
        spawner: s,
        platform: "darwin",
        pid: Number(victim.pid),
        maxMiB: 64,
      });
      yield* Effect.exit(Effect.timeout(watch, "1500 millis"));
      assert.isAtLeast(ps, 2);
      const st = yield* Effect.timeout(victim.exitStatus, "10 seconds");
      assert.deepStrictEqual(st, { _tag: "Signaled", signal: "SIGKILL" });
    }).pipe(Effect.scoped, Effect.provide(NodeServices.layer))
  );
  it("maps a systemd-scope SIGKILL to the memory-cap failure", () => {
    const guard: V.MemGuard = { kind: "systemd", bin: SD, maxMiB: 64, env: {} };
    const code = CPS.ExitCode;
    const sig: CPS.ExitStatus = { _tag: "Signaled", signal: "SIGKILL" };
    const ex137: CPS.ExitStatus = { _tag: "Exited", code: code(137) };
    const ex1: CPS.ExitStatus = { _tag: "Exited", code: code(1) };
    assert.isTrue(V.capKilled({ guard, status: sig }));
    assert.isTrue(V.capKilled({ guard, status: ex137 }));
    assert.isFalse(V.capKilled({ guard, status: ex1 }));
    assert.isFalse(V.capKilled({ guard: WD, status: sig }));
    assert.isFalse(V.capKilled({ guard: undefined, status: sig }));
    const msg = V.capMessage({ maxMiB: 64, detail: "systemd SIGKILL" });
    assert.match(msg, /^memory cap 64 MiB/);
  });
  it("shares one memory-cap module across verifier and witness", () => {
    const shared = new URL("../../src/mem.ts", import.meta.url);
    assert.isTrue(existsSync(shared));
    assert.isFalse(
      existsSync(new URL("../../src/verifier/mem.ts", import.meta.url))
    );
    assert.isFalse(
      existsSync(new URL("../../src/witness/mem.ts", import.meta.url))
    );
    assert.include(
      readFileSync(
        new URL("../../src/verifier/zygote-pool.ts", import.meta.url),
        "utf8"
      ),
      'from "../mem.ts"'
    );
    assert.include(
      readFileSync(
        new URL("../../src/witness/runtime.ts", import.meta.url),
        "utf8"
      ),
      'from "../mem.ts"'
    );
  });
});
