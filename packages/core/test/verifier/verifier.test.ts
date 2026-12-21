import { spawn, spawnSync } from "node:child_process";
import { existsSync, realpathSync } from "node:fs";
import { connect } from "node:net";
import { homedir } from "node:os";
import { join } from "node:path";

import { afterAll, assert, beforeAll, describe, it } from "@effect/vitest";
import * as C from "@proofseam/core/contract";
import * as V from "@proofseam/core/verifier";
import * as Arr from "effect/Array";
import * as Cause from "effect/Cause";
import * as Effect from "effect/Effect";
import * as Exit from "effect/Exit";
import * as FS from "effect/FileSystem";
import * as Layer from "effect/Layer";
import { ChildProcess } from "effect/process";
import * as Result from "effect/Result";
import * as Schema from "effect/Schema";
import * as Str from "effect/String";

import {
  type Call,
  cfg,
  type Cfg,
  cleanupVerifierHarness,
  type Code,
  DW,
  getDriverCache,
  isStr,
  K_SEC,
  LIN,
  live,
  mapSp,
  mkL,
  NS,
  okVal,
  REQ_SB,
  SEC,
  SPEC,
  spoofed,
  STEP_MS,
  TC,
  TOK,
  vh,
  withLive,
  withTcp,
} from "./verifier-harness.ts";

const { auditTemp, eq, failRe, icLayer, one, req, runWith, verifyTemp } = vh;

beforeAll(() => Effect.asVoid(one("w", "def w := sorry\n")));
afterAll(cleanupVerifierHarness);

const MAC = "/usr/bin/sandbox-exec";
const BASE: V.SandboxSpec = {
  platform: "linux",
  sandboxBin: "/usr/bin/bwrap",
  stageDir: "/tmp/s",
  tmpDir: "/tmp/t",
  elanHome: "/opt/e",
  command: "/opt/e/bin/lean",
  args: ["--run", "/tmp/d/d.lean"],
};
const mkSb = (o?: Partial<V.SandboxSpec>) =>
  V.buildSandboxInvocation({ ...BASE, ...o });
const inc = (a: string, k: string) => Str.includes(k)(a);
const hasAll = (xs: ReadonlyArray<string>, ks: ReadonlyArray<string>) =>
  Arr.every(ks, (k) => xs.includes(k));
const assertSuccess = <A, E, R>(effect: Effect.Effect<A, E, R>) =>
  effect.pipe(
    Effect.exit,
    Effect.flatMap((exit) =>
      Effect.sync(() =>
        assert(
          exit._tag === "Success",
          exit._tag === "Failure" ? Cause.pretty(exit.cause) : ""
        )
      )
    )
  );
const probeSandbox = Effect.gen(function* () {
  const fs = yield* FS.FileSystem;
  const b = yield* fs.makeTempDirectoryScoped({ prefix: "ps-ct-" });
  const j = (x: string) => join(b, x);
  const [s0, t0, sec, pwn] = [j("s"), j("t"), j("k"), j("pwn")];
  for (const d of [s0, t0]) yield* fs.makeDirectory(d);
  yield* fs.writeFileString(sec, TOK);
  const tcp = yield* withTcp;
  const prb = `def main : IO Unit := do\n  try let s ← IO.FS.readFile "${sec}"; IO.println s catch _ => pure ()\n  try IO.FS.writeFile "${pwn}" "x" catch _ => pure ()\n  if let some v ← IO.getEnv "${K_SEC}" then IO.println v\n  try let _ ← IO.Process.output { cmd := "/usr/bin/curl", args := #["-fsS", "--max-time", "1", "http://127.0.0.1:${String(tcp[0])}"] } catch _ => pure ()\n  IO.println "PROBE_OK"\n`;
  yield* fs.writeFileString(join(s0, "p.lean"), prb);
  const [stg, tmp] = [realpathSync(s0), realpathSync(t0)];
  const eh = process.env.ELAN_HOME ?? join(homedir(), ".elan");
  const tc = join(eh, "toolchains/leanprover--lean4---v4.36.0/bin/lean");
  const lin = process.platform === "linux";
  const base = {
    platform: process.platform,
    sandboxBin: lin ? "/usr/bin/bwrap" : MAC,
    stageDir: stg,
    tmpDir: tmp,
    elanHome: eh,
  };
  const o0 = { cwd: stg, encoding: "utf8" as const, timeout: 4000 };
  const run1 = (i: ReturnType<typeof mkSb>, env: NodeJS.ProcessEnv = i.env) =>
    spawnSync(i.command, i.args, { ...o0, env });
  const pre = run1(mkSb({ ...base, command: "/usr/bin/true", args: [] }));
  if (REQ_SB) eq(pre.status, 0, pre.stderr);
  let sn = 0;
  const cnt = Effect.promise(
    () =>
      new Promise<number>((d) => {
        sn += 1;
        const k = connect(tcp[0], "127.0.0.1").resume();
        k.on("error", () => k.destroy()).on("close", () => d(tcp[1]() - sn));
      })
  );
  const runA = (c: string, a: ReadonlyArray<string>, env: NodeJS.ProcessEnv) =>
    Effect.andThen(
      Effect.promise(
        () =>
          new Promise((d) => {
            const o = { cwd: stg, env, stdio: "ignore" as const };
            spawn(c, a, o).on("error", d).on("close", d);
          })
      ),
      cnt
    );
  const inv = mkSb({
    ...base,
    env: { ELAN_TOOLCHAIN: TC, ELAN_HOME: eh, PATH: "/usr/bin:/bin" },
    command: existsSync(tc) ? tc : join(eh, "bin/lean"),
    args: ["--run", join(stg, "p.lean")],
  });
  const r = run1(inv, lin ? { ...inv.env, [K_SEC]: SEC } : inv.env);
  const all = `${r.stdout}\n${r.stderr}`;
  assert.isFalse(inc(all, TOK) || inc(all, SEC) || existsSync(pwn));
  eq(yield* cnt, 0);
  const [p, ip] = [String(tcp[0]), "127.0.0.1"];
  const [nb, na] = DW
    ? ["/usr/bin/nc", ["-z", "-w", "1", ip, p]]
    : ["/usr/bin/curl", ["-sS", "--max-time", "1", `http://${ip}:${p}`]];
  if (existsSync(nb)) {
    const c1 = yield* runA(nb, na, { PATH: "/usr/bin:/bin" });
    assert.isAtLeast(c1, 1);
    const ni = mkSb({ ...base, command: nb, args: na });
    eq(yield* runA(ni.command, ni.args, ni.env), c1);
  }
  const bl = /bwrap:|sandbox-exec|not permitted|denied/i;
  const probeOk =
    pre.status === 0
      ? r.status === 0 && inc(r.stdout, "PROBE_OK")
      : !REQ_SB && r.status !== 0 && bl.test(all);
  assert.isTrue(probeOk, all);
}).pipe(Effect.scoped, Effect.provide(NS));

describe("@proofseam/core/verifier OS sandbox", () => {
  const ST = { sandboxMode: "strict" as const };
  it("builds fail-closed bwrap and sandbox-exec invocations", () => {
    const lb = mkSb({ writableStage: true, driverDir: "/tmp/d" });
    eq(lb.command, "/usr/bin/bwrap");
    const fl = Str.split(" ")(
      "--unshare-all --unshare-user --disable-userns --cap-drop --die-with-parent --clearenv /opt/e"
    );
    assert.isTrue(hasAll(lb.args, fl) && !mkSb().args.includes("--bind"));
    assert.isTrue(lb.args.indexOf("--tmpfs") < lb.args.indexOf("--bind"));
    assert.deepStrictEqual(lb.env, { PATH: "/usr/bin:/bin" });
    const mb = { platform: "darwin" as const, sandboxBin: MAC };
    const mr = mkSb(mb);
    const pf = mr.args[1] ?? "";
    eq(`${mr.command}/${mr.args[0] ?? ""}`, `${MAC}/-p`);
    assert.isTrue(inc(pf, "(deny default)") && inc(pf, "(deny network*)"));
    const wr = '(subpath "/tmp/t") (subpath "/tmp/s")';
    assert.isFalse(inc(pf, wr));
    const has = [
      "(deny process-info*)",
      "(allow process-info* (target self))",
      "(deny file-map-exe",
    ];
    const aw = Str.split("(allow file-write*")(pf)[1] ?? "";
    assert.isTrue(inc(aw, "(deny file-map-exe"), pf);
    const no = ["process-fork", "sysctl-read)", "file-read-metadata)"];
    assert.isTrue(
      Arr.every(has, (k) => inc(pf, k)),
      pf
    );
    assert.isFalse(
      Arr.some(no, (k) => inc(pf, k)),
      pf
    );
    assert.isTrue(inc(pf, '(allow process-exec (literal "/opt/e/bin/lean"))'));
    assert.isTrue(inc(mkSb({ ...mb, writableStage: true }).args[1] ?? "", wr));
    assert.throws(() => mkSb({ ...mb, stageDir: "/tmp/x\n)" }), /control/i);
    assert.throws(() => mkSb({ env: { "--bad": "1" } }), /env key/i);
    assert.throws(() => mkSb({ platform: "win32" }), /unsupported/i);
    assert.isTrue(Schema.is(V.SandboxMode)("strict"));
  });
  it.live("fails closed in strict mode on missing or blocked sandbox", () =>
    Effect.gen(function* () {
      const go = (c: Cfg) =>
        runWith(
          mkL({ ...c, driverCache: getDriverCache() }).pipe(Layer.provide(NS)),
          SPEC
        );
      const chk = (o: Partial<Cfg>, r: RegExp, k: Code) =>
        Effect.map(go({ ...cfg, ...o }), (e) => failRe(e, r, k));
      const [sbC, ivC] = ["sandbox-unavailable", "invalid-input"] as const;
      yield* chk({ ...ST, sandboxCommand: "/no/b" }, /unavailable/i, sbC);
      yield* chk({ ...ST, sandboxCommand: "bwrap" }, /absolute/i, ivC);
      yield* chk({ sandboxMode: "off", timeoutMs: 0 }, /timeoutMs/i, ivC);
      const def = yield* go(cfg);
      if (Exit.isFailure(def) && !REQ_SB) failRe(def, /OS sandbox/i, sbC);
      else {
        const r = okVal(def);
        const ev = `${String(r.theoremCount)}:${r.claims[0]?.evidence ?? ""}`;
        let tag = "(?:bwrap|sandbox-exec)";
        if (LIN) tag = "bwrap";
        else if (DW) tag = "sandbox-exec";
        assert.match(ev, new RegExp(`^9:.*sandbox=${tag}$`));
      }
    })
  );
  it.live("caches resolveSb preflight across calls on the same layer", () =>
    Effect.gen(function* () {
      const calls: Array<Call> = [];
      const lin = process.platform === "linux";
      const ov = { ...ST, sandboxCommand: "/bin/sh", timeoutMs: STEP_MS };
      const src = "theorem ok : True := trivial\n";
      const sp = icLayer(calls, lin);
      const fs = yield* FS.FileSystem;
      const d = yield* fs.makeTempDirectoryScoped({ prefix: "ps-c-" });
      yield* fs.makeDirectory(join(d, "ps"), { recursive: true });
      yield* fs.writeFileString(join(d, "ps/ok.lean"), src);
      const layer = mkL({
        projectDir: d,
        workspaceDir: d,
        driverCache: getDriverCache(),
        ...ov,
      }).pipe(Layer.provide(sp), Layer.provide(NS));
      const target = req("ps.ok", "ps/ok.lean");
      const [r1, r2] = yield* Effect.flatMap(V.VerifierBackend, (b) =>
        Effect.all([b.verifyModule(target), b.verifyModule(target)], {
          concurrency: 2,
        })
      ).pipe(Effect.provide(layer));
      assert.strictEqual(r1.theoremCount, 1);
      assert.strictEqual(r2.theoremCount, 1);
      const preflights = Arr.filter(
        calls,
        ([, a]) => a.includes("/usr/bin/true") || a.includes("/bin/true")
      );
      assert.strictEqual(preflights.length, 1);
    }).pipe(Effect.scoped, Effect.provide(NS))
  );
  it.live(
    "does not cache degraded auto-mode sandbox fallback across calls",
    () =>
      Effect.gen(function* () {
        const lin = process.platform === "linux";
        let preflightCount = 0;
        const flaky = mapSp((r, cmd) => {
          if (cmd._tag !== "StandardCommand" || cmd.command !== "/bin/sh")
            return r.spawn(cmd);
          const a = Arr.filter(cmd.args, isStr);
          const i = a.indexOf("--");
          if (i < 0) return r.spawn(cmd);
          const target = a[i + 1] ?? "";
          if (target === "/usr/bin/true" || target === "/bin/true") {
            preflightCount += 1;
            if (preflightCount === 1)
              return r.spawn(
                ChildProcess.make("/bin/sh", ["-c", "exit 1"], {
                  ...cmd.options,
                  extendEnv: false,
                })
              );
          }
          const le: Record<string, string> = {};
          if (lin)
            for (let j = 0; j < i; j += 1)
              if (a[j] === "--setenv") le[a[j + 1] ?? ""] = a[j + 2] ?? "";
          const env = lin ? le : cmd.options.env;
          return r.spawn(
            ChildProcess.make(target, a.slice(i + 2), {
              ...cmd.options,
              env,
              extendEnv: false,
            })
          );
        });
        const fs = yield* FS.FileSystem;
        const d = yield* fs.makeTempDirectoryScoped({ prefix: "ps-auto-" });
        yield* fs.makeDirectory(join(d, "ps"), { recursive: true });
        yield* fs.writeFileString(
          join(d, "ps/ok.lean"),
          "theorem ok : True := trivial\n"
        );
        const layer = mkL({
          projectDir: d,
          workspaceDir: d,
          sandboxMode: "auto",
          sandboxCommand: "/bin/sh",
          timeoutMs: STEP_MS,
          driverCache: getDriverCache(),
        }).pipe(Layer.provide(flaky), Layer.provide(NS));
        const target = req("ps.ok", "ps/ok.lean");
        const [r1, r2] = yield* Effect.flatMap(V.VerifierBackend, (b) =>
          Effect.all([b.verifyModule(target), b.verifyModule(target)], {
            concurrency: 1,
          })
        ).pipe(Effect.provide(layer));
        assert.strictEqual(preflightCount, 2);
        assert.match(r1.claims[0]?.evidence ?? "", /sandbox=none$/);
        assert.match(
          r2.claims[0]?.evidence ?? "",
          /sandbox=(bwrap|sandbox-exec)$/
        );
      }).pipe(Effect.scoped, Effect.provide(NS))
  );
  it.live("wraps every Lean step in OS sandbox and passes CPU control", () =>
    Effect.gen(function* () {
      const calls: Array<Call> = [];
      const lin = process.platform === "linux";
      const ov = { ...ST, sandboxCommand: "/bin/sh", timeoutMs: STEP_MS };
      const src = "theorem ok : True := trivial\n";
      const sp = icLayer(calls, lin);
      const ex = yield* verifyTemp("ok", [["ps/ok.lean", src]], { ov, sp });
      const ev = okVal(ex).claims[0]?.evidence ?? "";
      assert.match(ev, /sandbox=(bwrap|sandbox-exec)/);
      assert.isAtLeast(calls.length, 4);
      const lks = ["--unshare-all", "--disable-userns", "--die-with-parent"];
      const net = "(deny network*)";
      for (const [c, a, l] of calls) {
        eq(c, "/bin/sh");
        assert.isFalse(l);
        assert.isTrue(lin ? hasAll(a, lks) : inc(a[1] ?? "", net));
      }
      const b = (i: number) => calls[i]?.[1].includes("--bind") ?? false;
      if (lin) assert.isTrue(b(1) && !b(2) && !b(3));
    })
  );
  it.live("contains unfiltered IO probe under OS sandbox", () =>
    assertSuccess(probeSandbox)
  );
});

describe("@proofseam/core/verifier core audit and receipt guarantees", () => {
  it.live("verifies proofseam.arith", () =>
    Effect.map(runWith(live, SPEC), (ex) => {
      const r = okVal(ex);
      eq(r.toolchain, TC);
      eq(r.deBruijnBudgetLoc, C.DEFAULT_DE_BRUIJN_BUDGET_LOC);
      const s = `${r.theoremCount}/${r.tcbLoc}/${C.countByStatus(r, "proven")}`;
      eq(s, "9/34/9");
      if (REQ_SB) {
        const want = LIN ? "sandbox=bwrap" : "sandbox=sandbox-exec";
        for (const claim of r.claims) assert.include(claim.evidence, want);
      }
      assert.isTrue(C.withinAuditBudget(r));
    })
  );
  it.live("rejects bad inputs and stdout spoof", () =>
    Effect.gen(function* () {
      failRe(yield* runWith(live, req("proofseam.«x»")), /invalid/i);
      failRe(yield* runWith(live, req("Lean.Foo")), /invalid/i);
      const go = (o: Partial<Cfg>) => runWith(withLive({ ...cfg, ...o }), SPEC);
      failRe(yield* go({ expectedAxioms: ["_native.x"] }), /invalid axiom/i);
      failRe(yield* go({ lakeCommand: "lake" }), /absolute/i);
      failRe(yield* go({ lakeCommand: "/nonexistent/lake" }), /missing lean/i);
      failRe(yield* runWith(spoofed, SPEC), /spoofing/i);
    })
  );
  it("audits proof-only zones deterministically", () => {
    const check = V.auditProofZoneDeclarations(["ps.p"]);
    const ok = check([
      { moduleName: "ps.s", name: "f", kind: "def" },
      { moduleName: "ps.p", name: "t", kind: "theorem" },
      { moduleName: "ps.p", name: "l", kind: "lemma" },
    ]);
    const bad = check([
      { moduleName: "ps.p", name: "f", kind: "def" },
      { moduleName: "ps.p", name: "a", kind: "axiom" },
    ]);
    assert.isTrue(
      Result.isSuccess(ok) && Result.isFailure(bad) && bad.failure.length === 2
    );
  });
  it.live("blocks H1 proof-zone smuggling (def, axiom, where, let rec)", () =>
    Effect.gen(function* () {
      const ov = { proofOnlyModules: ["ps.p"], expectedAxioms: ["x"] };
      const cases = [
        "def x : Nat := 1\ntheorem ok : True := trivial\n",
        "axiom x : True\ntheorem ok : True := x\n",
        "theorem ok : True := by let _ := match_impl; trivial\nwhere match_impl : Nat := 5\n",
        "theorem ok : True := by let _ := _hid; trivial\nwhere _hid : Nat := 5\n",
        "theorem ok : True := by\n  let rec match_go : Nat → Nat | 0 => 0 | n + 1 => match_go n\n  let _ := match_go 0; trivial\n",
      ];
      const results = yield* Effect.forEach(
        cases,
        (src) => verifyTemp("p", [["ps/p.lean", src]], { ov }),
        { concurrency: 5 }
      );
      for (const res of results)
        failRe(res, /proof-zone/i, "proof-zone-violation");
    })
  );
  it.live("catches M3 eq_/match_ duplicate copies in clean proof-zone", () =>
    Effect.gen(function* () {
      const specSrc =
        "def fee (x : Nat) : Nat := x + 1\ndef eq_fee (y : Nat) : Nat := y + 1\ndef match_fee (z : Nat) : Nat := z + 1\ndef wrap (x : Nat) : Nat := fee x\n";
      const okProof =
        "import ps.s\ntheorem wrap_ge (x : Nat) : wrap x ≥ 1 := Nat.succ_le_succ (Nat.zero_le x)\ntheorem tm (n : Nat) : (match n with | 0 => 0 | k + 1 => k + 1) = n := by cases n <;> rfl\n";
      const report = okVal(
        yield* auditTemp(
          "p",
          [
            ["ps/s.lean", specSrc],
            ["ps/p.lean", okProof],
          ],
          { proofOnlyModules: ["ps.p"] }
        )
      );
      eq(report.metrics.customDefCount, 4);
      assert.isAbove(report.metrics.proofMachineryLoc, 0);
      assert.isAbove(report.metrics.specAndAssumptionsLoc, 0);
      const byName = new Map(
        Arr.map(report.compiledDefs, (entry) => [entry.name, entry] as const)
      );
      const dFee = byName.get("fee");
      eq(byName.get("wrap")?.copyStatus.status, "compared");
      eq(dFee?.copyStatus.status, "reached");
      for (const name of ["eq_fee", "match_fee"]) {
        const dup = byName.get(name);
        eq(dup?.copyStatus.status, "left-out");
        eq(dup?.bodyDigest, dFee?.bodyDigest);
        assert.include(dup?.duplicateCopies ?? [], "fee");
        if (dup?.copyStatus.status === "left-out")
          assert.match(dup.copyStatus.reason, /duplicate.*fee/);
      }
    })
  );
  it.live(
    "catches H2 private internal axioms, M4 id laundering, and L5 ∧ unfolding",
    () =>
      Effect.gen(function* () {
        const bothSrc =
          "def Both := (1 = 1) ∧ (2 = 2)\naxiom aBoth : Both\naxiom bundled (n : Nat) : n + 0 = n ∧ 0 + n = n ∧ n * 1 = n ∧ 1 * n = n\ntheorem t : 1 = 1 ∧ 0 + 0 = 0 := ⟨aBoth.1, (bundled 0).1⟩\n";
        const launderSrc =
          "theorem sP (P : id Prop) (hp : P) : P := hp\ntheorem sF : id ((∀ n : Nat, n = 0) → 1 = 0) := fun h => h 1\n";
        const pubCore =
          "namespace Core\naxiom leak : True\nend Core\ntheorem t : True := Core.leak\n";
        const privCore =
          "namespace Core\nprivate axiom leak : True\nend Core\ntheorem t : True := Core.leak\n";
        const core = { internalModulePrefixes: ["Core"] };
        const pubOpts = { ...core, expectedAxioms: ["Core.leak"] };
        const priv = { ...core, expectedAxioms: ["_private.ps.p.0.Core.leak"] };
        const a1 = (m: string, src: string, ov?: Partial<Cfg>) =>
          auditTemp(m, [[`ps/${m}.lean`, src]], ov);
        const v1 = (m: string, src: string, ov: Partial<Cfg>) =>
          verifyTemp(m, [[`ps/${m}.lean`, src]], { ov });
        const [eBoth, eLn, ePubA, ePubV, ePrivV, ePrivExp] = yield* Effect.all(
          [
            a1("b", bothSrc, { expectedAxioms: ["aBoth", "bundled"] }),
            a1("l", launderSrc),
            a1("i", pubCore, pubOpts),
            v1("i", pubCore, pubOpts),
            v1("p", privCore, core),
            v1("p", privCore, priv),
          ],
          { concurrency: 6 }
        );
        eq(okVal(eBoth).metrics.atomicAssumptionCount, 6);
        const rLn = okVal(eLn);
        assert.deepStrictEqual(rLn.parameterLaunderingTheorems, ["sF", "sP"]);
        assert.isAtLeast(rLn.metrics.atomicAssumptionCount, 2);
        eq(String(okVal(ePubA).metrics.internalAxiomViolations), "Core.leak");
        failRe(ePubV, /internal axiom/i, "internal-axiom");
        failRe(ePrivV, /Core\.leak/, "internal-axiom");
        failRe(ePrivExp, /invalid axiom/i, "invalid-input");
      })
  );
  it.live(
    "fails before Lean execution on unrelated or malformed specHash pin and accepts matching pin (P1-1)",
    () =>
      Effect.gen(function* () {
        let spawns = 0;
        const spy = mapSp((r, cmd) => {
          spawns += 1;
          return r.spawn(cmd);
        });
        const src = "theorem ok : True := trivial\n";
        const fs = yield* FS.FileSystem;
        const d = yield* fs.makeTempDirectoryScoped({ prefix: "ps-pin-" });
        yield* fs.makeDirectory(join(d, "ps"), { recursive: true });
        yield* fs.writeFileString(join(d, "ps/pin.lean"), src);
        const localCache = yield* Effect.acquireRelease(
          Effect.sync(() => V.makeLeanDriverCache()),
          (cache) => Effect.sync(() => cache.dispose())
        );
        const layer = mkL({
          projectDir: d,
          workspaceDir: d,
          sandboxMode: "off",
          driverCache: localCache,
        }).pipe(Layer.provide(spy), Layer.provide(NS));
        const badReq: V.VerifyRequest = {
          moduleName: "ps.pin",
          specHash: C.sha256Digest("unrelated-spec"),
          sourcePath: "ps/pin.lean",
        };
        const badExit = yield* runWith(layer, badReq);
        failRe(badExit, /spec hash.*!= pinned/i, "invalid-input");
        eq(spawns, 0);
        const malformedReq: V.VerifyRequest = { ...badReq };
        Object.defineProperty(malformedReq, "specHash", {
          value: "sha256:DEADBEEF-not-the-real-spec",
          enumerable: true,
        });
        assert.isTrue(
          Result.isFailure(Schema.decodeResult(V.VerifyRequest)(malformedReq))
        );
        const malformedExit = yield* runWith(layer, malformedReq);
        failRe(malformedExit, /invalid specHash pin/i, "invalid-input");
        eq(spawns, 0);
        const unpinned = okVal(
          yield* runWith(layer, { ...badReq, specHash: "unpinned" })
        );
        assert.isAbove(spawns, 0);
        spawns = 0;
        const okExit = yield* runWith(layer, {
          ...badReq,
          specHash: unpinned.specHash,
        });
        eq(okVal(okExit).specHash, unpinned.specHash);
        assert.isAbove(spawns, 0);
      }).pipe(Effect.scoped, Effect.provide(NS))
  );
  it.live(
    "round-trips live diagnostic and strict receipts and proves audit alone cannot authorize acceptance (P1-2)",
    () =>
      Effect.gen(function* () {
        const src =
          "namespace Core\naxiom leak : True\nend Core\ntheorem ok : True := trivial\n";
        const opts = {
          internalModulePrefixes: ["Core"],
          expectedAxioms: ["Core.leak"],
        };
        const [diagRes, strictRes] = yield* Effect.all(
          [
            auditTemp("diag", [["ps/diag.lean", src]], opts),
            verifyTemp("clean", [
              ["ps/clean.lean", "theorem ok : True := trivial\n"],
            ]),
          ],
          { concurrency: 2 }
        );
        const diagReport = okVal(diagRes);
        const strictReceipt = okVal(strictRes);
        const codec = Schema.fromJsonString(C.VerificationReceipt);
        const rtDiag = yield* Schema.decodeEffect(codec)(
          yield* Schema.encodeEffect(codec)(diagReport.receipt)
        );
        const rtStrict = yield* Schema.decodeEffect(codec)(
          yield* Schema.encodeEffect(codec)(strictReceipt)
        );
        eq(rtDiag.mode, "diagnostic");
        eq(rtStrict.mode, "strict");
        assert.isFalse(C.receiptDischargesAll(rtDiag));
        assert.isTrue(C.receiptDischargesAll(rtStrict));
        assert.include(diagReport.metrics.internalAxiomViolations, "Core.leak");
        const tcPin = {
          toolchain: TC,
          backend: "lean4" as const,
          kernelVersion: TC,
        };
        const ledger = C.makeAssumptionsLedger({
          status: "verified",
          sealed: true,
          entries: [
            {
              id: "ax:ok",
              kind: "axiom",
              scope: "ps.clean",
              statement: "ok",
              evidence: "ok",
            },
          ],
        });
        const intent = C.makeIntentLedger([]);
        if (Result.isFailure(ledger) || Result.isFailure(intent))
          assert.fail("ledger setup");
        const vecId = yield* Schema.decodeEffect(C.CaseId)("v1");
        const vec = {
          caseId: vecId,
          inputJson: "{}",
          expectedJson: "{}",
        };
        const mk = (r: C.VerificationReceipt, thmName: string) =>
          C.makeAssuranceManifest({
            moduleName: r.moduleName,
            specSources: [{ path: "s.lean", digest: C.sha256Digest("s") }],
            theorems: [{ name: thmName, digest: C.sha256Digest(thmName) }],
            receiptDigest: C.receiptDigest(r),
            receipt: r,
            artifacts: [
              {
                path: "out.ts",
                role: "realized",
                digest: C.sha256Digest("out"),
              },
            ],
            toolchain: tcPin,
            assumptions: ledger.success,
            intent: intent.success,
            differentialVectors: [
              { caseId: vecId, digest: C.conformanceVectorDigest(vec) },
            ],
          });
        const diagManifest = mk(rtDiag, "ok");
        const strictManifest = mk(rtStrict, "ok");
        assert.isTrue(
          Result.isSuccess(diagManifest) &&
            diagManifest.success.status === "inconclusive"
        );
        assert.isTrue(
          Result.isSuccess(strictManifest) &&
            strictManifest.success.status === "verified"
        );
      })
  );
});
