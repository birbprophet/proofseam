import { mkdirSync, mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { basename, join } from "node:path";

import { NodeServices } from "@effect/platform-node";
import { assert, describe, it } from "@effect/vitest";
import * as V from "@proofseam/verifier";
import * as Arr from "effect/Array";
import * as Cause from "effect/Cause";
import * as Effect from "effect/Effect";
import * as Exit from "effect/Exit";
import * as Layer from "effect/Layer";
import { ChildProcess } from "effect/process";
import * as CPS from "effect/process/ChildProcessSpawner";
import * as Schema from "effect/Schema";
import * as Str from "effect/String";

type Code = V.VerifierDiagnosticCode;
type Cfg = Partial<V.Lean4VerifierConfig>;
type SpL = Layer.Layer<CPS.ChildProcessSpawner, never, CPS.ChildProcessSpawner>;
const S = "forbidden-syntax" as const;
const DW = process.platform === "darwin";
const LIN = process.platform === "linux";
const REQ_SB =
  DW ||
  (LIN &&
    (process.env.CI === "true" ||
      process.env.PROOFSEAM_REQUIRE_SANDBOX === "1"));
const MODE: V.SandboxMode = REQ_SB ? "strict" : "auto";
const OK = "theorem t : True := trivial\n";
const isStr = (a: unknown): a is string => typeof a === "string";

const verify = (src: string, ov: Cfg = {}, sp?: SpL) =>
  Effect.acquireUseRelease(
    Effect.sync(() => {
      const d = mkdtempSync(join(tmpdir(), "ps241-"));
      mkdirSync(join(d, "ps"));
      writeFileSync(join(d, "ps", "m.lean"), src);
      return d;
    }),
    (d) => {
      const c = { projectDir: d, workspaceDir: d, sandboxMode: MODE, ...ov };
      const l0 = V.makeLean4VerifierLayer(c);
      const l = (sp ? l0.pipe(Layer.provide(sp)) : l0).pipe(
        Layer.provide(NodeServices.layer)
      );
      const r = { moduleName: "ps.m", specHash: "unpinned" as const };
      const eff = Effect.flatMap(V.VerifierBackend, (b) =>
        b.verifyModule({ ...r, sourcePath: "ps/m.lean" })
      );
      return Effect.exit(eff.pipe(Effect.provide(l)));
    },
    (d) => Effect.sync(() => rmSync(d, { recursive: true, force: true }))
  );
const failWith = (e: Exit.Exit<unknown, unknown>, re: RegExp, code: Code) => {
  if (!Exit.isFailure(e)) return assert.fail("expected failure");
  const err = Cause.squash(e.cause);
  if (!Schema.is(V.VerifierError)(err)) return assert.fail(String(err));
  assert.strictEqual(err.code, code, err.message);
  assert.match(err.message, re);
};
const okVal = <A>(e: Exit.Exit<A, unknown>): A =>
  Exit.isSuccess(e) ? e.value : assert.fail(String(Cause.squash(e.cause)));

const ESCAPES: ReadonlyArray<readonly [string, string, Code, RegExp]> = [
  ["sorry", "theorem t : False := sorry\n", S, /sorry/],
  ["sorryAx", "theorem t : False := sorryAx False false\n", S, /sorryAx/],
  ["admit", "theorem t : False := by admit\n", S, /admit/],
  [
    "axiom",
    "axiom a : False\ntheorem t : False := a\n",
    "unexpected-axiom",
    /axioms: a/,
  ],
  ["opaque", "opaque o : Nat\n", "opaque-declaration", /opaque/],
  ["native_decide", "theorem t : 2 + 2 = 4 := by native_decide\n", S, /native/],
  ["+native", "theorem t : 2 + 2 = 4 := by decide +native\n", S, /native/],
  [
    "macro_rules",
    "macro_rules | `(tactic| trivial) => `(tactic| rfl)\n",
    S,
    /forbidden command/,
  ],
  [
    "elab_rules",
    "elab_rules : tactic | `(tactic| trivial) => pure ()\n",
    S,
    /forbidden command/,
  ],
  ["run_cmd", "run_cmd pure ()\n", S, /forbidden command/],
  ["run_elab", "run_elab pure ()\n", S, /forbidden command/],
  ["run_meta", "run_meta pure ()\n", S, /forbidden command/],
  ["initialize", "initialize pure ()\n", S, /forbidden command/],
  ["builtin_initialize", "builtin_initialize pure ()\n", S, /forbidden/],
  [
    "implemented_by",
    "def a (n : Nat) := n\n@[implemented_by a] def b (n : Nat) := n\n",
    S,
    /forbidden attr/,
  ],
  [
    "attribute [implemented_by",
    "def a (n : Nat) := n\ndef b (n : Nat) := n\nattribute [implemented_by a] b\n",
    S,
    /forbidden attr/,
  ],
  ["@[extern", '@[extern "c_f"] def f (n : Nat) := n\n', S, /forbidden attr/],
  [
    "attribute [extern",
    'def f (n : Nat) := n\nattribute [extern "c_f"] f\n',
    S,
    /forbidden attr/,
  ],
  ["#print", `${OK}#print t\n`, S, /print/],
];
const QUIET = `-- initialize run_cmd #print sorry\n/- @[extern "x"] implemented_by +native admit -/\ndef s := "builtin_initialize native_decide opaque axiom"\n${OK}`;

describe("@proofseam/verifier elaboration-escape blocklist #241", () => {
  describe.concurrent("fails closed outside comments", () => {
    for (const [label, src, code, re] of ESCAPES)
      it.live(`rejects ${label}`, () =>
        Effect.map(verify(src), (e) => failWith(e, re, code))
      );
  });
  it.live("admits escape spellings inside comments and strings", () =>
    Effect.map(verify(QUIET), (e) => {
      assert.strictEqual(okVal(e).theoremCount, 1);
    })
  );
});

describe("@proofseam/verifier lean -j thread bound and memory cap #241", () => {
  it.live("passes -j to every direct lean invocation", () =>
    Effect.gen(function* () {
      const seen: Array<ReadonlyArray<string>> = [];
      const cap: SpL = Layer.effect(
        CPS.ChildProcessSpawner,
        Effect.map(CPS.ChildProcessSpawner, (r) =>
          CPS.make((c) => {
            if (c._tag !== "StandardCommand") return r.spawn(c);
            const argv = [c.command, ...Arr.filter(c.args, isStr)];
            seen.push(argv);
            if (basename(c.command) !== "leanc") return r.spawn(c);
            return r.spawn(ChildProcess.make("/usr/bin/false", [], c.options));
          })
        )
      );
      const ev =
        okVal(yield* verify(OK, { timeoutMs: 300_000 }, cap)).claims[0]
          ?.evidence ?? "";
      assert.match(ev, DW ? /mem=watchdog; sandbox=/ : /mem=\w+; sandbox=/);
      const runs = Arr.flatMap(seen, (argv) => {
        const i = Arr.findFirstIndex(argv, Str.endsWith("/bin/lean"));
        return i._tag === "None" ? [] : [argv.slice(i.value + 1)];
      });
      const j = ["-j", String(V.LEAN_THREADS)];
      assert.isTrue(Arr.some(runs, Arr.contains("-c")), "driver compile");
      assert.isTrue(Arr.some(runs, Arr.contains("--run")), "interpreted run");
      for (const a of runs) assert.deepStrictEqual(a.slice(0, 2), j);
      assert.isAtLeast(V.LEAN_THREADS, 1);
    })
  );
  it.live("rejects a memory cap below the floor", () =>
    Effect.map(verify(OK, { memoryMaxMiB: 8 }), (e) =>
      failWith(e, /memoryMaxMiB/, "invalid-input")
    )
  );
  it.live.runIf(DW)(
    "kills lean once the process tree passes the watchdog cap",
    () =>
      Effect.map(verify(OK, { memoryMaxMiB: 64 }), (e) =>
        failWith(e, /memory cap 64 MiB exceeded/, "budget-exceeded")
      )
  );
});
