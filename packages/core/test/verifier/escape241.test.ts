import { basename } from "node:path";

import { afterAll, assert, describe, it } from "@effect/vitest";
import * as V from "@proofseam/core/verifier";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Layer from "effect/Layer";
import { ChildProcess } from "effect/process";
import * as CPS from "effect/process/ChildProcessSpawner";
import * as Str from "effect/String";

import {
  cleanupVerifierHarness,
  type Code,
  DW,
  isStr,
  okVal,
  vh,
} from "./verifier-harness.ts";

afterAll(cleanupVerifierHarness);

type Cfg = Partial<V.Lean4VerifierConfig>;
type SpL = Layer.Layer<CPS.ChildProcessSpawner, never, CPS.ChildProcessSpawner>;
const S = "forbidden-syntax" as const;
const OK = "theorem t : True := trivial\n";
const verify = (src: string, ov: Cfg = {}, sp?: SpL) =>
  vh.verifyTemp(
    "m",
    [["ps/m.lean", src]],
    sp === undefined ? { ov } : { ov, sp }
  );
const failWith = (e: Parameters<typeof vh.failRe>[0], re: RegExp, code: Code) =>
  vh.failRe(e, re, code);

const eCode = (c: string): Code => {
  if (c === "unexpected-axiom") return "unexpected-axiom";
  if (c === "opaque-declaration") return "opaque-declaration";
  return S;
};
const ESCAPES: ReadonlyArray<readonly [string, string, Code, RegExp]> = Arr.map(
  [
    "sorry ;; theorem t : False := sorry\n ;; forbidden-syntax ;; sorry",
    "sorryAx ;; theorem t : False := sorryAx False false\n ;; forbidden-syntax ;; sorryAx",
    "admit ;; theorem t : False := by admit\n ;; forbidden-syntax ;; admit",
    "axiom ;; axiom a : False\ntheorem t : False := a\n ;; unexpected-axiom ;; axioms: a",
    "opaque ;; opaque o : Nat\n ;; opaque-declaration ;; opaque",
    "native_decide ;; theorem t : 2 + 2 = 4 := by native_decide\n ;; forbidden-syntax ;; native",
    "+native ;; theorem t : 2 + 2 = 4 := by decide +native\n ;; forbidden-syntax ;; native",
    "macro_rules ;; macro_rules | `(tactic| trivial) => `(tactic| rfl)\n ;; forbidden-syntax ;; forbidden command",
    "elab_rules ;; elab_rules : tactic | `(tactic| trivial) => pure ()\n ;; forbidden-syntax ;; forbidden command",
    "run_cmd ;; run_cmd pure ()\n ;; forbidden-syntax ;; forbidden command",
    "run_elab ;; run_elab pure ()\n ;; forbidden-syntax ;; forbidden command",
    "run_meta ;; run_meta pure ()\n ;; forbidden-syntax ;; forbidden command",
    "initialize ;; initialize pure ()\n ;; forbidden-syntax ;; forbidden command",
    "builtin_initialize ;; builtin_initialize pure ()\n ;; forbidden-syntax ;; forbidden",
    "implemented_by ;; def a (n : Nat) := n\n@[implemented_by a] def b (n : Nat) := n\n ;; forbidden-syntax ;; forbidden attr",
    "attribute [implemented_by ;; def a (n : Nat) := n\ndef b (n : Nat) := n\nattribute [implemented_by a] b\n ;; forbidden-syntax ;; forbidden attr",
    '@[extern ;; @[extern "c_f"] def f (n : Nat) := n\n ;; forbidden-syntax ;; forbidden attr',
    'attribute [extern ;; def f (n : Nat) := n\nattribute [extern "c_f"] f\n ;; forbidden-syntax ;; forbidden attr',
    "#print ;; theorem t : True := trivial\n#print t\n ;; forbidden-syntax ;; print",
  ],
  (r) => {
    const [l, src = "", c = S, re = ""] = Str.split(" ;; ")(r);
    return [l, src, eCode(c), new RegExp(re)] as const;
  }
);
const QUIET = `-- initialize run_cmd #print sorry\n/- @[extern "x"] implemented_by +native admit -/\ndef s := "builtin_initialize native_decide opaque axiom"\n${OK}`;

describe("@proofseam/core/verifier elaboration-escape blocklist #241", () => {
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

describe("@proofseam/core/verifier lean -j thread bound and memory cap #241", () => {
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
      const driverCache = V.makeLeanDriverCache();
      try {
        const ev =
          okVal(yield* verify(OK, { timeoutMs: 300_000, driverCache }, cap))
            .claims[0]?.evidence ?? "";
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
      } finally {
        driverCache.dispose();
      }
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
