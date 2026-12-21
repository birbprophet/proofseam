import * as fs from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";

import { assert, describe, it } from "@effect/vitest";
import * as W from "@proofseam/core/witness";
import * as A from "effect/Array";
import * as Def from "effect/Deferred";
import * as E from "effect/Effect";
import * as Fiber from "effect/Fiber";
import * as Str from "effect/String";

import * as T from "./helpers.ts";

const MULTI_CFG =
  'name = "layerpkg"\n[[lean_lib]]\nname = "SharedPkg"\n[[lean_lib]]\nname = "Root"\n';
const wrt = (d: string, rel: string, src: string) => T.F.wf(join(d, rel), src);

describe("Unified dependency scheduler", () => {
  it.effect(
    "runs fast depth-2 and dirty branches while slow depth-0 shared sibling is still running",
    () =>
      E.gen(function* () {
        const slowStarted = yield* Def.make<void>();
        const releaseSlow = yield* Def.make<void>();
        const leafDone = yield* Def.make<void>();
        const headDone = yield* Def.make<void>();
        const events: Array<string> = [];
        const nodes: ReadonlyArray<W.DagNode> = [
          { id: "u:SlowShared", label: "SlowShared", deps: [] },
          { id: "u:FastShared", label: "FastShared", deps: [] },
          { id: "b:Mid", label: "Mid", deps: ["u:FastShared"] },
          { id: "b:Leaf", label: "Leaf", deps: ["b:Mid"] },
          { id: "h:Dirty", label: "Dirty", deps: ["u:FastShared"] },
          { id: "b:Root", label: "Root", deps: ["u:SlowShared", "b:Leaf"] },
        ];
        const run = (n: W.DagNode) =>
          E.gen(function* () {
            events.push(`start:${n.id}`);
            if (n.id === "u:SlowShared") {
              yield* Def.succeed(slowStarted, undefined);
              yield* Def.await(releaseSlow);
            }
            events.push(`end:${n.id}`);
            if (n.id === "b:Leaf") yield* Def.succeed(leafDone, undefined);
            if (n.id === "h:Dirty") yield* Def.succeed(headDone, undefined);
          });
        const fiber = yield* E.forkChild(
          W.scheduleDag({ nodes, run, onCycle: (m) => m })
        );
        yield* Def.await(slowStarted);
        yield* Def.await(leafDone);
        yield* Def.await(headDone);
        assert.isFalse(events.includes("end:u:SlowShared"));
        assert.isFalse(events.includes("start:b:Root"));
        assert.isTrue(events.includes("end:b:Leaf"));
        assert.isTrue(events.includes("end:h:Dirty"));
        yield* Def.succeed(releaseSlow, undefined);
        yield* Fiber.join(fiber);
        assert.isTrue(events.includes("end:u:SlowShared"));
        assert.isTrue(events.includes("end:b:Root"));
        assert.isBelow(
          events.indexOf("end:b:Leaf"),
          events.indexOf("end:u:SlowShared")
        );
        assert.isBelow(
          events.indexOf("end:h:Dirty"),
          events.indexOf("end:u:SlowShared")
        );
        assert.isBelow(
          events.indexOf("end:u:SlowShared"),
          events.indexOf("start:b:Root")
        );
      })
  );

  it.effect(
    "fails closed on compilation errors and interrupts siblings without deadlocking",
    () =>
      E.gen(function* () {
        const slowStarted = yield* Def.make<void>();
        const slowInterrupted = yield* Def.make<void>();
        const started: Array<string> = [];
        const nodes: ReadonlyArray<W.DagNode> = [
          { id: "u:Slow", label: "Slow", deps: [] },
          { id: "u:Broken", label: "Broken", deps: [] },
          { id: "b:WaitBroken", label: "WaitBroken", deps: ["u:Broken"] },
          { id: "b:WaitBoth", label: "WaitBoth", deps: ["u:Slow", "u:Broken"] },
        ];
        const run = (n: W.DagNode) =>
          E.gen(function* () {
            started.push(n.id);
            if (n.id === "u:Slow") {
              yield* Def.succeed(slowStarted, undefined);
              return yield* E.never.pipe(
                E.onInterrupt(() => Def.succeed(slowInterrupted, undefined))
              );
            }
            if (n.id === "u:Broken") {
              yield* Def.await(slowStarted);
              return yield* E.fail("compile Broken failed");
            }
          });
        const err = yield* W.scheduleDag({
          nodes,
          run,
          onCycle: (m) => m,
        }).pipe(E.flip);
        assert.strictEqual(err, "compile Broken failed");
        yield* Def.await(slowInterrupted);
        assert.isFalse(started.includes("b:WaitBroken"));
        assert.isFalse(started.includes("b:WaitBoth"));
      })
  );

  it.effect(
    "rejects import cycles before spawning tasks using Lean import cycle format",
    () =>
      E.gen(function* () {
        let ran = 0;
        const run = () =>
          E.sync(() => {
            ran += 1;
          });
        const c1 = yield* W.scheduleDag({
          nodes: [
            { id: "b:A", label: "A", deps: ["b:B"] },
            { id: "b:B", label: "B", deps: ["b:C"] },
            { id: "b:C", label: "C", deps: ["b:A"] },
          ],
          run,
          onCycle: (m) => m,
        }).pipe(E.flip);
        assert.strictEqual(c1, "Lean import cycle: A -> B -> C -> A");
        const c2 = yield* W.scheduleDag({
          nodes: [{ id: "u:X", label: "X", deps: ["u:X"] }],
          run,
          onCycle: (m) => m,
        }).pipe(E.flip);
        assert.strictEqual(c2, "Lean import cycle: X -> X");
        const c3 = yield* W.scheduleDag({
          nodes: [
            { id: "u:Ok", label: "Ok", deps: [] },
            { id: "b:Leaf", label: "Leaf", deps: ["u:Ok"] },
            { id: "b:A", label: "A", deps: ["b:B"] },
            { id: "b:B", label: "B", deps: ["b:A"] },
          ],
          run,
          onCycle: (m) => m,
        }).pipe(E.flip);
        assert.strictEqual(c3, "Lean import cycle: A -> B -> A");
        const bigNodes = Array.from({ length: 60 }, (_, i) => ({
          id: `b:M${String(i)}`,
          label: `M${String(i)}`,
          deps: [`b:M${String((i + 1) % 60)}`],
        }));
        const cBig = yield* W.scheduleDag({
          nodes: bigNodes,
          run,
          onCycle: (m) => m,
        }).pipe(E.flip);
        assert.isTrue(Str.startsWith("Lean import cycle: M0 -> M1 -> ")(cBig));
        assert.include(cBig, "... (+44 more) -> M0");
        assert.isAtMost(cBig.length, 512);
        assert.strictEqual(ran, 0);
      })
  );

  it.effect(
    "rejects duplicate node ids fail-closed before spawning tasks",
    () =>
      E.gen(function* () {
        let ran = 0;
        const err = yield* W.scheduleDag({
          nodes: [
            { id: "u:Dup", label: "Dup", deps: [] },
            { id: "u:Dup", label: "Dup", deps: [] },
            { id: "b:Child", label: "Child", deps: ["u:Dup"] },
          ],
          run: () =>
            E.sync(() => {
              ran += 1;
            }),
          onCycle: (m) => m,
        }).pipe(E.flip);
        assert.strictEqual(err, "Duplicate DAG node id: u:Dup");
        assert.strictEqual(ran, 0);
      })
  );

  it.live(
    "compiles cross-package and same-package shared modules via layered LEAN_PATH",
    () =>
      T.F.withLakePair("ps-layer-", MULTI_CFG, (b, h) =>
        E.gen(function* () {
          for (const d of [b, h]) {
            wrt(d, "SharedPkg/Base.lean", "def sharedVal : Nat := 7\n");
            wrt(
              d,
              "SharedPkg.lean",
              "import SharedPkg.Base\ndef sharedPlus (x : Nat) : Nat := x + sharedVal\n"
            );
            wrt(
              d,
              "Root/SamePkgShared.lean",
              "import SharedPkg\ndef samePkgVal (x : Nat) : Nat := sharedPlus x + 1\n"
            );
          }
          wrt(
            b,
            "Root/Dirty.lean",
            "import SharedPkg\nimport Root.SamePkgShared\ntheorem check_val (x : Nat) : samePkgVal x = x + 8 := by unfold samePkgVal sharedPlus sharedVal; omega\n"
          );
          wrt(
            h,
            "Root/Dirty.lean",
            "import SharedPkg\nimport Root.SamePkgShared\ntheorem check_val (x : Nat) : samePkgVal x >= x := by unfold samePkgVal sharedPlus sharedVal; omega\n"
          );
          wrt(
            b,
            "Root.lean",
            "import Root.Dirty\ntheorem top_ok (x : Nat) : sharedPlus x >= x := by unfold sharedPlus sharedVal; omega\n"
          );
          wrt(
            h,
            "Root.lean",
            "import Root.Dirty\ntheorem top_ok (x : Nat) : sharedPlus x >= x := by unfold sharedPlus sharedVal; omega\n"
          );
          const diff = yield* W.diffLeanSpecs({
            basePath: b,
            headPath: h,
            projectDir: h,
          });
          assert.strictEqual(T.sum(diff), "SILENT_WEAKENING/true");
          const f = T.F.finding(diff, "check_val");
          assert.strictEqual(f?.direction, "weaker");
          const imm = yield* W.verifyStatementImmutability({
            basePath: b,
            headPath: h,
            projectDir: h,
          });
          assert.strictEqual(imm.immutable, false);
          assert.isTrue(A.some(imm.violations, (v) => v.name === "check_val"));
          assert.isTrue(
            A.some(
              imm.entries,
              (e) => e.name === "top_ok" && e.status === "unchanged"
            )
          );
        })
      )
  );

  it.live(
    "rejects cyclic imports with a bounded diagnostic before invoking Lean",
    () =>
      E.gen(function* () {
        const dir = fs.mkdtempSync(join(tmpdir(), "ps-cyc-preflight-"));
        const prevEnv = process.env.ELAN_HOME;
        try {
          const [b, h, bBig, hBig] = [
            join(dir, "b"),
            join(dir, "h"),
            join(dir, "bb"),
            join(dir, "hb"),
          ];
          wrt(b, "Ok.lean", "def ok : Nat := 1\n");
          wrt(h, "Ok.lean", "def ok : Nat := 2\n");
          wrt(b, "A.lean", "def a : Nat := 1\n");
          wrt(h, "A.lean", "import B\ndef a : Nat := 1\n");
          wrt(b, "B.lean", "def b : Nat := 1\n");
          wrt(h, "B.lean", "import A\ndef b : Nat := 1\n");
          for (let i = 0; i < 60; i += 1) {
            const name = `M${Str.padStart(2, "0")(String(i))}`;
            const next = `M${Str.padStart(2, "0")(String((i + 1) % 60))}`;
            wrt(bBig, `${name}.lean`, `def v${String(i)} : Nat := 1\n`);
            wrt(
              hBig,
              `${name}.lean`,
              `import ${next}\ndef v${String(i)} : Nat := 2\n`
            );
          }
          const sentinel = join(dir, "lean-called");
          const bin = join(dir, `elan/toolchains/${T.TC_DIR}/bin`);
          for (const n of ["lean", "leanc", "lake"]) {
            T.F.wf(
              join(bin, n),
              `#!/bin/sh\nprintf x >> ${sentinel}\nexit 99\n`
            );
            fs.chmodSync(join(bin, n), 0o755);
          }
          process.env.ELAN_HOME = join(dir, "elan");
          const smallErr = yield* W.diffLeanSpecs({
            basePath: b,
            headPath: h,
          }).pipe(E.flip);
          const bigErr = yield* W.diffLeanSpecs({
            basePath: bBig,
            headPath: hBig,
          }).pipe(E.flip);
          assert.isTrue(
            Str.includes("Lean import cycle: A -> B -> A")(smallErr.message)
          );
          assert.isTrue(
            Str.includes("Lean import cycle: M00 -> M01 -> ")(bigErr.message)
          );
          assert.isTrue(Str.includes("... (+44 more) -> M00")(bigErr.message));
          assert.isAtMost(bigErr.message.length, 512);
          assert.isFalse(fs.existsSync(sentinel));
        } finally {
          delete process.env.ELAN_HOME;
          if (prevEnv !== undefined) process.env.ELAN_HOME = prevEnv;
          fs.rmSync(dir, { recursive: true, force: true });
        }
      })
  );

  it.live(
    "preserves independent acyclic ordering when base and head invert module dependencies",
    () =>
      T.F.withTempDir("ps-acyc-inv-", (dir) =>
        E.gen(function* () {
          const [b, h] = [join(dir, "b"), join(dir, "h")];
          wrt(b, "B.lean", "def bVal : Nat := 1\n");
          wrt(b, "A.lean", "import B\ndef aVal (x : Nat) : Nat := x + bVal\n");
          wrt(h, "A.lean", "def aVal (x : Nat) : Nat := x + 1\n");
          wrt(h, "B.lean", "import A\ndef bVal : Nat := aVal 0\n");
          const r = yield* W.diffLeanSpecs({ basePath: b, headPath: h });
          assert.strictEqual(T.sum(r), "REFACTOR_ONLY/false");
        })
      )
  );
});
