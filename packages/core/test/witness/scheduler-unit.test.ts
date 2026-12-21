import * as fs from "node:fs";
import { join } from "node:path";

import { assert, describe, it } from "@effect/vitest";
import * as W from "@proofseam/core/witness";
import * as A from "effect/Array";
import * as Def from "effect/Deferred";
import * as E from "effect/Effect";
import * as Fiber from "effect/Fiber";
import * as Str from "effect/String";

import { H, sum } from "./helpers.ts";

const {
  diffPaths: dP,
  eq,
  finding: fd,
  installFakeElan: fE,
  wf,
  withElanHome: wEH,
  withLakePair: wLP,
  withTempDir: td,
  writeTree: wt,
} = H;
const MULTI =
  'name = "layerpkg"\n[[lean_lib]]\nname = "SharedPkg"\n[[lean_lib]]\nname = "Root"\n';
const onCycle = (m: string) => m;
const c1 = { concurrency: 1 } as const;
const nd = (
  id: string,
  deps: ReadonlyArray<string> = [],
  label = Str.replace(/^[ubh]:/, "")(id)
): W.DagNode => ({ id, label, deps });
const mk = () => Def.make<void>();
const { scheduleDag, verifyStatementImmutability } = W;

describe("Unified dependency scheduler", () => {
  it.effect(
    "runs fast depth-2 and dirty branches while slow shared sibling runs",
    () =>
      E.gen(function* () {
        const [ss, rs, ld, hd] = yield* E.all([mk(), mk(), mk(), mk()], c1);
        const ev: Array<string> = [];
        const nodes = [
          nd("u:SlowShared"),
          nd("u:FastShared"),
          nd("b:Mid", ["u:FastShared"]),
          nd("b:Leaf", ["b:Mid"]),
          nd("h:Dirty", ["u:FastShared"]),
          nd("b:Root", ["u:SlowShared", "b:Leaf"]),
        ];
        const fb = yield* E.forkChild(
          scheduleDag({
            nodes,
            onCycle,
            run: (n) =>
              E.gen(function* () {
                ev.push(`start:${n.id}`);
                if (n.id === "u:SlowShared") {
                  yield* Def.succeed(ss, undefined);
                  yield* Def.await(rs);
                }
                ev.push(`end:${n.id}`);
                if (n.id === "b:Leaf") yield* Def.succeed(ld, undefined);
                if (n.id === "h:Dirty") yield* Def.succeed(hd, undefined);
              }),
          })
        );
        yield* E.all([Def.await(ss), Def.await(ld), Def.await(hd)], {
          concurrency: 3,
        });
        assert.isFalse(
          ev.includes("end:u:SlowShared") || ev.includes("start:b:Root")
        );
        assert.isTrue(ev.includes("end:b:Leaf") && ev.includes("end:h:Dirty"));
        yield* Def.succeed(rs, undefined);
        yield* Fiber.join(fb);
        assert.isTrue(
          ev.includes("end:u:SlowShared") && ev.includes("end:b:Root")
        );
        assert.isBelow(
          ev.indexOf("end:b:Leaf"),
          ev.indexOf("end:u:SlowShared")
        );
        assert.isBelow(
          ev.indexOf("end:h:Dirty"),
          ev.indexOf("end:u:SlowShared")
        );
        assert.isBelow(
          ev.indexOf("end:u:SlowShared"),
          ev.indexOf("start:b:Root")
        );
      })
  );

  it.effect("fails closed on compile errors and interrupts siblings", () =>
    E.gen(function* () {
      const [ss, si] = yield* E.all([mk(), mk()], c1);
      const st: Array<string> = [];
      const nodes = [
        nd("u:Slow"),
        nd("u:Broken"),
        nd("b:WaitBroken", ["u:Broken"]),
        nd("b:WaitBoth", ["u:Slow", "u:Broken"]),
      ];
      const err = yield* scheduleDag({
        nodes,
        onCycle,
        run: (n) =>
          E.gen(function* () {
            st.push(n.id);
            if (n.id === "u:Slow") {
              yield* Def.succeed(ss, undefined);
              return yield* E.never.pipe(
                E.onInterrupt(() => Def.succeed(si, undefined))
              );
            }
            if (n.id === "u:Broken") {
              yield* Def.await(ss);
              return yield* E.fail("compile Broken failed");
            }
          }),
      }).pipe(E.flip);
      eq(err, "compile Broken failed");
      yield* Def.await(si);
      assert.isFalse(st.includes("b:WaitBroken") || st.includes("b:WaitBoth"));
    })
  );

  it.effect(
    "rejects import cycles and duplicate node ids before spawning tasks",
    () =>
      E.gen(function* () {
        let ran = 0;
        const run = () =>
          E.sync(() => {
            ran += 1;
          });
        for (const [nodes, exp] of [
          [
            [nd("b:A", ["b:B"]), nd("b:B", ["b:C"]), nd("b:C", ["b:A"])],
            "Lean import cycle: A -> B -> C -> A",
          ],
          [[nd("u:X", ["u:X"])], "Lean import cycle: X -> X"],
          [
            [
              nd("u:Ok"),
              nd("b:Leaf", ["u:Ok"]),
              nd("b:A", ["b:B"]),
              nd("b:B", ["b:A"]),
            ],
            "Lean import cycle: A -> B -> A",
          ],
          [
            [nd("u:Dup"), nd("u:Dup"), nd("b:Child", ["u:Dup"])],
            "Duplicate DAG node id: u:Dup",
          ],
        ] as const)
          eq(yield* scheduleDag({ nodes, run, onCycle }).pipe(E.flip), exp);
        const big = Array.from({ length: 60 }, (_, i) =>
          nd(`b:M${i}`, [`b:M${(i + 1) % 60}`])
        );
        const cb = yield* scheduleDag({ nodes: big, run, onCycle }).pipe(
          E.flip
        );
        assert.isTrue(Str.startsWith("Lean import cycle: M0 -> M1 -> ")(cb));
        assert.include(cb, "... (+44 more) -> M0");
        assert.isAtMost(cb.length, 512);
        eq(ran, 0);
      })
  );

  it.live(
    "compiles layered cross-package and same-package shared modules",
    () =>
      wLP("ps-layer-", MULTI, (b, h) =>
        E.gen(function* () {
          for (const d of [b, h])
            wt(d, [
              ["SharedPkg/Base.lean", "def sharedVal : Nat := 7\n"],
              [
                "SharedPkg.lean",
                "import SharedPkg.Base\ndef sharedPlus (x : Nat) : Nat := x + sharedVal\n",
              ],
              [
                "Root/SamePkgShared.lean",
                "import SharedPkg\ndef samePkgVal (x : Nat) : Nat := sharedPlus x + 1\n",
              ],
              [
                "Root.lean",
                "import Root.Dirty\ntheorem top_ok (x : Nat) : sharedPlus x >= x := by unfold sharedPlus sharedVal; omega\n",
              ],
            ]);
          wf(
            join(b, "Root/Dirty.lean"),
            "import SharedPkg\nimport Root.SamePkgShared\ntheorem check_val (x : Nat) : samePkgVal x = x + 8 := by unfold samePkgVal sharedPlus sharedVal; omega\n"
          );
          wf(
            join(h, "Root/Dirty.lean"),
            "import SharedPkg\nimport Root.SamePkgShared\ntheorem check_val (x : Nat) : samePkgVal x >= x := by unfold samePkgVal sharedPlus sharedVal; omega\n"
          );
          const df = yield* dP(b, h, h);
          eq(
            `${sum(df)}/${fd(df, "check_val")?.direction}`,
            "SILENT_WEAKENING/true/weaker"
          );
          const im = yield* verifyStatementImmutability({
            basePath: b,
            headPath: h,
            projectDir: h,
          });
          eq(im.immutable, false);
          assert.isTrue(
            A.some(im.violations, (v) => v.name === "check_val") &&
              A.some(
                im.entries,
                (e) => e.name === "top_ok" && e.status === "unchanged"
              )
          );
        })
      )
  );

  it.live(
    "rejects cyclic imports before Lean and allows inverted acyclic deps",
    () =>
      td("ps-cyc-preflight-", (d) =>
        E.gen(function* () {
          const [b, h, bb, hb, bi, hi] = [
            join(d, "b"),
            join(d, "h"),
            join(d, "bb"),
            join(d, "hb"),
            join(d, "bi"),
            join(d, "hi"),
          ];
          wt(b, [
            ["Ok.lean", "def ok : Nat := 1\n"],
            ["A.lean", "def a : Nat := 1\n"],
            ["B.lean", "def b : Nat := 1\n"],
          ]);
          wt(h, [
            ["Ok.lean", "def ok : Nat := 2\n"],
            ["A.lean", "import B\ndef a : Nat := 1\n"],
            ["B.lean", "import A\ndef b : Nat := 1\n"],
          ]);
          for (let i = 0; i < 60; i++) {
            const [nm, nx] = [
              `M${Str.padStart(2, "0")(String(i))}`,
              `M${Str.padStart(2, "0")(String((i + 1) % 60))}`,
            ];
            wf(join(bb, `${nm}.lean`), `def v${i} : Nat := 1\n`);
            wf(join(hb, `${nm}.lean`), `import ${nx}\ndef v${i} : Nat := 2\n`);
          }
          const { elan, sentinel } = fE(d, "lean-called");
          const [se, be] = yield* wEH(
            elan,
            E.all([dP(b, h).pipe(E.flip), dP(bb, hb).pipe(E.flip)], {
              concurrency: 2,
            })
          );
          assert.include(se.message, "Lean import cycle: A -> B -> A");
          assert.include(be.message, "Lean import cycle: M00 -> M01 -> ");
          assert.include(be.message, "... (+44 more) -> M00");
          assert.isAtMost(be.message.length, 512);
          assert.isFalse(fs.existsSync(sentinel));
          wt(bi, [
            ["B.lean", "def bVal : Nat := 1\n"],
            ["A.lean", "import B\ndef aVal (x : Nat) : Nat := x + bVal\n"],
          ]);
          wt(hi, [
            ["A.lean", "def aVal (x : Nat) : Nat := x + 1\n"],
            ["B.lean", "import A\ndef bVal : Nat := aVal 0\n"],
          ]);
          eq(sum(yield* dP(bi, hi)), "REFACTOR_ONLY/false");
        })
      )
  );
});
