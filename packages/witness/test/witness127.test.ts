import { join } from "node:path";

import { assert, describe, it } from "@effect/vitest";
import * as W from "@proofseam/witness";
import * as A from "effect/Array";
import * as E from "effect/Effect";
import * as Str from "effect/String";

import * as T from "./helpers.ts";

const CFG = 'name = "mypkg"\n[[lean_lib]]\nname = "Root"\n';
const wrt = (d: string, rel: string, src: string) => T.F.wf(join(d, rel), src);

describe("Issue #127 barrel pruning and DAG deadlock", () => {
  it("classifies import-only Lean modules", () => {
    const yes = [
      "import Foo\n",
      "import Foo.Bar\nimport Baz\n",
      "\n \n-- c\nimport A.B\n\n-- standalone comment\nimport Baz.Qux\n",
      "import A.B \r\n-- comment\r\n\r\n",
      "import A_B.C'\n",
      "import publicFoo\nimport imported\nimport allFoo\nimport metaData\n",
    ];
    for (const src of yes)
      assert.strictEqual(W.isImportOnlyLean(src), true, src);
    const no = [
      "",
      "   \n",
      "import\n",
      "import all\n",
      "import all Foo\n",
      "\timport Root.Leaf\n",
      "import\tRoot.Leaf\n",
      "import Root.Leaf\t\n",
      " \timport Root.Leaf\n",
      "\n\t\nimport Root.Leaf\n",
      "--\tcomment\nimport Root.Leaf\n",
      "import public\n",
      "import meta\n",
      "import module\n",
      "import prelude\n",
      "import import\n",
      "import public.Foo\n",
      "import meta.Foo\n",
      "import module.Foo\n",
      "import prelude.Foo\n",
      "import all.Foo\n",
      "import import.Foo\n",
      "module\nimport Foo\n",
      "prelude\nimport Init\n",
      "public import Foo\n",
      "meta import Foo\n",
      "public meta import Foo\n",
      "import/- 0 -/ Root.Other\n",
      "/- comment -/\nimport Foo\n",
      "import Foo /- comment -/\n",
      "import Foo -- inline\n",
      "-- only\n",
      "def x := 1\n",
      "import Foo\ndef x := 1\n",
      "theorem t : True := trivial\n",
      "import Foo\nopen Foo\n",
      "import Foo\nnamespace X\nend X\n",
      "import Foo\nset_option pp.all true\n",
      "import Foo\n#check Nat\n",
      'import Foo\ndef s := "hi"\n',
      "import Foo\n/- unclosed",
      "import Foo.Bar baz\n",
      "private import Foo\n",
      "module module\nimport Foo\n",
      "prelude prelude\nimport Foo\n",
      "import Foo\nimport\n",
      "@[inline] def f := 1\n",
      "import «Foo»\n",
      'import Foo\n#eval "x"\n',
    ];
    for (const src of no)
      assert.strictEqual(W.isImportOnlyLean(src), false, src);
    assert.strictEqual(
      W.isImportOnlyLean('import Init\n"not a command"'),
      false
    );
    assert.strictEqual(W.isImportOnlyLean("import Init\n'a'"), false);
    assert.strictEqual(
      W.isImportOnlyLean("/- /- nested -/ -/\nimport Init"),
      false
    );
    assert.strictEqual(W.isImportOnlyLean("/- unclosed\nimport Init"), false);
  });

  it.live("prunes unchanged and additive import-only barrels", () =>
    T.F.withLakePair("ps127-0-", CFG, (b0, h0) =>
      T.F.withLakePair("ps127-1-", CFG, (b1, h1) =>
        E.gen(function* () {
          const broken = 'def broken : Nat := "not a nat"\n';
          const leaf0 =
            "def v : Nat := 1\ntheorem t (x : Nat) : x + v > x := by unfold v; omega\n";
          const leaf1 =
            "def v : Nat := 1\ntheorem t (x : Nat) : x + v >= 0 := by unfold v; omega\n";
          const root = "import Root.Leaf\nimport Root.UntouchedBroken\n";
          for (const d of [b0, h0]) {
            wrt(d, "Root/Leaf.lean", d === b0 ? leaf0 : leaf1);
            wrt(d, "Root/UntouchedBroken.lean", broken);
            wrt(d, "Root.lean", root);
          }
          const r0 = yield* W.diffLeanSpecs({
            basePath: b0,
            headPath: h0,
            projectDir: h0,
          });
          assert.strictEqual(T.sum(r0), "SILENT_WEAKENING/true");
          const f = T.F.finding(r0, "t") ?? T.F.finding(r0, "Root.Leaf.t");
          assert.strictEqual(f?.direction, "weaker");

          const leaf = "theorem ok : True := trivial\n";
          const newLeaf = "def added : Nat := 1\n";
          const rootBase = "import Root.Leaf\nimport Root.UntouchedBroken\n";
          const rootHead =
            "import Root.Leaf\nimport Root.NewLeaf\nimport Root.UntouchedBroken\n";
          for (const [d, rootSrc] of [
            [b1, rootBase],
            [h1, rootHead],
          ] as const) {
            wrt(d, "Root/Leaf.lean", leaf);
            wrt(d, "Root/UntouchedBroken.lean", broken);
            wrt(d, "Root.lean", rootSrc);
          }
          wrt(h1, "Root/NewLeaf.lean", newLeaf);
          const r1 = yield* W.diffLeanSpecs({
            basePath: b1,
            headPath: h1,
            projectDir: h1,
          });
          assert.strictEqual(r1.verdict, "REFACTOR_ONLY");
          const a =
            T.F.finding(r1, "added") ?? T.F.finding(r1, "Root.NewLeaf.added");
          assert.strictEqual(a?.direction, "added");
        })
      )
    )
  );

  it.live("fails closed on import-removing barrels", () =>
    T.F.withLakePair("ps127-2-", CFG, (b, h) =>
      E.gen(function* () {
        const leaf = "theorem ok : True := trivial\n";
        const broken = 'def broken : Nat := "not a nat"\n';
        wrt(b, "Root/Leaf.lean", leaf);
        wrt(b, "Root/Dropped.lean", broken);
        wrt(b, "Root.lean", "import Root.Leaf\nimport Root.Dropped\n");
        wrt(h, "Root/Leaf.lean", leaf);
        wrt(h, "Root/Dropped.lean", broken);
        wrt(h, "Root.lean", "import Root.Leaf\n");
        const exit = yield* W.diffLeanSpecs({
          basePath: b,
          headPath: h,
          projectDir: h,
        }).pipe(E.exit);
        assert.strictEqual(exit._tag, "Failure");
      })
    )
  );

  it.live("fails closed when a retained barrel import is deleted", () =>
    T.F.withLakePair("ps127-6-", CFG, (b, h) =>
      E.gen(function* () {
        for (const d of [b, h]) wrt(d, "Root.lean", "import Root.Leaf\n");
        wrt(b, "Root/Leaf.lean", "import Init\n");
        const err = yield* W.diffLeanSpecs({
          basePath: b,
          headPath: h,
          projectDir: h,
        }).pipe(E.flip);
        assert.strictEqual(err._tag, "WitnessError");
      })
    )
  );

  it.live("fails closed when a barrel adds an unresolved import", () =>
    T.F.withLakePair("ps127-5-", CFG, (b, h) =>
      E.gen(function* () {
        wrt(b, "Root.lean", "import Init\n");
        wrt(h, "Root.lean", "import Init\nimport Missing.NonExistent\n");
        const err = yield* W.diffLeanSpecs({
          basePath: b,
          headPath: h,
          projectDir: h,
        }).pipe(E.flip);
        assert.strictEqual(err._tag, "WitnessError");
      })
    )
  );

  it.live(
    "detects payload declarations newly reachable through a pre-existing barrel",
    () =>
      T.F.withLakePair("ps127-7-", CFG, (b, h) =>
        E.gen(function* () {
          for (const d of [b, h]) {
            wrt(d, "Root/A.lean", "def a : Nat := 1\n");
            wrt(d, "Root/Barrel.lean", "import Root.Payload\n");
            wrt(d, "Root/Payload.lean", "axiom payloadAx : False\n");
          }
          wrt(b, "Root.lean", "import Root.A\n");
          wrt(h, "Root.lean", "import Root.A\nimport Root.Barrel\n");
          const r = yield* W.diffLeanSpecs({
            basePath: b,
            headPath: h,
            projectDir: h,
          });
          assert.strictEqual(T.sum(r), "SILENT_WEAKENING/true");
          const f =
            T.F.finding(r, "payloadAx") ??
            T.F.finding(r, "Root.Payload.payloadAx");
          assert.strictEqual(f?.declKind, "axiom");
          assert.strictEqual(f?.kind, "SILENT_WEAKENING");
          assert.strictEqual(f?.direction, "weaker");
        })
      )
  );

  it.live(
    "detects payload newly reachable from a changed declaring module",
    () =>
      T.F.withLakePair("ps127-10-", CFG, (b, h) =>
        E.gen(function* () {
          for (const d of [b, h]) {
            wrt(d, "Root/Barrel.lean", "import Root.Payload\n");
            wrt(d, "Root/Payload.lean", "axiom payloadAx : False\n");
          }
          wrt(b, "Root.lean", "def x : Nat := 1\n");
          wrt(h, "Root.lean", "import Root.Barrel\ndef x : Nat := 1\n");
          const r = yield* W.diffLeanSpecs({
            basePath: b,
            headPath: h,
            projectDir: h,
          });
          assert.strictEqual(T.sum(r), "SILENT_WEAKENING/true");
          const f =
            T.F.finding(r, "payloadAx") ??
            T.F.finding(r, "Root.Payload.payloadAx");
          assert.strictEqual(f?.declKind, "axiom");
          assert.strictEqual(f?.kind, "SILENT_WEAKENING");
          assert.strictEqual(f?.direction, "weaker");
        })
      )
  );

  it.live("fails closed on a newly introduced barrel import cycle", () =>
    T.F.withLakePair("ps127-8-", CFG, (b, h) =>
      E.gen(function* () {
        for (const d of [b, h]) {
          wrt(d, "Root/A.lean", "def a : Nat := 1\n");
          wrt(d, "Root/Subbarrel.lean", "import Root\n");
        }
        wrt(b, "Root.lean", "import Root.A\n");
        wrt(h, "Root.lean", "import Root.A\nimport Root.Subbarrel\n");
        const err = yield* W.diffLeanSpecs({
          basePath: b,
          headPath: h,
          projectDir: h,
        }).pipe(E.flip);
        assert.strictEqual(err._tag, "WitnessError");
        assert.isTrue(
          Str.includes("Lean import cycle: Root -> Root.Subbarrel -> Root")(
            err.message
          )
        );
      })
    )
  );

  it.live("fails closed on a newly introduced barrel self-import cycle", () =>
    T.F.withLakePair("ps127-9-", CFG, (b, h) =>
      E.gen(function* () {
        for (const d of [b, h]) wrt(d, "Root/A.lean", "def a : Nat := 1\n");
        wrt(b, "Root.lean", "import Root.A\n");
        wrt(h, "Root.lean", "import Root.A\nimport Root\n");
        const err = yield* W.diffLeanSpecs({
          basePath: b,
          headPath: h,
          projectDir: h,
        }).pipe(E.flip);
        assert.strictEqual(err._tag, "WitnessError");
        assert.isTrue(
          Str.includes("Lean import cycle: Root -> Root")(err.message)
        );
      })
    )
  );

  it.live("visits downstream declarers of pruned barrels", () =>
    T.F.withLakePair("ps127-3-", CFG, (b, h) =>
      E.gen(function* () {
        const leaf0 = "def val : Nat := 1\ntheorem t : val = 1 := rfl\n";
        const leaf1 = "def val : Nat := 2\ntheorem t : val = 2 := rfl\n";
        const root = "import Root.Leaf\n";
        const down =
          "import Root\ntheorem d : Root.Leaf.val = 1 := Root.Leaf.t\n";
        for (const [d, leaf] of [
          [b, leaf0],
          [h, leaf1],
        ] as const) {
          wrt(d, "Root/Leaf.lean", leaf);
          wrt(d, "Root.lean", root);
          wrt(d, "Root/Downstream.lean", down);
        }
        const exit = yield* W.diffLeanSpecs({
          basePath: b,
          headPath: h,
          projectDir: h,
        }).pipe(E.exit);
        assert.strictEqual(exit._tag, "Failure");
      })
    )
  );

  it.live("compiles multi-wave module graph across topological waves", () =>
    T.F.withLakePair("ps127-4-", CFG, (b, h) =>
      E.gen(function* () {
        const n = 5;
        const mods = [] as Array<string>;
        for (let i = 1; i <= n; i += 1) mods.push(`import Root.M${String(i)}`);
        const root = A.join(mods, "\n") + "\n";
        for (const [d, v] of [
          [b, 1],
          [h, 2],
        ] as const) {
          wrt(d, "Root/M1.lean", `def v : Nat := ${String(v)}\n`);
          wrt(d, "Root.lean", root);
          for (let i = 2; i <= n; i += 1)
            wrt(
              d,
              `Root/M${String(i)}.lean`,
              `import Root.M1\ndef x${String(i)} : Nat := ${String(i)}\n`
            );
        }
        const r = yield* W.diffLeanSpecs({
          basePath: b,
          headPath: h,
          projectDir: h,
        });
        assert.strictEqual(r.verdict, "UNCOVERED_CHANGE");
        assert.isTrue(r.findings.length > 0);
        const f = T.F.finding(r, "v") ?? T.F.finding(r, "Root.M1.v");
        assert.strictEqual(f?.kind, "UNCOVERED_CHANGE");
        assert.strictEqual(f?.direction, "incomparable");
      })
    )
  );
});
