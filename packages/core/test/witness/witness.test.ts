import { execFileSync } from "node:child_process";
import * as fs from "node:fs";
import { join } from "node:path";

import { assert, describe, it } from "@effect/vitest";
import * as W from "@proofseam/core/witness";
import * as A from "effect/Array";
import * as Cause from "effect/Cause";
import * as E from "effect/Effect";
import * as Exit from "effect/Exit";
import * as Rec from "effect/Record";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import {
  H,
  LEAN_DIR,
  LR_DECOYS,
  TC,
  dirSnap,
  sp,
  sum,
  toolchainBin,
} from "./helpers.ts";

const {
  diff,
  diffPaths: dP,
  eq,
  finding: fd,
  fw,
  rows,
  wf,
  withTempDir: td,
  writeLakeProject: wL,
  writeTree: wt,
} = H;
const mkP = (t: string, n: string, tc: string, cfg?: string) => {
  const d = join(t, n);
  fs.mkdirSync(join(d, ".git"), { recursive: true });
  wf(join(d, "lakefile.toml"), 'name = "P"\n');
  wf(join(d, "lean-toolchain"), `${tc}\n`);
  if (cfg) wf(join(d, ".git/config"), cfg);
  return d;
};
const snap = (d: string) => {
  const b = join(d, "proofseam-baseline.json");
  return `${fs.existsSync(b)}:${fs.existsSync(b) ? fs.readFileSync(b, "utf8") : ""}:${dirSnap(d)}`;
};
const cli = (d: string, xs: ReadonlyArray<string>) =>
  W.runCli(["analyze", "--cwd", d, ...xs]);
const cF = (d: string, a: string, m: string) =>
  E.exit(cli(d, sp(a))).pipe(E.map((x) => fw(x, m)));
const mF = (
  d: string,
  b: Record<string, unknown>,
  x: Record<string, unknown>,
  m: string
) =>
  E.exit(
    W.runAnalyze(Object.assign({ cwd: d, ...b }, x) as W.RunAnalyzeInput)
  ).pipe(E.map((e) => fw(e, m)));
const bad = (x: Exit.Exit<unknown, unknown>, s: S.Top) =>
  Exit.isFailure(x) && S.is(s)(Cause.squash(x.cause));
const [aL, bT] = [
  "theorem t : True := by sorry\n",
  "export const now = () => Date.now();\n",
];
const c2 = { concurrency: 2 } as const;

describe("@proofseam/core/witness sandbox & audit", () => {
  it.live(
    "blocks weaker arithmetic bound and runs multi-file Lake DAG with read-only deps",
    () =>
      td("psw-s2a-", (dir) =>
        E.gen(function* () {
          const bS = fs.readFileSync(
            join(LEAN_DIR, "proofseam/arith.lean"),
            "utf8"
          );
          const s0 = "saturatingAdd bound a b ≤ bound";
          const lk = yield* diff(
            bS,
            Str.replace(s0, `${s0} + 1`)(bS),
            LEAN_DIR
          );
          eq(`${lk.mode}/${sum(lk)}`, "lake/SILENT_WEAKENING/true");
          const [eD, bD, hD] = [join(dir, "e"), join(dir, "b"), join(dir, "h")];
          const eF = join(eD, "ExtDep/Val.lean");
          wf(eF, "namespace ExtDep\ndef base : Nat := 10\nend ExtDep\n");
          execFileSync(toolchainBin("lean"), [
            "-j",
            "1",
            "-R",
            eD,
            "-o",
            join(eD, "ExtDep/Val.olean"),
            eF,
          ]);
          const eN = fs.readdirSync(join(eD, "ExtDep")).length;
          for (const [d, lim, unc] of [
            [bD, 7, 1],
            [hD, 1, 2],
          ] as const)
            wL(d, 'name = "demo"\n[[lean_lib]]\nname = "Demo"\n', [
              ["Shared.lean", "namespace Demo\ndef pad : Nat := 2\nend Demo\n"],
              [
                "Core.lean",
                `import ExtDep.Val\nimport Shared\nnamespace Demo\ndef lim : Nat := ExtDep.base + pad + ${lim}\ndef clamp (x : Nat) : Nat := max x lim\ndef uncovered (x : Nat) : Nat := x + ${unc}\nend Demo\n`,
              ],
              [
                "Spec.lean",
                "import Core\nnamespace Demo\ntheorem clamp_ge (x : Nat) : clamp x ≥ lim := by unfold clamp; omega\nend Demo\n",
              ],
            ]);
          const r = yield* dP(`${bD}/`, `${hD}/`, hD, [eD]);
          const [cl, uc, lm] = [
            fd(r, "Demo.clamp_ge"),
            fd(r, "Demo.uncovered"),
            fd(r, "Demo.lim"),
          ];
          eq(
            `${r.mode}/${sum(r)}/${cl?.kind}/${A.contains(cl?.unfoldedDeps ?? [], "Demo.lim")}/${uc?.kind}/${(uc?.coveringTheorems ?? []).length}/${A.contains(lm?.coveringTheorems ?? [], "Demo.clamp_ge")}`,
            "lake/SILENT_WEAKENING/true/SILENT_WEAKENING/true/UNCOVERED_CHANGE/0/true"
          );
          eq(fs.readdirSync(join(eD, "ExtDep")).length, eN);
        })
      )
  );

  it.live("rejects untrusted toolchains and .git reads", () =>
    td("psw-test-", (tmp) =>
      E.gen(function* () {
        const [badP, gp] = [
          mkP(tmp, "bad", "evil/lean4:v0.0.1"),
          mkP(tmp, "gp", TC, "SECRET_CANARY_999"),
        ];
        const [e1, e2] = yield* E.all(
          [
            E.exit(diff("def a := 1\n", "def a := 2\n", badP)),
            E.exit(
              diff(
                "def a := 1\n",
                `def a : String := include_str "${join(gp, ".git/config")}"\n`,
                gp
              )
            ),
          ],
          c2
        );
        assert.isTrue(
          fw(e1, "Untrusted") &&
            (Exit.isFailure(e2) || e2.value.blocking) &&
            !Str.includes("SECRET_CANARY")(String(e2))
        );
      })
    )
  );

  it("preserves import edges after leading prelude", () => {
    assert.deepStrictEqual(
      W.parseImports(
        "prelude\nimport Foo\nimport Bar.Baz\ndef x := 1\nimport No"
      ),
      ["Foo", "Bar.Baz"]
    );
    assert.deepStrictEqual(
      W.parseImports("module\nprelude\npublic import all Foo\nmeta import Bar"),
      ["Foo", "Bar"]
    );
    for (const x of LR_DECOYS) assert.deepStrictEqual(W.leanReqs(x), []);
    assert.deepStrictEqual(W.leanReqs('require "scope" / "esc" from "../e"'), [
      "../e",
    ]);
  });

  it.live(
    "explains PROOFSEAM_* codes and enforces monotonic baseline CLI",
    () =>
      td("psw-dx-", (d) =>
        E.gen(function* () {
          const [ex, bd] = yield* E.all(
            [
              W.runCli(["explain", "PROOFSEAM_NONDETERMINISM"]),
              E.exit(W.runCli(["explain", "BAD"])),
            ],
            c2
          );
          assert.strictEqual(
            `${ex.exitCode}/${Str.includes("Before:")(ex.output)}/${Exit.isFailure(bd)}`,
            "0/true/true"
          );
          wt(d, [
            ["a.lean", aL],
            ["b.ts", bT],
          ]);
          assert.strictEqual(
            `${(yield* cli(d, ["--preview"])).exitCode}/${(yield* cli(d, ["--baseline", "init"])).exitCode}`,
            "0/0"
          );
          wf(join(d, "b.ts"), "export const now = (t: number) => t;\n");
          assert.isTrue(
            Str.includes("1 resolved, 1 remaining")(
              (yield* cli(d, ["--baseline", "update"])).output
            ) && (yield* cli(d, [])).exitCode === 0
          );
          wf(join(d, "c.ts"), "export const r = () => Math.random();\n");
          assert.strictEqual(
            `${(yield* cli(d, ["--baseline", "update"])).exitCode}/${(yield* cli(d, ["--baseline", "init"])).exitCode}`,
            "2/2"
          );
        })
      )
  );

  it.live("rejects preview+baseline conflicts before filesystem access", () =>
    td("psw83-", (d) =>
      E.gen(function* () {
        wt(d, [
          ["a.lean", aL],
          ["b.ts", bT],
        ]);
        const s0 = snap(d);
        for (const a of [
          "--preview --baseline init",
          "--baseline init --preview",
          "--preview --baseline=update",
          "--baseline=update --preview",
          "--preview --baseline-init",
          "--baseline-update --preview",
        ])
          assert.isTrue(
            (yield* cF(d, a, "Mutually exclusive")) &&
              (yield* cF(d, a, "--preview")) &&
              snap(d) === s0
          );
        type PW = {
          readonly cwd: string;
          readonly preview: true;
          readonly baselineMode: "init";
        };
        const noPW: [PW] extends [W.RunAnalyzeInput] ? false : true = true;
        eq(noPW, true);
        for (const [b, x] of [
          [{ preview: true }, { baselineMode: "init" }],
          [{ operation: "init" }, { preview: true }],
          [{ operation: "preview" }, { baselineMode: "update" }],
        ] as const)
          assert.isTrue((yield* mF(d, b, x, "--preview")) && snap(d) === s0);
        const miss = join(d, "missing");
        assert.isTrue(
          (yield* cF(
            miss,
            "--preview --baseline init",
            "Mutually exclusive"
          )) &&
            (yield* mF(
              miss,
              { preview: true },
              { baselineMode: "update" },
              "Mutually exclusive"
            )) &&
            !fs.existsSync(miss)
        );
        assert.isTrue(
          (yield* mF(
            d,
            {},
            { baselineMode: "bogus" },
            "Invalid baseline mode"
          )) &&
            (yield* cF(d, "--baseline bogus", "Invalid --baseline: bogus")) &&
            snap(d) === s0
        );
        eq(
          `${(yield* W.runAnalyze({ cwd: d, preview: true })).exitCode}/${(yield* W.runAnalyze({ cwd: d, operation: "preview" })).exitCode}/${(yield* cli(d, ["--preview"])).exitCode}/${snap(d) === s0}`,
          "0/0/0/true"
        );
        eq((yield* W.runAnalyze({ cwd: d, operation: "init" })).exitCode, 0);
        const s1 = snap(d);
        assert.isTrue(
          (yield* cF(d, "--preview --baseline update", "Mutually exclusive")) &&
            (yield* mF(
              d,
              { preview: true },
              { baselineMode: "update" },
              "Mutually exclusive"
            )) &&
            snap(d) === s1 &&
            (yield* cli(d, ["--preview"])).exitCode === 0 &&
            snap(d) === s1
        );
        wf(join(d, "b.ts"), "export const now = (t: number) => t;\n");
        eq(
          `${(yield* cli(d, ["--baseline=update"])).exitCode}/${(yield* W.runAnalyze({ cwd: d, operation: "check" })).exitCode}/${(yield* W.runAnalyze({ cwd: d })).exitCode}/${(yield* cli(d, ["--baseline", "init"])).exitCode}`,
          "0/0/0/2"
        );
        yield* td("psw83bad-", (md) =>
          E.gen(function* () {
            wt(md, [
              ["a.lean", aL],
              ["proofseam-baseline.json", "malformed\n"],
            ]);
            const sm = snap(md);
            assert.isTrue(
              (yield* cF(
                md,
                "--baseline update --preview",
                "Mutually exclusive"
              )) &&
                (yield* mF(
                  md,
                  { preview: true },
                  { baselineMode: "init" },
                  "Mutually exclusive"
                )) &&
                snap(md) === sm &&
                (yield* cli(md, ["--preview"])).exitCode === 0 &&
                Exit.isFailure(yield* E.exit(cli(md, []))) &&
                snap(md) === sm
            );
          })
        );
      })
    )
  );

  it.live(
    "rejects invalid preview/baseline flag forms and accepts free-text PR flags",
    () =>
      td("psw83x-", (d) =>
        E.gen(function* () {
          wf(join(d, "a.lean"), aL);
          const bf = join(d, "proofseam-baseline.json");
          const badF = rows(
            [
              "--baseline init --baseline update",
              "--baseline-init --baseline-update",
              "--baseline bogus --baseline-init",
              "--baseline-init --baseline init",
              "--baseline=init --baseline=update",
              "--baseline --preview --baseline-init",
              "--baseline",
              "--baseline=",
              `--baseline --cwd ${d}`,
              "--cwd",
              "--cwd --preview",
              "--preview=false",
              "--baseline-init=false",
              "--baseline-update=bogus",
              "--json=false --preview",
            ],
            " "
          );
          for (const xs of badF)
            assert.isTrue(
              bad(yield* E.exit(cli(d, xs)), W.WitnessError) &&
                !fs.existsSync(bf)
            );
          const badO = [
            { operation: "check", preview: true },
            { operation: "preview", preview: false },
            { operation: "init", baselineMode: "update" },
            { preview: "yes" },
            { operation: "__proto__" },
            { baselineMode: "constructor" },
            Rec.fromEntries([["__proto__", "preview"]]),
            Rec.fromEntries([["constructor", "init"]]),
          ];
          for (const o of badO)
            assert.isTrue(
              bad(
                yield* E.exit(W.resolveAnalyzeOperation(o)),
                W.AnalyzeError
              ) && !fs.existsSync(bf)
            );
          const pv = (xs: ReadonlyArray<string>) =>
            cli(d, ["--preview", ...xs]);
          for (const xs of [
            ["--pr-body", ""],
            ["--pr-title", ""],
            ["--pr-body="],
            ["--pr-title="],
            ["--pr-body", "- bullet"],
            ["--pr-body", "---\nsummary"],
            ["--pr-title", "- WIP"],
            ["--pr-body=- bullet", "--pr-title=- WIP"],
          ])
            assert.isTrue((yield* pv(xs)).exitCode === 0 && !fs.existsSync(bf));
          for (const a of [
            "--baseline --preview --baseline-init",
            "--baseline",
            "--baseline=",
            "--pr-body",
            "--pr-title",
          ])
            assert.isTrue(
              (yield* cF(d, `--preview ${a}`, "Unknown")) && !fs.existsSync(bf)
            );
          assert.isTrue(
            (yield* cF(
              d,
              "--preview --baseline -x",
              "Invalid --baseline: -x"
            )) &&
              !fs.existsSync(bf) &&
              fw(
                yield* E.exit(W.runCli(["analyze", "--cwd", "--preview"])),
                "Unknown"
              )
          );
          const mc = yield* E.exit(
            W.runCli(["analyze", "--cwd", "-missing-psw83", "--preview"])
          );
          assert.isTrue(
            fw(mc, "ENOENT") &&
              !Str.includes("Unknown")(String(mc)) &&
              !fs.existsSync(bf) &&
              (yield* pv([
                "--project",
                "-dir",
                "--theorem",
                "-thm",
                "--pr-body",
                "- bullet",
                "--pr-title",
                "- WIP",
              ])).exitCode === 0 &&
              !fs.existsSync(bf)
          );
        })
      )
  );
});

describe("findAmb unambiguous olean short-circuit", () => {
  const mkP2 = (m: string, im: ReadonlyArray<string>): W.AmbPlan => ({
    sh: [m],
    bD: [],
    hD: [],
    bSrc: (x) => (x === m ? x : undefined),
    hSrc: (x) => (x === m ? x : undefined),
    im: (x) => (x === m ? im : []),
  });
  it.live(
    "skips unambiguous oleans, catches conflicts, and handles duplicates and large files",
    () =>
      td("psw-amb-", (d) =>
        E.sync(() => {
          const ds = [join(d, "d1"), join(d, "d2"), join(d, "d3")];
          const [d1, d2] = [ds[0] ?? "", ds[1] ?? ""];
          wf(join(d1, "ExtA.olean"), "a-bytes");
          wf(join(d2, "ExtB.olean"), "b-bytes");
          const reads: Array<string> = [];
          const rf = (p: string) => {
            reads.push(p);
            return fs.readFileSync(p);
          };
          const pl = mkP2("LocalMod", ["ExtA", "ExtB", "MissingMod"]);
          eq(
            `${W.findAmb({ plan: pl, deps: [], readFile: rf })}${W.findAmb({ plan: pl, deps: [d1], readFile: rf })}/${reads.length}`,
            "/0"
          );
          eq(
            W.findAmb({
              plan: pl,
              deps: [d1, d2],
              readFile: () => {
                throw new Error("should not read unambiguous olean");
              },
            }),
            ""
          );
          wf(join(d1, "LocalMod.olean"), "conflict");
          eq(
            W.findAmb({ plan: pl, deps: [d1], readFile: rf }),
            `Ambiguous module LocalMod: project source conflicts with ${d1}`
          );
          eq(reads.length, 0);
          fs.rmSync(join(d1, "LocalMod.olean"));
          for (const x of ds)
            wf(join(x, "Dup.olean"), "identical-olean-payload");
          const dp = mkP2("LocalMod", ["Dup"]);
          eq(
            `${W.findAmb({ plan: dp, deps: ds, readFile: rf })}/${reads.length}`,
            "/3"
          );
          reads.length = 0;
          wf(join(d2, "Dup.olean"), "different-payload");
          eq(
            `${W.findAmb({ plan: dp, deps: ds, readFile: rf })}/${reads.length}`,
            `Ambiguous module Dup: distinct outputs at ${A.join(ds, ", ")}/2`
          );
          reads.length = 0;
          const pay = Buffer.alloc(4 * 1024 * 1024, 0x5a);
          const mods = ["Dep1", "Dep2", "Dep3", "Dep4"];
          for (const [i, m] of mods.entries())
            fs.writeFileSync(join(i % 2 === 0 ? d1 : d2, `${m}.olean`), pay);
          assert.strictEqual(
            `${W.findAmb({ plan: mkP2("LocalMod", mods), deps: [d1, d2], readFile: rf })}/${reads.length}`,
            "/0"
          );
        })
      )
  );
});
