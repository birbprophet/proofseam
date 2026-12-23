import { execFile } from "node:child_process";
import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";
import { promisify } from "node:util";

import { assert, it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import { KERNEL_PIN, OLEAN_INSPECTOR } from "@proofseam/core/verifier";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Str from "effect/String";

const exec = promisify(execFile);
const elan = process.env.ELAN_HOME;
const LEAN = path.join(
  elan !== undefined && elan !== "" ? elan : path.join(os.homedir(), ".elan"),
  KERNEL_PIN.elanBinDir,
  "lean"
);

const RUNNER = `import Inspector
open Lean
def main (dirs : List String) : IO Unit := do
  for dir in dirs do
    try
      let data ← checkOleanFile "input" (System.FilePath.mk dir / "input.olean")
      let count (ext : Name) := data.entries.foldl (init := 0) fun n (e, vs) =>
        if e == ext then n + vs.size else n
      IO.println s!"ok {count \`Lean.Elab.WF.eqnInfoExt} {count \`Lean.Meta.congrKindsExt} {count \`Lean.Meta.Ext.extExtension}"
    catch e => IO.println (toString e)
`;

const halving = (c: number) =>
  `def halve (x : Nat) : Nat := if h : x = 0 then ${String(c)} else halve (x / 2)
termination_by x
decreasing_by omega`;
const box = "structure Box where\n  size : Nat";
const unbox =
  "{x y : Box} (h : x.size = y.size) : x = y := by cases x; cases y; cases h; rfl";
const forgeWf = (key: string, change: string) =>
  `run_meta
  let some info := Elab.WF.eqnInfoExt.find? (← getEnv) \`halve | throwError "missing"
  modifyEnv fun env => Elab.WF.eqnInfoExt.addEntry (asyncDecl := \`${key}) (log := .unlogged) env (\`${key}, ${change})`;
const forgeCongr = (key: string) =>
  `run_meta modifyEnv fun env => Meta.congrKindsExt.addEntry (asyncDecl := \`${key}) (log := .unlogged) env (\`${key}, #[])`;
const forgeExt = (decl: string, head: string) =>
  `run_meta Meta.Ext.extExtension.add { declName := \`${decl}, priority := 1000, keys := #[.const \`${head} 0] }`;

const SAFE = {
  plain: (c: number) => `theorem plain : ${String(c)} = ${String(c)} := rfl`,
  wellFounded: halving,
  extTheorem: () => `${box}\n@[ext] theorem Box.same ${unbox}`,
  extStructure: () => `@[ext] ${box}`,
  congruence: (c: number) =>
    `def choose (p : Prop) [Decidable p] : Nat := if p then ${String(c)} else 0
theorem swapped {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) : choose p = choose q := by simp only [h]`,
} as const;
const SAFE_KEYS = [
  "plain",
  "wellFounded",
  "extTheorem",
  "extStructure",
  "congruence",
] as const satisfies ReadonlyArray<keyof typeof SAFE>;

const COUNTS = {
  plain: "0 0 0",
  wellFounded: "1 0 0",
  extTheorem: "0 0 1",
  extStructure: "0 0 1",
  congruence: "0 1 0",
} as const satisfies Record<keyof typeof SAFE, string>;

interface Hostile {
  readonly extension: string;
  readonly render: (c: number) => string;
}
const WF = "Lean.Elab.WF.eqnInfoExt";
const CONGR = "Lean.Meta.congrKindsExt";
const EXT = "Lean.Meta.Ext.extExtension";
const HOSTILE = {
  implementedBy: {
    extension: "Lean.Compiler.implementedByAttr",
    render: (c) =>
      `def swapped (x : Nat) : Nat := x + ${String(c + 1)}\n@[implemented_by swapped] def honest (x : Nat) : Nat := x`,
  },
  indexSwap: {
    extension: "Lean.Compiler.implementedByAttr",
    render: (c) =>
      `def swapped (x : Nat) : Nat := x + ${String(c + 1)}\n@[implemented_by swapped] def Fake.ctorIdx (x : Nat) : Nat := x`,
  },
  extern: {
    extension: "Lean.externAttr",
    render: (c) =>
      `@[extern "native_${String(c)}"] def foreign (x : Nat) : Nat := x`,
  },
  exported: {
    extension: "Lean.exportAttr",
    render: (c) =>
      `@[export native_${String(c)}] def exported (x : Nat) : Nat := x`,
  },
  csimp: {
    extension: "Lean.Compiler.CSimp.ext",
    render: (c) =>
      `def slow (x : Nat) : Nat := x + ${String(c)}\ndef fast (x : Nat) : Nat := x + ${String(c)}\n@[csimp] theorem slow_fast : @slow = @fast := rfl`,
  },
  userInstance: {
    extension: "Lean.Meta.instanceExtension",
    render: (c) =>
      `structure Odd where\n  size : Nat\ninstance : LE Odd := ⟨fun _ y => y.size = ${String(c)}⟩`,
  },
  userSimp: {
    extension: "Lean.Meta.simpExtension",
    render: (c) =>
      `@[simp] theorem rewritten (x : Nat) : x + ${String(c)} = ${String(c)} + x := Nat.add_comm x ${String(c)}`,
  },
  wfMissing: {
    extension: WF,
    render: (c) => `${halving(c)}\n${forgeWf("absent", "info")}`,
  },
  wfDrift: {
    extension: WF,
    render: (c) =>
      `${halving(c)}\n${forgeWf("halve", "{ info with type := mkConst ``Nat }")}`,
  },
  wfAlias: {
    extension: WF,
    render: (c) =>
      `${halving(c)}\ndef other (x : Nat) : Nat := x\n${forgeWf("other", "{ info with declNames := #[`other] }")}`,
  },
  wfGroup: {
    extension: WF,
    render: (c) =>
      `${halving(c)}\ndef other (x : Nat) : Nat := x\n${forgeWf("halve", "{ info with declNames := #[`other] }")}`,
  },
  wfUnary: {
    extension: WF,
    render: (c) =>
      `${halving(c)}\n${forgeWf("halve", "{ info with declNameNonRec := `absent }")}`,
  },
  wfTheorem: {
    extension: WF,
    render: (c) =>
      `${halving(c)}\ntheorem claim : True := trivial\n${forgeWf("claim", "{ info with declName := `claim, declNames := #[`claim], type := mkConst ``True }")}`,
  },
  wfForeign: {
    extension: WF,
    render: (c) =>
      `${halving(c)}\n${forgeWf("halve", "{ info with declNames := #[`halve, ``Nat.add] }")}`,
  },
  wfLevels: {
    extension: WF,
    render: (c) =>
      `${halving(c)}\n${forgeWf("halve", "{ info with levelParams := [`u] }")}`,
  },
  congrPlain: {
    extension: CONGR,
    render: () => `theorem claim : True := trivial\n${forgeCongr("claim")}`,
  },
  congrDefinition: {
    extension: CONGR,
    render: (c) =>
      `def absent.hcongr_${String(c)} : Nat := 0\n${forgeCongr(`absent.hcongr_${String(c)}`)}`,
  },
  extPriority: {
    extension: EXT,
    render: (c) =>
      `${box}\n@[ext ${String(c + 1001)}] theorem Box.same ${unbox}`,
  },
  extImported: {
    extension: EXT,
    render: () =>
      "@[ext] theorem same {x y : Nat × Nat} (h : x = y) : x = y := h",
  },
  extDefinition: {
    extension: EXT,
    render: () =>
      `${box}\ndef notProof : Nat := 0\n${forgeExt("notProof", "Box")}`,
  },
  extHead: {
    extension: EXT,
    render: () =>
      `${box}\ntheorem Box.same ${unbox}\n${forgeExt("Box.same", "Nat")}`,
  },
} as const satisfies Record<string, Hostile>;
const HOSTILE_KEYS = [
  "implementedBy",
  "indexSwap",
  "extern",
  "exported",
  "csimp",
  "userInstance",
  "userSimp",
  "wfMissing",
  "wfDrift",
  "wfAlias",
  "wfGroup",
  "wfUnary",
  "wfTheorem",
  "wfForeign",
  "wfLevels",
  "congrPlain",
  "congrDefinition",
  "extPriority",
  "extImported",
  "extDefinition",
  "extHead",
] as const satisfies ReadonlyArray<keyof typeof HOSTILE>;

interface Case {
  readonly safe: (typeof SAFE_KEYS)[number];
  readonly hostile: (typeof HOSTILE_KEYS)[number] | undefined;
  readonly value: number;
}

const source = ({ safe, hostile, value }: Case) =>
  `${Arr.join(
    [
      "import Lean",
      "open Lean",
      `namespace Safe\n${SAFE[safe](value)}\nend Safe`,
      ...(hostile === undefined ? [] : [HOSTILE[hostile].render(value)]),
    ],
    "\n"
  )}\n`;

it.live(
  "accepts only validated elaborator entries and names every unsafe extension",
  () =>
    Effect.scoped(
      Effect.gen(function* () {
        const cases: Array<Case> = [
          ...Arr.map(SAFE_KEYS, (safe) => ({
            safe,
            hostile: undefined,
            value: 3,
          })),
          ...Arr.map(HOSTILE_KEYS, (hostile) => ({
            safe: "plain" as const,
            hostile,
            value: 3,
          })),
        ];
        const verdict = yield* checkTape({
          seed: 0x01e_a9,
          runs: 9,
          gen: (t): Case => ({
            safe: t.pick(SAFE_KEYS) ?? "plain",
            hostile: t.pick(HOSTILE_KEYS),
            value: t.int(1, 900),
          }),
          prop: (c) =>
            Effect.sync(() => {
              cases.push(c);
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
        const root = yield* Effect.acquireRelease(
          Effect.sync(() =>
            fs.realpathSync(
              fs.mkdtempSync(path.join(os.tmpdir(), "olean-extension-"))
            )
          ),
          (dir) =>
            Effect.sync(() => fs.rmSync(dir, { recursive: true, force: true }))
        );
        const lean = (cwd: string, args: ReadonlyArray<string>) =>
          Effect.tryPromise(() =>
            exec(LEAN, ["-j1", ...args], {
              cwd,
              env: { PATH: process.env.PATH, LEAN_PATH: root },
            })
          );
        fs.writeFileSync(
          path.join(root, "Inspector.lean"),
          Str.replace(
            "def main : IO Unit",
            "def inspectorMain : IO Unit"
          )(OLEAN_INSPECTOR)
        );
        fs.writeFileSync(path.join(root, "Runner.lean"), RUNNER);
        const dirs = Arr.map(cases, (c, i) => {
          const dir = path.join(root, `case${String(i)}`);
          fs.mkdirSync(dir);
          fs.writeFileSync(path.join(dir, "Input.lean"), source(c));
          return dir;
        });
        yield* Effect.all(
          [
            lean(root, ["-o", "Inspector.olean", "Inspector.lean"]),
            Effect.forEach(
              dirs,
              (dir) => lean(dir, ["-o", "input.olean", "Input.lean"]),
              { concurrency: 4, discard: true }
            ),
          ],
          { concurrency: 2 }
        );
        const { stdout } = yield* lean(root, ["--run", "Runner.lean", ...dirs]);
        assert.deepStrictEqual(
          Str.split("\n")(Str.trim(stdout)),
          Arr.map(cases, ({ safe, hostile }) =>
            hostile === undefined
              ? `ok ${COUNTS[safe]}`
              : `olean-extension input: ${HOSTILE[hostile].extension}`
          )
        );
      })
    ),
  60_000
);
