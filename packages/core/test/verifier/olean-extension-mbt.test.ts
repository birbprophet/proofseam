import { execFile } from "node:child_process";
import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";
import { promisify } from "node:util";

import { assert, it } from "@effect/vitest";
import { KERNEL_PIN, OLEAN_INSPECTOR } from "@proofseam/core/verifier";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Str from "effect/String";

import { drawTapeRuns, replayTapeRuns, type Tape } from "../tape-replay.ts";

const exec = promisify(execFile);
const elan = process.env.ELAN_HOME;
const LEAN = path.join(
  elan !== undefined && elan !== "" ? elan : path.join(os.homedir(), ".elan"),
  KERNEL_PIN.elanBinDir,
  "lean"
);

const BUILDER = `prelude
import Lean
open Lean Elab
run_cmd
  let base ← getEnv
  let opts := Options.empty.setBool \`Elab.async false
  for dir in (← IO.FS.lines "cases.txt") do
    let file := System.FilePath.mk dir / "Input.lean"
    let ic := Parser.mkInputContext (← IO.FS.readFile file) file.toString
    let (_, ps, msgs) ← Parser.parseHeader ic
    let done ← IO.processCommands ic ps (Command.mkState (base.setMainModule \`Input) msgs opts)
    for m in done.commandState.messages.toList do
      if m.severity != .information then throwError (← m.toString)
    writeModule done.commandState.env (System.FilePath.mk dir / "input.olean")
`;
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
const forgeCongr = (key: string, kinds = "#[]") =>
  `run_meta modifyEnv fun env => Meta.congrKindsExt.addEntry (asyncDecl := \`${key}) (log := .unlogged) env (\`${key}, ${kinds})`;
const forgeCongrThm = (src: string, dst: string, kinds: string) =>
  `run_meta
  let info ← getConstInfo \`${src}
  addDecl <| .thmDecl { name := \`${dst}, levelParams := [], type := info.type, value := mkConst \`${src} }
${forgeCongr(dst, kinds)}`;
const forgeExt = (decl: string, head: string) =>
  `run_meta Meta.Ext.extExtension.add { declName := \`${decl}, priority := 1000, keys := #[.const \`${head} 0] }`;

const forgeSimp = (origin: string, proof: string, keys = "#[.const `Nat 0]") =>
  `run_meta Meta.simpExtension.add (.thm { keys := ${keys}, proof := mkConst \`${proof}, origin := .decl \`${origin}, rfl := false })`;

const SAFE = {
  plain: (c: number) => `theorem plain : ${String(c)} = ${String(c)} := rfl`,
  wellFounded: halving,
  extTheorem: () => `${box}\n@[ext] theorem Box.same ${unbox}`,
  extStructure: () => `@[ext] ${box}`,
  congruence: (c: number) =>
    `def choose (p : Prop) [Decidable p] : Nat := if p then ${String(c)} else 0
theorem swapped {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) : choose p = choose q := by simp only [h]`,
  castTransport: (c: number) =>
    `def guarded (p : Prop) [Decidable p] (h : (if p then 1 else 0) = 1) (_h2 : h = h) : Nat := ${String(c)}
theorem transported {p q : Prop} [dp : Decidable p] [dq : Decidable q] (e : p = q) (h : (if p then 1 else 0) = 1) :
    guarded p h rfl = guarded q (by subst e; rw [Subsingleton.elim dq dp]; exact h) rfl := by
  simp only [e]`,
  simpLemmas: (c: number) =>
    `@[simp] theorem rewritten (x : Nat) : x + ${String(c)} = ${String(c)} + x := Nat.add_comm x ${String(c)}
@[simp] theorem split (x : Nat) : ¬ (x + ${String(c)} = 0) ∧ (x = x ↔ True) := by simp
@[simp ← 1100] private theorem unfolded (x : Nat) : x = x + 0 + 0 := rfl
@[simp] theorem ordered (x : Nat) : x + ${String(c)} ≥ ${String(c)} := by omega`,
  heterogeneous: (c) =>
    `inductive Sized : Nat → Type where | mk (n : Nat) : Sized n
def weight {n : Nat} (_ : Sized n) : Nat := n + ${String(c)}
theorem weighed {n m : Nat} (v : Sized n) (w : Sized m) (_h : n = m) (_e : HEq v w) : weight v = weight w := by grind`,
} as const satisfies Record<string, (c: number) => string>;
const SAFE_KEYS = [
  "plain",
  "wellFounded",
  "extTheorem",
  "extStructure",
  "congruence",
  "castTransport",
  "heterogeneous",
  "simpLemmas",
] as const satisfies ReadonlyArray<keyof typeof SAFE>;

const forgeKinds = (c: number, kinds: string) =>
  `${SAFE.congruence(c)}\n${forgeCongr("choose.congr_simp", kinds)}`;

const COUNTS = {
  plain: "0 0 0",
  wellFounded: "1 0 0",
  extTheorem: "0 0 1",
  extStructure: "0 0 1",
  congruence: "0 1 0",
  castTransport: "0 1 0",
  heterogeneous: "0 2 0",
  simpLemmas: "0 0 0",
} as const satisfies Record<keyof typeof SAFE, string>;

interface Hostile {
  readonly extension: string;
  readonly detail?: string;
  readonly render: (c: number) => string;
}
const WF = "Lean.Elab.WF.eqnInfoExt";
const CONGR = "Lean.Meta.congrKindsExt";
const EXT = "Lean.Meta.Ext.extExtension";
const SIMP = "Lean.Meta.simpExtension";
const CLAIM = "theorem claim : 1 = 1 := rfl";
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
    detail:
      ' (not a public derived or Decidable instance of this module: "instLEOdd")',
    render: (c) =>
      `structure Odd where\n  size : Nat\ninstance : LE Odd := ⟨fun _ y => y.size = ${String(c)}⟩`,
  },
  simpDefinition: {
    extension: SIMP,
    render: (c) => `@[simp] def bumped (x : Nat) : Nat := x + ${String(c)}`,
  },
  simpImported: {
    extension: SIMP,
    render: () => forgeSimp("Nat.add_comm", "Nat.add_comm"),
  },
  simpProof: {
    extension: SIMP,
    render: () => `${CLAIM}\n${forgeSimp("claim", "Nat.add_comm")}`,
  },
  simpNeighbour: {
    extension: SIMP,
    render: () =>
      `${CLAIM}\ntheorem other : 2 = 2 := rfl\n${forgeSimp("claim", "other")}`,
  },
  simpOrigin: {
    extension: SIMP,
    render: (c) =>
      `def value : Nat := ${String(c)}\n${forgeSimp("value", "value")}`,
  },
  simpUnkeyed: {
    extension: SIMP,
    render: () => `${CLAIM}\n${forgeSimp("claim", "claim", "#[]")}`,
  },
  simpDetached: {
    extension: SIMP,
    render: () =>
      `${CLAIM}\ntheorem claim._simp_1 : 2 = 2 := rfl\n${forgeSimp("claim", "claim._simp_1")}`,
  },
  simpBorrowed: {
    extension: SIMP,
    render: () =>
      `${CLAIM}\ntheorem other._simp_1 : 1 = 1 := claim\n${forgeSimp("claim", "other._simp_1")}`,
  },
  simpMislabelled: {
    extension: SIMP,
    render: () =>
      `${CLAIM}\ntheorem claim.alias : 1 = 1 := claim\n${forgeSimp("claim", "claim.alias")}`,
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
  congrTruncated: {
    extension: CONGR,
    render: (c) => forgeKinds(c, "#[.eq]"),
  },
  congrMisread: {
    extension: CONGR,
    render: (c) => forgeKinds(c, "#[.fixed, .fixed]"),
  },
  congrHetero: {
    extension: CONGR,
    render: (c) => forgeKinds(c, "#[.heq, .subsingletonInst]"),
  },
  congrPadded: {
    extension: CONGR,
    render: (c) => forgeKinds(c, "#[.eq, .subsingletonInst, .fixedNoParam]"),
  },
  congrForeign: {
    extension: CONGR,
    render: () =>
      `theorem absent.congr_simp (n : Nat) : Nat.succ n = Nat.succ n := rfl\n${forgeCongr("absent.congr_simp", "#[.fixed]")}`,
  },
  congrArity: {
    extension: CONGR,
    render: (c) =>
      `def tally (n : Nat) : Nat := n + ${String(c)}
theorem tallied (a b : Nat) (h : a = b) : HEq (tally a) (tally b) := by rw [h]
${forgeCongrThm("tallied", "tally.hcongr_2", "#[.eq]")}`,
  },
  congrCastUntransported: {
    extension: CONGR,
    render: (c) =>
      `def forged (n : Nat) (_h : n = n) : Nat := n + ${String(c)}
theorem forged_thm (n m : Nat) (e : n = m) (h : n = n) : forged n h = forged m rfl := by cases e; rfl
${forgeCongrThm("forged_thm", "forged.congr_simp", "#[.eq, .cast]")}`,
  },
  congrCastWrongTarget: {
    extension: CONGR,
    render: (c) =>
      `def twin (n : Nat) (_h1 _h2 : n = n) : Nat := n + ${String(c)}
theorem twin_thm (n m : Nat) (e : n = m) (h1 h2 : n = n) :
    twin n h1 h2 = twin m (Eq.ndrec (motive := fun k => k = k) h1 e) (Eq.ndrec (motive := fun k => k = k) h1 e) := by
  cases e; rfl
${forgeCongrThm("twin_thm", "twin.congr_simp", "#[.eq, .cast, .cast]")}`,
  },
  congrCastBogusMajor: {
    extension: CONGR,
    render: (c) =>
      `def bogus (n : Nat) (_h : True) : Nat := n + ${String(c)}
theorem bogus_thm (n m : Nat) (e : n = m) (h : True) :
    bogus n h = bogus m (@Eq.ndrec Nat 0 (fun _ => True) h 0 rfl) := by
  cases e; rfl
${forgeCongrThm("bogus_thm", "bogus.congr_simp", "#[.eq, .cast]")}`,
  },
  congrCastUnchanged: {
    extension: CONGR,
    render: (c) =>
      `def unchanged (n : Nat) (_h : True) : Nat := n + ${String(c)}
theorem unchanged_thm (n m : Nat) (e : n = m) (h : True) :
    unchanged n h = unchanged m h := by
  cases e; rfl
${forgeCongrThm("unchanged_thm", "unchanged.congr_simp", "#[.eq, .cast]")}`,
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
  "simpDefinition",
  "simpImported",
  "simpProof",
  "simpNeighbour",
  "simpOrigin",
  "simpUnkeyed",
  "simpDetached",
  "simpBorrowed",
  "simpMislabelled",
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
  "congrTruncated",
  "congrMisread",
  "congrHetero",
  "congrPadded",
  "congrForeign",
  "congrArity",
  "congrCastUntransported",
  "congrCastWrongTarget",
  "congrCastBogusMajor",
  "congrCastUnchanged",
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
        const gen = (t: Tape): Case => ({
          safe: t.pick(SAFE_KEYS) ?? "plain",
          hostile: t.pick(HOSTILE_KEYS),
          value: t.int(1, 900),
        });
        const drawn = drawTapeRuns({ seed: 0x01e_a9, runs: 9, gen });
        const fixed: ReadonlyArray<Case> = [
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
        const cases = [...fixed, ...Arr.map(drawn, ({ value }) => value)];
        const root = yield* Effect.acquireRelease(
          Effect.sync(() =>
            fs.realpathSync(
              fs.mkdtempSync(path.join(os.tmpdir(), "olean-extension-"))
            )
          ),
          (dir) =>
            Effect.sync(() => fs.rmSync(dir, { recursive: true, force: true }))
        );
        const lean = (args: ReadonlyArray<string>) =>
          Effect.tryPromise(() =>
            exec(LEAN, ["-j1", ...args], {
              cwd: root,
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
        fs.writeFileSync(path.join(root, "Builder.lean"), BUILDER);
        fs.writeFileSync(path.join(root, "Runner.lean"), RUNNER);
        const dirs = Arr.map(cases, (c, i) => {
          const dir = path.join(root, `case${String(i)}`);
          fs.mkdirSync(dir);
          fs.writeFileSync(path.join(dir, "Input.lean"), source(c));
          return dir;
        });
        fs.writeFileSync(
          path.join(root, "cases.txt"),
          `${Arr.join(dirs, "\n")}\n`
        );
        yield* Effect.all(
          [
            lean(["-o", "Inspector.olean", "Inspector.lean"]),
            lean(["Builder.lean"]),
          ],
          { concurrency: 2 }
        );
        const { stdout } = yield* lean(["--run", "Runner.lean", ...dirs]);
        const outcomes = Str.split("\n")(Str.trim(stdout));
        const expected = ({ safe, hostile }: Case) =>
          hostile === undefined
            ? `ok ${COUNTS[safe]}`
            : `olean-extension input: ${HOSTILE[hostile].extension}${hostile === "userInstance" ? HOSTILE[hostile].detail : ""}`;
        yield* replayTapeRuns({
          drawn,
          gen,
          prop: (c, run) =>
            Effect.sync(() =>
              assert.strictEqual(outcomes[fixed.length + run], expected(c))
            ),
        });
        assert.deepStrictEqual(outcomes, Arr.map(cases, expected));
      })
    ),
  60_000
);
