import { execFile } from "node:child_process";
import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";
import { promisify } from "node:util";

import { assert, it } from "@effect/vitest";
import { exhaustive } from "@milkenjoyer/formal/mbt";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Str from "effect/String";

import { OLEAN_INSPECTOR } from "../../src/verifier/lean-driver.ts";
import { KERNEL_PIN } from "../../src/verifier/types.ts";

const TIMEOUT = 60_000;
const exec = promisify(execFile);
const elan = process.env.ELAN_HOME;
const LEAN = path.join(
  elan !== undefined && elan !== "" ? elan : path.join(os.homedir(), ".elan"),
  KERNEL_PIN.elanBinDir,
  "lean"
);

const STATEMENTS = {
  equation: "(n : Nat) : n + 0 = n := rfl",
  negation: "(n : Nat) : ¬ (n + 1 = 0) := by omega",
  equivalence: "(n : Nat) : n = 0 ↔ 0 = n := by omega",
  conjunction: "(n : Nat) : n + 0 = n ∧ ¬ (n + 1 = 0) := by omega",
  permutation: "(a b : Nat) : max a b = max b a := Nat.max_comm a b",
  reducibleHead: "(n : Nat) : n + 1 ≥ 1 := by omega",
  conditional: "(n : Nat) (h : n ≠ 3) : (n == 3) = false := by simp [h]",
  polymorphic:
    "{α : Type u} (a : α) (l : List α) : (a :: l).length = l.length + 1 := rfl",
} as const;
const STATEMENT_KEYS = [
  "equation",
  "negation",
  "equivalence",
  "conjunction",
  "permutation",
  "reducibleHead",
  "conditional",
  "polymorphic",
] as const satisfies ReadonlyArray<keyof typeof STATEMENTS>;
const CORRUPTIONS = {
  none: "t",
  headKey:
    "{ t with keys := #[.const ``Nat 0] ++ t.keys.extract 1 t.keys.size }",
  droppedKey: "{ t with keys := t.keys.pop }",
  extraKey: "{ t with keys := t.keys.push .star }",
  permutation: "{ t with perm := !t.perm }",
  definitional: "{ t with rfl := !t.rfl }",
  backward: "{ t with backwardRfl := !t.backwardRfl }",
  phase: "{ t with post := !t.post }",
  direction: "{ t with origin := .decl n true true }",
  universe: "{ t with levelParams := #[`v] }",
  fakeChild: '{ t with proof := mkConst (n.str "_simp_9") }',
  copiedChild: '{ t with proof := mkConst (n.str "_simp_8") }',
} as const;
const CORRUPTION_KEYS = [
  "none",
  "headKey",
  "droppedKey",
  "extraKey",
  "permutation",
  "definitional",
  "backward",
  "phase",
  "direction",
  "universe",
  "fakeChild",
  "copiedChild",
] as const satisfies ReadonlyArray<keyof typeof CORRUPTIONS>;

const BUILDER = `prelude
import Lean
open Lean Elab
run_cmd
  let base ← getEnv
  let opts := Options.empty.setBool \`Elab.async false
  for name in (← IO.FS.lines "cases.txt") do
    let ic := Parser.mkInputContext (← IO.FS.readFile (name ++ ".lean")) name
    let (_, ps, msgs) ← Parser.parseHeader ic
    let done ← IO.processCommands ic ps (Command.mkState (base.setMainModule name.toName) msgs opts)
    for m in done.commandState.messages.toList do
      if m.severity != .information then throwError (← m.toString)
    writeModule done.commandState.env (name ++ ".olean")
`;
const RUNNER = `import Inspector
open Lean
def main (names : List String) : IO Unit := do
  initSearchPath (← findSysroot) ["."]
  unsafe enableInitializersExecution
  let env := (← importModules (names.toArray.map fun n => { module := n.toName, importAll := true }) {} (loadExts := true)).setExporting false
  for name in names do
    try
      let data ← checkOleanFile name (name ++ ".olean")
      checkSimpEntries name data env
      IO.println "accepted"
    catch e => IO.println (toString e)
`;
const source = (
  i: number,
  [statement, corruption]: readonly [
    (typeof STATEMENT_KEYS)[number],
    (typeof CORRUPTION_KEYS)[number],
  ]
) => `import Lean
open Lean Meta
universe u
theorem Case${String(i)}.fact ${STATEMENTS[statement]}
run_meta
  let n := \`Case${String(i)}.fact
  let info ← getConstInfo n
  let us := info.levelParams.map mkLevelParam
  let t :: _ := (← withDeclNameForAuxNaming n (mkSimpTheoremFromConst n)).toList | throwError "no entry"
  let fake ← mkEq (mkConst n us) (mkConst n us)
  addDecl <| .thmDecl { name := n.str "_simp_9", levelParams := info.levelParams, type := fake, value := ← mkEqRefl (mkConst n us) }
  addDecl <| .thmDecl { name := n.str "_simp_8", levelParams := info.levelParams, type := info.type, value := mkConst n us }
  simpExtension.add (.thm (${CORRUPTIONS[corruption]}))
`;

it.live(
  "accepts a simp entry only when it equals the entry Lean rebuilds from its theorem",
  () =>
    Effect.scoped(
      Effect.gen(function* () {
        const root = yield* Effect.acquireRelease(
          Effect.sync(() =>
            fs.realpathSync(
              fs.mkdtempSync(path.join(os.tmpdir(), "simp-entry-"))
            )
          ),
          (dir) =>
            Effect.sync(() => fs.rmSync(dir, { recursive: true, force: true }))
        );
        const lean = (args: ReadonlyArray<string>) =>
          Effect.tryPromise(() =>
            exec(LEAN, ["-j1", ...args], {
              cwd: root,
              env: { PATH: path.dirname(LEAN), LEAN_PATH: root },
            })
          );
        const cases = Arr.flatMap(STATEMENT_KEYS, (statement) =>
          Arr.map(
            CORRUPTION_KEYS,
            (corruption) => [statement, corruption] as const
          )
        );
        const names = Arr.map(cases, (_, i) => `Case${String(i)}`);
        for (const [i, c] of cases.entries())
          fs.writeFileSync(
            path.join(root, `Case${String(i)}.lean`),
            source(i, c)
          );
        fs.writeFileSync(
          path.join(root, "cases.txt"),
          `${Arr.join(names, "\n")}\n`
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
        yield* Effect.all(
          [
            lean(["-o", "Inspector.olean", "Inspector.lean"]),
            lean(["Builder.lean"]),
          ],
          { concurrency: 2 }
        );
        const { stdout } = yield* lean(["--run", "Runner.lean", ...names]);
        const outcomes = Str.split("\n")(Str.trim(stdout));
        assert.strictEqual(outcomes.length, cases.length, stdout);
        const verdict = yield* exhaustive({
          axes: { statement: STATEMENT_KEYS, corruption: CORRUPTION_KEYS },
          prop: ({ statement, corruption }) =>
            Effect.sync(() => {
              const at =
                STATEMENT_KEYS.indexOf(statement) * CORRUPTION_KEYS.length +
                CORRUPTION_KEYS.indexOf(corruption);
              const outcome = outcomes[at] ?? "";
              if (corruption === "none")
                assert.strictEqual(outcome, "accepted");
              else
                assert.match(
                  outcome,
                  /^olean-extension Case\d+: Lean\.Meta\.simpExtension/u
                );
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      })
    ),
  TIMEOUT
);
