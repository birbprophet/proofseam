import { execFile } from "node:child_process";
import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";
import { promisify } from "node:util";

import { assert, it } from "@effect/vitest";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import { exhaustive } from "../exhaustive.fake.ts";
import { DRV_SRC, OLEAN_INSPECTOR } from "./lean-driver.ts";
import { buildFixture, reusingCompile } from "./lean-services.fake.ts";
import { KERNEL_PIN } from "./types.ts";

const TIMEOUT = 120_000;
const exec = promisify(execFile);
const elan = process.env.ELAN_HOME;
const LEAN = path.join(
  elan !== undefined && elan !== "" ? elan : path.join(os.homedir(), ".elan"),
  KERNEL_PIN.elanBinDir,
  "lean"
);
const LEANC = path.join(path.dirname(LEAN), "leanc");
const ENTRIES = ["Inspector", "Driver"] as const;
const PARTS = ["exported", "server", "private"] as const;
const FORGERIES = {
  genuine: { extension: "", forge: "entries" },
  instance: {
    extension: "Lean.Meta.instanceExtension",
    forge: `forge entries \`Lean.Meta.instanceExtension fun v =>
      let e : ScopedEnvExtension.Entry Meta.InstanceEntry := unsafeCast v
      match e with
      | .global e => if e.globalName? == some \`low then
          some (unsafeCast (ScopedEnvExtension.Entry.global { e with keys := #[.const \`\`Decidable 1, .star] })) else none
      | _ => none`,
  },
  simp: {
    extension: "Lean.Meta.simpExtension",
    forge: `forge entries \`Lean.Meta.simpExtension fun v =>
      let e : ScopedEnvExtension.Entry Meta.SimpEntry := unsafeCast v
      match e with
      | .global (.thm t) => if t.origin.key == \`fact then
          some (unsafeCast (ScopedEnvExtension.Entry.global (Meta.SimpEntry.thm { t with post := !t.post }))) else none
      | _ => none`,
  },
} as const;
const KINDS = ["genuine", "instance", "simp"] as const satisfies ReadonlyArray<
  keyof typeof FORGERIES
>;
const SOURCE = `module
public section
inductive Pair where
  | left (n : Nat)
  | right (b : Bool)
deriving DecidableEq
@[expose] def Low (n : Nat) : Prop := n < 3
instance low (n : Nat) : Decidable (Low n) := decidable_of_iff (n < 3) Iff.rfl
@[simp] theorem fact (n : Nat) : n + 0 = n := rfl
end
`;
const MODULES = {
  Fact: "theorem fact : True := trivial",
  Value: "def value : Nat := 1",
  EmptyChoice: "inductive EmptyChoice where",
  TwoChoices: "inductive TwoChoices where | first | second",
} as const;
const FORGER = `import Lean.Environment
import Lean.Meta.Instances
import Lean.Meta.Tactic.Simp.SimpTheorems
open Lean
unsafe def forge (entries : Array (Name × Array EnvExtensionEntry)) (ext : Name)
    (change : EnvExtensionEntry → Option EnvExtensionEntry) : Array (Name × Array EnvExtensionEntry) :=
  entries.map fun (n, vs) => if n == ext then (n, vs ++ vs.filterMap change) else (n, vs)
def files (dir : String) : Array System.FilePath :=
  #["", ".server", ".private"].map fun s => ⟨s!"{dir}/input.olean{s}"⟩
unsafe def main : IO Unit := do
  IO.FS.createDirAll "changed"
  for name in ["Fact", "Value", "EmptyChoice", "TwoChoices"] do
    let (data, _) ← readModuleData (name ++ ".olean")
    let changed := if name == "Fact" || name == "Value" then
        { data with entries := data.entries.filter (·.1 != \`Lean.declRangeExt) }
      else
        let idx := name.toName.str "ctorIdx"
        let target := if name == "EmptyChoice" then idx else idx.str "_impl"
        let constants := data.constants.map fun ci => match ci with
          | .defnInfo d => if d.name == target then .defnInfo { d with value := .mdata {} d.value } else ci
          | _ => ci
        { data with constants }
    saveModuleData ("changed/" ++ name ++ ".olean") name.toName changed
  let parts := (← readModuleDataParts (files ".")).map (·.1)
  let kinds : List (String × (Array (Name × Array EnvExtensionEntry) → Array (Name × Array EnvExtensionEntry))) := [
${Arr.join(
  Arr.map(
    KINDS,
    (kind) => `    ("${kind}", fun entries => ${FORGERIES[kind].forge})`
  ),
  ",\n"
)}]
  for (kind, change) in kinds do
    for (name, target) in ["${Arr.join(PARTS, '", "')}"].zipIdx do
      let forged := parts.mapIdx fun i (part : ModuleData) =>
        if i == target then { part with entries := change part.entries } else part
      let count (ps : Array ModuleData) := ps.foldl (init := 0) fun n p => p.entries.foldl (init := n) fun n (_, vs) => n + vs.size
      unless count forged == count parts + (if kind == "genuine" then 0 else 1) do
        throw <| IO.userError s!"forged {count forged - count parts} entries for {kind} {name}"
      saveModuleDataParts \`input ((files s!"{kind}-{name}").zip forged)
`;

it.live(
  "every part of a multipart olean is rebuilt by the inspector and the audit driver",
  () =>
    Effect.scoped(
      Effect.gen(function* () {
        const root = yield* Effect.acquireRelease(
          Effect.sync(() =>
            fs.realpathSync(
              fs.mkdtempSync(path.join(os.tmpdir(), "olean-parts-"))
            )
          ),
          (dir) =>
            Effect.sync(() => fs.rmSync(dir, { recursive: true, force: true }))
        );
        const run = ({
          command,
          cwd,
          args,
        }: {
          readonly command: string;
          readonly cwd: string;
          readonly args: ReadonlyArray<string>;
        }) =>
          Effect.tryPromise({
            try: () =>
              exec(command, [...args], {
                cwd,
                env: {
                  PATH: `${path.dirname(LEAN)}:/usr/bin:/bin`,
                  LEAN_PATH: `${cwd}:${root}`,
                  LEAN_SYSROOT: path.dirname(path.dirname(LEAN)),
                },
                maxBuffer: 1 << 26,
              }),
            catch: (e) =>
              typeof e === "object" && e !== null && "stderr" in e
                ? Str.trim(
                    `${"stdout" in e ? String(e.stdout) : ""}${String(e.stderr)}`
                  )
                : String(e),
          });
        const fixture = path.join(root, "fixture");
        fs.mkdirSync(fixture);
        const files = {
          "Inspector.lean": OLEAN_INSPECTOR,
          "Driver.lean": DRV_SRC,
        };
        for (const [name, text] of Rec.toEntries(files))
          fs.writeFileSync(path.join(root, name), text);
        for (const [name, source] of Rec.toEntries(MODULES))
          fs.writeFileSync(path.join(fixture, `${name}.lean`), source);
        fs.writeFileSync(path.join(fixture, "input.lean"), SOURCE);
        fs.writeFileSync(path.join(fixture, "Forger.lean"), FORGER);
        for (const kind of KINDS)
          for (const part of PARTS)
            fs.mkdirSync(path.join(fixture, `${kind}-${part}`));
        const sysroot = path.dirname(path.dirname(LEAN));
        const rootEnv = {
          PATH: `${path.dirname(LEAN)}:/usr/bin:/bin`,
          LEAN_PATH: `${root}:${root}`,
          LEAN_SYSROOT: sysroot,
        };
        const compile = (command: string, args: ReadonlyArray<string>) =>
          reusingCompile({
            command,
            args,
            cwd: root,
            env: rootEnv,
            extendEnv: false,
            run: run({ command, cwd: root, args }),
          });
        const inRoot = (name: string) => path.join(root, name);
        yield* Effect.all(
          [
            buildFixture({
              lean: LEAN,
              cwd: fixture,
              steps: [
                ...Arr.map(Rec.keys(MODULES), (name) => [
                  "-o",
                  `${name}.olean`,
                  `${name}.lean`,
                ]),
                ["-o", "input.olean", "input.lean"],
                ["--run", "Forger.lean"],
              ],
            }),
            ...Arr.map(ENTRIES, (name) =>
              Effect.andThen(
                compile(LEAN, [
                  "-j1",
                  "-Dlinter.all=false",
                  "-c",
                  inRoot(`${name}.c`),
                  inRoot(`${name}.lean`),
                ]),
                compile(LEANC, [
                  "-O0",
                  inRoot(`${name}.c`),
                  "-o",
                  inRoot(name),
                  "-lleanshared",
                  `-Wl,-rpath,${path.join(sysroot, "lib/lean")}`,
                ])
              )
            ),
          ],
          { concurrency: 3, discard: true }
        );
        const declarations = yield* exhaustive({
          axes: { name: Rec.keys(MODULES), changed: [false, true] as const },
          prop: ({ name, changed }) =>
            Effect.gen(function* () {
              const result = yield* Effect.result(
                run({
                  command: inRoot("Driver"),
                  cwd: changed ? path.join(fixture, "changed") : fixture,
                  args: ["audit", "n", name],
                })
              );
              assert.strictEqual(
                Result.isFailure(result),
                changed,
                JSON.stringify({ name, result })
              );
              if (Result.isFailure(result))
                assert.include(
                  result.failure,
                  name === "Fact" || name === "Value"
                    ? "missing declaration range"
                    : "Lean.Compiler.implementedByAttr"
                );
            }),
        });
        assert.strictEqual(
          declarations._tag,
          "Passed",
          JSON.stringify(declarations)
        );
        const cases = Arr.flatMap(KINDS, (kind) =>
          Arr.flatMap(PARTS, (part) =>
            Arr.map(ENTRIES, (entry) => ({ kind, part, entry }))
          )
        );
        const outcomes = yield* Effect.forEach(
          cases,
          ({ kind, part, entry }) =>
            Effect.result(
              run({
                command: path.join(root, entry),
                cwd: path.join(fixture, `${kind}-${part}`),
                args: entry === "Driver" ? ["audit", "n", "input"] : [],
              })
            ),
          { concurrency: 3 }
        );
        const verdict = yield* exhaustive({
          axes: { index: Arr.range(0, cases.length - 1) },
          prop: ({ index }) =>
            Effect.sync(() => {
              const outcome = outcomes[index];
              const { kind, part, entry } = Arr.getUnsafe(cases, index);
              if (outcome === undefined) return assert.fail("missing outcome");
              const label = `${kind} ${part} ${entry}`;
              if (kind === "genuine") {
                assert.isTrue(
                  Result.isSuccess(outcome),
                  `${label} ${JSON.stringify(outcome)}`
                );
                return;
              }
              assert.isTrue(Result.isFailure(outcome), label);
              if (Result.isFailure(outcome))
                assert.match(
                  outcome.failure,
                  new RegExp(
                    `^uncaught exception: olean-extension input: ${Str.replaceAll(".", "\\.")(FORGERIES[kind].extension)} entry for .+ differs from the entry Lean builds$`,
                    "u"
                  ),
                  label
                );
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      })
    ),
  TIMEOUT
);
