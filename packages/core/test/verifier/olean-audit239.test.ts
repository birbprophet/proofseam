import { execFile, execFileSync } from "node:child_process";
import {
  existsSync,
  mkdtempSync,
  rmSync,
  unlinkSync,
  writeFileSync,
} from "node:fs";
import { homedir, tmpdir } from "node:os";
import { join } from "node:path";
import { promisify } from "node:util";

import { NodeServices } from "@effect/platform-node";
import { afterAll, assert, beforeAll, describe, it } from "@effect/vitest";
import * as V from "@proofseam/core/verifier";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Layer from "effect/Layer";
import * as Result from "effect/Result";
import * as Str from "effect/String";

const elanHome = process.env.ELAN_HOME ?? join(homedir(), ".elan");
const tcDir = join(
  elanHome,
  Str.replace(/\/bin$/u, "")(V.KERNEL_PIN.elanBinDir)
);
const lean = join(
  elanHome,
  V.KERNEL_PIN.elanBinDir,
  process.platform === "win32" ? "lean.exe" : "lean"
);
const leanc = join(
  elanHome,
  V.KERNEL_PIN.elanBinDir,
  process.platform === "win32" ? "leanc.exe" : "leanc"
);
const leanEnv = () => ({
  ...process.env,
  ELAN_TOOLCHAIN: V.KERNEL_PIN.toolchain,
  LEAN_SYSROOT: tcDir,
});

const execFileAsync = promisify(execFile);
const execAsync = (
  cmd: string,
  args: ReadonlyArray<string>,
  cwd: string,
  timeout = 15_000
) =>
  Effect.map(
    Effect.promise(() =>
      execFileAsync(cmd, [...args], {
        cwd,
        env: leanEnv(),
        encoding: "utf8",
        timeout,
      })
    ),
    (r) => r.stdout
  );

const DUMP_SRC = `import Lean.Environment
open Lean
def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "args")
  initSearchPath (← findSysroot)
  let (data, _) ← readModuleData path
  for (ext, _) in data.entries do
    IO.println ext.toString
`;

const FORGE_SRC = `import Lean.Elab.Frontend
import Lean.Meta.Tactic.Simp.Attr
import Lean.Meta.Tactic.Grind.Attr
open Lean
unsafe def forge (mode outPath : String) : IO Unit := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let opts := Options.empty.setBool \`autoImplicit false
  let src := "inductive Tree | leaf | node (l r : Tree)\\n"
  let ic := Parser.mkInputContext src "T.lean"
  let (hdr, ps, msgs) ← Parser.parseHeader ic
  let (base, msgs) ← Elab.processHeader hdr opts msgs ic (mainModule := \`T)
  let mut cs := Elab.Command.mkState base msgs opts
  let mut ps := ps
  repeat
    let sc := cs.scopes.head!
    let cpos := ps.pos
    let (cmd, ps', msgs') := Parser.parseCommand ic { env := cs.env, options := sc.opts, currNamespace := sc.currNamespace, openDecls := sc.openDecls } ps cs.messages
    ps := ps'
    cs := { cs with messages := msgs' }
    if cmd.isOfKind \`Lean.Parser.Command.eoi then break
    match ← EIO.toIO' ((Elab.Command.elabCommandTopLevel cmd { cmdPos := cpos, fileName := "T.lean", fileMap := ic.fileMap, snap? := none, cancelTk? := none }).run cs) with
    | .ok (_, cs') => cs := cs'
    | .error e => throw (IO.userError (← e.toMessageData.toString))
  let mut env := cs.env
  match mode with
  | "simp-proof" =>
    env := Meta.simpExtension.addEntry env (.thm {
      keys := #[.const \`Eq 3, .const \`Tree 0, .const \`Tree.node 2, .star, .star, .const \`Tree.node 2, .star, .star]
      levelParams := #[]
      proof := .const \`Nat.add_comm []
      priority := 1000
      post := true
      perm := false
      origin := .decl \`Tree.node.injEq true false
      rfl := false
      backwardRfl := false
    })
  | "simp-keys" =>
    env := Meta.simpExtension.addEntry env (.thm {
      keys := #[.const \`Eq 3, .const \`Nat 0, .star, .star]
      levelParams := #[]
      proof := .const \`Tree.node.injEq []
      priority := 1000
      post := true
      perm := false
      origin := .decl \`Tree.node.injEq true false
      rfl := false
      backwardRfl := false
    })
  | "grind-proof" =>
    env := Meta.Grind.grindExt.addEntry env (.ematch {
      levelParams := #[]
      proof := .const \`Nat.add_comm []
      numParams := 0
      patterns := [mkApp3 (.const \`SizeOf.sizeOf [1]) (.const \`Tree []) (.const \`Tree._sizeOf_inst []) (.const \`Tree.leaf [])]
      symbols := [.const \`SizeOf.sizeOf, .const \`Tree.leaf]
      origin := .decl \`Tree.leaf.sizeOf_spec
      kind := .default false
      minIndexable := false
      cnstrs := []
    })
  | "grind-pat" =>
    env := Meta.Grind.grindExt.addEntry env (.ematch {
      levelParams := #[]
      proof := .const \`Tree.leaf.sizeOf_spec []
      numParams := 0
      patterns := [mkApp3 (.const \`Eq [1]) (.const \`Nat []) (.bvar 0) (.bvar 1)]
      symbols := [.const \`Eq]
      origin := .decl \`Tree.leaf.sizeOf_spec
      kind := .default false
      minIndexable := false
      cnstrs := []
    })
  | _ => throw (IO.userError "bad mode")
  writeModule env outPath
def main (args : List String) : IO Unit :=
  match args with
  | [m, o] => unsafe forge m o
  | _ => throw (IO.userError "args")
`;

const compileHelper = (dir: string, name: string, source: string): string => {
  const leanFile = join(dir, `${name}.lean`);
  const cFile = join(dir, `${name}.c`);
  const bin = join(dir, name);
  writeFileSync(leanFile, source);
  if (
    process.platform !== "win32" &&
    existsSync(join(tcDir, "lib/lean")) &&
    existsSync(leanc)
  ) {
    execFileSync(lean, ["-j2", "-R", dir, "-c", cFile, leanFile], {
      cwd: dir,
      env: leanEnv(),
      timeout: 30_000,
    });
    execFileSync(
      leanc,
      [
        "-O0",
        cFile,
        "-o",
        bin,
        "-lleanshared",
        `-Wl,-rpath,${join(tcDir, "lib/lean")}`,
      ],
      { cwd: dir, env: leanEnv(), timeout: 30_000 }
    );
    return bin;
  }
  return "";
};

let helperDir = "";
let dumpBin = "";
let forgeBin = "";
let verifyDir = "";
let driverCache: V.LeanDriverCache;
let verifySeq = 0;

beforeAll(() => {
  driverCache = V.makeLeanDriverCache();
  helperDir = mkdtempSync(join(tmpdir(), "ps239h-"));
  dumpBin = compileHelper(helperDir, "Dump", DUMP_SRC);
  forgeBin = compileHelper(helperDir, "Forge", FORGE_SRC);
  verifyDir = mkdtempSync(join(tmpdir(), "ps239v-"));
  writeFileSync(
    join(verifyDir, "lakefile.toml"),
    `name = "ps239"\n[[lean_lib]]\nname = "SpecMod"\n`
  );
  writeFileSync(
    join(verifyDir, "lean-toolchain"),
    `${V.KERNEL_PIN.toolchain}\n`
  );
});

afterAll(() => {
  driverCache.dispose();
  if (helperDir) rmSync(helperDir, { recursive: true, force: true });
  if (verifyDir) rmSync(verifyDir, { recursive: true, force: true });
});

const inspect = (source: string, sandboxMode: V.SandboxMode = "strict") =>
  Effect.acquireUseRelease(
    Effect.sync(() => mkdtempSync(join(tmpdir(), "ps239-"))),
    (dir) =>
      Effect.gen(function* () {
        const file = join(dir, "Fixture.lean");
        const output = join(dir, "Fixture.olean");
        writeFileSync(file, source);
        yield* execAsync(
          lean,
          [
            "-j2",
            "-DautoImplicit=false",
            "-DwarningAsError=true",
            "-o",
            output,
            file,
          ],
          dir
        );
        unlinkSync(file);
        return yield* Effect.result(
          V.auditOlean({ path: output, sandboxMode })
        );
      }),
    (dir) => Effect.sync(() => rmSync(dir, { recursive: true, force: true }))
  ).pipe(Effect.provide(NodeServices.layer));

const verifyModule = (source: string) =>
  Effect.gen(function* () {
    const id = (verifySeq += 1);
    const modName = `SpecMod${String(id)}`;
    const file = join(verifyDir, `${modName}.lean`);
    writeFileSync(file, source);
    const layer = V.makeLean4VerifierLayer({
      projectDir: verifyDir,
      workspaceDir: verifyDir,
      sandboxMode: "strict",
      driverCache,
    }).pipe(Layer.provide(NodeServices.layer));
    return yield* Effect.flatMap(V.VerifierBackend, (v) =>
      v.verifyModule({
        moduleName: modName,
        specHash: "unpinned",
        sourcePath: file,
      })
    ).pipe(Effect.provide(layer), Effect.result);
  });

const rejected = (
  src: string,
  code: V.VerifierDiagnosticCode,
  detail: string
) =>
  Effect.map(inspect(src), (result) => {
    if (Result.isSuccess(result))
      return assert.fail("accepted forbidden module");
    assert.strictEqual(result.failure.code, code, result.failure.message);
    assert.include(result.failure.message, detail);
  });

const accepted = (src: string) =>
  Effect.map(inspect(src), (result) => {
    if (Result.isFailure(result)) assert.fail(result.failure.message);
  });

const registrations = [
  ["macro", 'macro "myTok" : term => `(2)', "Lean.Elab.macroAttribute"],
  [
    "notation",
    'notation "myToken" => (1 : Nat)',
    "Lean.Parser.parserExtension",
  ],
  ["parser", 'syntax "myTok" : term', "Lean.Parser.parserExtension"],
  [
    "hidden instance",
    "private instance : Inhabited (Fin 3) := ⟨0⟩",
    "Lean.Meta.instanceExtension",
  ],
  [
    "foreign public instance",
    "instance : Inhabited Nat := ⟨42⟩",
    "Lean.Meta.instanceExtension",
  ],
  [
    "simp",
    "@[simp] theorem yes (a : Nat) : a + 0 = a := rfl",
    "Lean.Meta.simpExtension",
  ],
  [
    "implemented_by",
    "def implFn (x : Nat) : Nat := x\n@[implemented_by implFn] def specFn (x : Nat) : Nat := x",
    "Lean.Compiler.implementedByAttr",
  ],
  [
    "attribute",
    "import Lean.Meta.Tactic.Simp.RegisterCommand\nregister_simp_attr local_rules",
    "Lean.regularInitAttr",
  ],
  [
    "smuggled simp alongside inductive",
    "inductive Color | r | g\n@[simp] theorem Color.r.sizeOf_spec_evil (a : Nat) : a + 0 = a := rfl",
    "Lean.Meta.simpExtension",
  ],
  [
    "smuggled simp using canonical nullary injEq name",
    "inductive Color | r | g\n@[simp] theorem Color.r.injEq (a : Nat) : (a + 0 = a) = True := by simp",
    "Lean.Meta.simpExtension",
  ],
  [
    "smuggled grind using canonical nullary injEq name",
    "inductive Color | r | g\n@[grind =] theorem Color.r.injEq (a b : Nat) : a + b = b + a := Nat.add_comm a b",
    "Lean.Meta.Grind.grindExt",
  ],
  [
    "smuggled simp using canonical proof-only injEq name",
    "inductive OnlyProof | mk (h : True)\n@[simp] theorem OnlyProof.mk.injEq : (OnlyProof.mk trivial = OnlyProof.mk trivial) = True := by simp",
    "Lean.Meta.simpExtension",
  ],
  [
    "smuggled simp using canonical prop-inductive sizeOf_spec name",
    "inductive Flag : Prop | yes | no\n@[simp] theorem Flag.yes.sizeOf_spec (a : Nat) : a + 0 = a := rfl",
    "Lean.Meta.simpExtension",
  ],
  [
    "user elab_as_elim attribute",
    "inductive Color | r | g\n@[elab_as_elim] def myElim {motive : Color → Sort _} (hr : motive .r) (hg : motive .g) (c : Color) : motive c := Color.casesOn c hr hg",
    "Lean.Elab.Term.elabAsElim",
  ],
  [
    "smuggled private instance alongside inductive",
    "inductive Color | r | g\nprivate instance : Inhabited Color := ⟨Color.r⟩",
    "Lean.Meta.instanceExtension",
  ],
  [
    "smuggled high-priority instance alongside inductive",
    "inductive Color | r | g\ninstance (priority := 2000) instInhabitedColor : Inhabited Color := ⟨Color.r⟩",
    "Lean.Meta.instanceExtension",
  ],
  [
    "smuggled foreign instance alongside inductive",
    "inductive Color | r | g\ninstance : Inhabited Nat := ⟨42⟩",
    "Lean.Meta.instanceExtension",
  ],
  [
    "specialize attribute alongside LCNF specExtension",
    "@[specialize] def countSpec (keep : Nat → Bool) : List Nat → Nat\n  | [] => 0\n  | x :: xs => (if keep x then 1 else 0) + countSpec keep xs",
    "Lean.Compiler.specializeAttr",
  ],
] as const;

const acceptedWithExtensions = (
  source: string,
  expectedExts: ReadonlyArray<string>
) =>
  Effect.acquireUseRelease(
    Effect.sync(() => mkdtempSync(join(tmpdir(), "ps290-"))),
    (dir) =>
      Effect.gen(function* () {
        const file = join(dir, "Fixture.lean");
        const output = join(dir, "Fixture.olean");
        writeFileSync(file, source);
        yield* execAsync(
          lean,
          [
            "-j2",
            "-DautoImplicit=false",
            "-DwarningAsError=true",
            "-o",
            output,
            file,
          ],
          dir
        );
        const rawDump = yield* dumpBin !== ""
          ? execAsync(dumpBin, [output], dir)
          : execAsync(
              lean,
              ["--run", join(helperDir, "Dump.lean"), output],
              dir
            );
        const emitted = new Set(
          Arr.filter(Str.split(Str.trim(rawDump), "\n"), Str.isNonEmpty)
        );
        for (const ext of expectedExts) {
          assert.isTrue(
            emitted.has(ext),
            `expected compiled .olean to emit ${ext}`
          );
        }
        unlinkSync(file);
        const result = yield* Effect.result(
          V.auditOlean({ path: output, sandboxMode: "strict" })
        );
        if (Result.isFailure(result)) assert.fail(result.failure.message);
      }),
    (dir) => Effect.sync(() => rmSync(dir, { recursive: true, force: true }))
  ).pipe(Effect.provide(NodeServices.layer));

const positives = [
  ["plain inductive", "inductive Color | r | g"],
  ["plain structure", "structure P where\n  x : Nat\n  y : Nat"],
  [
    "inductive with deriving",
    "inductive Color | r | g deriving DecidableEq, Repr, Inhabited, BEq, Hashable, Ord, Nonempty",
  ],
  [
    "namespaced inductive with deriving",
    "namespace Foo\ninductive Bar | a | b deriving DecidableEq, Repr, Inhabited, BEq, Hashable, Ord, Nonempty\nend Foo",
  ],
  [
    "namespaced structure with deriving",
    "namespace Ns\nstructure S where\n  x : Nat\n  y : Nat\nderiving DecidableEq, Repr, Inhabited, BEq, Hashable, Ord, Nonempty\nend Ns",
  ],
  [
    "recursive inductive with deriving",
    "inductive Tree | leaf | node (l r : Tree) deriving DecidableEq, Repr, Inhabited, BEq",
  ],
  [
    "inductive with lawful deriving",
    "inductive Tok | a | b deriving BEq, ReflBEq, LawfulBEq",
  ],
  [
    "indexed inductive",
    "inductive Vec (α : Type) : Nat → Type\n  | nil : Vec α 0\n  | cons : {n : Nat} → α → Vec α n → Vec α (n + 1)",
  ],
  [
    "mutual inductive",
    "mutual\n  inductive MutA | a0 | a1 (b : MutB)\n  inductive MutB | b0 | b1 (a : MutA)\nend",
  ],
  ["dependent constructor inductive", "inductive Dep | mk (α : Type) (x : α)"],
  [
    "class inductive",
    "class inductive Flag (α : Type) : Prop\n  | yes : α → Flag α\n  | no : Flag α",
  ],
  [
    "split module inductive with deriving",
    "module\npublic inductive Color | r | g deriving DecidableEq",
  ],
  [
    "clean def and theorem using Classical.choice",
    "def clean (n : Nat) := n + 1\ntheorem ok (p : Prop) (h : Nonempty p) : p := Classical.choice h",
  ],
] as const;

describe.concurrent("compiled Lean modules", () => {
  for (const [name, source, ext] of registrations) {
    it.live(`rejects ${name} registration`, () =>
      rejected(source, "olean-extension", ext)
    );
  }
  for (const [name, source] of positives) {
    it.live(`accepts ${name}`, () => accepted(source));
  }
  it.live(
    "accepts higher-order computable def emitting LCNF specExtension",
    () =>
      acceptedWithExtensions(
        `def countItems (keep : Nat → Bool) (n : Nat) : Nat :=
  (List.range n).foldl (fun acc x => if keep x then acc + 1 else acc) 0`,
        ["Lean.Compiler.LCNF.specExtension"]
      )
  );
  it.live(
    "accepts polymorphic computable def call site emitting LCNF specCacheExt",
    () =>
      acceptedWithExtensions(
        `def readVal {α : Type} [DecidableEq α] (a b : α) : Bool :=
  if a = b then true else false
def checkNat (a b : Nat) : Bool := readVal a b`,
        [
          "_private.Lean.Compiler.LCNF.Specialize.0.Lean.Compiler.LCNF.Specialize.specCacheExt",
        ]
      )
  );
  it.live("refuses sandboxMode off for untrusted olean audit", () =>
    Effect.map(inspect("def clean : Nat := 1", "off"), (result) => {
      if (Result.isSuccess(result))
        return assert.fail("accepted sandboxMode off");
      assert.strictEqual(result.failure.code, "sandbox-unavailable");
    })
  );
  it.live("rejects Classical.choose in a spec def", () =>
    rejected(
      "noncomputable def pick : Nat := Classical.choose (show ∃ n : Nat, n = 1 from ⟨1, rfl⟩)",
      "definition-choice",
      "pick depends on Classical.choice"
    )
  );
  it.live("rejects choice in a split module's private definition", () =>
    rejected(
      "module\nprivate noncomputable def hidden : Nat := Classical.choice (inferInstance : Nonempty Nat)",
      "definition-choice",
      "hidden depends on Classical.choice"
    )
  );
  it.live(
    "rejects canonical nullary injEq simp smuggling through full verify path",
    () =>
      Effect.map(
        verifyModule(`inductive Color | r | g
@[simp] theorem Color.r.injEq (a : Nat) : (a + 0 = a) = True := by simp
theorem t (a : Nat) : a + 0 = a := by simp`),
        (result) => {
          if (Result.isSuccess(result))
            return assert.fail("verified smuggled Color.r.injEq simp lemma");
          assert.strictEqual(
            result.failure.code,
            "olean-extension",
            result.failure.message
          );
          assert.include(result.failure.message, "Lean.Meta.simpExtension");
        }
      )
  );
  it.live(
    "rejects canonical nullary injEq grind smuggling through full verify path",
    () =>
      Effect.map(
        verifyModule(`inductive Color | r | g
@[grind =] theorem Color.r.injEq (a b : Nat) : a + b = b + a := Nat.add_comm a b
theorem t (a : Nat) : a + 0 = a := by simp`),
        (result) => {
          if (Result.isSuccess(result))
            return assert.fail("verified smuggled Color.r.injEq grind lemma");
          assert.strictEqual(
            result.failure.code,
            "forbidden-syntax",
            result.failure.message
          );
          assert.include(result.failure.message, "Lean.Parser.Attr.grind");
        }
      )
  );
  it.live(
    "verifies inductive, structure, and deriving DecidableEq through full verify path",
    () =>
      Effect.map(
        verifyModule(`inductive Color | r | g deriving DecidableEq
structure P where
  x : Nat
  y : Nat
deriving DecidableEq
theorem sameColor (c : Color) : c = c := rfl
theorem sameP (p : P) : p.x = p.x := rfl`),
        (result) => {
          if (Result.isFailure(result)) assert.fail(result.failure.message);
        }
      )
  );
  for (const [mode, ext] of [
    ["simp-proof", "Lean.Meta.simpExtension"],
    ["simp-keys", "Lean.Meta.simpExtension"],
    ["grind-proof", "Lean.Meta.Grind.grindExt"],
    ["grind-pat", "Lean.Meta.Grind.grindExt"],
  ] as const) {
    it.live(`rejects crafted .olean ${mode} entry mismatch`, () =>
      Effect.acquireUseRelease(
        Effect.sync(() => mkdtempSync(join(tmpdir(), "ps239f-"))),
        (dir) =>
          Effect.gen(function* () {
            const output = join(dir, "Forged.olean");
            yield* forgeBin !== ""
              ? execAsync(forgeBin, [mode, output], dir)
              : execAsync(
                  lean,
                  ["--run", join(helperDir, "Forge.lean"), mode, output],
                  dir
                );
            const result = yield* Effect.result(
              V.auditOlean({ path: output, sandboxMode: "strict" })
            );
            if (Result.isSuccess(result))
              return assert.fail(`accepted crafted ${mode} .olean`);
            assert.strictEqual(
              result.failure.code,
              "olean-extension",
              result.failure.message
            );
            assert.include(result.failure.message, ext);
          }),
        (dir) =>
          Effect.sync(() => rmSync(dir, { recursive: true, force: true }))
      ).pipe(Effect.provide(NodeServices.layer))
    );
  }
});
