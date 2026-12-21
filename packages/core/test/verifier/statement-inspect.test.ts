import {
  existsSync,
  mkdtempSync,
  rmSync,
  unlinkSync,
  writeFileSync,
} from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";

import {
  afterAll,
  afterEach,
  assert,
  beforeAll,
  describe,
  it,
} from "@effect/vitest";
import * as C from "@proofseam/core/contract";
import * as V from "@proofseam/core/verifier";
import * as SI from "@proofseam/core/verifier/statement-inspect";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Layer from "effect/Layer";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import {
  DW,
  lean,
  LIVE_MODE,
  NS,
  okResult,
  okVal,
  vh,
} from "./verifier-harness.ts";

const { strictEqual } = assert;
const eq = strictEqual;
const roots: Array<string> = [];
afterEach(() => {
  for (const r of roots.splice(0)) rmSync(r, { recursive: true, force: true });
});
const makeProject = (files: Record<string, string>) => {
  const root = mkdtempSync(join(tmpdir(), "ps-show-test-"));
  roots.push(root);
  vh.writeFiles(root, Rec.toEntries(files));
  return { root, projectDir: join(root, "lean") };
};
const runInspect = (
  cfg: V.StatementInspectConfig,
  req: V.StatementInspectRequest
) =>
  Effect.exit(
    V.inspectStatements({
      config: { sandboxMode: LIVE_MODE, ...cfg },
      request: req,
    }).pipe(Effect.provide(NS))
  );
const eqDef = {
  name: "Eq",
  module: "Init.Prelude",
  kind: "inductive",
  levelParams: ["u"],
  elaboratedType: "∀ {α : Sort u}, α → α → Prop",
  rawType: "F(S(u),F(B0,F(B1,S(0))))",
  elaboratedValue: null,
  rawValue: null,
  axioms: [],
  references: [],
};
const natDef = {
  name: "Nat",
  module: "Init.Prelude",
  kind: "inductive",
  levelParams: [],
  elaboratedType: "Type",
  rawType: "S(1)",
  elaboratedValue: null,
  rawValue: null,
  axioms: [],
  references: [],
};
const helperDef = {
  name: "helper",
  module: "Demo",
  kind: "def",
  levelParams: [],
  elaboratedType: "Nat → Nat",
  rawType: "F(C(Nat,[]),C(Nat,[]))",
  elaboratedValue: "fun (n : Nat) => n",
  rawValue: "L(C(Nat,[]),B0)",
  axioms: [],
  references: ["Nat"],
};
const sampleOut = (
  n: string,
  ov?: {
    readonly version?: string;
    readonly mods?: ReadonlyArray<string>;
    readonly thms?: ReadonlyArray<Record<string, unknown>>;
    readonly defs?: ReadonlyArray<Record<string, unknown>>;
    readonly omitEnd?: boolean;
  }
) => {
  const thms = ov?.thms ?? [
    {
      name: "t_main",
      module: "Demo",
      levelParams: [],
      elaboratedType: "∀ (n : Nat), @Eq.{1} Nat (helper n) n",
      rawType:
        "F(C(Nat,[]),A(A(A(C(Eq,[1]),C(Nat,[])),A(C(helper,[]),B0)),B0))",
      axioms: [],
      directReferences: ["Eq", "Nat", "helper"],
    },
  ];
  const lines = [
    `${n}:START:${ov?.version ?? V.KERNEL_VERSION}`,
    ...Arr.map(ov?.mods ?? ["Demo"], (m) => `${n}:MOD:${m}`),
    ...Arr.map(thms, (t) => `${n}:THM:${JSON.stringify(t)}`),
    ...Arr.map(
      ov?.defs ?? [eqDef, natDef, helperDef],
      (d) => `${n}:DEF:${JSON.stringify(d)}`
    ),
  ];
  if (ov?.omitEnd !== true) lines.push(`${n}:END`);
  return `${Arr.join(lines, "\n")}\n`;
};
const baseIn = (
  output: string,
  nonce = "deadbeef01234567"
): SI.ParseStatementInspectorInput => ({
  output,
  nonce,
  expectedVersion: V.KERNEL_VERSION,
  toolchain: V.KERNEL_PIN.toolchain,
  moduleName: "Demo",
  specHash: C.sha256Digest("spec-v1"),
  closureModules: ["Demo"],
  stdAllowedPrefixes: ["Std.Data"],
  sandbox: "sandbox-exec",
  memGuard: "watchdog",
});

describe("statement-inspect unit checks", () => {
  it("allows shadowed names, raw/regular strings, and comments while blocking escapes", () => {
    const okSrc = Arr.join(
      [
        "namespace Shadow",
        "def Nat := Bool",
        "def Eq (a b : Nat) : Prop := a = b",
        "end Shadow",
        "abbrev idNat (n : _root_.Nat) : _root_.Nat := n",
        "-- sorry unsafe opaque IO elab initialize",
        "/- nested /- sorry -/ block comment -/",
        'def note : String := "sorry unsafe IO extern"',
        'def rawNote : String := r"sorry #eval IO"',
        'def rawHash : String := r#"quoted "sorry" #eval"#',
        "def ch : Char := 'a'",
        "theorem «at» : True := trivial",
        "theorem «open» : True := trivial",
        "theorem t (n' : _root_.Nat) (x y : Shadow.Nat) : Shadow.Eq x y → x ≠ y → (∃ k : _root_.Nat, k = n') → True := fun _ _ _ => trivial",
      ],
      "\n"
    );
    assert.isTrue(
      Result.isSuccess(SI.scanStatementSource({ raw: okSrc, path: "Demo" }))
    );
    const blocked = [
      "theorem t : True := sorry",
      "theorem t : True := admit",
      "unsafe def f : Nat := 0",
      "partial def f : Nat := f",
      "opaque f : Nat := 0 ;; opaque-declaration",
      "meta def f : Nat := 0",
      "theorem t : True := by native_decide",
      'elab "x" : term => sorry',
      "initialize x : Nat := pure 0",
      '@[extern "c_fn"] def f : Nat := 0',
      "set_option autoImplicit true",
      "#eval 1 + 1",
      "def f : IO Nat := pure 0",
      "def f : Nat := Lean.ofReduceBool",
      "theorem t : «a\tb» = «a\tb» := rfl",
      "theorem t : «sorry» = «sorry» := rfl",
      "theorem t : True := trivial »",
      "theorem t : «unterminated := True := trivial",
      'macro "sneak" : term => `(True)',
      "macro_rules | `(True) => `(True)",
      'local notation:50 x " ≡ " y => x = y',
      'syntax "mykw" : term',
      'def a : String := r"\\"\n#eval 1 + 1\ndef b : String := "x"',
      'def a : String := r#"\\"#\n#eval 1 + 1\ndef b : String := "x"',
      'def a : String := r"unterminated',
      'def a : String := "unterminated',
      "theorem t : True := trivial\0 ;; invalid-input",
      "/- unterminated",
    ];
    for (const row of blocked) {
      const [raw, code = "forbidden-syntax"] = Str.split(" ;; ")(row);
      const r = SI.scanStatementSource({ raw, path: "Bad" });
      assert.isTrue(Result.isFailure(r));
      if (Result.isFailure(r))
        strictEqual(r.failure.code, code, r.failure.message);
    }
  });

  it("parses deterministically, computes hashes, and detects helper definition changes", () => {
    const n = "aa11bb22cc33dd44";
    const r1 = okResult(
      SI.parseStatementInspectorOutput(baseIn(sampleOut(n), n))
    );
    assert.isTrue(r1.cacheBypassed);
    eq(r1.cacheHits, 0);
    eq(r1.theorems.length, 1);
    assert.deepStrictEqual(r1.theorems[0]?.closureNames, [
      "Eq",
      "Nat",
      "helper",
    ]);
    const r2 = okResult(
      SI.parseStatementInspectorOutput(
        baseIn(
          sampleOut(n, {
            defs: [
              eqDef,
              natDef,
              {
                ...helperDef,
                elaboratedValue: "fun (n : Nat) => Nat.succ n",
                rawValue: "L(C(Nat,[]),A(C(Nat.succ,[]),B0))",
              },
            ],
          }),
          n
        )
      )
    );
    eq(r2.theorems[0]?.statementHash, r1.theorems[0]?.statementHash);
    assert.notStrictEqual(
      r2.theorems[0]?.transitiveClosureHash,
      r1.theorems[0]?.transitiveClosureHash
    );
    const fmt = SI.formatStatementInspectReport(r1);
    for (const s of [
      "cacheBypassed: true | cacheHits: 0 | zeroCache: true",
      "theorem t_main",
      "def helper",
    ])
      assert.isTrue(Str.includes(s)(fmt));
  });

  it("fails closed on spoofing, missing closure refs, unaudited modules, opaques, and bad axioms", () => {
    const n = "deadbeef01234567";
    const thm = (axioms: ReadonlyArray<string>) => [
      {
        name: "t_main",
        module: "Demo",
        levelParams: [],
        elaboratedType: "True",
        rawType: "C(True,[])",
        axioms,
        directReferences: ["Eq", "Nat", "helper"],
      },
    ];
    const cases: ReadonlyArray<
      readonly [SI.ParseStatementInspectorInput, string]
    > = [
      [baseIn(sampleOut(n, { omitEnd: true }), n), "spoofing"],
      [baseIn(sampleOut("wrongnonce000000"), n), "spoofing"],
      [baseIn(sampleOut(n, { version: "0.0.0" }), n), "spoofing"],
      [baseIn(sampleOut(n, { mods: ["Demo", "Evil"] }), n), "unaudited-import"],
      [baseIn(sampleOut(n, { mods: [] }), n), "spoofing"],
      [baseIn(sampleOut(n, { thms: [] }), n), "missing-theorem"],
      [
        { ...baseIn(sampleOut(n), n), requestedTheorems: ["t_missing"] },
        "missing-theorem",
      ],
      [baseIn(sampleOut(n, { defs: [] }), n), "spoofing"],
      [baseIn(sampleOut(n, { thms: thm(["sorryAx"]) }), n), "unexpected-axiom"],
      [
        baseIn(sampleOut(n, { thms: thm(["CustomUnpermittedAx"]) }), n),
        "unexpected-axiom",
      ],
      [
        baseIn(
          sampleOut(n, {
            defs: [
              {
                ...eqDef,
                levelParams: [],
                elaboratedType: "Prop",
                rawType: "S(0)",
              },
              natDef,
              {
                ...helperDef,
                kind: "opaque",
                elaboratedValue: null,
                rawValue: null,
                references: [],
              },
            ],
          }),
          n
        ),
        "opaque-declaration",
      ],
    ];
    for (const [input, code] of cases) {
      const r = SI.parseStatementInspectorOutput(input);
      assert.isTrue(Result.isFailure(r), `expected failure ${code}`);
      if (Result.isFailure(r))
        strictEqual(r.failure.code, code, r.failure.message);
    }
  });

  it.effect("rejects invalid inspect configs before Lean runs", () =>
    Effect.gen(function* () {
      const { root, projectDir } = makeProject({
        "lean/Demo.lean": "theorem t : True := trivial\n",
      });
      const r0 = { moduleName: "Demo", sourcePath: "lean/Demo.lean" };
      for (const [c, r, code] of [
        [
          { projectDir, workspaceDir: root, sandboxMode: "off" as const },
          r0,
          "sandbox-unavailable",
        ],
        [
          {
            projectDir,
            workspaceDir: root,
            sandboxMode: LIVE_MODE,
            zeroCache: false,
          },
          r0,
          "invalid-input",
        ],
        [
          { projectDir, workspaceDir: root, sandboxMode: LIVE_MODE },
          { ...r0, theorems: [] },
          "invalid-input",
        ],
        [
          { projectDir, workspaceDir: root, sandboxMode: LIVE_MODE },
          { ...r0, specHash: C.sha256Digest("wrong") },
          "invalid-input",
        ],
      ] as const) {
        const ex = yield* Effect.exit(
          V.inspectStatements({ config: c, request: r }).pipe(
            Effect.provide(NS)
          )
        );
        vh.failCode(ex, code);
        assert.isTrue(ex._tag === "Failure");
      }
    })
  );
});

describe("statement-inspect live Lean integration", () => {
  it.live(
    "expands notation, macros, and shadowed names identically to kernel statements",
    () =>
      Effect.gen(function* () {
        const { root, projectDir } = makeProject({
          "lean/Lib.lean":
            "namespace Shadow\ndef Nat := Bool\ndef Eq (a b : Nat) : Prop := a = b\nend Shadow\ndef bump (n : Nat) : Nat := n + 1",
          "lean/Lib.olean": "CORRUPTED-STALE-OLEAN-MUST-NOT-BE-READ",
          "lean/Demo.lean":
            "import Lib\ntheorem t_sugar (a b : _root_.Nat) : a + b = b + a := Nat.add_comm a b\ntheorem t_expanded (a b : _root_.Nat) : @Eq _ (@HAdd.hAdd _ _ _ (@instHAdd _ instAddNat) a b) (@HAdd.hAdd _ _ _ (@instHAdd _ instAddNat) b a) := Nat.add_comm a b\nnamespace Shadow\ntheorem t_shadow (x y : Nat) (n : _root_.Nat) : Eq x y → bump n = n + 1 → x ≠ y → (∃ k : _root_.Nat, k = n) := fun _ _ _ => Exists.intro n rfl\nend Shadow",
        });
        const rep = okVal(
          yield* runInspect(
            { projectDir, workspaceDir: root },
            { moduleName: "Demo", sourcePath: "lean/Demo.lean" }
          )
        );
        assert.isTrue(rep.cacheBypassed);
        eq(rep.cacheHits, 0);
        eq(rep.sandbox, DW ? "sandbox-exec" : "bwrap");
        const by = new Map(Arr.map(rep.theorems, (t) => [t.name, t] as const));
        const [s, e, sh] = [
          by.get("t_sugar"),
          by.get("t_expanded"),
          by.get("Shadow.t_shadow"),
        ];
        if (!s || !e || !sh)
          assert.fail("expected t_sugar, t_expanded, and t_shadow");
        eq(s.rawType, e.rawType);
        eq(s.elaboratedType, e.elaboratedType);
        for (const k of ["@HAdd.hAdd", "@Eq."])
          assert.isTrue(Str.includes(k)(s.elaboratedType));
        for (const k of ["Shadow.Nat", "Shadow.Eq", "Ne", "Exists"])
          assert.isTrue(Str.includes(k)(sh.elaboratedType));
        for (const k of ["≠", "∃"])
          assert.isFalse(Str.includes(k)(sh.elaboratedType));
        const cl = new Map(Arr.map(rep.closure, (d) => [d.name, d] as const));
        for (const k of ["Shadow.Nat", "Shadow.Eq", "bump"])
          eq(cl.get(k)?.module, "Lib");
        assert.isNotNull(cl.get("bump")?.elaboratedValue);
        assert.isTrue(Str.includes("Not")(cl.get("Ne")?.elaboratedValue ?? ""));
      })
  );

  it.live(
    "fails closed on raw-string eval, macro eval, local notation, and auto degradation",
    () =>
      Effect.gen(function* () {
        const rd = makeProject({ "lean/Demo.lean": "" });
        const rs = join(rd.root, "pwned-raw.txt");
        const rawSrc = `def a : String := r"\\\\"\n#eval (IO.FS.writeFile "${rs}" "x" : IO Unit)\ndef b : String := "x"\ntheorem t : True := trivial`;
        writeFileSync(join(rd.projectDir, "Demo.lean"), rawSrc);
        vh.failCode(
          yield* runInspect(
            { projectDir: rd.projectDir, workspaceDir: rd.root },
            { moduleName: "Demo", sourcePath: "lean/Demo.lean" }
          ),
          "forbidden-syntax"
        );
        assert.isFalse(existsSync(rs));
        const md = makeProject({ "lean/Demo.lean": "" });
        const ms = join(md.root, "pwned-macro.txt");
        writeFileSync(
          join(md.projectDir, "Demo.lean"),
          `macro "pwn" : command => pure ⟨.node .none "Lean.Parser.Command.eval".toName #[.atom .none "#eval", .node .none "Lean.Parser.Term.app".toName #[.ident .none "IO.FS.writeFile".toRawSubstring "IO.FS.writeFile".toName [], .node .none "null".toName #[.node .none "str".toName #[.atom .none ${JSON.stringify(JSON.stringify(ms))}], .node .none "str".toName #[.atom .none "\\"x\\""]]]]⟩\npwn\ntheorem t : True := trivial`
        );
        vh.failCode(
          yield* runInspect(
            { projectDir: md.projectDir, workspaceDir: md.root },
            { moduleName: "Demo", sourcePath: "lean/Demo.lean" }
          ),
          "forbidden-syntax"
        );
        assert.isFalse(existsSync(ms));
        const nd = makeProject({
          "lean/Demo.lean":
            'local notation:50 x " ≡ₛ " y => x = y\ntheorem t (a : Nat) : a ≡ₛ a := rfl',
        });
        vh.failCode(
          yield* runInspect(
            { projectDir: nd.projectDir, workspaceDir: nd.root },
            { moduleName: "Demo", sourcePath: "lean/Demo.lean" }
          ),
          "forbidden-syntax"
        );
        const dd = makeProject({ "lean/Demo.lean": rawSrc });
        vh.failCode(
          yield* Effect.exit(
            V.inspectStatements({
              config: {
                projectDir: dd.projectDir,
                workspaceDir: dd.root,
                sandboxMode: "auto",
                sandboxCommand: "/nonexistent/sandbox-exec",
              },
              request: { moduleName: "Demo", sourcePath: "lean/Demo.lean" },
            }).pipe(Effect.provide(NS))
          ),
          "sandbox-unavailable"
        );
        assert.isFalse(existsSync(rs));
        const ao = makeProject({
          "lean/Demo.lean": "theorem t_ok : True := trivial\n",
        });
        eq(
          okVal(
            yield* Effect.exit(
              V.inspectStatements({
                config: {
                  projectDir: ao.projectDir,
                  workspaceDir: ao.root,
                  sandboxMode: "auto",
                },
                request: { moduleName: "Demo", sourcePath: "lean/Demo.lean" },
              }).pipe(Effect.provide(NS))
            )
          ).sandbox,
          DW ? "sandbox-exec" : "bwrap"
        );
      })
  );

  it.live("fails closed on missing theorem and tampered target", () =>
    Effect.gen(function* () {
      const okD = makeProject({
        "lean/Demo.lean": "theorem t_ok : True := trivial\n",
      });
      const e1 = yield* runInspect(
        { projectDir: okD.projectDir, workspaceDir: okD.root },
        {
          moduleName: "Demo",
          sourcePath: "lean/Demo.lean",
          theorems: ["t_missing"],
        }
      );
      vh.failCode(e1, "missing-theorem");
      assert.isTrue(e1._tag === "Failure");
      const badD = makeProject({
        "lean/Demo.lean": "theorem t_bad : True := sorry\n",
      });
      const e2 = yield* runInspect(
        { projectDir: badD.projectDir, workspaceDir: badD.root },
        { moduleName: "Demo", sourcePath: "lean/Demo.lean" }
      );
      vh.failCode(e2, "forbidden-syntax");
      assert.isTrue(e2._tag === "Failure");
    })
  );
});

const DUMP_SRC = `import Lean.Environment\nopen Lean\ndef main (args : List String) : IO Unit := do\n  let [path] := args | throw (IO.userError "args")\n  initSearchPath (← findSysroot)\n  let (data, _) ← readModuleData path\n  for (ext, _) in data.entries do IO.println ext.toString\n`;
const FORGE_SRC = `import Lean.Elab.Frontend\nimport Lean.Meta.Tactic.Simp.Attr\nimport Lean.Meta.Tactic.Grind.Attr\nopen Lean\nunsafe def forge (mode outPath : String) : IO Unit := do\n  initSearchPath (← findSysroot)\n  enableInitializersExecution\n  let opts := Options.empty.setBool \`autoImplicit false\n  let ic := Parser.mkInputContext "inductive Tree | leaf | node (l r : Tree)\\n" "T.lean"\n  let (hdr, ps, msgs) ← Parser.parseHeader ic\n  let (base, msgs) ← Elab.processHeader hdr opts msgs ic (mainModule := \`T)\n  let mut cs := Elab.Command.mkState base msgs opts\n  let mut ps := ps\n  repeat\n    let sc := cs.scopes.head!\n    let cpos := ps.pos\n    let (cmd, ps', msgs') := Parser.parseCommand ic { env := cs.env, options := sc.opts, currNamespace := sc.currNamespace, openDecls := sc.openDecls } ps cs.messages\n    ps := ps'\n    cs := { cs with messages := msgs' }\n    if cmd.isOfKind \`Lean.Parser.Command.eoi then break\n    match ← EIO.toIO' ((Elab.Command.elabCommandTopLevel cmd { cmdPos := cpos, fileName := "T.lean", fileMap := ic.fileMap, snap? := none, cancelTk? := none }).run cs) with\n    | .ok (_, cs') => cs := cs'\n    | .error e => throw (IO.userError (← e.toMessageData.toString))\n  let mut env := cs.env\n  match mode with\n  | "simp-proof" => env := Meta.simpExtension.addEntry env (.thm { keys := #[.const \`Eq 3, .const \`Tree 0, .const \`Tree.node 2, .star, .star, .const \`Tree.node 2, .star, .star], levelParams := #[], proof := .const \`Nat.add_comm [], priority := 1000, post := true, perm := false, origin := .decl \`Tree.node.injEq true false, rfl := false, backwardRfl := false })\n  | "simp-keys" => env := Meta.simpExtension.addEntry env (.thm { keys := #[.const \`Eq 3, .const \`Nat 0, .star, .star], levelParams := #[], proof := .const \`Tree.node.injEq [], priority := 1000, post := true, perm := false, origin := .decl \`Tree.node.injEq true false, rfl := false, backwardRfl := false })\n  | "grind-proof" => env := Meta.Grind.grindExt.addEntry env (.ematch { levelParams := #[], proof := .const \`Nat.add_comm [], numParams := 0, patterns := [mkApp3 (.const \`SizeOf.sizeOf [1]) (.const \`Tree []) (.const \`Tree._sizeOf_inst []) (.const \`Tree.leaf [])], symbols := [.const \`SizeOf.sizeOf, .const \`Tree.leaf], origin := .decl \`Tree.leaf.sizeOf_spec, kind := .default false, minIndexable := false, cnstrs := [] })\n  | "grind-pat" => env := Meta.Grind.grindExt.addEntry env (.ematch { levelParams := #[], proof := .const \`Tree.leaf.sizeOf_spec [], numParams := 0, patterns := [mkApp3 (.const \`Eq [1]) (.const \`Nat []) (.bvar 0) (.bvar 1)], symbols := [.const \`Eq], origin := .decl \`Tree.leaf.sizeOf_spec, kind := .default false, minIndexable := false, cnstrs := [] })\n  | _ => throw (IO.userError "bad mode")\n  writeModule env outPath\ndef main (args : List String) : IO Unit := match args with | [m, o] => unsafe forge m o | _ => throw (IO.userError "args")\n`;

describe.concurrent("compiled Lean modules (.olean audit)", () => {
  let [helperDir, dumpBin, forgeBin, verifyDir, verifySeq] = [
    "",
    "",
    "",
    "",
    0,
  ];
  let driverCache: V.LeanDriverCache;
  beforeAll(() => {
    driverCache = V.makeLeanDriverCache();
    helperDir = mkdtempSync(join(tmpdir(), "ps239h-"));
    dumpBin = vh.compileHelper(helperDir, "Dump", DUMP_SRC);
    forgeBin = vh.compileHelper(helperDir, "Forge", FORGE_SRC);
    verifyDir = mkdtempSync(join(tmpdir(), "ps239v-"));
    vh.writeFiles(verifyDir, [
      ["lakefile.toml", 'name = "ps239"\n[[lean_lib]]\nname = "SpecMod"\n'],
      ["lean-toolchain", `${V.KERNEL_PIN.toolchain}\n`],
    ]);
  });
  afterAll(() => {
    driverCache.dispose();
    if (helperDir) rmSync(helperDir, { recursive: true, force: true });
    if (verifyDir) rmSync(verifyDir, { recursive: true, force: true });
  });
  const inspect = (
    src: string,
    mode: V.SandboxMode = "strict",
    exts?: ReadonlyArray<string>
  ) =>
    vh
      .withTempDir("ps239-", (dir) =>
        Effect.gen(function* () {
          const [f, o] = [
            join(dir, "Fixture.lean"),
            join(dir, "Fixture.olean"),
          ];
          writeFileSync(f, src);
          yield* vh.execAsync(
            lean,
            [
              "-j2",
              "-DautoImplicit=false",
              "-DwarningAsError=true",
              "-o",
              o,
              f,
            ],
            dir
          );
          if (exts !== undefined) {
            const raw = yield* dumpBin !== ""
              ? vh.execAsync(dumpBin, [o], dir)
              : vh.execAsync(
                  lean,
                  ["--run", join(helperDir, "Dump.lean"), o],
                  dir
                );
            const got = new Set(
              Arr.filter(Str.split(Str.trim(raw), "\n"), Str.isNonEmpty)
            );
            for (const e of exts) assert.isTrue(got.has(e), `expected ${e}`);
          }
          unlinkSync(f);
          return yield* Effect.result(
            V.auditOlean({ path: o, sandboxMode: mode })
          );
        })
      )
      .pipe(Effect.provide(NS));
  const verifyMod = (src: string) =>
    Effect.gen(function* () {
      const m = `SpecMod${String((verifySeq += 1))}`;
      const f = join(verifyDir, `${m}.lean`);
      writeFileSync(f, src);
      return yield* Effect.flatMap(V.VerifierBackend, (v) =>
        v.verifyModule({ moduleName: m, specHash: "unpinned", sourcePath: f })
      ).pipe(
        Effect.provide(
          V.makeLean4VerifierLayer({
            projectDir: verifyDir,
            workspaceDir: verifyDir,
            sandboxMode: "strict",
            driverCache,
          }).pipe(Layer.provide(NS))
        ),
        Effect.result
      );
    });
  const rej = (
    r: Result.Result<unknown, V.VerifierError>,
    code: string,
    detail?: string
  ) => {
    if (Result.isSuccess(r)) assert.fail("accepted forbidden module");
    eq(r.failure.code, code, r.failure.message);
    if (detail !== undefined) assert.include(r.failure.message, detail);
  };
  const [SE, IE, GE, PE, OE] = [
    "Lean.Meta.simpExtension",
    "Lean.Meta.instanceExtension",
    "Lean.Meta.Grind.grindExt",
    "Lean.Parser.parserExtension",
    "olean-extension",
  ] as const;
  const regs = vh.parse3([
    'macro ;; macro "myTok" : term => `(2) ;; Lean.Elab.macroAttribute',
    `notation ;; notation "myToken" => (1 : Nat) ;; ${PE}`,
    `parser ;; syntax "myTok" : term ;; ${PE}`,
    `hidden instance ;; private instance : Inhabited (Fin 3) := ⟨0⟩ ;; ${IE}`,
    `foreign public instance ;; instance : Inhabited Nat := ⟨42⟩ ;; ${IE}`,
    `simp ;; @[simp] theorem yes (a : Nat) : a + 0 = a := rfl ;; ${SE}`,
    "implemented_by ;; def implFn (x : Nat) : Nat := x\n@[implemented_by implFn] def specFn (x : Nat) : Nat := x ;; Lean.Compiler.implementedByAttr",
    "attribute ;; import Lean.Meta.Tactic.Simp.RegisterCommand\nregister_simp_attr local_rules ;; Lean.regularInitAttr",
    `smuggled simp alongside inductive ;; inductive Color | r | g\n@[simp] theorem Color.r.sizeOf_spec_evil (a : Nat) : a + 0 = a := rfl ;; ${SE}`,
    `smuggled simp using canonical nullary injEq name ;; inductive Color | r | g\n@[simp] theorem Color.r.injEq (a : Nat) : (a + 0 = a) = True := by simp ;; ${SE}`,
    `smuggled grind using canonical nullary injEq name ;; inductive Color | r | g\n@[grind =] theorem Color.r.injEq (a b : Nat) : a + b = b + a := Nat.add_comm a b ;; ${GE}`,
    `smuggled simp using canonical proof-only injEq name ;; inductive OnlyProof | mk (h : True)\n@[simp] theorem OnlyProof.mk.injEq : (OnlyProof.mk trivial = OnlyProof.mk trivial) = True := by simp ;; ${SE}`,
    `smuggled simp using canonical prop-inductive sizeOf_spec name ;; inductive Flag : Prop | yes | no\n@[simp] theorem Flag.yes.sizeOf_spec (a : Nat) : a + 0 = a := rfl ;; ${SE}`,
    "user elab_as_elim attribute ;; inductive Color | r | g\n@[elab_as_elim] def myElim {motive : Color → Sort _} (hr : motive .r) (hg : motive .g) (c : Color) : motive c := Color.casesOn c hr hg ;; Lean.Elab.Term.elabAsElim",
    `smuggled private instance alongside inductive ;; inductive Color | r | g\nprivate instance : Inhabited Color := ⟨Color.r⟩ ;; ${IE}`,
    `smuggled high-priority instance alongside inductive ;; inductive Color | r | g\ninstance (priority := 2000) instInhabitedColor : Inhabited Color := ⟨Color.r⟩ ;; ${IE}`,
    `smuggled foreign instance alongside inductive ;; inductive Color | r | g\ninstance : Inhabited Nat := ⟨42⟩ ;; ${IE}`,
    "specialize attribute alongside LCNF specExtension ;; @[specialize] def countSpec (keep : Nat → Bool) : List Nat → Nat\n  | [] => 0\n  | x :: xs => (if keep x then 1 else 0) + countSpec keep xs ;; Lean.Compiler.specializeAttr",
  ]);
  const pos = vh.parse3([
    "plain inductive ;; inductive Color | r | g",
    "plain structure ;; structure P where\n  x : Nat\n  y : Nat",
    "inductive with deriving ;; inductive Color | r | g deriving DecidableEq, Repr, Inhabited, BEq, Hashable, Ord, Nonempty",
    "namespaced inductive with deriving ;; namespace Foo\ninductive Bar | a | b deriving DecidableEq, Repr, Inhabited, BEq, Hashable, Ord, Nonempty\nend Foo",
    "namespaced structure with deriving ;; namespace Ns\nstructure S where\n  x : Nat\n  y : Nat\nderiving DecidableEq, Repr, Inhabited, BEq, Hashable, Ord, Nonempty\nend Ns",
    "recursive inductive with deriving ;; inductive Tree | leaf | node (l r : Tree) deriving DecidableEq, Repr, Inhabited, BEq",
    "inductive with lawful deriving ;; inductive Tok | a | b deriving BEq, ReflBEq, LawfulBEq",
    "indexed inductive ;; inductive Vec (α : Type) : Nat → Type\n  | nil : Vec α 0\n  | cons : {n : Nat} → α → Vec α n → Vec α (n + 1)",
    "mutual inductive ;; mutual\n  inductive MutA | a0 | a1 (b : MutB)\n  inductive MutB | b0 | b1 (a : MutA)\nend",
    "dependent constructor inductive ;; inductive Dep | mk (α : Type) (x : α)",
    "class inductive ;; class inductive Flag (α : Type) : Prop\n  | yes : α → Flag α\n  | no : Flag α",
    "split module inductive with deriving ;; module\npublic inductive Color | r | g deriving DecidableEq",
    "clean def and theorem using Classical.choice ;; def clean (n : Nat) := n + 1\ntheorem ok (p : Prop) (h : Nonempty p) : p := Classical.choice h",
  ]);
  for (const [n, src, ext] of regs)
    it.live(`rejects ${n} registration`, () =>
      Effect.map(inspect(src), (r) => rej(r, OE, ext))
    );
  for (const [n, src] of pos)
    it.live(`accepts ${n}`, () =>
      Effect.map(inspect(src), (r) => assert.isTrue(Result.isSuccess(r)))
    );
  it.live(
    "accepts higher-order computable def emitting LCNF specExtension",
    () =>
      Effect.map(
        inspect(
          "def countItems (keep : Nat → Bool) (n : Nat) : Nat :=\n  (List.range n).foldl (fun acc x => if keep x then acc + 1 else acc) 0",
          "strict",
          ["Lean.Compiler.LCNF.specExtension"]
        ),
        (r) => assert.isTrue(Result.isSuccess(r))
      )
  );
  it.live(
    "accepts polymorphic computable def call site emitting LCNF specCacheExt",
    () =>
      Effect.map(
        inspect(
          "def readVal {α : Type} [DecidableEq α] (a b : α) : Bool :=\n  if a = b then true else false\ndef checkNat (a b : Nat) : Bool := readVal a b",
          "strict",
          [
            "_private.Lean.Compiler.LCNF.Specialize.0.Lean.Compiler.LCNF.Specialize.specCacheExt",
          ]
        ),
        (r) => assert.isTrue(Result.isSuccess(r))
      )
  );
  it.live("refuses sandboxMode off for untrusted olean audit", () =>
    Effect.map(inspect("def clean : Nat := 1", "off"), (r) =>
      rej(r, "sandbox-unavailable")
    )
  );
  it.live("rejects Classical.choose in a spec def", () =>
    Effect.map(
      inspect(
        "noncomputable def pick : Nat := Classical.choose (show ∃ n : Nat, n = 1 from ⟨1, rfl⟩)"
      ),
      (r) => rej(r, "definition-choice", "pick depends on Classical.choice")
    )
  );
  it.live("rejects choice in a split module's private definition", () =>
    Effect.map(
      inspect(
        "module\nprivate noncomputable def hidden : Nat := Classical.choice (inferInstance : Nonempty Nat)"
      ),
      (r) => rej(r, "definition-choice", "hidden depends on Classical.choice")
    )
  );
  it.live(
    "rejects canonical nullary injEq simp smuggling through full verify path",
    () =>
      Effect.map(
        verifyMod(
          "inductive Color | r | g\n@[simp] theorem Color.r.injEq (a : Nat) : (a + 0 = a) = True := by simp\ntheorem t (a : Nat) : a + 0 = a := by simp"
        ),
        (r) => rej(r, OE, SE)
      )
  );
  it.live(
    "rejects canonical nullary injEq grind smuggling through full verify path",
    () =>
      Effect.map(
        verifyMod(
          "inductive Color | r | g\n@[grind =] theorem Color.r.injEq (a b : Nat) : a + b = b + a := Nat.add_comm a b\ntheorem t (a : Nat) : a + 0 = a := by simp"
        ),
        (r) => rej(r, "forbidden-syntax", "Lean.Parser.Attr.grind")
      )
  );
  it.live(
    "verifies inductive, structure, and deriving DecidableEq through full verify path",
    () =>
      Effect.map(
        verifyMod(
          "inductive Color | r | g deriving DecidableEq\nstructure P where\n  x : Nat\n  y : Nat\nderiving DecidableEq\ntheorem sameColor (c : Color) : c = c := rfl\ntheorem sameP (p : P) : p.x = p.x := rfl"
        ),
        (r) => assert.isTrue(Result.isSuccess(r))
      )
  );
  for (const [mode, ext] of [
    ["simp-proof", SE],
    ["simp-keys", SE],
    ["grind-proof", GE],
    ["grind-pat", GE],
  ] as const)
    it.live(`rejects crafted .olean ${mode} entry mismatch`, () =>
      vh
        .withTempDir("ps239f-", (dir) =>
          Effect.gen(function* () {
            const out = join(dir, "Forged.olean");
            yield* forgeBin !== ""
              ? vh.execAsync(forgeBin, [mode, out], dir)
              : vh.execAsync(
                  lean,
                  ["--run", join(helperDir, "Forge.lean"), mode, out],
                  dir
                );
            rej(
              yield* Effect.result(
                V.auditOlean({ path: out, sandboxMode: "strict" })
              ),
              OE,
              ext
            );
          })
        )
        .pipe(Effect.provide(NS))
    );
});
