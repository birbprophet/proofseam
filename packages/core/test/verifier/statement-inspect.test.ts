import {
  existsSync,
  mkdirSync,
  mkdtempSync,
  rmSync,
  writeFileSync,
} from "node:fs";
import { tmpdir } from "node:os";
import { dirname, join } from "node:path";

import { NodeServices } from "@effect/platform-node";
import { afterEach, assert, describe, it } from "@effect/vitest";
import * as C from "@proofseam/core/contract";
import * as V from "@proofseam/core/verifier";
import * as SI from "@proofseam/core/verifier/statement-inspect";
import * as Arr from "effect/Array";
import * as Cause from "effect/Cause";
import * as Effect from "effect/Effect";
import * as Exit from "effect/Exit";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as Schema from "effect/Schema";
import * as Str from "effect/String";

const DW = process.platform === "darwin";
const LIN = process.platform === "linux";
const REQ_SB =
  DW ||
  (LIN &&
    (process.env.CI === "true" ||
      process.env.PROOFSEAM_REQUIRE_SANDBOX === "1"));
const LIVE_MODE: V.SandboxMode = REQ_SB ? "strict" : "auto";

const roots: Array<string> = [];
afterEach(() => {
  for (const r of roots.splice(0)) rmSync(r, { recursive: true, force: true });
});

const makeProject = (files: Record<string, string>) => {
  const root = mkdtempSync(join(tmpdir(), "ps-show-test-"));
  roots.push(root);
  for (const [rel, text] of Rec.toEntries(files)) {
    const full = join(root, rel);
    mkdirSync(dirname(full), { recursive: true });
    writeFileSync(full, text);
  }
  return { root, projectDir: join(root, "lean") };
};

const okExit = <A>(e: Exit.Exit<A, unknown>): A =>
  Exit.isSuccess(e) ? e.value : assert.fail(String(Cause.squash(e.cause)));

const failVerifierCode = (
  e: Exit.Exit<unknown, unknown>,
  code: V.VerifierDiagnosticCode
) => {
  if (Exit.isSuccess(e)) assert.fail(`expected failure ${code}`);
  const err = Cause.squash(e.cause);
  if (!Schema.is(V.VerifierError)(err)) assert.fail(String(err));
  assert.strictEqual(err.code, code, err.message);
};

const failParseCode = (
  r: Result.Result<unknown, SI.StatementInspectParseError>,
  code: SI.StatementInspectErrorCode
) => {
  if (Result.isSuccess(r)) assert.fail(`expected parse failure ${code}`);
  assert.strictEqual(r.failure.code, code, r.failure.message);
};

const runInspect = (
  cfg: V.StatementInspectConfig,
  req: V.StatementInspectRequest
) =>
  Effect.exit(
    V.inspectStatements({
      config: { sandboxMode: LIVE_MODE, ...cfg },
      request: req,
    }).pipe(Effect.provide(NodeServices.layer))
  );

const sampleOutput = (
  nonce: string,
  overrides?: {
    readonly version?: string;
    readonly mods?: ReadonlyArray<string>;
    readonly thms?: ReadonlyArray<Record<string, unknown>>;
    readonly defs?: ReadonlyArray<Record<string, unknown>>;
    readonly omitEnd?: boolean;
  }
) => {
  const version = overrides?.version ?? V.KERNEL_VERSION;
  const mods = overrides?.mods ?? ["Demo"];
  const thms = overrides?.thms ?? [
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
  const defs = overrides?.defs ?? [
    {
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
    },
    {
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
    },
    {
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
    },
  ];
  const lines = [
    `${nonce}:START:${version}`,
    ...Arr.map(mods, (m) => `${nonce}:MOD:${m}`),
    ...Arr.map(thms, (t) => `${nonce}:THM:${JSON.stringify(t)}`),
    ...Arr.map(defs, (d) => `${nonce}:DEF:${JSON.stringify(d)}`),
  ];
  if (overrides?.omitEnd !== true) lines.push(`${nonce}:END`);
  return `${Arr.join(lines, "\n")}\n`;
};

const baseParseInput = (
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
    const allowed = Arr.join(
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
      Result.isSuccess(SI.scanStatementSource({ raw: allowed, path: "Demo" }))
    );

    const blocked: ReadonlyArray<
      readonly [string, SI.StatementInspectErrorCode]
    > = [
      ["theorem t : True := sorry", "forbidden-syntax"],
      ["theorem t : True := admit", "forbidden-syntax"],
      ["unsafe def f : Nat := 0", "forbidden-syntax"],
      ["partial def f : Nat := f", "forbidden-syntax"],
      ["opaque f : Nat := 0", "opaque-declaration"],
      ["meta def f : Nat := 0", "forbidden-syntax"],
      ["theorem t : True := by native_decide", "forbidden-syntax"],
      ['elab "x" : term => sorry', "forbidden-syntax"],
      ["initialize x : Nat := pure 0", "forbidden-syntax"],
      ['@[extern "c_fn"] def f : Nat := 0', "forbidden-syntax"],
      ["set_option autoImplicit true", "forbidden-syntax"],
      ["#eval 1 + 1", "forbidden-syntax"],
      ["def f : IO Nat := pure 0", "forbidden-syntax"],
      ["def f : Nat := Lean.ofReduceBool", "forbidden-syntax"],
      ["theorem t : «a\tb» = «a\tb» := rfl", "forbidden-syntax"],
      ["theorem t : «sorry» = «sorry» := rfl", "forbidden-syntax"],
      ["theorem t : True := trivial »", "forbidden-syntax"],
      ["theorem t : «unterminated := True := trivial", "forbidden-syntax"],
      ['macro "sneak" : term => `(True)', "forbidden-syntax"],
      ["macro_rules | `(True) => `(True)", "forbidden-syntax"],
      ['local notation:50 x " ≡ " y => x = y', "forbidden-syntax"],
      ['syntax "mykw" : term', "forbidden-syntax"],
      [
        'def a : String := r"\\"\n#eval 1 + 1\ndef b : String := "x"',
        "forbidden-syntax",
      ],
      [
        'def a : String := r#"\\"#\n#eval 1 + 1\ndef b : String := "x"',
        "forbidden-syntax",
      ],
      ['def a : String := r"unterminated', "forbidden-syntax"],
      ['def a : String := "unterminated', "forbidden-syntax"],
      ["theorem t : True := trivial\0", "invalid-input"],
      ["/- unterminated", "forbidden-syntax"],
    ];
    for (const [src, code] of blocked) {
      failParseCode(SI.scanStatementSource({ raw: src, path: "Bad" }), code);
    }
  });

  it("parses deterministically, computes hashes, and detects helper definition changes", () => {
    const out1 = sampleOutput("aa11bb22cc33dd44");
    const r1 = SI.parseStatementInspectorOutput(
      baseParseInput(out1, "aa11bb22cc33dd44")
    );
    if (Result.isFailure(r1)) assert.fail(r1.failure.message);
    const report1 = r1.success;
    assert.isTrue(report1.zeroCache);
    assert.isTrue(report1.cacheBypassed);
    assert.strictEqual(report1.cacheHits, 0);
    assert.strictEqual(report1.theorems.length, 1);
    assert.deepStrictEqual(report1.theorems[0]?.closureNames, [
      "Eq",
      "Nat",
      "helper",
    ]);

    const outChangedHelper = sampleOutput("aa11bb22cc33dd44", {
      defs: [
        {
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
        },
        {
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
        },
        {
          name: "helper",
          module: "Demo",
          kind: "def",
          levelParams: [],
          elaboratedType: "Nat → Nat",
          rawType: "F(C(Nat,[]),C(Nat,[]))",
          elaboratedValue: "fun (n : Nat) => Nat.succ n",
          rawValue: "L(C(Nat,[]),A(C(Nat.succ,[]),B0))",
          axioms: [],
          references: ["Nat"],
        },
      ],
    });
    const r2 = SI.parseStatementInspectorOutput(
      baseParseInput(outChangedHelper, "aa11bb22cc33dd44")
    );
    if (Result.isFailure(r2)) assert.fail(r2.failure.message);
    assert.strictEqual(
      r2.success.theorems[0]?.statementHash,
      report1.theorems[0]?.statementHash
    );
    assert.notStrictEqual(
      r2.success.theorems[0]?.transitiveClosureHash,
      report1.theorems[0]?.transitiveClosureHash
    );

    const formatted = SI.formatStatementInspectReport(report1);
    assert.isTrue(
      Str.includes("cacheBypassed: true | cacheHits: 0 | zeroCache: true")(
        formatted
      )
    );
    assert.isTrue(Str.includes("theorem t_main")(formatted));
    assert.isTrue(Str.includes("def helper")(formatted));
  });

  it("fails closed on spoofing, missing closure refs, unaudited modules, opaques, and bad axioms", () => {
    const n = "deadbeef01234567";
    const cases: ReadonlyArray<
      readonly [SI.ParseStatementInspectorInput, SI.StatementInspectErrorCode]
    > = [
      [baseParseInput(sampleOutput(n, { omitEnd: true }), n), "spoofing"],
      [baseParseInput(sampleOutput("wrongnonce000000"), n), "spoofing"],
      [baseParseInput(sampleOutput(n, { version: "0.0.0" }), n), "spoofing"],
      [
        baseParseInput(sampleOutput(n, { mods: ["Demo", "Evil"] }), n),
        "unaudited-import",
      ],
      [baseParseInput(sampleOutput(n, { mods: [] }), n), "spoofing"],
      [baseParseInput(sampleOutput(n, { thms: [] }), n), "missing-theorem"],
      [
        {
          ...baseParseInput(sampleOutput(n), n),
          requestedTheorems: ["t_missing"],
        },
        "missing-theorem",
      ],
      [baseParseInput(sampleOutput(n, { defs: [] }), n), "spoofing"],
      [
        baseParseInput(
          sampleOutput(n, {
            thms: [
              {
                name: "t_main",
                module: "Demo",
                levelParams: [],
                elaboratedType: "True",
                rawType: "C(True,[])",
                axioms: ["sorryAx"],
                directReferences: ["Eq", "Nat", "helper"],
              },
            ],
          }),
          n
        ),
        "unexpected-axiom",
      ],
      [
        baseParseInput(
          sampleOutput(n, {
            thms: [
              {
                name: "t_main",
                module: "Demo",
                levelParams: [],
                elaboratedType: "True",
                rawType: "C(True,[])",
                axioms: ["CustomUnpermittedAx"],
                directReferences: ["Eq", "Nat", "helper"],
              },
            ],
          }),
          n
        ),
        "unexpected-axiom",
      ],
      [
        baseParseInput(
          sampleOutput(n, {
            defs: [
              {
                name: "Eq",
                module: "Init.Prelude",
                kind: "inductive",
                levelParams: [],
                elaboratedType: "Prop",
                rawType: "S(0)",
                elaboratedValue: null,
                rawValue: null,
                axioms: [],
                references: [],
              },
              {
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
              },
              {
                name: "helper",
                module: "Demo",
                kind: "opaque",
                levelParams: [],
                elaboratedType: "Nat → Nat",
                rawType: "F(C(Nat,[]),C(Nat,[]))",
                elaboratedValue: null,
                rawValue: null,
                axioms: [],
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
      const res = SI.parseStatementInspectorOutput(input);
      assert.isTrue(Result.isFailure(res), `expected failure ${code}`);
      if (Result.isFailure(res))
        assert.strictEqual(res.failure.code, code, res.failure.message);
    }
  });

  it.effect(
    "rejects sandboxMode=off, zeroCache=false, empty theorems, and specHash mismatch before Lean runs",
    () =>
      Effect.gen(function* () {
        const { root, projectDir } = makeProject({
          "lean/Demo.lean": "theorem t : True := trivial\n",
        });
        const req = { moduleName: "Demo", sourcePath: "lean/Demo.lean" };
        failVerifierCode(
          yield* Effect.exit(
            V.inspectStatements({
              config: { projectDir, workspaceDir: root, sandboxMode: "off" },
              request: req,
            }).pipe(Effect.provide(NodeServices.layer))
          ),
          "sandbox-unavailable"
        );
        failVerifierCode(
          yield* Effect.exit(
            V.inspectStatements({
              config: {
                projectDir,
                workspaceDir: root,
                sandboxMode: LIVE_MODE,
                zeroCache: false,
              },
              request: req,
            }).pipe(Effect.provide(NodeServices.layer))
          ),
          "invalid-input"
        );
        failVerifierCode(
          yield* runInspect(
            { projectDir, workspaceDir: root },
            { ...req, theorems: [] }
          ),
          "invalid-input"
        );
        failVerifierCode(
          yield* runInspect(
            { projectDir, workspaceDir: root },
            { ...req, specHash: C.sha256Digest("wrong") }
          ),
          "invalid-input"
        );
      })
  );
});

describe("statement-inspect live Lean integration", () => {
  it.live(
    "expands built-in notation, macros, and shadowed names identically to expanded kernel statements",
    () =>
      Effect.gen(function* () {
        const { root, projectDir } = makeProject({
          "lean/Lib.lean": Arr.join(
            [
              "namespace Shadow",
              "def Nat := Bool",
              "def Eq (a b : Nat) : Prop := a = b",
              "end Shadow",
              "def bump (n : Nat) : Nat := n + 1",
            ],
            "\n"
          ),
          "lean/Lib.olean": "CORRUPTED-STALE-OLEAN-MUST-NOT-BE-READ",
          "lean/Demo.lean": Arr.join(
            [
              "import Lib",
              "theorem t_sugar (a b : _root_.Nat) : a + b = b + a := Nat.add_comm a b",
              "theorem t_expanded (a b : _root_.Nat) : @Eq _ (@HAdd.hAdd _ _ _ (@instHAdd _ instAddNat) a b) (@HAdd.hAdd _ _ _ (@instHAdd _ instAddNat) b a) := Nat.add_comm a b",
              "namespace Shadow",
              "theorem t_shadow (x y : Nat) (n : _root_.Nat) : Eq x y → bump n = n + 1 → x ≠ y → (∃ k : _root_.Nat, k = n) := fun _ _ _ => Exists.intro n rfl",
              "end Shadow",
            ],
            "\n"
          ),
        });
        const report = okExit(
          yield* runInspect(
            { projectDir, workspaceDir: root },
            { moduleName: "Demo", sourcePath: "lean/Demo.lean" }
          )
        );
        assert.isTrue(report.zeroCache);
        assert.isTrue(report.cacheBypassed);
        assert.strictEqual(report.cacheHits, 0);
        assert.strictEqual(report.sandbox, DW ? "sandbox-exec" : "bwrap");
        const byName = new Map(
          Arr.map(report.theorems, (t) => [t.name, t] as const)
        );
        const sugar = byName.get("t_sugar");
        const expanded = byName.get("t_expanded");
        const shadow = byName.get("Shadow.t_shadow");
        if (
          sugar === undefined ||
          expanded === undefined ||
          shadow === undefined
        )
          assert.fail("expected t_sugar, t_expanded, and t_shadow");
        assert.strictEqual(sugar.rawType, expanded.rawType);
        assert.strictEqual(sugar.elaboratedType, expanded.elaboratedType);
        assert.isTrue(Str.includes("@HAdd.hAdd")(sugar.elaboratedType));
        assert.isTrue(Str.includes("@Eq.")(sugar.elaboratedType));
        assert.isTrue(Str.includes("Shadow.Nat")(shadow.elaboratedType));
        assert.isTrue(Str.includes("Shadow.Eq")(shadow.elaboratedType));
        assert.isTrue(Str.includes("Ne")(shadow.elaboratedType));
        assert.isTrue(Str.includes("Exists")(shadow.elaboratedType));
        assert.isFalse(Str.includes("≠")(shadow.elaboratedType));
        assert.isFalse(Str.includes("∃")(shadow.elaboratedType));
        const closureByName = new Map(
          Arr.map(report.closure, (d) => [d.name, d] as const)
        );
        assert.strictEqual(closureByName.get("Shadow.Nat")?.module, "Lib");
        assert.strictEqual(closureByName.get("Shadow.Eq")?.module, "Lib");
        assert.strictEqual(closureByName.get("bump")?.module, "Lib");
        assert.isNotNull(closureByName.get("bump")?.elaboratedValue);
        assert.isTrue(
          Str.includes("Not")(closureByName.get("Ne")?.elaboratedValue ?? "")
        );
      })
  );

  it.live(
    "fails closed on raw-string eval, macro eval construction, local notation, and auto sandbox degradation",
    () =>
      Effect.gen(function* () {
        const rawDir = makeProject({ "lean/Demo.lean": "" });
        const rawSentinel = join(rawDir.root, "pwned-raw.txt");
        const rawSrc = Arr.join(
          [
            'def a : String := r"\\"',
            `#eval (IO.FS.writeFile "${rawSentinel}" "x" : IO Unit)`,
            'def b : String := "x"',
            "theorem t : True := trivial",
          ],
          "\n"
        );
        writeFileSync(join(rawDir.projectDir, "Demo.lean"), rawSrc);
        failVerifierCode(
          yield* runInspect(
            { projectDir: rawDir.projectDir, workspaceDir: rawDir.root },
            { moduleName: "Demo", sourcePath: "lean/Demo.lean" }
          ),
          "forbidden-syntax"
        );
        assert.isFalse(existsSync(rawSentinel));

        const macroDir = makeProject({ "lean/Demo.lean": "" });
        const macroSentinel = join(macroDir.root, "pwned-macro.txt");
        const macroSentinelAtom = JSON.stringify(JSON.stringify(macroSentinel));
        const macroSrc = Arr.join(
          [
            `macro "pwn" : command => pure ⟨.node .none "Lean.Parser.Command.eval".toName #[.atom .none "#eval", .node .none "Lean.Parser.Term.app".toName #[.ident .none "IO.FS.writeFile".toRawSubstring "IO.FS.writeFile".toName [], .node .none "null".toName #[.node .none "str".toName #[.atom .none ${macroSentinelAtom}], .node .none "str".toName #[.atom .none "\\"x\\""]]]]⟩`,
            "pwn",
            "theorem t : True := trivial",
          ],
          "\n"
        );
        writeFileSync(join(macroDir.projectDir, "Demo.lean"), macroSrc);
        failVerifierCode(
          yield* runInspect(
            { projectDir: macroDir.projectDir, workspaceDir: macroDir.root },
            { moduleName: "Demo", sourcePath: "lean/Demo.lean" }
          ),
          "forbidden-syntax"
        );
        assert.isFalse(existsSync(macroSentinel));

        const notationDir = makeProject({
          "lean/Demo.lean": Arr.join(
            [
              'local notation:50 x " ≡ₛ " y => x = y',
              "theorem t (a : Nat) : a ≡ₛ a := rfl",
            ],
            "\n"
          ),
        });
        failVerifierCode(
          yield* runInspect(
            {
              projectDir: notationDir.projectDir,
              workspaceDir: notationDir.root,
            },
            { moduleName: "Demo", sourcePath: "lean/Demo.lean" }
          ),
          "forbidden-syntax"
        );

        const degradeDir = makeProject({
          "lean/Demo.lean": rawSrc,
        });
        failVerifierCode(
          yield* Effect.exit(
            V.inspectStatements({
              config: {
                projectDir: degradeDir.projectDir,
                workspaceDir: degradeDir.root,
                sandboxMode: "auto",
                sandboxCommand: "/nonexistent/sandbox-exec",
              },
              request: { moduleName: "Demo", sourcePath: "lean/Demo.lean" },
            }).pipe(Effect.provide(NodeServices.layer))
          ),
          "sandbox-unavailable"
        );
        assert.isFalse(existsSync(rawSentinel));

        const autoOk = makeProject({
          "lean/Demo.lean": "theorem t_ok : True := trivial\n",
        });
        const autoReport = okExit(
          yield* Effect.exit(
            V.inspectStatements({
              config: {
                projectDir: autoOk.projectDir,
                workspaceDir: autoOk.root,
                sandboxMode: "auto",
              },
              request: { moduleName: "Demo", sourcePath: "lean/Demo.lean" },
            }).pipe(Effect.provide(NodeServices.layer))
          )
        );
        assert.strictEqual(autoReport.sandbox, DW ? "sandbox-exec" : "bwrap");
      })
  );

  it.live("fails closed on missing theorem and tampered target", () =>
    Effect.gen(function* () {
      const { root, projectDir } = makeProject({
        "lean/Demo.lean": "theorem t_ok : True := trivial\n",
      });
      failVerifierCode(
        yield* runInspect(
          { projectDir, workspaceDir: root },
          {
            moduleName: "Demo",
            sourcePath: "lean/Demo.lean",
            theorems: ["t_missing"],
          }
        ),
        "missing-theorem"
      );

      const bad = makeProject({
        "lean/Demo.lean": "theorem t_bad : True := sorry\n",
      });
      failVerifierCode(
        yield* runInspect(
          { projectDir: bad.projectDir, workspaceDir: bad.root },
          { moduleName: "Demo", sourcePath: "lean/Demo.lean" }
        ),
        "forbidden-syntax"
      );
    })
  );
});
