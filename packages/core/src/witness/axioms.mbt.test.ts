import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";

import { assert, describe, it } from "@effect/vitest";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";
import * as Schema from "effect/Schema";
import * as Str from "effect/String";

import { exhaustive } from "../exhaustive.fake.ts";
import { diffLeanSpecs, runCli, verifyStatementImmutability } from "./index.ts";

const proofs = ["True.intro", "firstAx", "secondAx"] as const;

const project = (dir: string, head: boolean, changes: boolean) => {
  const changed = changes && head;
  const library = ["axiom firstAx : True", "axiom secondAx : True"];
  if (head) library.reverse();
  const main = ["import Library"];
  const moved = head ? main : library;
  moved.push("axiom movedAx : True", "theorem moved : True := movedAx");
  const dependencies = new Map<string, string>();
  const claim = (name: string, proof: string) => {
    main.push(`theorem ${name} : True := ${proof}`);
    dependencies.set(name, proof);
  };
  for (const [i, before] of proofs.entries())
    for (const [j, after] of proofs.entries()) {
      const name = `claim${i}${j}`;
      claim(name, changed ? after : before);
      claim(`via${i}${j}`, name);
    }
  claim(changed ? "renamed" : "original", "firstAx");
  const replacement = changes ? "firstAx" : "True.intro";
  claim("former", head ? replacement : "removed");
  if (changed) {
    claim("fresh", "secondAx");
    main.push("theorem standard : True = True := propext Iff.rfl");
  }
  if (changes) {
    library.push("axiom Local._native.rule : True");
    claim("nativeUse", "Local._native.rule");
    main.push(
      head
        ? "theorem auxNative : True := by as_aux_lemma => exact Local._native.rule"
        : "theorem auxNative : True := Local._native.rule"
    );
    dependencies.set("auxNative", "Local._native.rule");
  }
  main.push(
    head
      ? "theorem refactor : True := by as_aux_lemma => exact firstAx"
      : "theorem refactor : True := firstAx"
  );
  dependencies.set("refactor", "firstAx");
  main.push(
    changed
      ? "theorem auxNew : True := by as_aux_lemma => exact secondAx"
      : "theorem auxNew : True := True.intro"
  );
  dependencies.set("auxNew", changed ? "secondAx" : "True.intro");
  main.push(
    changed
      ? "theorem orphan : True := by change (fun _ : True => True) (by as_aux_lemma => exact firstAx); exact True.intro"
      : "theorem orphan : True := True.intro"
  );
  if (changed) dependencies.set("orphan._proof", "firstAx");
  const ctorBody = changed ? "False" : "True";
  library.push(
    `inductive CtorProp : Prop where | mk : ${ctorBody} → CtorProp`,
    `structure FieldProp : Prop where\n  field : ${ctorBody}`
  );
  const axioms = new Map([
    ["direct", changed ? "False" : "True"],
    ["indirect", "aliasProp"],
    ["poly", changed ? "Type → Type" : "Type u → Type u"],
    ["ctorAx", "CtorProp"],
    ["fieldAx", "FieldProp"],
  ]);
  if (changed) axioms.set("added", "True");
  if (!head) axioms.set("removed", "True");
  const definitions = new Map([
    ["sourceProp", changed ? "False" : "True"],
    ["aliasProp", "sourceProp"],
    ["CtorProp", ctorBody],
    ["FieldProp", ctorBody],
  ]);
  for (const [name, value] of definitions)
    if (name !== "CtorProp" && name !== "FieldProp")
      library.push(`def ${name} : Prop := ${value}`);
  for (const [name, type] of axioms) library.push(`axiom ${name} : ${type}`);
  fs.mkdirSync(dir);
  const write = (name: string, lines: ReadonlyArray<string>) =>
    fs.writeFileSync(
      path.join(dir, name),
      Arr.join(lines, head ? "\n\n" : "\n")
    );
  write("Library.lean", library);
  write("Main.lean", main);
  const resolve = (graph: Map<string, string>, start: string): string => {
    const next = graph.get(start);
    return next === undefined ? start : resolve(graph, next);
  };
  return {
    uses: new Map(
      Arr.map(
        [...dependencies.keys()],
        (name) => [name, resolve(dependencies, name)] as const
      )
    ),
    types: new Map(
      Arr.map(
        [...axioms],
        ([name, type]) => [name, resolve(definitions, type)] as const
      )
    ),
  };
};

const workspace = Effect.acquireRelease(
  Effect.sync(() =>
    fs.realpathSync(fs.mkdtempSync(path.join(os.tmpdir(), "axioms-")))
  ),
  (dir) => Effect.sync(() => fs.rmSync(dir, { recursive: true, force: true }))
);

describe("Lean witness", () => {
  it.live(
    "matches declaration dependencies and axiom signatures across Lean modules in both modes",
    () =>
      Effect.scoped(
        Effect.gen(function* () {
          const root = yield* workspace;
          const verdict = yield* exhaustive({
            axes: { changes: [true, false] },
            prop: ({ changes }) =>
              Effect.gen(function* () {
                const basePath = path.join(root, `base-${changes}`);
                const headPath = path.join(root, `head-${changes}`);
                const base = project(basePath, false, changes);
                const head = project(headPath, true, changes);
                const expected: Array<string> = [];
                for (const [name, ax] of head.uses)
                  if (
                    ax !== "True.intro" &&
                    (ax === "Local._native.rule" || base.uses.get(name) !== ax)
                  )
                    expected.push(`${name}: axiom dependency: ${ax}`);
                if (changes)
                  expected.push(
                    "Local._native.rule: axiom dependency: Local._native.rule"
                  );
                for (const [name, type] of head.types)
                  if (base.types.get(name) !== type)
                    expected.push(
                      `${name}: ${base.types.has(name) ? "axiom modified" : "new axiom"}`
                    );
                const input = { basePath, headPath };
                const [full, hashes] = yield* Effect.all(
                  [
                    Effect.result(diffLeanSpecs(input)),
                    Effect.result(verifyStatementImmutability(input)),
                  ],
                  { concurrency: 2 }
                );
                assert.isTrue(
                  Result.isSuccess(full),
                  Result.isFailure(full) ? full.failure.message : ""
                );
                const normalize = Str.replace(
                  /orphan\._proof_[0-9_]+/,
                  "orphan._proof"
                );
                if (Result.isSuccess(full)) {
                  const actual = Arr.flatMap(full.success.findings, (f) =>
                    f.declKind === "axiom" ||
                    Str.startsWith("axiom dependency:")(f.detail)
                      ? [normalize(`${f.kind} ${f.name}: ${f.detail}`)]
                      : []
                  );
                  assert.deepStrictEqual(
                    actual.sort(),
                    Arr.map(expected, (s) => `SILENT_WEAKENING ${s}`).sort()
                  );
                }
                assert.strictEqual(Result.isFailure(hashes), changes);
                if (Result.isFailure(hashes))
                  assert.deepStrictEqual(
                    Arr.map(
                      Str.split("\n")(hashes.failure.message),
                      normalize
                    ).sort(),
                    Arr.map(expected, (s) => `SILENT_WEAKENING ${s}`).sort()
                  );
                else assert.isTrue(hashes.success.immutable);
              }),
          });
          assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
          assert.strictEqual(verdict.runs, 2);
        })
      ),
    120_000
  );

  it.live(
    "reports changed out-of-scope axioms on in-scope dependents under spec roots in both modes",
    () =>
      Effect.scoped(
        Effect.gen(function* () {
          const root = yield* workspace;
          const verdict = yield* exhaustive({
            axes: { changes: [true, false] },
            prop: ({ changes }) =>
              Effect.gen(function* () {
                const basePath = path.join(root, `scoped-base-${changes}`);
                const headPath = path.join(root, `scoped-head-${changes}`);
                fs.mkdirSync(basePath);
                fs.mkdirSync(headPath);
                fs.writeFileSync(
                  path.join(basePath, "Lib.lean"),
                  "axiom Lib.ax : True\n"
                );
                fs.writeFileSync(
                  path.join(basePath, "Spec.lean"),
                  "import Lib\ntheorem Spec.claim : True := Lib.ax\n"
                );
                fs.writeFileSync(
                  path.join(headPath, "Lib.lean"),
                  `axiom Lib.ax : ${changes ? "False" : "True"}\n`
                );
                fs.writeFileSync(
                  path.join(headPath, "Spec.lean"),
                  `import Lib\ntheorem Spec.claim : True := ${changes ? "Lib.ax.elim" : "Lib.ax"}\n`
                );
                const input = { basePath, headPath, specRoots: ["Spec"] };
                const [full, hashes] = yield* Effect.all(
                  [
                    Effect.result(diffLeanSpecs(input)),
                    Effect.result(verifyStatementImmutability(input)),
                  ],
                  { concurrency: 2 }
                );
                assert.isTrue(
                  Result.isSuccess(full),
                  Result.isFailure(full) ? full.failure.message : ""
                );
                if (Result.isSuccess(full)) {
                  const actual = Arr.flatMap(full.success.findings, (f) =>
                    f.declKind === "axiom" ||
                    Str.startsWith("axiom dependency:")(f.detail)
                      ? [`${f.kind} ${f.name}: ${f.detail}`]
                      : []
                  );
                  assert.deepStrictEqual(
                    actual,
                    changes
                      ? [
                          "SILENT_WEAKENING Spec.claim: axiom dependency: Lib.ax",
                        ]
                      : []
                  );
                  assert.strictEqual(full.success.blocking, changes);
                }
                assert.strictEqual(Result.isFailure(hashes), changes);
                if (Result.isFailure(hashes))
                  assert.strictEqual(
                    hashes.failure.message,
                    "SILENT_WEAKENING Spec.claim: axiom dependency: Lib.ax"
                  );
                else assert.isTrue(hashes.success.immutable);
              }),
          });
          assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
          assert.strictEqual(verdict.runs, 2);
        })
      ),
    120_000
  );

  const report = Schema.fromJsonString(
    Schema.Struct({
      acceptedAxiomUseCount: Schema.Int,
      acceptedAxiomUses: Schema.Array(
        Schema.Struct({ declaration: Schema.String, axiom: Schema.String })
      ),
      unusedAllowAxioms: Schema.optionalKey(Schema.Array(Schema.String)),
      errors: Schema.optionalKey(Schema.Array(Schema.String)),
    })
  );

  const invoke = (
    root: string,
    base: string,
    head: string,
    names: ReadonlyArray<string>,
    hashes: boolean,
    json: boolean
  ) => {
    const paths = Arr.map([base, head], (source, i) => {
      const file = path.join(root, `Side${String(i)}.lean`);
      fs.writeFileSync(file, source);
      return file;
    });
    return runCli([
      ...paths,
      "--gate",
      ...Arr.flatMap(names, (name) => ["--allow-axiom", name]),
      ...(hashes ? ["--immutability"] : []),
      ...(json ? ["--json"] : []),
    ]);
  };

  const compare = (
    root: string,
    base: string,
    head: string,
    names: ReadonlyArray<string>,
    hashes: boolean,
    json: boolean
  ) =>
    Effect.gen(function* () {
      const outcome = yield* Effect.result(
        invoke(root, base, head, names, hashes, json)
      );
      assert.isTrue(
        Result.isSuccess(outcome),
        Result.isFailure(outcome) ? outcome.failure.message : ""
      );
      return yield* Effect.fromResult(outcome);
    });

  it.live(
    "lists each approved dependency in text and JSON for both comparison modes",
    () =>
      Effect.scoped(
        Effect.gen(function* () {
          const root = yield* workspace;
          const names = ["Own.first", "Own.second"];
          const common = Arr.join(
            Arr.map(names, (n) => `axiom ${n} : True`),
            "\n"
          );
          const before = `${common}\ntheorem existing : True := True.intro\n`;
          const uses = new Map([
            ["existing", "Own.first"],
            ["fresh", "Own.second"],
            ["caller", "Own.first"],
          ]);
          const after = Arr.join(
            [
              common,
              ...Arr.map(
                [...uses],
                ([n, a]) =>
                  `theorem ${n} : True := ${n === "caller" ? "existing" : a}`
              ),
            ],
            "\n"
          );
          const verdict = yield* exhaustive({
            axes: { hashes: [true, false], json: [true, false] },
            prop: ({ hashes, json }) =>
              Effect.gen(function* () {
                const result = yield* compare(
                  root,
                  before,
                  after,
                  names,
                  hashes,
                  json
                );
                assert.strictEqual(result.exitCode, 0, result.output);
                if (json) {
                  const decoded = Schema.decodeResult(report)(result.output);
                  assert.isTrue(Result.isSuccess(decoded), result.output);
                  if (Result.isSuccess(decoded)) {
                    assert.strictEqual(
                      decoded.success.acceptedAxiomUseCount,
                      uses.size
                    );
                    assert.deepStrictEqual(
                      new Map(
                        Arr.map(
                          decoded.success.acceptedAxiomUses,
                          (u) => [u.declaration, u.axiom] as const
                        )
                      ),
                      uses
                    );
                  }
                } else {
                  assert.include(
                    result.output,
                    `Accepted axiom uses (${String(uses.size)})`
                  );
                  for (const [n, a] of uses)
                    assert.include(result.output, `${n} uses ${a}`);
                }
              }),
          });
          assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
          assert.strictEqual(verdict.runs, 4);
        })
      ),
    120_000
  );

  it.live(
    "rejects unused, partial, new, changed and forbidden names while retaining every decision",
    () =>
      Effect.scoped(
        Effect.gen(function* () {
          const root = yield* workspace;
          const rejected = [
            "Own.fresh",
            "Own.changed",
            "Own.indirect",
            "Own.ctorAx",
            "Own.fieldAx",
            "Own._native.bad",
          ];
          const unused = [...rejected, "Own.old", "Own", "all", "sorryAx"];
          const common = [
            "axiom Own.good : True",
            "axiom Own.goodExtra : True",
            "axiom Own.old : True",
            "theorem kept : True := Own.old",
            "axiom Own._native.bad : True",
            "theorem nativeUse : True := Own._native.bad",
          ];
          const before = Arr.join(
            [
              ...common,
              "axiom Own.changed : True",
              "def Alias : Prop := True",
              "axiom Own.indirect : Alias",
              "inductive Own.P : Prop where | mk : True → Own.P",
              "axiom Own.ctorAx : Own.P",
              "structure Own.S : Prop where\n  field : True",
              "axiom Own.fieldAx : Own.S",
            ],
            "\n"
          );
          const after = Arr.join(
            [
              ...common,
              "axiom Own.changed : True ∧ True",
              "def Alias : Prop := True ∧ True",
              "axiom Own.indirect : Alias",
              "inductive Own.P : Prop where | mk : False → Own.P",
              "axiom Own.ctorAx : Own.P",
              "structure Own.S : Prop where\n  field : False",
              "axiom Own.fieldAx : Own.S",
              "axiom Own.fresh : True",
              "theorem accepted : True := Own.good",
              "theorem other : True := Own.goodExtra",
              "theorem freshUse : True := Own.fresh",
              "theorem changedUse : True := Own.changed.left",
              "theorem indirectUse : True := Own.indirect.left",
              "theorem ctorUse : False := match Own.ctorAx with | .mk h => h",
              "theorem fieldUse : False := Own.fieldAx.field",
            ],
            "\n"
          );
          const verdict = yield* exhaustive({
            axes: { hashes: [true, false] },
            prop: ({ hashes }) =>
              Effect.gen(function* () {
                const dupBase = "axiom Own.good : True\n";
                const dupHead =
                  "axiom Own.good : True\ntheorem accepted : True := Own.good\n";
                const dup = yield* Effect.result(
                  invoke(
                    root,
                    dupBase,
                    dupHead,
                    ["Own.good", "Own.good"],
                    hashes,
                    true
                  )
                );
                assert.isTrue(Result.isFailure(dup));
                if (Result.isFailure(dup))
                  assert.strictEqual(
                    dup.failure.message,
                    "Duplicate --allow-axiom: Own.good"
                  );
                for (const bad of ["", "Own.*", "Own.a b"]) {
                  const invalid = yield* Effect.result(
                    invoke(root, dupBase, dupHead, [bad], hashes, true)
                  );
                  assert.isTrue(Result.isFailure(invalid), bad);
                  if (Result.isFailure(invalid))
                    assert.strictEqual(
                      invalid.failure.message,
                      `Invalid --allow-axiom: ${bad}`
                    );
                }
                const litBase =
                  "axiom Own.«a b» : True\naxiom Own.«*» : True\naxiom Own.good : True\n";
                const litHead =
                  `${litBase}theorem litSpace : True := Own.«a b»\n` +
                  "theorem litStar : True := Own.«*»\n";
                const litOk = yield* compare(
                  root,
                  litBase,
                  litHead,
                  ["Own.«a b»", "Own.«*»"],
                  hashes,
                  true
                );
                assert.strictEqual(litOk.exitCode, 0, litOk.output);
                const litDecoded = Schema.decodeResult(report)(litOk.output);
                assert.isTrue(Result.isSuccess(litDecoded), litOk.output);
                if (Result.isSuccess(litDecoded))
                  assert.strictEqual(
                    litDecoded.success.acceptedAxiomUseCount,
                    2
                  );
                const litOnlyHead =
                  `${litBase}theorem litStar : True := Own.«*»\n` +
                  "theorem other : True := Own.good\n";
                const litOnly = yield* compare(
                  root,
                  litBase,
                  litOnlyHead,
                  ["Own.«*»"],
                  hashes,
                  true
                );
                assert.strictEqual(
                  litOnly.exitCode,
                  hashes ? 1 : 2,
                  litOnly.output
                );
                assert.include(litOnly.output, "axiom dependency: Own.good");
                const litOnlyDecoded = Schema.decodeResult(report)(
                  litOnly.output
                );
                assert.isTrue(Result.isSuccess(litOnlyDecoded), litOnly.output);
                if (Result.isSuccess(litOnlyDecoded))
                  assert.deepStrictEqual(
                    litOnlyDecoded.success.acceptedAxiomUses,
                    [{ declaration: "litStar", axiom: "Own.«*»" }]
                  );
                const stable =
                  "axiom Own.old : True\ntheorem kept : True := Own.old\n";
                const stale = yield* compare(
                  root,
                  stable,
                  stable,
                  ["Own.old"],
                  hashes,
                  true
                );
                assert.strictEqual(stale.exitCode, 1, stale.output);
                assert.include(
                  stale.output,
                  "Invalid or unused --allow-axiom: Own.old"
                );
                const result = yield* compare(
                  root,
                  before,
                  after,
                  ["Own.good", ...unused],
                  hashes,
                  true
                );
                assert.strictEqual(result.exitCode, 1, result.output);
                const decoded = Schema.decodeResult(report)(result.output);
                assert.isTrue(Result.isSuccess(decoded), result.output);
                if (Result.isSuccess(decoded)) {
                  const r = decoded.success;
                  assert.deepStrictEqual(r.unusedAllowAxioms, unused);
                  assert.deepStrictEqual(r.acceptedAxiomUses, [
                    { declaration: "accepted", axiom: "Own.good" },
                  ]);
                  assert.strictEqual(r.acceptedAxiomUseCount, 1);
                  const errors = r.errors ?? [];
                  for (const name of [...rejected, "Own.goodExtra"])
                    assert.isTrue(
                      Arr.some(errors, (e) =>
                        Str.endsWith(`axiom dependency: ${name}`)(e)
                      ),
                      result.output
                    );
                  for (const name of [
                    "Own.changed",
                    "Own.indirect",
                    "Own.ctorAx",
                    "Own.fieldAx",
                  ])
                    assert.include(
                      errors,
                      `SILENT_WEAKENING ${name}: axiom modified`
                    );
                  assert.include(
                    errors,
                    "SILENT_WEAKENING Own.fresh: new axiom"
                  );
                }
              }),
          });
          assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
          assert.strictEqual(verdict.runs, 2);
        })
      ),
    120_000
  );

  it.live(
    "detects predicate weakening referenced through structure fields and inductive constructors",
    () =>
      Effect.scoped(
        Effect.gen(function* () {
          const root = yield* workspace;
          const render = (weakened: boolean, extraGap: boolean) => {
            const body = weakened ? "True" : "n > 5";
            const proof = weakened ? "True.intro" : "(by decide : 10 > 5)";
            return Arr.join(
              [
                `def Good (n : Nat) : Prop := ${body}`,
                "structure ValidStruct (n : Nat) : Prop where",
                "  ok : Good n",
                "inductive ValidInd (n : Nat) : Prop where",
                "  | mk : Good n → ValidInd n",
                "structure InnerStruct (n : Nat) : Prop where",
                "  ok : Good n",
                "structure OuterStruct (n : Nat) : Prop where",
                "  inner : InnerStruct n",
                `theorem structClaim : ValidStruct 10 := ⟨${proof}⟩`,
                `theorem indClaim : ValidInd 10 := ValidInd.mk ${proof}`,
                `theorem nestedClaim : OuterStruct 10 := ⟨⟨${proof}⟩⟩`,
              ],
              extraGap ? "\n\n" : "\n"
            );
          };
          const verdict = yield* exhaustive({
            axes: { weakened: [true, false] },
            prop: ({ weakened }) =>
              Effect.gen(function* () {
                const basePath = path.join(root, `ctor-base-${weakened}.lean`);
                const headPath = path.join(root, `ctor-head-${weakened}.lean`);
                fs.writeFileSync(basePath, render(false, false));
                fs.writeFileSync(headPath, render(weakened, true));
                const outcome = yield* Effect.result(
                  verifyStatementImmutability({ basePath, headPath })
                );
                assert.isTrue(
                  Result.isSuccess(outcome),
                  Result.isFailure(outcome) ? outcome.failure.message : ""
                );
                if (Result.isSuccess(outcome)) {
                  const rep = outcome.success;
                  const claims = ["indClaim", "nestedClaim", "structClaim"];
                  const statusByName = new Map(
                    Arr.map(rep.entries, (e) => [e.name, e.status] as const)
                  );
                  const violatedNames = new Set(
                    Arr.map(rep.violations, (v) => v.name)
                  );
                  assert.isAtLeast(rep.checkedCount, claims.length);
                  assert.strictEqual(rep.immutable, !weakened);
                  for (const name of claims) {
                    assert.strictEqual(
                      statusByName.get(name),
                      weakened ? "changed" : "unchanged",
                      name
                    );
                    assert.strictEqual(
                      violatedNames.has(name),
                      weakened,
                      name
                    );
                  }
                  if (!weakened) assert.deepStrictEqual(rep.violations, []);
                }
              }),
          });
          assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
          assert.strictEqual(verdict.runs, 2);
        })
      ),
    120_000
  );
});
