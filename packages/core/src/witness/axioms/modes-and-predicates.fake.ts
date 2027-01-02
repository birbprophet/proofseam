import * as fs from "node:fs";
import * as path from "node:path";

import { assert } from "@effect/vitest";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import { exhaustive } from "../../exhaustive.fake.ts";
import { diffLeanSpecs, verifyStatementImmutability } from "../index.ts";
import { axiomsOps, workspace } from "./fixtures.fake.ts";

const { project } = axiomsOps;

export const runModuleDependenciesBothModes = () =>
  Effect.scoped(
    Effect.gen(function* () {
      const root = yield* workspace;
      const cases = [true, false] as const;
      const prepared = Arr.map(cases, (changes) => {
        const basePath = path.join(root, `base-${changes}`);
        const headPath = path.join(root, `head-${changes}`);
        const base = project(basePath, false, changes);
        const head = project(headPath, true, changes);
        return { changes, base, head, input: { basePath, headPath } };
      });
      const byChanges = new Map(
        yield* Effect.forEach(
          prepared,
          (item) =>
            Effect.all(
              [
                Effect.result(diffLeanSpecs(item.input)),
                Effect.result(verifyStatementImmutability(item.input)),
              ],
              { concurrency: 2 }
            ).pipe(
              Effect.map(
                ([full, hashes]) =>
                  [item.changes, { ...item, full, hashes }] as const
              )
            ),
          { concurrency: 2 }
        )
      );
      const verdict = yield* exhaustive({
        axes: { changes: cases },
        prop: ({ changes }) =>
          Effect.sync(() => {
            const entry = byChanges.get(changes);
            assert.isDefined(entry);
            if (entry === undefined) return;
            const { base, head, full, hashes } = entry;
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
  );

export const runScopedOutOfScopeAxioms = () =>
  Effect.scoped(
    Effect.gen(function* () {
      const root = yield* workspace;
      const cases = [true, false] as const;
      const prepared = Arr.map(cases, (changes) => {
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
        return { changes, input: { basePath, headPath, specRoots: ["Spec"] } };
      });
      const byChanges = new Map(
        yield* Effect.forEach(
          prepared,
          (item) =>
            Effect.all(
              [
                Effect.result(diffLeanSpecs(item.input)),
                Effect.result(verifyStatementImmutability(item.input)),
              ],
              { concurrency: 2 }
            ).pipe(
              Effect.map(
                ([full, hashes]) => [item.changes, { full, hashes }] as const
              )
            ),
          { concurrency: 2 }
        )
      );
      const verdict = yield* exhaustive({
        axes: { changes: cases },
        prop: ({ changes }) =>
          Effect.sync(() => {
            const entry = byChanges.get(changes);
            assert.isDefined(entry);
            if (entry === undefined) return;
            const { full, hashes } = entry;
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
                  ? ["SILENT_WEAKENING Spec.claim: axiom dependency: Lib.ax"]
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
  );

export const runPredicateWeakeningThroughTypes = () =>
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
      const cases = [true, false] as const;
      const prepared = Arr.map(cases, (weakened) => {
        const basePath = path.join(root, `ctor-base-${weakened}.lean`);
        const headPath = path.join(root, `ctor-head-${weakened}.lean`);
        fs.writeFileSync(basePath, render(false, false));
        fs.writeFileSync(headPath, render(weakened, true));
        return { weakened, basePath, headPath };
      });
      const byWeakened = new Map(
        yield* Effect.forEach(
          prepared,
          ({ weakened, basePath, headPath }) =>
            Effect.result(
              verifyStatementImmutability({ basePath, headPath })
            ).pipe(Effect.map((outcome) => [weakened, outcome] as const)),
          { concurrency: 2 }
        )
      );
      const verdict = yield* exhaustive({
        axes: { weakened: cases },
        prop: ({ weakened }) =>
          Effect.sync(() => {
            const outcome = byWeakened.get(weakened);
            assert.isDefined(outcome);
            if (outcome === undefined) return;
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
                assert.strictEqual(violatedNames.has(name), weakened, name);
              }
              if (!weakened) assert.deepStrictEqual(rep.violations, []);
            }
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      assert.strictEqual(verdict.runs, 2);
    })
  );

export const runInternalNameRelocationImmutability = () =>
  Effect.scoped(
    Effect.gen(function* () {
      const root = yield* workspace;
      const baseSpec = Arr.join(
        [
          "namespace Demo",
          "private def hiddenStep (n : Nat) : Nat := n + 2",
          "private def widenedStep (n : Nat) : Nat := n + 3",
          "def matchStep : Nat → Nat",
          "  | 0 => 1",
          "  | n + 1 => n + 2",
          "def listScoreA : List Nat → Nat",
          "  | [] => 0",
          "  | [x] => x",
          "  | x :: _ => x + 1",
          "def listScoreB : List Nat → Nat",
          "  | [] => 0",
          "  | [x] => x",
          "  | x :: _ => x + 2",
          "def pubComb (n : Nat) : Nat :=",
          "  hiddenStep n + widenedStep n + matchStep n + listScoreA [n]",
          "private theorem privClaim : hiddenStep 1 = 3 := rfl",
          "theorem pubClaim : pubComb 0 + listScoreB [0] = 6 := rfl",
          "end Demo",
        ],
        "\n"
      );
      const scenarios = [
        "relocate-clean",
        "mutate-private-body",
        "mutate-match-branch",
        "mutate-split-sparse-match",
        "mutate-private-type",
        "mutate-public-theorem-type",
        "rename-public-theorem",
        "mutate-public-def-body",
        "rename-public-def",
      ] as const;
      const verdict = yield* exhaustive({
        axes: { scenario: scenarios },
        prop: ({ scenario }) =>
          Effect.gen(function* () {
            const basePath = path.join(root, `reloc-base-${scenario}`);
            const headPath = path.join(root, `reloc-head-${scenario}`);
            fs.mkdirSync(basePath);
            fs.mkdirSync(headPath);
            fs.writeFileSync(path.join(basePath, "Spec.lean"), baseSpec);
            const hiddenBody =
              scenario === "mutate-private-body"
                ? "if n = 0 then 2 else n + 2"
                : "n + 2";
            const matchBranch =
              scenario === "mutate-match-branch" ? "n + 9" : "n + 2";
            const sparseBranch =
              scenario === "mutate-split-sparse-match" ? "x + 9" : "x + 2";
            const combName =
              scenario === "rename-public-def" ? "pubCombRenamed" : "pubComb";
            const combBody =
              scenario === "mutate-public-def-body"
                ? "matchStep n + widenedStep n + hiddenStep n + listScoreA [n]"
                : "hiddenStep n + widenedStep n + matchStep n + listScoreA [n]";
            const privLine =
              scenario === "mutate-private-type"
                ? "private theorem privClaim : hiddenStep 1 = 3 ∧ True := ⟨rfl, trivial⟩"
                : "private theorem privClaim : hiddenStep 1 = 3 := rfl";
            const headSub = Arr.join(
              [
                "namespace Demo",
                `private def hiddenStep (n : Nat) : Nat := ${hiddenBody}`,
                "def widenedStep (n : Nat) : Nat := n + 3",
                "def matchStep : Nat → Nat",
                "  | 0 => 1",
                `  | n + 1 => ${matchBranch}`,
                "def listScoreA : List Nat → Nat",
                "  | [] => 0",
                "  | [x] => x",
                "  | x :: _ => x + 1",
                `def ${combName} (n : Nat) : Nat := ${combBody}`,
                privLine,
                "end Demo",
              ],
              "\n"
            );
            const pubSuffix =
              scenario === "rename-public-theorem" ? "Renamed" : "";
            const pubLine =
              scenario === "mutate-public-theorem-type"
                ? `theorem pubClaim : ${combName} 0 + listScoreB [0] = 6 ∧ True := ⟨rfl, trivial⟩`
                : `theorem pubClaim${pubSuffix} : ${combName} 0 + listScoreB [0] = 6 := rfl`;
            const headSpec = Arr.join(
              [
                "import SpecSub",
                "namespace Demo",
                "def listScoreB : List Nat → Nat",
                "  | [] => 0",
                "  | [x] => x",
                `  | x :: _ => ${sparseBranch}`,
                pubLine,
                "end Demo",
              ],
              "\n"
            );
            fs.writeFileSync(path.join(headPath, "SpecSub.lean"), headSub);
            fs.writeFileSync(path.join(headPath, "Spec.lean"), headSpec);
            const outcome = yield* Effect.result(
              verifyStatementImmutability({ basePath, headPath })
            );
            assert.isTrue(
              Result.isSuccess(outcome),
              Result.isFailure(outcome) ? outcome.failure.message : ""
            );
            if (Result.isSuccess(outcome)) {
              const rep = outcome.success;
              const statusByName = new Map(
                Arr.map(rep.entries, (e) => [e.name, e.status] as const)
              );
              const accepted = scenario === "relocate-clean";
              assert.strictEqual(rep.immutable, accepted, scenario);
              if (accepted) {
                assert.deepStrictEqual(rep.violations, [], scenario);
                assert.strictEqual(
                  statusByName.get("Demo.pubClaim"),
                  "unchanged",
                  scenario
                );
              } else {
                assert.isAbove(rep.violations.length, 0, scenario);
                if (scenario === "rename-public-theorem") {
                  assert.strictEqual(
                    statusByName.get("Demo.pubClaim"),
                    "removed",
                    scenario
                  );
                } else if (scenario !== "mutate-private-type") {
                  assert.strictEqual(
                    statusByName.get("Demo.pubClaim"),
                    "changed",
                    scenario
                  );
                }
              }
            }
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      assert.strictEqual(verdict.runs, scenarios.length);
    })
  );
