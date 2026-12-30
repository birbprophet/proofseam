import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";

import { assert, it } from "@effect/vitest";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import { exhaustive } from "../exhaustive.fake.ts";
import { diffLeanSpecs, verifyStatementImmutability } from "./index.ts";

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
  }
  const axioms = new Map([
    ["direct", changed ? "False" : "True"],
    ["indirect", "aliasProp"],
    ["poly", changed ? "Type → Type" : "Type u → Type u"],
  ]);
  if (changed) axioms.set("added", "True");
  if (!head) axioms.set("removed", "True");
  const definitions = new Map([
    ["sourceProp", changed ? "False" : "True"],
    ["aliasProp", "sourceProp"],
  ]);
  for (const [name, value] of definitions)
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

it.live(
  "matches declaration dependencies and axiom signatures across Lean modules in both modes",
  () =>
    Effect.scoped(
      Effect.gen(function* () {
        const root = yield* Effect.acquireRelease(
          Effect.sync(() =>
            fs.realpathSync(fs.mkdtempSync(path.join(os.tmpdir(), "axioms-")))
          ),
          (dir) =>
            Effect.sync(() => fs.rmSync(dir, { recursive: true, force: true }))
        );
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
              if (Result.isSuccess(full)) {
                const actual = Arr.flatMap(full.success.findings, (f) =>
                  f.declKind === "axiom" ||
                  Str.startsWith("axiom dependency:")(f.detail)
                    ? [`${f.kind} ${f.name}: ${f.detail}`]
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
                  Str.split("\n")(hashes.failure.message).sort(),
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
