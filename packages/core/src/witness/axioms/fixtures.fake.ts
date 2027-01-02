import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";

import { assert } from "@effect/vitest";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";
import * as Schema from "effect/Schema";

import { type CliResult, runCli, type WitnessError } from "../index.ts";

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

export const workspace = Effect.acquireRelease(
  Effect.sync(() =>
    fs.realpathSync(fs.mkdtempSync(path.join(os.tmpdir(), "axioms-")))
  ),
  (dir) => Effect.sync(() => fs.rmSync(dir, { recursive: true, force: true }))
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

export const decodeReport = Schema.decodeResult(report);

let sideSeq = 0;

const invoke = (
  root: string,
  base: string,
  head: string,
  names: ReadonlyArray<string>,
  hashes: boolean,
  json: boolean
) => {
  sideSeq += 1;
  const id = String(sideSeq);
  const paths = Arr.map([base, head], (source, i) => {
    const file = path.join(root, `Side${id}_${String(i)}.lean`);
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

const assertOutcome = (
  outcome: Result.Result<CliResult, WitnessError>
): CliResult => {
  assert.isTrue(
    Result.isSuccess(outcome),
    Result.isFailure(outcome) ? outcome.failure.message : ""
  );
  if (Result.isFailure(outcome)) throw new Error(outcome.failure.message);
  return outcome.success;
};

export const axiomsOps = { assertOutcome, invoke, project };
