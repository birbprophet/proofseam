import * as fs from "node:fs";
import * as path from "node:path";

import { assert, it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as V from "@proofseam/core/verifier";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";

import { exhaustive } from "../../exhaustive.fake.ts";
import { parseBuildOutput } from "../lean-audit.ts";
import {
  locateRoot,
  oleanImportInspector,
  replaceOnce,
  resolveDepPolicy,
  resolveSearchDirs,
} from "../olean-deps.ts";
import {
  attempt,
  oleanDepsOps,
  passed,
  sha,
  withRoot,
} from "./fixtures.fake.ts";

const { assertRefused, write } = oleanDepsOps;

const BUDGETS = [
  undefined,
  1,
  2199,
  2200,
  2201,
  50_000,
  Number.MAX_SAFE_INTEGER,
  0,
  -1,
  1.5,
  Number.NaN,
  Number.POSITIVE_INFINITY,
  Number.MAX_SAFE_INTEGER + 1,
] as const;

const DEP_ROOTS = ["Dep", "Other", "Aeneas", "Std", "Lean", "Bad.Root", "1x"];
const PINS = [undefined, sha("a"), "sha256:zz"] as const;

const DIR_FAULTS = {
  intact: { make: (d: string) => [d], refusal: undefined },
  missing: { make: (d: string) => [`${d}-gone`], refusal: /does not exist/ },
  relative: { make: () => ["ext"], refusal: /must be absolute/ },
  file: {
    make: (d: string) => {
      write(`${d}-file`, "");
      return [`${d}-file`];
    },
    refusal: /not a directory/,
  },
  symlink: {
    make: (d: string) => {
      fs.symlinkSync(d, `${d}-link`);
      return [`${d}-link`];
    },
    refusal: /is a symlink/,
  },
  duplicate: { make: (d: string) => [d, `${d}/`], refusal: /Duplicate/ },
  alias: {
    make: (d: string) => {
      fs.symlinkSync(path.dirname(d), `${d}-parent`);
      return [d, path.join(`${d}-parent`, path.basename(d))];
    },
    refusal: /Duplicate/,
  },
  shadowFile: {
    make: (d: string) => {
      write(path.join(d, "Init.olean"), "");
      return [d];
    },
    refusal: /shadows toolchain root Init/,
  },
  shadowDir: {
    make: (d: string) => {
      write(path.join(d, "Std", "Data.olean"), "");
      return [d];
    },
    refusal: /shadows toolchain root Std/,
  },
} as const;

const FORMS = ["absent", "file", "dir", "both"] as const;

export const registerPolicyAndDirTests = () => {
  it.effect(
    "admits only positive safe integer budgets and enforces the configured one everywhere",
    () =>
      Effect.gen(function* () {
        const verdict = yield* exhaustive({
          axes: { index: Arr.range(0, BUDGETS.length - 1) },
          prop: ({ index }) =>
            Effect.sync(() => {
              const maxTcbLoc = BUDGETS[index];
              const label = String(maxTcbLoc);
              const result = attempt(() => resolveDepPolicy({ maxTcbLoc }));
              const valid =
                maxTcbLoc === undefined ||
                (Number.isSafeInteger(maxTcbLoc) && maxTcbLoc > 0);
              if (!valid) {
                assertRefused(result, "invalid-input", /maxTcbLoc/, label);
              } else {
                assert(Result.isSuccess(result), label);
                const { budgetLoc, drvSrc } = result.success;
                assert.strictEqual(budgetLoc, maxTcbLoc ?? 2200, label);
                assert.include(
                  drvSrc,
                  `st.1.size > ${String(budgetLoc)} then die`,
                  label
                );
                assert.strictEqual(
                  drvSrc === V.DRV_SRC,
                  budgetLoc === 2200,
                  label
                );
                const measured = (loc: number) =>
                  attempt(() =>
                    parseBuildOutput({
                      out:
                        `n:MODLOC:M:${String(loc)}::\nn:DRV:${V.KERNEL_VERSION}:${String(loc)}\n`,
                      nonce: "n",
                      expectedMods: 1,
                      budgetLoc,
                    })
                  );
                assert.isTrue(Result.isSuccess(measured(budgetLoc)), label);
                if (budgetLoc < 100_000)
                  assertRefused(
                    measured(budgetLoc + 1),
                    "budget-exceeded",
                    /exceeds budget/,
                    label
                  );
              }
            }),
        });
        passed(verdict);
      }),
    { timeout: 60_000 }
  );

  it.effect(
    "accepts exactly the well-formed external dependency policies",
    () =>
      Effect.gen(function* () {
        const seen = new Set<string>();
        const verdict = yield* checkTape({
          seed: 0x218_001,
          runs: 600,
          gen: (t) => ({
            deps: Arr.makeBy(t.int(1, 3), () => ({
              root: t.pick(DEP_ROOTS) ?? "Dep",
              pin: t.int(0, 2),
            })).slice(t.int(0, 1)),
            leanPath: t.int(0, 1) === 1,
            reuse: t.pick([undefined, false, true]),
            oleanDir: t.int(0, 1) === 1,
          }),
          prop: ({ deps, leanPath, reuse, oleanDir }) =>
            Effect.sync(() => {
              const names = Arr.map(deps, (d) => d.root);
              const faults = [
                (reuse === true) !== oleanDir,
                deps.length > 0 && !leanPath && !oleanDir,
                Arr.some(
                  names,
                  (n) => n !== "Dep" && n !== "Other" && n !== "Aeneas"
                ),
                Arr.dedupe(names).length !== names.length,
                Arr.some(deps, (d) => d.pin === 2),
              ];
              const result = attempt(() =>
                resolveDepPolicy({
                  leanPaths: leanPath ? ["/a"] : undefined,
                  reuseOleans: reuse,
                  oleanDir: oleanDir ? "/b" : undefined,
                  leanDeps: Arr.map(deps, (d) => ({
                    root: d.root,
                    sha256: PINS[d.pin],
                  })),
                })
              );
              const label = JSON.stringify({ deps, leanPath, reuse, oleanDir });
              const valid = !Arr.some(faults, (f) => f);
              for (const [i, fault] of faults.entries())
                if (fault && Arr.filter(faults, (f) => f).length === 1)
                  seen.add(String(i));
              if (valid) seen.add("valid");
              assert.strictEqual(Result.isSuccess(result), valid, label);
              if (Result.isFailure(result)) {
                assertRefused(result, "invalid-input", /./, label);
              } else {
                const { roots, drvSrc, searchDirs } = result.success;
                assert.deepStrictEqual(searchDirs, [
                  ...(leanPath ? ["/a"] : []),
                  ...(oleanDir ? ["/b"] : []),
                ]);
                assert.sameMembers([...roots.keys()], names, label);
                for (const d of deps)
                  assert.strictEqual(roots.get(d.root), PINS[d.pin], label);
                const added = Arr.filter(names, (n) => n !== "Aeneas");
                assert.strictEqual(
                  drvSrc === V.DRV_SRC,
                  added.length === 0,
                  label
                );
                for (const n of added)
                  assert.match(
                    drvSrc,
                    new RegExp(`\\+\\+ \\[[^\\]]*\`${n}\\b`)
                  );
              }
            }),
        });
        passed(verdict);
        assert.sameMembers([...seen], ["0", "1", "2", "3", "4", "valid"]);
        for (const source of ["", "xx"])
          assertRefused(
            attempt(() => replaceOnce({ source, find: "x", replace: "y" })),
            "process-failed",
            /anchor drifted/,
            source
          );
        assert.include(oleanImportInspector(), "def main (args : List String)");
      }),
    { timeout: 60_000 }
  );

  it.effect(
    "refuses every search directory that is not one canonical dependency directory",
    () =>
      Effect.gen(function* () {
        const verdict = yield* exhaustive({
          axes: {
            fault: [
              "intact",
              "missing",
              "relative",
              "file",
              "symlink",
              "duplicate",
              "alias",
              "shadowFile",
              "shadowDir",
            ] as const,
          },
          prop: ({ fault }) =>
            withRoot((root) =>
              Effect.sync(() => {
                const dir = path.join(root, "ext");
                write(path.join(dir, "Dep.olean"), "dep");
                const { make, refusal } = DIR_FAULTS[fault];
                const raw = make(dir);
                const result = attempt(() => resolveSearchDirs(raw));
                if (refusal === undefined)
                  assert.deepStrictEqual(result, Result.succeed([dir]));
                else assertRefused(result, "unaudited-import", refusal, fault);
              })
            ),
        });
        passed(verdict);
      }),
    { timeout: 60_000 }
  );

  it.effect(
    "resolves an external root only when exactly one search directory holds it",
    () =>
      Effect.gen(function* () {
        const verdict = yield* exhaustive({
          axes: { a: FORMS, b: FORMS },
          prop: (forms) =>
            withRoot((root) =>
              Effect.sync(() => {
                const dirs = Arr.map(["a", "b"] as const, (name) => {
                  const dir = path.join(root, name);
                  fs.mkdirSync(dir);
                  const form = forms[name];
                  if (form === "file" || form === "both")
                    write(path.join(dir, "Dep.olean"), "");
                  if (form === "dir" || form === "both")
                    fs.mkdirSync(path.join(dir, "Dep"));
                  return dir;
                });
                const hits = Arr.filter(
                  dirs,
                  (_, i) => (i === 0 ? forms.a : forms.b) !== "absent"
                );
                const result = attempt(() => locateRoot({ dirs, root: "Dep" }));
                const label = `${forms.a} ${forms.b}`;
                if (hits.length === 1)
                  assert.deepStrictEqual(
                    result,
                    Result.succeed(hits[0] ?? ""),
                    label
                  );
                else
                  assertRefused(
                    result,
                    "unaudited-import",
                    hits.length === 0 ? /Unresolved/ : /Ambiguous/,
                    label
                  );
              })
            ),
        });
        passed(verdict);
      }),
    { timeout: 60_000 }
  );
};
