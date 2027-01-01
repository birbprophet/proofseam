import * as fs from "node:fs";
import * as path from "node:path";

import { assert, it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import { exhaustive } from "../../exhaustive.fake.ts";
import {
  collectOleans,
  readExternalOlean,
  recheckStagedOleans,
  resolveDepPolicy,
} from "../olean-deps.ts";
import {
  attempt,
  decodeUtf8,
  oleanDepsOps,
  passed,
  sha,
  withRoot,
} from "./fixtures.fake.ts";

const { assertRefused, write } = oleanDepsOps;

const FILE_FAULTS = {
  intact: { apply: () => {}, refusal: undefined },
  missing: {
    apply: (file: string) => fs.rmSync(file),
    refusal: /Missing external olean/,
  },
  linkOutside: {
    apply: (file: string, root: string) => {
      write(path.join(root, "evil.olean"), "evil");
      fs.rmSync(file);
      fs.symlinkSync(path.join(root, "evil.olean"), file);
    },
    refusal: /escapes/,
  },
  linkParent: {
    apply: (file: string, root: string) => {
      const parent = path.dirname(file);
      write(path.join(root, "evil", "Base.olean"), "evil");
      fs.rmSync(parent, { recursive: true });
      fs.symlinkSync(path.join(root, "evil"), parent);
    },
    refusal: /escapes/,
  },
  directory: {
    apply: (file: string) => {
      fs.rmSync(file);
      fs.mkdirSync(file);
    },
    refusal: /not a regular file/,
  },
} as const;

const MODULES = [
  "Dep",
  "Dep.A",
  "Dep.B",
  "Aeneas",
  "Aeneas.C",
  "Hidden",
  "Hidden.D",
] as const;
const TOOLCHAIN_IMPORTS = ["Init", "Init.Data", "Std.Data.HashMap"] as const;
const FORBIDDEN_IMPORTS = ["Lean", "Lake.Build", "Std.Net", "Init2"] as const;

export const registerStagingAndClosureTests = () => {
  it.effect(
    "reads external oleans without following links and detects staged tampering",
    () =>
      Effect.gen(function* () {
        const reads = yield* exhaustive({
          axes: {
            fault: [
              "intact",
              "missing",
              "linkOutside",
              "linkParent",
              "directory",
            ] as const,
          },
          prop: ({ fault }) =>
            withRoot((root) =>
              Effect.sync(() => {
                const dir = path.join(root, "ext");
                const file = path.join(dir, "Dep", "Base.olean");
                write(file, "bytes");
                const { apply, refusal } = FILE_FAULTS[fault];
                apply(file, root);
                const result = attempt(() =>
                  readExternalOlean({ dir, moduleName: "Dep.Base" })
                );
                if (refusal !== undefined) {
                  assertRefused(result, "unaudited-import", refusal, fault);
                  return;
                }
                assert.isTrue(Result.isSuccess(result), fault);
                if (Result.isSuccess(result))
                  assert.strictEqual(decodeUtf8(result.success), "bytes");
              })
            ),
        });
        passed(reads);
        const tamper = yield* checkTape({
          seed: 0x218_002,
          runs: 60,
          gen: (t) => ({
            size: t.int(1, 5),
            hit: t.int(0, 5),
            link: t.int(0, 1) === 1,
          }),
          prop: ({ size, hit, link }) =>
            withRoot((stageDir) =>
              Effect.sync(() => {
                const oleans = Arr.makeBy(size, (i) => {
                  write(
                    path.join(stageDir, "Dep", `M${String(i)}.olean`),
                    "ok"
                  );
                  return { moduleName: `Dep.M${String(i)}`, sha256: sha("ok") };
                });
                const changed = hit < size;
                const target = path.join(
                  stageDir,
                  "Dep",
                  `M${String(hit)}.olean`
                );
                if (changed && link) {
                  write(path.join(stageDir, "same"), "ok");
                  fs.rmSync(target);
                  fs.symlinkSync(path.join(stageDir, "same"), target);
                } else if (changed) fs.writeFileSync(target, "no");
                const result = attempt(() =>
                  recheckStagedOleans({ stageDir, oleans })
                );
                if (changed)
                  assertRefused(
                    result,
                    link ? "process-failed" : "spoofing",
                    link
                      ? /ELOOP|symbolic link/iu
                      : new RegExp(`during verification: Dep.M${String(hit)}`),
                    String(hit)
                  );
                else assert.isTrue(Result.isSuccess(result));
              })
            ),
        });
        passed(tamper);
      }),
    { timeout: 60_000 }
  );

  it.effect(
    "stages exactly the reachable closure and refuses any import outside the allowed roots",
    () =>
      Effect.gen(function* () {
        const seen = new Set<string>();
        const rootsFor = (aeneas: boolean) =>
          resolveDepPolicy({
            leanPaths: ["/ext"],
            leanDeps: [
              { root: "Dep" },
              ...(aeneas ? [{ root: "Aeneas" }] : []),
            ],
          }).roots;
        const verdict = yield* checkTape({
          seed: 0x218_003,
          runs: 400,
          gen: (t) => ({
            aeneas: t.int(0, 4) > 0,
            shadow: t.pick(["none", "none", "none", "Dep", "Aeneas"] as const),
            form: t.pick(["file", "dir"] as const),
            seeds: Arr.dedupe(
              Arr.makeBy(
                t.int(1, 2),
                () => t.pick(MODULES.slice(0, 3)) ?? "Dep"
              )
            ),
            graph: Arr.map(MODULES, (name) => ({
              name,
              imports: Arr.dedupe(
                Arr.makeBy(t.int(0, 3), () => {
                  const roll = t.int(0, 24);
                  if (roll === 0) return t.pick(FORBIDDEN_IMPORTS) ?? "Init";
                  if (roll < 5) return t.pick(TOOLCHAIN_IMPORTS) ?? "Init";
                  const pool = roll === 5 ? MODULES : MODULES.slice(0, 5);
                  return t.pick(pool) ?? "Init";
                })
              ),
            })),
          }),
          prop: ({ aeneas, shadow, form, seeds, graph }) =>
            withRoot((root) =>
              Effect.gen(function* () {
                const dir = path.join(root, "ext");
                const projectDir = path.join(root, "project");
                fs.mkdirSync(projectDir);
                if (shadow !== undefined && shadow !== "none")
                  write(
                    path.join(
                      projectDir,
                      form === "file" ? `${shadow}.lean` : `${shadow}/Own.lean`
                    ),
                    ""
                  );
                const external = aeneas
                  ? /^(?:Dep|Aeneas)(?:\.|$)/u
                  : /^Dep(?:\.|$)/u;
                const importsOf = (m: string) =>
                  Arr.flatMap(graph, (g) => (g.name === m ? g.imports : []));
                for (const { name } of graph)
                  write(
                    path.join(dir, `${Str.replaceAll(".", "/")(name)}.olean`),
                    name
                  );
                const reachable = new Set<string>();
                const imported = new Set<string>();
                const todo: Array<string> = [...seeds];
                for (let m = todo.pop(); m !== undefined; m = todo.pop()) {
                  if (reachable.has(m)) continue;
                  reachable.add(m);
                  for (const imp of importsOf(m)) {
                    imported.add(imp);
                    if (external.test(imp)) todo.push(imp);
                  }
                }
                const shadowed = Arr.some(
                  [...reachable],
                  (m) => m === shadow || Str.startsWith(`${shadow ?? ""}.`)(m)
                );
                const allowed =
                  !shadowed &&
                  Arr.every(
                    [...imported],
                    (imp) =>
                      reachable.has(imp) ||
                      Arr.some(TOOLCHAIN_IMPORTS, (ok) => ok === imp)
                  );
                const written = new Map<string, string>();
                const inspected: Array<string> = [];
                const result = yield* Effect.result(
                  collectOleans({
                    put: (rel, bytes) =>
                      Effect.sync(() => {
                        assert.isFalse(written.has(rel), rel);
                        written.set(rel, decodeUtf8(bytes));
                      }),
                    dirs: [dir],
                    projectDir,
                    roots: rootsFor(aeneas),
                    seeds,
                    inspect: (modules) =>
                      Effect.sync(() => {
                        inspected.push(...modules);
                        return Arr.map(modules, importsOf);
                      }),
                  })
                );
                const seedShadow = Arr.some(seeds, (m) =>
                  Str.startsWith(shadow ?? "none")(m)
                );
                if (allowed) seen.add("allowed");
                else if (!shadowed) seen.add("unaudited");
                else seen.add(seedShadow ? "seed-shadow" : "transitive-shadow");
                assert.isFalse(
                  Arr.some([...written.values()], Str.startsWith("Hidden"))
                );
                if (!allowed) {
                  assertRefused(
                    result,
                    "unaudited-import",
                    shadowed
                      ? /shadows external root|Unaudited external import/
                      : /Unaudited external import/,
                    JSON.stringify({ aeneas, shadow, seeds, graph })
                  );
                  return;
                }
                assert.isTrue(Result.isSuccess(result), JSON.stringify(result));
                if (Result.isFailure(result)) return;
                assert.sameMembers(
                  Arr.map(result.success, (o) => o.moduleName),
                  [...reachable]
                );
                assert.sameMembers(inspected, [...reachable]);
                assert.sameMembers([...written.values()], [...reachable]);
                for (const o of result.success)
                  assert.strictEqual(o.sha256, sha(o.moduleName));
              })
            ),
        });
        passed(verdict);
        assert.sameMembers(
          [...seen],
          ["allowed", "unaudited", "seed-shadow", "transitive-shadow"]
        );
      }),
    { timeout: 60_000 }
  );
};
