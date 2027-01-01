import * as fs from "node:fs";
import * as path from "node:path";

import { assert } from "@effect/vitest";
import type * as V from "@proofseam/core/verifier";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";

import { exhaustive } from "../../exhaustive.fake.ts";
import {
  bindSpecHash,
  collectOleans,
  COMPANIONS,
  inspectorArg,
  policyDigests,
  recheckStagedOleans,
  resolveDepPolicy,
  reusedOleanDigest,
} from "../olean-deps.ts";
import {
  attempt,
  KINDS,
  metaPolicyOps,
  passed,
  sha,
  withRoot,
} from "./fixtures.fake.ts";

const { policyOf, refused, write } = metaPolicyOps;

const IMPORTERS = ["Dep", "Other"] as const;
const IMPORTS = [
  "Init.Data",
  "Std.Data.HashMap",
  "Std.Net",
  "Lean",
  "Lean.Elab.Tactic",
  "Leanish",
  "Lake.Build",
  "Hidden",
] as const;

const FAULTS = [
  "none",
  "missing",
  "symlink",
  "directory",
  "changed",
  "staged",
  "unstaged",
] as const;

const FORMS = ["file", "empty", "directory", "dangling"] as const;
const PLACES = ["seed", "imported"] as const;

const decodeUtf8 = (bytes: Uint8Array): string =>
  new TextDecoder("utf-8", { fatal: true }).decode(bytes);

export const runPolicyDigests = () =>
  Effect.gen(function* () {
    const seen = new Map<string, string>();
    const verdict = yield* exhaustive({
      axes: { dep: KINDS, other: KINDS },
      prop: ({ dep, other }) =>
        Effect.sync(() => {
          const label = `${dep} ${other}`;
          const policy = policyOf(dep, other);
          const key = Arr.join(policyDigests(policy), " ");
          assert.isUndefined(seen.get(key), label);
          seen.set(key, label);
          const meta = [
            ...(dep === "meta" ? ["Dep"] : []),
            ...(other === "meta" ? ["Other"] : []),
          ];
          assert.sameMembers([...policy.metaRoots], meta, label);
          assert.include(
            policy.drvSrc,
            `def metaRoots : List Name := [${Arr.join(
              Arr.map(meta, (r) => `\`${r}`),
              ", "
            )}]`,
            label
          );
          assert.strictEqual(
            inspectorArg({
              metaRoots: policy.metaRoots,
              moduleName: "Dep.A",
            }),
            dep === "meta" ? "meta:Dep.A" : "Dep.A",
            label
          );
        }),
    });
    passed(verdict);
    assert.strictEqual(seen.size, 9);
    refused(
      attempt(() =>
        resolveDepPolicy({
          leanPaths: ["/ext"],
          leanDeps: [{ root: "Dep" }, { root: "Dep", meta: true }],
        })
      ),
      "invalid-input",
      /Duplicate external root/,
      "both kinds"
    );
  });

export const runMetaRootImports = () =>
  Effect.gen(function* () {
    const verdict = yield* exhaustive({
      axes: { dep: KINDS, importer: IMPORTERS, imported: IMPORTS },
      prop: ({ dep, importer, imported }) =>
        withRoot((root) =>
          Effect.gen(function* () {
            if (dep === "absent") {
              const policy = policyOf(dep, "plain");
              assert.isFalse(policy.roots.has("Dep"));
              assert.isFalse(policy.metaRoots.has("Dep"));
              return;
            }
            const label = `${dep} ${importer} ${imported}`;
            for (const m of IMPORTERS)
              write(path.join(root, "ext", `${m}.olean`), m);
            const { roots, metaRoots } = policyOf(dep, "plain");
            const result = yield* Effect.result(
              collectOleans({
                put: () => Effect.void,
                dirs: [path.join(root, "ext")],
                projectDir: root,
                roots,
                metaRoots,
                seeds: ["Dep", "Other"],
                inspect: (modules) =>
                  Effect.succeed(
                    Arr.map(modules, (m) => (m === importer ? [imported] : []))
                  ),
              })
            );
            const audited =
              imported === "Init.Data" || imported === "Std.Data.HashMap";
            const library =
              imported === "Std.Net" ||
              imported === "Lean" ||
              imported === "Lean.Elab.Tactic";
            if (audited || (library && dep === "meta" && importer === "Dep"))
              assert.isTrue(Result.isSuccess(result), label);
            else
              refused(
                result,
                "unaudited-import",
                /Unaudited external import/,
                label
              );
          })
        ),
    });
    passed(verdict);
  });

export const runCompanionStagingAndRecheck = () =>
  Effect.gen(function* () {
    const verdict = yield* exhaustive({
      axes: { suffix: COMPANIONS, fault: FAULTS },
      prop: ({ suffix, fault }) =>
        withRoot((root) =>
          Effect.gen(function* () {
            const label = `${suffix} ${fault}`;
            const [dir, stage] = [
              path.join(root, "ext"),
              path.join(root, "stage"),
            ];
            const target = path.join(dir, `Dep/A${suffix}`);
            for (const ext of [".olean", ...COMPANIONS])
              write(path.join(dir, `Dep/A${ext}`), ext);
            const collect = (into: string) =>
              Effect.result(
                collectOleans({
                  put: (rel, bytes) =>
                    Effect.sync(() => {
                      write(path.join(into, rel), decodeUtf8(bytes));
                    }),
                  dirs: [dir],
                  projectDir: root,
                  roots: new Map([["Dep", undefined]]),
                  metaRoots: new Set(["Dep"]),
                  seeds: ["Dep.A"],
                  inspect: (modules) =>
                    Effect.succeed(Arr.map(modules, () => [])),
                })
              );
            const honest = yield* collect(path.join(root, "honest"));
            if (fault === "missing" || fault === "directory") fs.rmSync(target);
            if (fault === "directory") fs.mkdirSync(target);
            if (fault === "symlink") {
              fs.renameSync(target, `${target}.real`);
              fs.symlinkSync(`${target}.real`, target);
            }
            if (fault === "changed") write(target, "changed");
            const result = yield* collect(stage);
            assert.isTrue(Result.isSuccess(honest), label);
            if (Result.isFailure(honest)) return;
            if (["missing", "symlink", "directory"].includes(fault)) {
              refused(
                result,
                "unaudited-import",
                /companion|not a regular file/iu,
                label
              );
              return;
            }
            assert.isTrue(Result.isSuccess(result), label);
            if (Result.isFailure(result)) return;
            const same = fault !== "changed";
            const hash = (oleans: ReadonlyArray<V.OleanArtifact>) => [
              reusedOleanDigest(oleans),
              bindSpecHash({ digests: ["source"], oleans }),
            ];
            for (const [was, now] of Arr.zip(
              hash(honest.success),
              hash(result.success)
            ))
              assert.strictEqual(was === now, same, label);
            const staged = path.join(stage, `Dep/A${suffix}`);
            if (fault === "staged") write(staged, "changed");
            if (fault === "unstaged") fs.rmSync(staged);
            const recheck = attempt(() =>
              recheckStagedOleans({ stageDir: stage, oleans: result.success })
            );
            if (fault === "staged")
              refused(recheck, "spoofing", /External companion changed/, label);
            else
              assert.strictEqual(
                Result.isSuccess(recheck),
                fault !== "unstaged",
                label
              );
          })
        ),
    });
    passed(verdict);
  });

export const runPlainBesideCompanion = () =>
  Effect.gen(function* () {
    const verdict = yield* exhaustive({
      axes: { suffix: COMPANIONS, form: FORMS, place: PLACES },
      prop: ({ suffix, form, place }) =>
        withRoot((root) =>
          Effect.gen(function* () {
            const label = `${suffix} ${form} ${place}`;
            const dir = path.join(root, "ext");
            for (const m of ["A", "B"])
              write(path.join(dir, `Dep/${m}.olean`), m);
            const staged: Array<string> = [];
            const collect = Effect.suspend(() => {
              staged.length = 0;
              return Effect.result(
                collectOleans({
                  put: (rel) => Effect.sync(() => staged.push(rel)),
                  dirs: [dir],
                  projectDir: root,
                  roots: new Map([["Dep", undefined]]),
                  metaRoots: new Set(["Other"]),
                  seeds: ["Dep.A"],
                  inspect: (modules) =>
                    Effect.succeed(
                      Arr.map(modules, (m) => (m === "Dep.A" ? ["Dep.B"] : []))
                    ),
                })
              );
            });
            const clean = yield* collect;
            assert.isTrue(Result.isSuccess(clean), label);
            if (Result.isSuccess(clean))
              assert.strictEqual(
                reusedOleanDigest(clean.success),
                sha(`olean:Dep.A\0${sha("A")}\nolean:Dep.B\0${sha("B")}`),
                label
              );
            const file = path.join(
              dir,
              `Dep/${place === "seed" ? "A" : "B"}${suffix}`
            );
            if (form === "directory") fs.mkdirSync(file);
            else if (form === "dangling") fs.symlinkSync("absent", file);
            else write(file, form === "file" ? "data" : "");
            refused(
              yield* collect,
              "unaudited-import",
              /Unexpected .* companion file of plain external olean/,
              label
            );
            assert.deepStrictEqual(
              staged,
              place === "seed" ? [] : ["Dep/A.olean"],
              label
            );
          })
        ),
    });
    passed(verdict);
  });
