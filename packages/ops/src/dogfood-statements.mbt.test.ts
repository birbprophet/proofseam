import { assert, it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import type * as W from "@proofseam/core/witness";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import { exhaustive } from "../../core/src/exhaustive.fake.ts";
import {
  type GitRunner,
  judgeImmutabilityReport,
  LEAN_BARREL_PATH,
  LEAN_CONFIG_PATHS,
  planLeanImmutability,
  readBaseLeanTree,
  resolveMergeBase,
  type RetiredLeanModule,
} from "./dogfood-statements.ts";

const TIMEOUT = 60_000;
const ZERO_SHA = Str.repeat(40)("0");

const settled = <A, E>(result: Result.Result<A, E>): A =>
  Result.isFailure(result)
    ? assert.fail(`unexpected failure: ${JSON.stringify(result.failure)}`)
    : result.success;

it.effect(
  "resolves merge-base cleanly and fails closed on shallow or missing git history",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: {
          shallow: [false, true],
          mode: ["branch", "pushed", "root", "no-main"] as const,
          before: ["none", "empty", "zero", "prev", "head", "missing"] as const,
        },
        prop: ({ shallow, mode, before }) =>
          Effect.sync(() => {
            const headSha = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa";
            const baseSha = "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb";
            const prevSha = "cccccccccccccccccccccccccccccccccccccccc";
            const parentSha = "dddddddddddddddddddddddddddddddddddddddd";
            const beforeArg = {
              none: undefined,
              empty: "",
              zero: ZERO_SHA,
              prev: prevSha,
              head: headSha,
              missing: "eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee",
            }[before];
            const runGit: GitRunner = ({ args }) => {
              const key = Arr.join(args, " ");
              if (key === "rev-parse --is-shallow-repository")
                return shallow ? "true\n" : "false\n";
              if (key === "rev-parse HEAD") return `${headSha}\n`;
              if (key === "merge-base origin/main HEAD") {
                if (mode === "no-main") return undefined;
                return mode === "branch" ? `${baseSha}\n` : `${headSha}\n`;
              }
              if (key === `merge-base --end-of-options ${prevSha} HEAD`)
                return `${prevSha}\n`;
              if (key === `merge-base --end-of-options ${headSha} HEAD`)
                return `${headSha}\n`;
              if (key === "rev-parse HEAD^")
                return mode === "root" ? undefined : `${parentSha}\n`;
              return undefined;
            };
            const result = resolveMergeBase({
              root: "/repo",
              before: beforeArg,
              runGit,
            });
            if (shallow) {
              assert.isTrue(Result.isFailure(result));
              if (Result.isFailure(result))
                assert.include(result.failure, "full git history");
              return;
            }
            if (mode === "no-main") {
              assert.isTrue(Result.isFailure(result));
              if (Result.isFailure(result))
                assert.include(result.failure, "merge-base");
              return;
            }
            if (mode === "branch") {
              assert.strictEqual(settled(result), baseSha);
              return;
            }
            if (before === "missing") {
              assert.isTrue(Result.isFailure(result));
              if (Result.isFailure(result))
                assert.include(result.failure, "previous commit");
              return;
            }
            if (before === "prev") {
              assert.strictEqual(settled(result), prevSha);
              return;
            }
            if (mode === "root") {
              assert.isTrue(Result.isFailure(result));
              if (Result.isFailure(result))
                assert.include(result.failure, "parent commit");
              return;
            }
            assert.strictEqual(settled(result), parentSha);
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));

      const treeVerdict = yield* exhaustive({
        axes: {
          listOk: [true, false],
          showOk: [true, false],
        },
        prop: ({ listOk, showOk }) =>
          Effect.sync(() => {
            const raw = "theorem t : 1 = 1 := rfl\n";
            const runGit: GitRunner = ({ args }) => {
              if (args[0] === "ls-tree")
                return listOk
                  ? `lean/proofseam/a.lean\nlean/proofseam/notes.txt\n${Arr.join(LEAN_CONFIG_PATHS, "\n")}\n`
                  : undefined;
              if (args[0] === "show") return showOk ? raw : undefined;
              return undefined;
            };
            const res = readBaseLeanTree({
              root: "/repo",
              base: "abc123",
              runGit,
            });
            if (!listOk || !showOk) {
              assert.isTrue(Result.isFailure(res));
              return;
            }
            const map = settled(res);
            assert.strictEqual(map.size, 1 + LEAN_CONFIG_PATHS.length);
            assert.strictEqual(map.get("lean/proofseam/a.lean"), raw);
            for (const configPath of LEAN_CONFIG_PATHS)
              assert.strictEqual(map.get(configPath), raw);
            assert.isFalse(map.has("lean/proofseam/notes.txt"));
          }),
      });
      assert.strictEqual(
        treeVerdict._tag,
        "Passed",
        JSON.stringify(treeVerdict)
      );
    }),
  TIMEOUT
);

const LEAN_THEOREM = (name: string, extra = "") =>
  `${extra}theorem ${name} : True := trivial\n`;

it.effect(
  "plans Lean immutability comparisons over changed modules, reverse importers, and approved retirements",
  () =>
    Effect.gen(function* () {
      const scenarios = [
        "unchanged",
        "leafChanged",
        "baseChangedWithImporter",
        "toolchainChanged",
        "lakefileChanged",
        "manifestChanged",
        "deletedUnapproved",
        "deletedApproved",
        "deletedWrongDigest",
        "deletedWrongModule",
        "barrelBaseDecl",
        "barrelHeadDecl",
        "badBasePath",
        "badHeadPath",
      ] as const;

      const verdict = yield* exhaustive({
        axes: { scenario: scenarios },
        prop: ({ scenario }) =>
          Effect.sync(() => {
            const modA = LEAN_THEOREM("a");
            const modB = LEAN_THEOREM("b", "import proofseam.a\n");
            const modC = LEAN_THEOREM("c", "import proofseam.b\n");
            const modR = LEAN_THEOREM("r");
            const barrel =
              "import proofseam.a\nimport proofseam.b\nimport proofseam.c\n";
            const baseTree = new Map<string, string>([
              [LEAN_BARREL_PATH, barrel],
              ["lean/lean-toolchain", "leanprover/lean4:v4.29.0\n"],
              ["lean/lakefile.toml", 'name = "proofseam"\n'],
              ["lean/lake-manifest.json", '{"version":"1.1.0"}\n'],
              ["lean/proofseam/a.lean", modA],
              ["lean/proofseam/b.lean", modB],
              ["lean/proofseam/c.lean", modC],
            ]);
            const headTree = new Map<string, string>(baseTree);
            let retired: ReadonlyArray<RetiredLeanModule> = [];

            if (scenario === "leafChanged") {
              headTree.set(
                "lean/proofseam/c.lean",
                LEAN_THEOREM("c", "import proofseam.b\n\n")
              );
            } else if (scenario === "baseChangedWithImporter") {
              headTree.set("lean/proofseam/a.lean", LEAN_THEOREM("a", "\n"));
            } else if (scenario === "toolchainChanged") {
              headTree.set("lean/lean-toolchain", "leanprover/lean4:v4.30.0\n");
            } else if (scenario === "lakefileChanged") {
              headTree.set(
                "lean/lakefile.toml",
                'name = "proofseam"\nmoreLeanArgs = []\n'
              );
            } else if (scenario === "manifestChanged") {
              headTree.set("lean/lake-manifest.json", '{"version":"1.2.0"}\n');
            } else if (scenario === "deletedUnapproved") {
              baseTree.set("lean/proofseam/r.lean", modR);
            } else if (scenario === "deletedApproved") {
              baseTree.set("lean/proofseam/r.lean", modR);
              retired = [
                {
                  module: "proofseam.r",
                  path: "lean/proofseam/r.lean",
                  sha256: C.sha256Digest(modR),
                },
              ];
            } else if (scenario === "deletedWrongDigest") {
              baseTree.set("lean/proofseam/r.lean", modR);
              retired = [
                {
                  module: "proofseam.r",
                  path: "lean/proofseam/r.lean",
                  sha256: C.sha256Digest("different"),
                },
              ];
            } else if (scenario === "deletedWrongModule") {
              baseTree.set("lean/proofseam/r.lean", modR);
              retired = [
                {
                  module: "proofseam.other",
                  path: "lean/proofseam/r.lean",
                  sha256: C.sha256Digest(modR),
                },
              ];
            } else if (scenario === "barrelBaseDecl") {
              baseTree.set(
                LEAN_BARREL_PATH,
                `${barrel}theorem bad : True := trivial\n`
              );
            } else if (scenario === "barrelHeadDecl") {
              headTree.set(
                LEAN_BARREL_PATH,
                `${barrel}theorem bad : True := trivial\n`
              );
            } else if (scenario === "badBasePath") {
              baseTree.set("lean/other/x.lean", modR);
            } else if (scenario === "badHeadPath") {
              headTree.set("lean/other/x.lean", modR);
            }

            const res = planLeanImmutability({ baseTree, headTree, retired });
            if (
              scenario === "barrelBaseDecl" ||
              scenario === "barrelHeadDecl" ||
              scenario === "badBasePath" ||
              scenario === "badHeadPath"
            ) {
              assert.isTrue(Result.isFailure(res), scenario);
              return;
            }
            const plan = settled(res);
            if (scenario === "unchanged") {
              assert.strictEqual(plan.kind, "unchanged");
              assert.deepStrictEqual(plan.affectedModules, []);
              assert.deepStrictEqual(plan.retiredModules, []);
            } else if (scenario === "deletedApproved") {
              assert.strictEqual(plan.kind, "unchanged");
              assert.deepStrictEqual(plan.affectedModules, []);
              assert.deepStrictEqual(plan.retiredModules, ["proofseam.r"]);
            } else if (scenario === "leafChanged") {
              assert.strictEqual(plan.kind, "compare");
              assert.deepStrictEqual(plan.affectedModules, ["proofseam.c"]);
              assert.sameMembers(
                [...plan.baseFiles.keys()],
                ["proofseam/a.lean", "proofseam/b.lean", "proofseam/c.lean"]
              );
              assert.sameMembers(
                [...plan.headFiles.keys()],
                ["proofseam/a.lean", "proofseam/b.lean", "proofseam/c.lean"]
              );
            } else if (
              scenario === "baseChangedWithImporter" ||
              scenario === "toolchainChanged" ||
              scenario === "lakefileChanged" ||
              scenario === "manifestChanged"
            ) {
              assert.strictEqual(plan.kind, "compare", scenario);
              assert.deepStrictEqual(plan.affectedModules, [
                "proofseam.a",
                "proofseam.b",
                "proofseam.c",
              ]);
              assert.sameMembers(
                [...plan.baseFiles.keys()],
                ["proofseam/a.lean", "proofseam/b.lean", "proofseam/c.lean"]
              );
              assert.sameMembers(
                [...plan.headFiles.keys()],
                ["proofseam/a.lean", "proofseam/b.lean", "proofseam/c.lean"]
              );
            } else {
              assert.strictEqual(plan.kind, "compare", scenario);
              assert.deepStrictEqual(plan.affectedModules, ["proofseam.r"]);
              assert.isTrue(plan.baseFiles.has("proofseam/r.lean"));
              assert.isFalse(plan.headFiles.has("proofseam/r.lean"));
            }
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  TIMEOUT
);

it.effect(
  "judges witness immutability reports fail-closed on changed or removed theorems",
  () =>
    Effect.gen(function* () {
      const statuses = ["unchanged", "added", "changed", "removed"] as const;
      const verdict = yield* checkTape({
        seed: 0x232_0011,
        runs: 200,
        gen: (t) => {
          const count = t.int(0, 5);
          const entries =
            count === 0
              ? []
              : Arr.makeBy(count, (i) => ({
                  name: `Proofseam.M.t${String(i)}`,
                  status: t.pick(statuses) ?? "unchanged",
                }));
          return {
            hasModules: t.int(0, 4) > 0,
            flagImmutable: t.int(0, 3) > 0,
            inconsistentViolation: t.int(0, 4) === 0,
            zeroCheckedCount: t.int(0, 3) === 0,
            entries,
          };
        },
        prop: ({
          hasModules,
          flagImmutable,
          inconsistentViolation,
          zeroCheckedCount,
          entries,
        }) =>
          Effect.sync(() => {
            const hash = C.sha256Digest("sig");
            const mapped: Array<W.TheoremHashEntry> = Arr.map(entries, (e) => ({
              name: e.name,
              status: e.status,
              ...(e.status === "added" ? {} : { baseHash: hash }),
              ...(e.status === "removed" ? {} : { headHash: hash }),
            }));
            const broken = Arr.filter(
              mapped,
              (e) => e.status === "changed" || e.status === "removed"
            );
            const checkedCount = zeroCheckedCount ? 0 : mapped.length;
            const report: W.StatementImmutabilityReport = {
              immutable: flagImmutable,
              mode: "lake",
              toolchain: "leanprover/lean4:v4.29.0",
              durationMs: 10,
              checkedCount,
              entries: mapped,
              violations: inconsistentViolation ? [] : broken,
            };
            const res = judgeImmutabilityReport({
              report,
              affectedModules: hasModules ? ["proofseam.a"] : [],
            });
            const shouldPass =
              hasModules &&
              flagImmutable &&
              broken.length === 0 &&
              checkedCount > 0 &&
              mapped.length > 0 &&
              checkedCount === mapped.length;
            assert.strictEqual(Result.isSuccess(res), shouldPass);
            if (Result.isSuccess(res)) {
              assert.strictEqual(res.success.checkedCount, mapped.length);
              assert.strictEqual(
                res.success.addedCount,
                Arr.filter(mapped, (e) => e.status === "added").length
              );
              assert.strictEqual(
                res.success.unchangedCount,
                Arr.filter(mapped, (e) => e.status === "unchanged").length
              );
            }
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));

      const countVerdict = yield* exhaustive({
        axes: {
          hasModules: [true, false],
          flagImmutable: [true, false],
          countMode: [
            "empty",
            "zeroChecked",
            "mismatchChecked",
            "valid",
          ] as const,
        },
        prop: ({ hasModules, flagImmutable, countMode }) =>
          Effect.sync(() => {
            const hash = C.sha256Digest("sig");
            const entry: W.TheoremHashEntry = {
              name: "Proofseam.M.t0",
              status: "unchanged",
              baseHash: hash,
              headHash: hash,
            };
            const entries: ReadonlyArray<W.TheoremHashEntry> =
              countMode === "empty" ? [] : [entry];
            const checkedCount = {
              empty: 0,
              zeroChecked: 0,
              mismatchChecked: 2,
              valid: 1,
            }[countMode];
            const report: W.StatementImmutabilityReport = {
              immutable: flagImmutable,
              mode: "lake",
              toolchain: "leanprover/lean4:v4.29.0",
              durationMs: 10,
              checkedCount,
              entries,
              violations: [],
            };
            const res = judgeImmutabilityReport({
              report,
              affectedModules: hasModules ? ["proofseam.a"] : [],
            });
            assert.strictEqual(
              Result.isSuccess(res),
              hasModules && flagImmutable && countMode === "valid"
            );
          }),
      });
      assert.strictEqual(
        countVerdict._tag,
        "Passed",
        JSON.stringify(countVerdict)
      );
    }),
  TIMEOUT
);
