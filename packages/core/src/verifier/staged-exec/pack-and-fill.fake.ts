import * as fs from "node:fs";
import * as path from "node:path";

import { assert, it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";

import { exhaustive } from "../../exhaustive.fake.ts";
import * as X from "../../staged-exec.ts";
import { hostOps, unframe, withRoot } from "../../staged-harness.fake.ts";

const { write } = hostOps;

const codeOf = (r: Result.Result<unknown, X.StagedExecError>) =>
  Result.isFailure(r) ? r.failure.code : undefined;

const upTo = <A>(n: number, make: (at: number) => A) =>
  Arr.take(Arr.makeBy(n, make), n);
const PIECES = ["", "-", "--", "--args", "/", "a b", "\n", "é", "𝄞"] as const;
const FDS = { argsFd: 4, infoFd: 5 };

const CAP = 9000;
const FIXED = 1 + 3 + 1;
const SEAL = ["--ro-bind-data", "3", "/d/tool", "--remount-ro", "/"];

const HOST_OPS = {
  aliased: ["--symlink", "/alias/tmp/a", "/tmp/a"],
  lookalike: ["--symlink", "/aliased/a", "/tmp/b"],
  relative: ["--symlink", "alias/a", "/tmp/c"],
  odd: ["--symlink", "--symlink", "/alias/d"],
  bound: ["--bind-try", "/alias/e", "/tmp/e"],
  view: ["--bind", "/tmp", "/alias/tmp"],
} as const;
const OP_KEYS = [
  "aliased",
  "lookalike",
  "relative",
  "odd",
  "bound",
  "view",
] as const;

export const registerPackAndFillTests = () => {
  it.live(
    "frames staging arguments so that each one is read back unchanged",
    () =>
      Effect.gen(function* () {
        let completedRuns = 0;
        const completedPoisons = new Set<number>();
        const verdict = yield* checkTape({
          seed: 0x266_01,
          runs: 200,
          gen: (t) => ({
            setup: upTo(t.int(0, 6), () => t.pick(PIECES) ?? ""),
            run: upTo(t.int(1, 4), () => t.pick(PIECES) ?? ""),
            poison: t.int(0, 3),
          }),
          prop: ({ setup, run, poison }) =>
            Effect.sync(() => {
              const link = ["--symlink", "/alias/x", "/x"];
              const seal = ["--remount-ro", "/", ""];
              const plan = { setup, links: [link], seal, run };
              const at = { ...FDS, path: "/tool" };
              const packed = X.packStage({ ...at, plan });
              assert(Result.isSuccess(packed));
              assert.deepStrictEqual(unframe(packed.success.data), [
                ...setup,
                ...link,
                ...seal,
              ]);
              assert.deepStrictEqual(packed.success.args, [
                "--args",
                "4",
                "--",
                ...run,
              ]);
              const bad = "a\0--bind";
              const poisoned = [
                { ...plan, setup: [...setup, bad] },
                { ...plan, links: [["--symlink", bad, "/x"]] },
                { ...plan, seal: [...seal, bad] },
                { ...plan, run: [...run, bad] },
              ][poison];
              assert.isDefined(poisoned);
              assert.strictEqual(
                codeOf(X.packStage({ ...at, plan: poisoned })),
                "malformed"
              );
              completedPoisons.add(poison);
              completedRuns += 1;
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
        assert.strictEqual(completedRuns, 200);
        assert.sameMembers([...completedPoisons], [0, 1, 2, 3]);
      }),
    60_000
  );

  it.live(
    "keeps every packed stage within the bwrap argument cap and refuses the rest",
    () =>
      Effect.gen(function* () {
        const edges = [-1, 0, 1, 2] as const;
        const linkCounts = [0, 1, 2990, 3500] as const;
        const modes = ["inline", "filled"] as const;
        const seen = new Set<string>();
        const completed = new Set<string>();
        let expectedInline = 0;
        let expectedFilled = 0;
        let expectedOversized = 0;
        let completedInline = 0;
        let completedFilled = 0;
        let completedOversized = 0;
        const verdict = yield* exhaustive({
          axes: {
            edge: edges,
            links: linkCounts,
            full: modes,
          },
          prop: ({ edge, links, full }) =>
            Effect.sync(() => {
              const key = `${String(edge)}:${String(links)}:${full}`;
              const ops = upTo(links, (n) => {
                const dir = n % 2 === 0 ? "/d" : "/e";
                return [
                  "--symlink",
                  `/alias${dir}/${String(n)}`,
                  `${dir}/${n}`,
                ];
              });
              const parents = Arr.take(["/d", "/e"], Math.min(links, 2));
              const extra = 2 + parents.length * 2 + 2 + 3;
              const used =
                FIXED + SEAL.length + (full === "inline" ? 3 * links : extra);
              const setup = upTo(Math.max(0, CAP - used + edge), String);
              const base = FIXED + setup.length + SEAL.length;
              const packed = X.packStage({
                ...FDS,
                path: "/d/tool",
                plan: { setup, links: ops, seal: SEAL, run: ["/d/tool"] },
              });
              if (base + 3 * links <= CAP) {
                expectedInline += 1;
                assert(Result.isSuccess(packed));
                assert.deepStrictEqual(packed.success.links, []);
                assert.deepStrictEqual(unframe(packed.success.data), [
                  ...setup,
                  ...Arr.flatten(ops),
                  ...SEAL,
                ]);
                completedInline += 1;
                seen.add("inline");
              } else if (links > 0 && base + extra <= CAP) {
                expectedFilled += 1;
                assert(Result.isSuccess(packed));
                assert.deepStrictEqual(packed.success.links, ops);
                assert.deepStrictEqual(unframe(packed.success.data), [
                  "--info-fd",
                  "5",
                  ...setup,
                  ...Arr.flatMap(parents, (dir) => ["--dir", dir]),
                  "--dir",
                  "/.proofseam-fill",
                  ...SEAL.slice(0, 3),
                  "--chmod",
                  "0500",
                  "/.proofseam-fill/done",
                  ...SEAL.slice(3),
                ]);
                completedFilled += 1;
                seen.add("filled");
              } else {
                expectedOversized += 1;
                assert.strictEqual(codeOf(packed), "oversized");
                completedOversized += 1;
                seen.add("oversized");
              }
              completed.add(key);
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
        assert.strictEqual(verdict.runs, 32);
        assert.isAtLeast(expectedInline, 1);
        assert.isAtLeast(expectedFilled, 1);
        assert.isAtLeast(expectedOversized, 1);
        assert.strictEqual(completedInline, expectedInline);
        assert.strictEqual(completedFilled, expectedFilled);
        assert.strictEqual(completedOversized, expectedOversized);
        assert.strictEqual(
          completedInline + completedFilled + completedOversized,
          32
        );
        assert.sameMembers(
          [...completed],
          Arr.flatMap(edges, (edge) =>
            Arr.flatMap(linkCounts, (links) =>
              Arr.map(
                modes,
                (full) => `${String(edge)}:${String(links)}:${full}`
              )
            )
          )
        );
        assert.sameMembers([...seen], ["inline", "filled", "oversized"]);
      }),
    60_000
  );

  it.live(
    "fills a held view with exactly the links into the crowded alias",
    () =>
      Effect.gen(function* () {
        let completedSplitRuns = 0;
        const seenKeys = new Set<string>();
        const split = yield* checkTape({
          seed: 0x266_02,
          runs: 120,
          gen: (t) => upTo(t.int(0, 12), () => t.pick(OP_KEYS) ?? "aliased"),
          prop: (keys) =>
            Effect.sync(() => {
              const { kept, links } = X.splitAliased({
                host: Arr.flatMap(keys, (key) => [...HOST_OPS[key]]),
                alias: "/alias",
              });
              const pick = (aliased: boolean): Array<ReadonlyArray<string>> =>
                Arr.map(
                  Arr.filter(keys, (key) => (key === "aliased") === aliased),
                  (key) => [...HOST_OPS[key]]
                );
              assert.deepStrictEqual<unknown>(kept, pick(false));
              assert.deepStrictEqual<unknown>(links, pick(true));
              for (const key of keys) seenKeys.add(key);
              completedSplitRuns += 1;
            }),
        });
        assert.strictEqual(split._tag, "Passed", JSON.stringify(split));
        assert.strictEqual(completedSplitRuns, 120);
        assert.sameMembers([...seenKeys], [...OP_KEYS]);
        const completedAll = new Set<string>();
        const completedUnfillable = new Set<string>();
        const completedClash = new Set<string>();
        const completedFilled = new Set<string>();
        const verdict = yield* exhaustive({
          axes: {
            count: [1, 40] as const,
            clash: [false, true] as const,
            marker: ["absent", "link", "dir"] as const,
          },
          prop: ({ count, clash, marker }) =>
            withRoot((root) =>
              Effect.sync(() => {
                const key = `${String(count)}:${String(clash)}:${marker}`;
                const fill = path.join(root, ".proofseam-fill");
                const done = path.join(fill, "done");
                fs.mkdirSync(path.join(root, "d"));
                if (marker === "link") fs.symlinkSync("d", fill);
                if (marker === "dir") fs.mkdirSync(fill);
                assert.strictEqual(X.isFillable(root), marker === "dir");
                if (marker === "dir") {
                  const names = upTo(count, (n) => `n${String(n)}`);
                  const links = Arr.map(names, (n) => [
                    "--symlink",
                    `/alias/d/${n}`,
                    `/d/${n}`,
                  ]);
                  const last = path.join(root, "d", `n${String(count - 1)}`);
                  if (clash) write(last, "mine");
                  const out = Result.try(() => X.fillStage({ root, links }));
                  assert.strictEqual(Result.isSuccess(out), !clash);
                  assert.strictEqual(fs.existsSync(done), !clash);
                  if (clash) {
                    assert.deepStrictEqual(
                      fs.readFileSync(last),
                      Buffer.from("mine")
                    );
                    completedClash.add(key);
                  } else {
                    assert.sameMembers(
                      fs.readdirSync(path.join(root, "d")),
                      names
                    );
                    for (const n of names)
                      assert.strictEqual(
                        fs.readlinkSync(path.join(root, "d", n)),
                        `/alias/d/${n}`
                      );
                    assert.isTrue(
                      Result.isFailure(
                        Result.try(() => X.fillStage({ root, links: [] }))
                      )
                    );
                    completedFilled.add(key);
                  }
                } else {
                  completedUnfillable.add(key);
                }
                completedAll.add(key);
              })
            ),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
        assert.strictEqual(verdict.runs, 12);
        assert.sameMembers(
          [...completedAll],
          Arr.flatMap([1, 40], (count) =>
            Arr.flatMap([false, true], (clash) =>
              Arr.map(
                ["absent", "link", "dir"],
                (marker) => `${String(count)}:${String(clash)}:${marker}`
              )
            )
          )
        );
        assert.sameMembers(
          [...completedUnfillable],
          Arr.flatMap([1, 40], (count) =>
            Arr.flatMap([false, true], (clash) =>
              Arr.map(
                ["absent", "link"],
                (marker) => `${String(count)}:${String(clash)}:${marker}`
              )
            )
          )
        );
        assert.sameMembers([...completedClash], ["1:true:dir", "40:true:dir"]);
        assert.sameMembers(
          [...completedFilled],
          ["1:false:dir", "40:false:dir"]
        );
      }),
    60_000
  );

  it.live(
    "mounts the staged executable read-only and seals the private root",
    () =>
      Effect.gen(function* () {
        const fds = [3, 4, 5] as const;
        const targets = [
          "/lean/bin/lean",
          "/usr/bin/tool",
          "/tmp/bin/tool",
        ] as const;
        const completed = new Set<string>();
        const verdict = yield* exhaustive({
          axes: {
            fd: fds,
            target: targets,
          },
          prop: ({ fd, target }) =>
            Effect.sync(() => {
              assert.deepStrictEqual(X.stageArgs({ fd, target }), [
                "--perms",
                "0555",
                "--ro-bind-data",
                String(fd),
                target,
                "--remount-ro",
                "/",
              ]);
              completed.add(`${String(fd)}:${target}`);
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
        assert.strictEqual(verdict.runs, 9);
        assert.sameMembers(
          [...completed],
          Arr.flatMap(fds, (fd) =>
            Arr.map(targets, (target) => `${String(fd)}:${target}`)
          )
        );
      }),
    60_000
  );
};
