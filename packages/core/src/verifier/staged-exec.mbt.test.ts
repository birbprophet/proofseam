import * as fs from "node:fs";
import * as path from "node:path";

import { assert, it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import { sha256Digest } from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";
import * as Stream from "effect/Stream";
import * as Str from "effect/String";

import { exhaustive } from "../exhaustive.fake.ts";
import * as X from "../staged-exec.ts";
import {
  FAULT_KEYS,
  FAULTS,
  hostOps,
  ORIGINAL,
  SWAP_KEYS,
  SWAPS,
  TAMPERED,
  unframe,
  withRoot,
} from "../staged-harness.fake.ts";

const { write } = hostOps;

const codeOf = (r: Result.Result<unknown, X.StagedExecError>) =>
  Result.isFailure(r) ? r.failure.code : undefined;
const textOf = (r: Result.Result<X.StagedExec, X.StagedExecError>) =>
  Result.isSuccess(r) ? new TextDecoder().decode(r.success.bytes) : undefined;

const EXPECTED = {
  intact: [undefined, undefined],
  "identical-replacement": [undefined, undefined],
  "rename-swap": ["changed", "changed"],
  "in-place-same-size": ["changed", "changed"],
  "symlink-to-identical": ["changed", "unreadable"],
  directory: ["not-executable", "not-executable"],
  "non-executable": ["not-executable", "not-executable"],
  missing: ["unresolved", "unreadable"],
} as const;

it.live(
  "admits only the bytes, file type, and path that were verified",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: { fault: FAULT_KEYS, linked: [false, true] as const },
        prop: ({ fault, linked }) =>
          withRoot((root) =>
            Effect.sync(() => {
              const tool = path.join(root, "bin", "tool");
              const link = path.join(root, "link");
              write(tool, ORIGINAL);
              fs.symlinkSync(tool, link);
              const command = linked ? link : tool;
              assert.strictEqual(
                codeOf(X.readPinnedExec(command)),
                "unverified"
              );
              assert.strictEqual(
                codeOf(X.resolveStagedExec(path.relative(root, tool))),
                "unresolved"
              );
              const resolved = X.resolveStagedExec(command);
              assert.isTrue(Result.isSuccess(resolved));
              if (Result.isFailure(resolved)) return;
              assert.strictEqual(resolved.success.path, tool);
              assert.strictEqual(
                resolved.success.sha256,
                sha256Digest(ORIGINAL)
              );
              FAULTS[fault].apply(tool);
              const [byCommand, byIdentity] = EXPECTED[fault];
              const pinned = X.readPinnedExec(command);
              const direct = X.readStagedExec(resolved.success);
              assert.strictEqual(codeOf(pinned), byCommand, fault);
              assert.strictEqual(codeOf(direct), byIdentity, fault);
              if (byCommand === undefined) {
                assert.strictEqual(textOf(pinned), ORIGINAL);
                assert.strictEqual(textOf(direct), ORIGINAL);
              }
            })
          ),
      });
      assert.strictEqual(verdict.runs, FAULT_KEYS.length * 2);
    }),
  60_000
);

type Op = {
  readonly tag: "write" | "resolve" | "read";
  readonly file: 0 | 1;
  readonly version: number;
};

it.live(
  "keeps the latest resolution of each path as its only accepted identity",
  () =>
    Effect.gen(function* () {
      const seen = new Set<string>();
      const verdict = yield* checkTape({
        seed: 0x236_01,
        runs: 60,
        gen: (t): ReadonlyArray<Op> =>
          Arr.makeBy(14, (): Op => ({
            tag: t.pick(["write", "resolve", "read"] as const) ?? "read",
            file: t.pick([0, 1] as const) ?? 0,
            version: t.int(0, 2),
          })),
        prop: (ops) =>
          withRoot((root) =>
            Effect.sync(() => {
              const files = [path.join(root, "a"), path.join(root, "b")];
              const host = [0, 0];
              const pins: Array<number | undefined> = [undefined, undefined];
              for (const file of files) write(file, "v0");
              for (const { tag, file, version } of ops) {
                const target = files[file] ?? "";
                if (tag === "write") {
                  SWAPS.rename(target, `v${String(version)}`);
                  host[file] = version;
                } else if (tag === "resolve") {
                  assert.isTrue(Result.isSuccess(X.resolveStagedExec(target)));
                  pins[file] = host[file];
                } else {
                  const read = X.readPinnedExec(target);
                  let expected: string | undefined;
                  if (pins[file] === undefined) expected = "unverified";
                  else if (pins[file] !== host[file]) expected = "changed";
                  seen.add(expected ?? "read");
                  assert.strictEqual(codeOf(read), expected);
                  if (expected === undefined)
                    assert.strictEqual(textOf(read), `v${String(host[file])}`);
                }
              }
            })
          ),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      assert.sameMembers([...seen], ["unverified", "changed", "read"]);
    }),
  60_000
);

const CHUNK = 1_048_576;

it.live(
  "feeds the sandbox exactly the verified buffer whatever happens to the host file",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: {
          size: [1, CHUNK - 1, CHUNK, CHUNK + 1, 2 * CHUNK + 7] as const,
          swap: SWAP_KEYS,
        },
        prop: ({ size, swap }) =>
          withRoot((root) =>
            Effect.gen(function* () {
              const tool = path.join(root, "bin", "tool");
              write(tool, Str.repeat(size)("x"));
              const exec = yield* Effect.fromResult(X.resolveStagedExec(tool));
              const input = X.stageInput(exec.bytes);
              SWAPS[swap](tool, TAMPERED);
              const chunks = yield* Stream.runCollect(input.stream);
              const sent = Buffer.concat(Arr.fromIterable(chunks));
              assert.strictEqual(input.type, "input");
              assert.strictEqual(sent.byteLength, size);
              assert.strictEqual(sha256Digest(sent), exec.sha256);
            })
          ),
      });
      assert.strictEqual(verdict.runs, 20);
    }),
  60_000
);

const KINDS = ["dir", "file", "link"] as const;

it.live(
  "rebuilds every directory above the executable and preserves its neighbours",
  () =>
    Effect.gen(function* () {
      const seen = new Set<string>();
      const verdict = yield* checkTape({
        seed: 0x236_02,
        runs: 80,
        gen: (t) => ({
          levels: Arr.makeBy(t.int(1, 4), () =>
            Arr.makeBy(t.int(0, 5), () => t.pick(KINDS) ?? "dir")
          ),
          limit: t.int(1, 4),
          crowded: t.int(0, 1) === 1,
          moved: t.int(0, 1) === 1,
          mention: t.int(0, 5),
        }),
        prop: ({ levels, limit, crowded, moved, mention }) =>
          withRoot((base) =>
            Effect.sync(() => {
              const root = path.join(base, "root");
              const target = moved ? "/lean" : root;
              const expected: Array<string> = [];
              const mentions = path.join(root, `n${String(mention)}`);
              let [from, to] = [root, target];
              for (const [depth, kinds] of levels.entries()) {
                const next =
                  depth === levels.length - 1 ? "tool" : `z${String(depth)}`;
                fs.mkdirSync(from, { recursive: true });
                const crowd = crowded && kinds.length + 1 > limit;
                const alias = path.join("/alias", from);
                if (crowd) expected.push(`--ro-bind ${from} ${alias}`);
                for (const [n, kind] of kinds.entries()) {
                  const name = `n${String(n)}`;
                  const file = path.join(from, name);
                  const dest = path.join(to, name);
                  if (kind === "dir") fs.mkdirSync(file);
                  else if (kind === "link") fs.symlinkSync(`to-${name}`, file);
                  else write(file, name, 0o644);
                  if (crowd && file !== mentions) {
                    seen.add("cold");
                    expected.push(`--symlink ${alias}/${name} ${dest}`);
                  } else if (kind === "link") {
                    seen.add("link");
                    expected.push(`--symlink to-${name} ${dest}`);
                  } else {
                    seen.add(crowd ? "mentioned" : "bound");
                    expected.push(`--ro-bind-try ${file} ${dest}`);
                  }
                }
                from = path.join(from, next);
                to = path.join(to, next);
              }
              write(from, ORIGINAL);
              const args = X.bindAround({
                root,
                target,
                command: from,
                bind: () => "--ro-bind",
                ...(crowded
                  ? { crowded: { limit, alias: "/alias", mentions } }
                  : {}),
              });
              const triples = Arr.map(Arr.chunksOf(args, 3), Arr.join(" "));
              assert.sameMembers(triples, expected);
              assert.strictEqual(new Set(triples).size, triples.length);
              const outside = { root, target, bind: () => "--ro-bind" };
              for (const command of [root, `${root}x/tool`, base])
                assert.deepStrictEqual(
                  X.bindAround({ ...outside, command }),
                  ["--ro-bind", root, target],
                  command
                );
            })
          ),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      assert.sameMembers([...seen], ["cold", "link", "mentioned", "bound"]);
    }),
  60_000
);

const upTo = <A>(n: number, make: (at: number) => A) =>
  Arr.take(Arr.makeBy(n, make), n);
const PIECES = ["", "-", "--", "--args", "/", "a b", "\n", "é", "𝄞"] as const;
const FDS = { argsFd: 4, infoFd: 5 };

it.live(
  "frames staging arguments so that each one is read back unchanged",
  () =>
    Effect.gen(function* () {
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
            assert.isTrue(Result.isSuccess(packed));
            if (Result.isFailure(packed)) return;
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
            if (poisoned === undefined) return assert.fail("no poison");
            assert.strictEqual(
              codeOf(X.packStage({ ...at, plan: poisoned })),
              "malformed"
            );
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  60_000
);

const CAP = 9000;
const FIXED = 1 + 3 + 1;
const SEAL = ["--ro-bind-data", "3", "/d/tool", "--remount-ro", "/"];

it.live(
  "keeps every packed stage within the bwrap argument cap and refuses the rest",
  () =>
    Effect.gen(function* () {
      const seen = new Set<string>();
      const verdict = yield* exhaustive({
        axes: {
          edge: [-1, 0, 1, 2] as const,
          links: [0, 1, 2990, 3500] as const,
          full: ["inline", "filled"] as const,
        },
        prop: ({ edge, links, full }) =>
          Effect.sync(() => {
            const ops = upTo(links, (n) => {
              const dir = n % 2 === 0 ? "/d" : "/e";
              return ["--symlink", `/alias${dir}/${String(n)}`, `${dir}/${n}`];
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
              seen.add("inline");
              assert(Result.isSuccess(packed));
              assert.deepStrictEqual(packed.success.links, []);
              assert.deepStrictEqual(unframe(packed.success.data), [
                ...setup,
                ...Arr.flatten(ops),
                ...SEAL,
              ]);
            } else if (links > 0 && base + extra <= CAP) {
              seen.add("filled");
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
            } else {
              seen.add("oversized");
              assert.strictEqual(codeOf(packed), "oversized");
            }
          }),
      });
      assert.strictEqual(verdict.runs, 32);
      assert.sameMembers([...seen], ["inline", "filled", "oversized"]);
    }),
  60_000
);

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

it.live(
  "fills a held view with exactly the links into the crowded alias",
  () =>
    Effect.gen(function* () {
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
          }),
      });
      assert.strictEqual(split._tag, "Passed", JSON.stringify(split));
      const completedAll = new Set<string>();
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
                  assert.strictEqual(fs.readFileSync(last, "utf8"), "mine");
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
              }
              completedAll.add(key);
            })
          ),
      });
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
      assert.sameMembers([...completedClash], ["1:true:dir", "40:true:dir"]);
      assert.sameMembers([...completedFilled], ["1:false:dir", "40:false:dir"]);
    }),
  60_000
);

it.live(
  "mounts the staged executable read-only and seals the private root",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: {
          fd: [3, 4, 5] as const,
          target: ["/lean/bin/lean", "/usr/bin/tool", "/tmp/bin/tool"] as const,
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
          }),
      });
      assert.strictEqual(verdict.runs, 9);
    }),
  60_000
);
