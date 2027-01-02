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

import { exhaustive } from "../../exhaustive.fake.ts";
import * as X from "../../staged-exec.ts";
import {
  FAULT_KEYS,
  FAULTS,
  hostOps,
  ORIGINAL,
  SWAP_KEYS,
  SWAPS,
  TAMPERED,
  withRoot,
} from "../../staged-harness.fake.ts";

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

type Op = {
  readonly tag: "write" | "resolve" | "read";
  readonly file: 0 | 1;
  readonly version: number;
};

const CHUNK = 1_048_576;
const KINDS = ["dir", "file", "link"] as const;

export const registerIdentityAndBindTests = () => {
  it.live(
    "admits only the bytes, file type, and path that were verified",
    () =>
      Effect.gen(function* () {
        const linkedFlags = [false, true] as const;
        const completedAccepted = new Set<string>();
        const completedRefused = new Set<string>();
        const verdict = yield* exhaustive({
          axes: { fault: FAULT_KEYS, linked: linkedFlags },
          prop: ({ fault, linked }) =>
            withRoot((root) =>
              Effect.sync(() => {
                const key = `${fault}:${String(linked)}`;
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
                assert(Result.isSuccess(resolved));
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
                  completedAccepted.add(key);
                } else {
                  completedRefused.add(key);
                }
              })
            ),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
        assert.strictEqual(verdict.runs, FAULT_KEYS.length * 2);
        assert.sameMembers(
          [...completedAccepted],
          Arr.flatMap(
            Arr.filter(FAULT_KEYS, (fault) => EXPECTED[fault][0] === undefined),
            (fault) =>
              Arr.map(
                linkedFlags,
                (linked) => `${String(fault)}:${String(linked)}`
              )
          )
        );
        assert.sameMembers(
          [...completedRefused],
          Arr.flatMap(
            Arr.filter(FAULT_KEYS, (fault) => EXPECTED[fault][0] !== undefined),
            (fault) =>
              Arr.map(
                linkedFlags,
                (linked) => `${String(fault)}:${String(linked)}`
              )
          )
        );
      }),
    60_000
  );

  it.live(
    "keeps the latest resolution of each path as its only accepted identity",
    () =>
      Effect.gen(function* () {
        const seen = new Set<string>();
        let completedRuns = 0;
        let expectedUnverified = 0;
        let expectedChanged = 0;
        let expectedRead = 0;
        let completedUnverified = 0;
        let completedChanged = 0;
        let completedRead = 0;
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
                    assert.isTrue(
                      Result.isSuccess(X.resolveStagedExec(target))
                    );
                    pins[file] = host[file];
                  } else {
                    const read = X.readPinnedExec(target);
                    let expected: string | undefined;
                    if (pins[file] === undefined) expected = "unverified";
                    else if (pins[file] !== host[file]) expected = "changed";
                    if (expected === "unverified") expectedUnverified += 1;
                    else if (expected === "changed") expectedChanged += 1;
                    else expectedRead += 1;
                    assert.strictEqual(codeOf(read), expected);
                    if (expected === undefined)
                      assert.strictEqual(
                        textOf(read),
                        `v${String(host[file])}`
                      );
                    if (expected === "unverified") completedUnverified += 1;
                    else if (expected === "changed") completedChanged += 1;
                    else completedRead += 1;
                    seen.add(expected ?? "read");
                  }
                }
                completedRuns += 1;
              })
            ),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
        assert.strictEqual(completedRuns, 60);
        assert.isAtLeast(expectedUnverified, 1);
        assert.isAtLeast(expectedChanged, 1);
        assert.isAtLeast(expectedRead, 1);
        assert.strictEqual(completedUnverified, expectedUnverified);
        assert.strictEqual(completedChanged, expectedChanged);
        assert.strictEqual(completedRead, expectedRead);
        assert.sameMembers([...seen], ["unverified", "changed", "read"]);
      }),
    60_000
  );

  it.live(
    "feeds the sandbox exactly the verified buffer whatever happens to the host file",
    () =>
      Effect.gen(function* () {
        const sizes = [1, CHUNK - 1, CHUNK, CHUNK + 1, 2 * CHUNK + 7] as const;
        const completed = new Set<string>();
        const verdict = yield* exhaustive({
          axes: {
            size: sizes,
            swap: SWAP_KEYS,
          },
          prop: ({ size, swap }) =>
            withRoot((root) =>
              Effect.gen(function* () {
                const tool = path.join(root, "bin", "tool");
                write(tool, Str.repeat(size)("x"));
                const exec = yield* Effect.fromResult(
                  X.resolveStagedExec(tool)
                );
                const input = X.stageInput(exec.bytes);
                SWAPS[swap](tool, TAMPERED);
                const chunks = yield* Stream.runCollect(input.stream);
                const sent = Buffer.concat(Arr.fromIterable(chunks));
                assert.strictEqual(input.type, "input");
                assert.strictEqual(sent.byteLength, size);
                assert.strictEqual(sha256Digest(sent), exec.sha256);
                completed.add(`${String(size)}:${swap}`);
              })
            ),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
        assert.strictEqual(verdict.runs, 20);
        assert.sameMembers(
          [...completed],
          Arr.flatMap(sizes, (size) =>
            Arr.map(SWAP_KEYS, (swap) => `${String(size)}:${swap}`)
          )
        );
      }),
    60_000
  );

  it.live(
    "rebuilds every directory above the executable and preserves its neighbours",
    () =>
      Effect.gen(function* () {
        const seen = new Set<string>();
        let completedRuns = 0;
        let completedOutside = 0;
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
                const runKinds = new Set<string>();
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
                    else if (kind === "link")
                      fs.symlinkSync(`to-${name}`, file);
                    else write(file, name, 0o644);
                    if (crowd && file !== mentions) {
                      runKinds.add("cold");
                      expected.push(`--symlink ${alias}/${name} ${dest}`);
                    } else if (kind === "link") {
                      runKinds.add("link");
                      expected.push(`--symlink to-${name} ${dest}`);
                    } else {
                      runKinds.add(crowd ? "mentioned" : "bound");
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
                for (const command of [root, `${root}x/tool`, base]) {
                  assert.deepStrictEqual(
                    X.bindAround({ ...outside, command }),
                    ["--ro-bind", root, target],
                    command
                  );
                  completedOutside += 1;
                }
                for (const kind of runKinds) seen.add(kind);
                completedRuns += 1;
              })
            ),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
        assert.strictEqual(completedRuns, 80);
        assert.strictEqual(completedOutside, 240);
        assert.sameMembers([...seen], ["cold", "link", "mentioned", "bound"]);
      }),
    60_000
  );
};
