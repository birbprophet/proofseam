import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";

import { assert } from "@effect/vitest";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Schedule from "effect/Schedule";
import * as Str from "effect/String";

import type { PackedStage, StagePlan } from "./staged-exec.ts";
import { readUtf8Strict } from "./strict-utf8.ts";

export type Leg = "staged" | "direct" | "refused";
export const LEGS: ReadonlyArray<Leg> =
  process.platform === "linux" ? ["staged", "direct"] : ["direct", "refused"];
const withLeg = <A, E, R>(leg: Leg, use: Effect.Effect<A, E, R>) =>
  Effect.acquireUseRelease(
    Effect.sync(() => {
      const previous = process.platform;
      const value = leg === "direct" ? "darwin" : "linux";
      Object.defineProperty(process, "platform", { value });
      return previous;
    }),
    () => use,
    (value) =>
      Effect.sync(() => {
        Object.defineProperty(process, "platform", { value });
      })
  );

export const ORIGINAL = "ORIGINAL";
export const TAMPERED = "TAMPERED";

const write = (file: string, text: string, mode = 0o755) => {
  fs.mkdirSync(path.dirname(file), { recursive: true });
  fs.writeFileSync(file, text);
  fs.chmodSync(file, mode);
};
const renameOver = (file: string, text: string) => {
  write(`${file}.next`, text);
  fs.renameSync(`${file}.next`, file);
};

export const SWAPS = {
  rename: renameOver,
  "in-place": (file: string, text: string) => fs.writeFileSync(file, text),
  symlink: (file: string, text: string) => {
    write(`${file}.target`, text);
    fs.rmSync(file);
    fs.symlinkSync(`${file}.target`, file);
  },
  parent: (file: string, text: string) => {
    const dir = path.dirname(file);
    fs.renameSync(dir, `${dir}.old`);
    write(file, text);
  },
} as const;
export const SWAP_KEYS = ["rename", "in-place", "symlink", "parent"] as const;

export const FAULTS = {
  intact: { apply: () => {}, code: undefined },
  "identical-replacement": {
    apply: (f: string) => renameOver(f, readUtf8Strict(f)),
    code: undefined,
  },
  "rename-swap": {
    apply: (f: string) => renameOver(f, `${readUtf8Strict(f)}\n`),
    code: "changed",
  },
  "in-place-same-size": {
    apply: (f: string) =>
      fs.writeFileSync(
        f,
        Str.replaceAll(ORIGINAL, TAMPERED)(readUtf8Strict(f))
      ),
    code: "changed",
  },
  "symlink-to-identical": {
    apply: (f: string) => {
      fs.copyFileSync(f, `${f}.copy`);
      fs.rmSync(f);
      fs.symlinkSync(`${f}.copy`, f);
    },
    code: "changed",
  },
  directory: {
    apply: (f: string) => {
      fs.rmSync(f);
      fs.mkdirSync(f);
    },
    code: "not-executable",
  },
  "non-executable": {
    apply: (f: string) => fs.chmodSync(f, 0o644),
    code: "not-executable",
  },
  missing: { apply: (f: string) => fs.rmSync(f), code: "missing" },
} as const;
export const FAULT_KEYS = [
  "intact",
  "identical-replacement",
  "rename-swap",
  "in-place-same-size",
  "symlink-to-identical",
  "directory",
  "non-executable",
  "missing",
] as const satisfies ReadonlyArray<keyof typeof FAULTS>;

export const REFUSALS = {
  changed: /changed after verification/u,
  "not-executable": /not an executable file/u,
  missing: /absolute path that resolves/u,
} as const;

export const reentrant = (tag: string) => `#!/bin/sh
{
if [ "$1" = again ]; then echo ${tag}; exit 0; fi
: > "$1/started"
while [ ! -e "$1/swapped" ]; do sleep 0.02; done
exec "$0" again
}
`;

const swapOnceStarted = (dir: string, swap: () => void) =>
  Effect.gen(function* () {
    yield* Effect.sync(() => fs.existsSync(path.join(dir, "started"))).pipe(
      Effect.repeat({
        until: (started) => started,
        schedule: Schedule.spaced(5),
      })
    );
    swap();
    fs.writeFileSync(path.join(dir, "swapped"), "");
  });

export const withRoot = <A, E, R>(
  use: (root: string) => Effect.Effect<A, E, R>
) =>
  Effect.acquireUseRelease(
    Effect.sync(() =>
      fs.realpathSync(fs.mkdtempSync(path.join(os.tmpdir(), "ps-staged-")))
    ),
    use,
    (root) =>
      Effect.sync(() => fs.rmSync(root, { recursive: true, force: true }))
  );

const assertDetached = (
  args: ReadonlyArray<string>,
  i: { readonly target: string; readonly fd: number }
) => {
  const covering = Arr.filter(
    args,
    (arg, at) =>
      /^--(?:ro-|dev-)?bind(?:-try)?$/u.test(arg) &&
      Str.startsWith(`${args[at + 2] ?? ""}/`)(i.target)
  );
  assert.deepStrictEqual(covering, [], i.target);
  const at = args.indexOf("--ro-bind-data");
  assert.deepStrictEqual(args.slice(at - 2, at + 5), [
    "--perms",
    "0555",
    "--ro-bind-data",
    String(i.fd),
    i.target,
    "--remount-ro",
    "/",
  ]);
};

export const unframe = (data: Uint8Array): ReadonlyArray<string> => {
  const out: Array<string> = [];
  const text = new TextDecoder("utf-8", { fatal: true });
  for (let at = 0; at < data.length;) {
    const end = data.indexOf(0, at);
    assert.isAtLeast(end, at);
    out.push(text.decode(data.subarray(at, end)));
    at = end + 1;
  }
  return out;
};
export const flatPlan = (plan: StagePlan): ReadonlyArray<string> => [
  ...plan.setup,
  ...Arr.flatten(plan.links),
  ...plan.seal,
  "--",
  ...plan.run,
];
export const unpack = (stage: PackedStage): ReadonlyArray<string> => {
  assert.deepStrictEqual(stage.args.slice(0, 3), ["--args", "4", "--"]);
  return [...unframe(stage.data), ...stage.args.slice(2)];
};

export const hostOps = { write, swapOnceStarted, assertDetached, withLeg };
