import { spawnSync } from "node:child_process";

import * as Config from "effect/Config";
import * as Effect from "effect/Effect";
import * as Option from "effect/Option";
import * as Result from "effect/Result";
import * as Str from "effect/String";

export const git = ({
  root,
  args,
}: {
  readonly root: string;
  readonly args: ReadonlyArray<string>;
}): string | undefined => {
  const r = spawnSync("git", args, {
    cwd: root,
    encoding: "utf8",
    maxBuffer: 67_108_864,
  });
  return r.status === 0 ? Str.trim(r.stdout) : undefined;
};

const comparisonBase = (input: {
  readonly root: string;
  readonly before: string | undefined;
}): Result.Result<string, string> => {
  const { root, before } = input;
  if (git({ root, args: ["rev-parse", "--is-shallow-repository"] }) !== "false")
    return Result.fail("cannot verify the merge base without full history");
  const head = git({ root, args: ["rev-parse", "HEAD"] });
  const merged = git({ root, args: ["merge-base", "origin/main", "HEAD"] });
  if (head === undefined || merged === undefined)
    return Result.fail("cannot find the merge base with origin/main");
  if (merged !== head) return Result.succeed(merged);
  const pushed =
    before === undefined
      ? head
      : git({ root, args: ["merge-base", "--end-of-options", before, "HEAD"] });
  if (pushed === undefined)
    return Result.fail(`cannot find the previous commit ${before ?? ""}`);
  const previous =
    pushed === head ? git({ root, args: ["rev-parse", "HEAD^"] }) : pushed;
  return previous === undefined
    ? Result.fail("cannot find the parent of HEAD")
    : Result.succeed(previous);
};

export const readAtBase = (input: {
  readonly root: string;
  readonly before: string | undefined;
  readonly file: string;
}): Result.Result<string | undefined, string> =>
  Result.flatMap(comparisonBase(input), (base) => {
    const { root, file } = input;
    const listed = git({
      root,
      args: ["ls-tree", "--name-only", base, "--", file],
    });
    if (listed === undefined)
      return Result.fail(`cannot list ${file} at ${base}`);
    if (listed === "") {
      const main = git({
        root,
        args: [
          "ls-tree",
          "--name-only",
          "refs/remotes/origin/main",
          "--",
          file,
        ],
      });
      if (main === undefined)
        return Result.fail(`cannot list ${file} at origin/main`);
      return main === ""
        ? Result.succeed(undefined)
        : Result.fail(
            `${file} is missing at ${base} but present on origin/main. Update the branch from main.`
          );
    }
    const text = git({ root, args: ["show", `${base}:${file}`] });
    return text === undefined
      ? Result.fail(`cannot read ${file} at ${base}`)
      : Result.succeed(text);
  });

export const baseFile = ({
  root,
  file,
}: {
  readonly root: string;
  readonly file: string;
}) =>
  Config.option(Config.String("BASE")).pipe(
    Effect.map((before) =>
      readAtBase({
        root,
        file,
        before: Option.getOrUndefined(Option.filter(before, Str.isNonEmpty)),
      })
    )
  );
