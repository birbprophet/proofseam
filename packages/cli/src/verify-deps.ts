import * as path from "node:path";

import * as C from "@proofseam/core/contract";
import type * as V from "@proofseam/core/verifier";
import * as A from "effect/Array";
import { Flag } from "effect/cli";
import * as O from "effect/Option";
import * as R from "effect/Result";
import * as S from "effect/Schema";
import * as T from "effect/String";

export const VERIFY_DEPS_USAGE = `  [--lean-path DIR]... [--lean-dep ROOT[=sha256:HEX]]... [--olean-dir DIR --reuse-oleans]
  [--max-tcb-loc N]
--lean-path adds a directory of prebuilt .olean dependencies; --reuse-oleans with
--olean-dir adds one Lake build directory. Only roots declared with --lean-dep load
from them, and every loaded root needs its own digest; an unpinned run prints it.
Reused .olean files are copied, hashed, inspected, and kernel-checked; modules with
source in --project are always rebuilt. Reuse needs an OS sandbox.
--show accepts them only when every --lean-dep root is pinned.
The spec hash covers --max-tcb-loc and every --lean-dep declaration.
--max-tcb-loc sets the closure LOC budget for rebuilt sources (default ${String(C.DEFAULT_DE_BRUIJN_BUDGET_LOC)}).`;

export const verifyDepFlags = {
  leanPath: Flag.String("lean-path").pipe(Flag.atLeast(0)),
  leanDep: Flag.String("lean-dep").pipe(Flag.atLeast(0)),
  oleanDir: Flag.String("olean-dir").pipe(Flag.optional),
  reuseOleans: Flag.Boolean("reuse-oleans").pipe(Flag.withDefault(false)),
  maxTcbLoc: Flag.String("max-tcb-loc").pipe(Flag.optional),
};

export interface VerifyDepInput {
  readonly leanPath: ReadonlyArray<string>;
  readonly leanDep: ReadonlyArray<string>;
  readonly oleanDir: O.Option<string>;
  readonly reuseOleans: boolean;
  readonly maxTcbLoc: O.Option<string>;
}

const decodeDigest = S.decodeResult(C.Sha256Digest);

const parseDep = (raw: string): R.Result<V.LeanDependency, string> => {
  const [root, ...rest] = T.split("=")(raw);
  if (rest.length === 0) return R.succeed({ root });
  const digest = decodeDigest(A.join(rest, "="));
  return R.isFailure(digest)
    ? R.fail(`Invalid --lean-dep digest: ${raw}`)
    : R.succeed({ root, sha256: digest.success });
};

const parseBudget = (raw: string): R.Result<number, string> => {
  const value = Number(raw);
  return /^[1-9][0-9]*$/.test(raw) && Number.isSafeInteger(value)
    ? R.succeed(value)
    : R.fail(`Invalid --max-tcb-loc: ${raw}`);
};

export const parseVerifyDeps = (i: {
  readonly input: VerifyDepInput;
  readonly cwd: string;
  readonly show: boolean;
}): R.Result<V.LeanDependencyConfig, string> => {
  const { leanPath, leanDep, oleanDir, reuseOleans, maxTcbLoc } = i.input;
  const external = A.some(leanDep, (dep) => !T.includes("=")(dep));
  if (i.show && external)
    return R.fail(
      "--show does not support unpinned external .olean dependencies"
    );
  if (reuseOleans !== O.isSome(oleanDir))
    return R.fail("--reuse-oleans and --olean-dir must be used together");
  const deps = A.map(leanDep, parseDep);
  for (const dep of deps) if (R.isFailure(dep)) return R.fail(dep.failure);
  const budget = O.map(maxTcbLoc, parseBudget);
  if (O.isSome(budget) && R.isFailure(budget.value))
    return R.fail(budget.value.failure);
  return R.succeed({
    ...(leanPath.length === 0
      ? {}
      : { leanPaths: A.map(leanPath, (p) => path.resolve(i.cwd, p)) }),
    ...(deps.length === 0 ? {} : { leanDeps: A.getSuccesses(deps) }),
    ...(O.isNone(oleanDir)
      ? {}
      : { reuseOleans, oleanDir: path.resolve(i.cwd, oleanDir.value) }),
    ...(O.isSome(budget) && R.isSuccess(budget.value)
      ? { maxTcbLoc: budget.value.success }
      : {}),
  });
};
