import * as fs from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";

import { afterEach, assert } from "@effect/vitest";
import * as C from "@proofseam/contract";
import * as A from "effect/Array";
import * as Result from "effect/Result";
import * as S from "effect/Schema";

const roots: Array<string> = [];
afterEach(() => {
  for (const r of roots.splice(0))
    fs.rmSync(r, { recursive: true, force: true });
});

export const workdir = () => {
  const root = fs.realpathSync(fs.mkdtempSync(join(tmpdir(), "ps-merkle-")));
  roots.push(root);
  return root;
};

export const depId = (raw: string) => S.decodeSync(C.DepNodeId)(raw);
export const must = <A, E>(r: Result.Result<A, E>): A =>
  Result.isSuccess(r) ? r.success : assert.fail(String(r.failure));

export const PIN: C.ToolchainPin = {
  toolchain: "leanprover/lean4:v4.36.0",
  backend: "lean4",
  kernelVersion: "leanchecker:v4.36.0",
};

const node = (
  id: string,
  body: string,
  deps: ReadonlyArray<string> = [],
  kind: C.DepNodeKind = "module"
): C.DepNode => ({
  id: depId(id),
  kind,
  contentHash: C.sha256Digest(body),
  deps: A.map(deps, depId),
});

export const diamondNodes = (): ReadonlyArray<C.DepNode> => [
  node("Base", "base-v1"),
  node("Left", "left-v1", ["Base"]),
  node("Right", "right-v1", ["Base"]),
  node("Top", "top-mod-v1", ["Left", "Right"], "module"),
  node("Top.invariant", "top-thm-v1", ["Top"], "theorem"),
];
