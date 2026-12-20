import { createHash } from "node:crypto";

import * as Arr from "effect/Array";
import * as Order from "effect/Order";
import * as Result from "effect/Result";
import * as S from "effect/Schema";

import { VerifierBackendKind } from "./receipt.ts";
import { isWellFormed as wf, WellFormedString } from "./text.ts";

const NE = WellFormedString;
const hashParts = (xs: ReadonlyArray<string>): Sha256Digest =>
  sha256Digest(
    Arr.join(
      Arr.map(xs, (p) => `${String(p.length)}:${p},`),
      ""
    )
  );
export const DepNodeId = NE.pipe(S.brand("DepNodeId"));
export type DepNodeId = typeof DepNodeId.Type;
export const Sha256Digest = NE.check(S.isPattern(/^sha256:[0-9a-f]{64}$/));
export type Sha256Digest = typeof Sha256Digest.Type;
export const sha256Digest = (content: string | Uint8Array): Sha256Digest =>
  `sha256:${createHash("sha256").update(content).digest("hex")}`;
export const DepNodeKind = S.Literals(["module", "theorem"]);
export type DepNodeKind = typeof DepNodeKind.Type;
export const DepNode = S.Struct({
  id: DepNodeId,
  kind: DepNodeKind,
  contentHash: Sha256Digest,
  deps: S.Array(DepNodeId),
}).check(
  S.makeFilter(
    (n) =>
      (new Set(n.deps).size === n.deps.length && !Arr.contains(n.deps, n.id)) ||
      "bad deps"
  )
);
export type DepNode = typeof DepNode.Type;
export const ToolchainPin = S.Struct({
  toolchain: NE,
  backend: VerifierBackendKind,
  kernelVersion: NE,
});
export type ToolchainPin = typeof ToolchainPin.Type;
const hashKey = (
  id: DepNodeId,
  kind: DepNodeKind,
  ch: Sha256Digest,
  p: ToolchainPin
): Sha256Digest =>
  hashParts([
    "proofseam:merkle-cache/1",
    id,
    kind,
    ch,
    p.toolchain,
    p.backend,
    p.kernelVersion,
  ]);
export const MerkleCacheKey = S.Struct({
  schemaVersion: S.Literal("merkle-cache/1"),
  targetId: DepNodeId,
  targetKind: DepNodeKind,
  closureHash: Sha256Digest,
  pin: ToolchainPin,
  cacheKey: Sha256Digest,
}).check(
  S.makeFilter(
    (e) =>
      e.cacheKey === hashKey(e.targetId, e.targetKind, e.closureHash, e.pin) ||
      "mismatch"
  )
);
export type MerkleCacheKey = typeof MerkleCacheKey.Type;
export const MerkleDagError = S.TaggedUnion({
  DuplicateNode: { nodeId: DepNodeId },
  MissingNode: { nodeId: DepNodeId },
  CycleDetected: { path: S.NonEmptyArray(DepNodeId) },
  IllFormedString: { field: NE },
});
export type MerkleDagError = typeof MerkleDagError.Type;
const fail = (err: MerkleDagError) => Result.fail<MerkleDagError>(err);
const miss = (nodeId: DepNodeId) => fail({ _tag: "MissingNode", nodeId });
const ill = (field: string) => fail({ _tag: "IllFormedString", field });
const depsOf = (n: DepNode) => Arr.dedupe(Arr.sort(n.deps, Order.String));
type DagInput = {
  readonly nodes: ReadonlyArray<DepNode>;
  readonly pin: ToolchainPin;
};
const resolveTargets = (
  { nodes, pin }: DagInput,
  targets: ReadonlyArray<DepNodeId>
): Result.Result<ReadonlyMap<DepNodeId, MerkleCacheKey>, MerkleDagError> => {
  if (!wf(pin.toolchain) || !wf(pin.kernelVersion)) return ill("pin");
  const byId = new Map<DepNodeId, DepNode>();
  for (const n of nodes) {
    if (!wf(n.id) || !wf(n.contentHash) || !Arr.every(n.deps, wf))
      return ill("node");
    if (byId.has(n.id)) return fail({ _tag: "DuplicateNode", nodeId: n.id });
    byId.set(n.id, n);
  }
  const memo = new Map<DepNodeId, Sha256Digest>();
  const out = new Map<DepNodeId, MerkleCacheKey>();
  for (const tid of targets) {
    if (!wf(tid)) return ill("targetId");
    const root = byId.get(tid);
    if (root === undefined) return miss(tid);
    if (!memo.has(tid)) {
      const work = [{ n: root, ds: depsOf(root), i: 0 }];
      const vis = new Map<DepNodeId, number>([[tid, 0]]);
      while (work.length > 0) {
        const top = work[work.length - 1];
        if (top === undefined) break;
        if (top.i < top.ds.length) {
          const d = top.ds[top.i];
          top.i += 1;
          if (d === undefined || memo.has(d)) continue;
          const ch = byId.get(d);
          if (ch === undefined) return miss(d);
          const at0 = vis.get(d);
          if (at0 !== undefined)
            return fail({
              _tag: "CycleDetected",
              path: [d, ...Arr.map(work.slice(at0 + 1), (f) => f.n.id), d],
            });
          vis.set(d, work.length);
          work.push({ n: ch, ds: depsOf(ch), i: 0 });
        } else {
          work.pop();
          const { n, ds } = top;
          vis.delete(n.id);
          const ps = Arr.flatMap(ds, (d) => [d, memo.get(d) ?? ""]);
          memo.set(
            n.id,
            hashParts([
              "proofseam:merkle-node/1",
              n.id,
              n.kind,
              n.contentHash,
              ...ps,
            ])
          );
        }
      }
    }
    const ch = memo.get(tid);
    if (ch === undefined) return miss(tid);
    const cacheKey = hashKey(root.id, root.kind, ch, pin);
    out.set(tid, {
      schemaVersion: "merkle-cache/1",
      targetId: root.id,
      targetKind: root.kind,
      closureHash: ch,
      pin,
      cacheKey,
    });
  }
  return Result.succeed(out);
};
export const computeMerkleCacheKey = (
  input: DagInput & { readonly targetId: DepNodeId }
): Result.Result<MerkleCacheKey, MerkleDagError> =>
  Result.flatMap(resolveTargets(input, [input.targetId]), (m) => {
    const key = m.get(input.targetId);
    return key === undefined ? miss(input.targetId) : Result.succeed(key);
  });
export const computeMerkleCacheKeys = (
  input: DagInput
): Result.Result<ReadonlyMap<DepNodeId, MerkleCacheKey>, MerkleDagError> =>
  resolveTargets(
    input,
    Arr.map(input.nodes, (n) => n.id)
  );
