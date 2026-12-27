import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as R from "effect/Result";

import * as Sh from "./cli-shared.ts";
import { readConfinedFile, readUnlinkedFile } from "./contract-gates.ts";

export const evaluateDecisionLockOnDisk = ({
  cwd,
  raw,
  baseManifestPath,
  replace,
}: {
  readonly cwd: string;
  readonly raw: string;
  readonly baseManifestPath: string | undefined;
  readonly replace: ReadonlyArray<string>;
}): C.DecisionLockVerdict => {
  const verifiedCwd = Sh.verifyUnlinkedPath({
    targetPath: cwd,
    kind: "directory",
    label: "Working directory",
  });
  if (R.isFailure(verifiedCwd))
    return C.refuseDecisionLock(verifiedCwd.failure);
  const manifest = C.decodeDecisionLockManifestJson(raw);
  if (R.isFailure(manifest)) return C.refuseDecisionLock(manifest.failure);
  const base =
    baseManifestPath === undefined
      ? undefined
      : R.flatMap(
          readUnlinkedFile(baseManifestPath),
          C.decodeDecisionLockManifestJson
        );
  if (base !== undefined && R.isFailure(base))
    return C.refuseDecisionLock(`Base manifest: ${base.failure}`);
  return C.evaluateDecisionLock({
    manifest: manifest.success,
    baseManifest: base?.success,
    replace,
    sources: Arr.map(
      C.decisionLockSourcePaths(manifest.success),
      (file): C.DecisionLockSource => ({
        path: file,
        content: R.getOrElse(
          readConfinedFile({ cwd: verifiedCwd.success, file }),
          () => null
        ),
      })
    ),
  });
};
