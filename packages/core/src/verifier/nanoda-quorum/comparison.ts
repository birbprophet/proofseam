import * as Arr from "effect/Array";
import * as Order from "effect/Order";
import * as S from "effect/Schema";

import * as C from "../../contract/index.ts";
import { LeanExportArtifact, parseLeanExportArtifact } from "./artifact.ts";
import { digest } from "./encoding.ts";
import type { DeclEntry, ExportIndex } from "./reader.ts";

export type StatementCompareResult =
  | { readonly ok: true; readonly compared: ReadonlyArray<string> }
  | { readonly ok: false; readonly reason: string };
const entryJson = (name: string, e: DeclEntry): S.Json => {
  if (e.kind === "inductive") return [e.kind, name, e.blockDigest];
  if (e.kind === "quot")
    return [e.kind, name, e.quotKind, e.levelParamCount, e.typeDigest];
  const row = [e.kind, name, e.levelParamCount, e.typeDigest];
  return e.kind === "def" ? [...row, e.valueDigest, e.safety] : row;
};
const closureDigest = (
  index: ExportIndex,
  root: string
): C.Sha256Digest | undefined => {
  const visited = new Set<string>();
  const stack: Array<string> = [root];
  while (stack.length > 0) {
    const name = stack.pop();
    if (name === undefined || visited.has(name)) continue;
    const entry = index.decls.get(name);
    if (entry === undefined) return undefined;
    visited.add(name);
    for (const dep of entry.deps) stack.push(dep);
  }
  const rows: Array<S.Json> = [];
  for (const name of Arr.sort(Arr.fromIterable(visited), Order.String)) {
    const entry = index.decls.get(name);
    if (entry === undefined) return undefined;
    rows.push(entryJson(name, entry));
  }
  return digest(rows);
};
export const compareLeanExportStatements = ({
  actual,
  expected,
  requiredClaims = [],
}: {
  readonly actual: LeanExportArtifact;
  readonly expected: LeanExportArtifact;
  readonly requiredClaims?: ReadonlyArray<string>;
}): StatementCompareResult => {
  const actualIdx = parseLeanExportArtifact({
    artifact: actual,
    collectIndex: true,
  });
  if (actualIdx === undefined)
    return { ok: false, reason: "invalid actual export artifact" };
  const expectedIdx = parseLeanExportArtifact({
    artifact: expected,
    collectIndex: true,
  });
  if (expectedIdx === undefined)
    return { ok: false, reason: "invalid compare export artifact" };
  const targets = Arr.sort(
    Arr.fromIterable(
      new Set(requiredClaims.length > 0 ? requiredClaims : expectedIdx.theorems)
    ),
    Order.String
  );
  if (targets.length === 0)
    return { ok: false, reason: "compare artifact declares no theorems" };
  for (const name of targets) {
    if (!expectedIdx.theorems.has(name))
      return {
        ok: false,
        reason: `missing theorem ${name} in compare artifact`,
      };
    if (!actualIdx.theorems.has(name))
      return { ok: false, reason: `missing theorem ${name} in export` };
    const [aDig, eDig] = [
      closureDigest(actualIdx, name),
      closureDigest(expectedIdx, name),
    ];
    if (aDig === undefined || eDig === undefined || aDig !== eDig)
      return { ok: false, reason: `statement mismatch for ${name}` };
  }
  return { ok: true, compared: targets };
};
