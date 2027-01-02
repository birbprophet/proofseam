import type { ArchSeamFinding, ResourceRegistrySeamDecl } from "../schema.ts";
import { evaluateResourceAccessFile } from "./access.ts";
import { evaluateOutcomeUnion } from "./outcome-union.ts";

export const evaluateResourceRegistrySeam = (input: {
  readonly decl: ResourceRegistrySeamDecl;
  readonly sourceMap: ReadonlyMap<string, string | null>;
}): ReadonlyArray<ArchSeamFinding> => {
  const { decl, sourceMap } = input;
  const findings: Array<ArchSeamFinding> = [];
  const push = (
    code: ArchSeamFinding["code"],
    message: string,
    target?: string
  ) =>
    findings.push({
      code,
      seamKind: "resource-registry",
      seamName: decl.name,
      ...(target === undefined ? {} : { target }),
      message,
    });

  const seenIds = new Set<string>();
  const seenNames = new Set<string>();
  for (const res of decl.resources ?? []) {
    if (seenIds.has(res.id) || seenNames.has(res.resource_name)) {
      push(
        "duplicate-resource",
        `Duplicate scoped resource id '${res.id}' or name '${res.resource_name}'`,
        res.id
      );
      continue;
    }
    seenIds.add(res.id);
    seenNames.add(res.resource_name);

    for (const file of res.read_files) {
      const src = sourceMap.get(file);
      if (src === undefined || src === null) {
        push("missing-source", `Missing read file: ${file}`, file);
        continue;
      }
      const err = evaluateResourceAccessFile({
        file,
        source: src,
        resource: res,
        scopeKey: decl.scope_key,
        mode: "read",
      });
      if (err !== undefined) push("unguarded-resource-read", err, file);
    }

    for (const file of res.write_files) {
      const src = sourceMap.get(file);
      if (src === undefined || src === null) {
        push("missing-source", `Missing write file: ${file}`, file);
        continue;
      }
      const err = evaluateResourceAccessFile({
        file,
        source: src,
        resource: res,
        scopeKey: decl.scope_key,
        mode: "write",
      });
      if (err !== undefined) push("unguarded-resource-write", err, file);
    }

    if (res.erasure_files.length === 0) {
      push(
        "missing-resource-erasure",
        `Scoped ${res.kind} '${res.resource_name}' declares no erasure_files`,
        res.id
      );
    } else {
      for (const file of res.erasure_files) {
        const src = sourceMap.get(file);
        if (src === undefined || src === null) {
          push("missing-source", `Missing erasure file: ${file}`, file);
          continue;
        }
        const err = evaluateResourceAccessFile({
          file,
          source: src,
          resource: res,
          scopeKey: decl.scope_key,
          mode: "erasure",
        });
        if (err !== undefined) push("uncovered-resource-erasure", err, file);
      }
    }
  }

  for (const union of decl.outcome_unions ?? []) {
    evaluateOutcomeUnion({
      seamName: decl.name,
      union,
      sourceMap,
      findings,
    });
  }

  return findings;
};
