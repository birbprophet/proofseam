import * as Arr from "effect/Array";
import * as Result from "effect/Result";

import { canonicalJson } from "../receipt.ts";
import { sha256Digest } from "../text.ts";
import {
  type ResolvedSeamAnchor,
  SEAM_RUNNER_SCHEMA_VERSION,
  type SeamDefinition,
  type SeamRunnerManifest,
  type SeamScopeEntry,
  type SeamScopeReport,
  type SeamScopeViolation,
  type SeamSelectionReason,
  sortStrings,
} from "./schema.ts";
import {
  computeSymbolClosure,
  makeGraphCtx,
  resolveSymbolAnchor,
  validateTransitiveGraph,
} from "./scope-graph.ts";

export { detectAnchorLanguage } from "./scope-graph.ts";

export interface SeamDagOrder {
  readonly order: ReadonlyArray<string>;
  readonly byId: ReadonlyMap<string, SeamDefinition>;
}

export const validateSeamDag = (
  seams: ReadonlyArray<SeamDefinition>
): Result.Result<SeamDagOrder, ReadonlyArray<SeamScopeViolation>> => {
  const violations: Array<SeamScopeViolation> = [];
  const byId = new Map<string, SeamDefinition>();
  const artifactOwners = new Map<string, string>();
  for (const seam of seams) {
    if (byId.has(seam.id)) {
      violations.push({
        code: "duplicate-seam-id",
        seamId: seam.id,
        file: null,
        symbol: null,
        message: `Duplicate seam id: ${seam.id}`,
      });
    } else {
      byId.set(seam.id, seam);
    }
    for (const art of seam.artifacts ?? []) {
      const prev = artifactOwners.get(art.relPath);
      if (prev !== undefined && prev !== seam.id) {
        violations.push({
          code: "overlapping-artifact-output",
          seamId: seam.id,
          file: art.relPath,
          symbol: null,
          message: `Artifact ${art.relPath} is declared by both ${prev} and ${seam.id}`,
        });
      } else {
        artifactOwners.set(art.relPath, seam.id);
      }
    }
  }
  for (const seam of seams) {
    for (const dep of seam.dependsOn ?? []) {
      if (!byId.has(dep)) {
        violations.push({
          code: "missing-seam-dep",
          seamId: seam.id,
          file: null,
          symbol: null,
          message: `Seam ${seam.id} depends on unknown seam ${dep}`,
        });
      }
    }
  }
  const state = new Map<string, number>();
  const order: Array<string> = [];
  const visit = (id: string, stack: Array<string>): void => {
    const st = state.get(id) ?? 0;
    if (st === 2) return;
    if (st === 1) {
      const idx = stack.indexOf(id);
      const cyc = [...stack.slice(idx < 0 ? 0 : idx), id];
      violations.push({
        code: "seam-dep-cycle",
        seamId: id,
        file: null,
        symbol: null,
        message: `Seam dependency cycle: ${Arr.join(cyc, " -> ")}`,
      });
      return;
    }
    state.set(id, 1);
    stack.push(id);
    const seam = byId.get(id);
    for (const dep of sortStrings(seam?.dependsOn ?? [])) {
      if (byId.has(dep)) visit(dep, stack);
    }
    stack.pop();
    state.set(id, 2);
    order.push(id);
  };
  for (const id of sortStrings(byId.keys())) visit(id, []);
  return violations.length === 0
    ? Result.succeed({ order, byId })
    : Result.fail(violations);
};

export interface ScopeChangedSeamsInput {
  readonly manifest: SeamRunnerManifest;
  readonly headFiles: ReadonlyMap<string, string>;
  readonly baseFiles?: ReadonlyMap<string, string> | undefined;
  readonly changedFiles?: ReadonlyArray<string> | undefined;
  readonly fullRun?: boolean | undefined;
  readonly externalRoots?: ReadonlyArray<string> | undefined;
}

const deriveChangedFiles = (
  baseFiles: ReadonlyMap<string, string>,
  headFiles: ReadonlyMap<string, string>
): ReadonlyArray<string> => {
  const all = sortStrings([...baseFiles.keys(), ...headFiles.keys()]);
  return Arr.filter(all, (f) => baseFiles.get(f) !== headFiles.get(f));
};

export const scopeChangedSeams = (
  input: ScopeChangedSeamsInput
): SeamScopeReport => {
  const { baseFiles, headFiles, manifest } = input;
  const fullRun = input.fullRun === true;
  const changed = sortStrings(
    input.changedFiles ??
      (baseFiles !== undefined ? deriveChangedFiles(baseFiles, headFiles) : [])
  );
  const changedSet = new Set(changed);
  const extRoots = new Set(input.externalRoots ?? []);
  const violations: Array<SeamScopeViolation> = [];
  const dagRes = validateSeamDag(manifest.seams);
  if (Result.isFailure(dagRes)) violations.push(...dagRes.failure);
  const headCtx = makeGraphCtx({ files: headFiles, externalRoots: extRoots });
  const baseCtx =
    baseFiles === undefined
      ? undefined
      : makeGraphCtx({ files: baseFiles, externalRoots: extRoots });
  const globalHits = Arr.filter(manifest.globalInvalidators ?? [], (f) =>
    changedSet.has(f)
  );
  interface AnchorInfo {
    readonly resolved: ResolvedSeamAnchor;
    readonly closureFiles: ReadonlyArray<string>;
    readonly hopFiles: ReadonlyArray<string>;
    readonly anchorSpec: SeamDefinition["anchors"][number];
  }
  const perSeamAnchors = new Map<string, ReadonlyArray<AnchorInfo>>();
  const perSeamReasons = new Map<string, Array<SeamSelectionReason>>();
  for (const seam of manifest.seams) {
    const anchorsOut: Array<AnchorInfo> = [];
    const reasons: Array<SeamSelectionReason> = [];
    for (const anchor of seam.anchors) {
      const graphViolations = validateTransitiveGraph({
        ctx: headCtx,
        rootFile: anchor.file,
        seamId: seam.id,
        explicitLang: anchor.language,
      });
      violations.push(...graphViolations);
      if (graphViolations.length > 0) continue;
      const targetRes = resolveSymbolAnchor({
        ctx: headCtx,
        file: anchor.file,
        symbol: anchor.symbol,
        seamId: seam.id,
        explicitLang: anchor.language,
      });
      if (Result.isFailure(targetRes)) {
        violations.push(targetRes.failure);
        continue;
      }
      const target = targetRes.success;
      const closure = computeSymbolClosure({
        ctx: headCtx,
        target,
        seamId: seam.id,
      });
      anchorsOut.push({
        resolved: {
          declaredFile: anchor.file,
          resolvedFile: target.file,
          symbol: anchor.symbol,
          moved: anchor.file !== target.file,
          symbolDigest: closure.digest,
        },
        closureFiles: closure.files,
        hopFiles: target.hopFiles,
        anchorSpec: anchor,
      });
    }
    perSeamAnchors.set(seam.id, anchorsOut);
    perSeamReasons.set(seam.id, reasons);
  }
  if (violations.length > 0) {
    const entries: ReadonlyArray<SeamScopeEntry> = Arr.map(
      manifest.seams,
      (s) => ({
        seamId: s.id,
        selected: false,
        resolvedAnchors: Arr.map(
          perSeamAnchors.get(s.id) ?? [],
          (a) => a.resolved
        ),
        transitiveFiles: sortStrings([
          ...Arr.flatMap(perSeamAnchors.get(s.id) ?? [], (a) => a.closureFiles),
          ...(s.extraFiles ?? []),
          ...(s.cache?.extraInputs ?? []),
          ...(manifest.globalInvalidators ?? []),
        ]),
        reasons: [],
      })
    );
    const body = {
      schemaVersion: SEAM_RUNNER_SCHEMA_VERSION,
      ok: false,
      fullRun,
      changedFiles: changed,
      selectedSeams: [] as ReadonlyArray<string>,
      skippedSeams: [] as ReadonlyArray<string>,
      entries,
      violations,
    };
    return {
      ...body,
      scopeDigest: sha256Digest(
        canonicalJson(["proofseam:seam-scope/1", body])
      ),
    };
  }
  const selectedSet = new Set<string>();
  for (const seam of manifest.seams) {
    const reasons = perSeamReasons.get(seam.id) ?? [];
    if (fullRun) {
      selectedSet.add(seam.id);
      reasons.push({ kind: "full-run", detail: "full run requested" });
      continue;
    }
    for (const g of globalHits) {
      selectedSet.add(seam.id);
      reasons.push({
        kind: "global-invalidator",
        detail: `global invalidator changed: ${g}`,
        file: g,
      });
    }
    const extraTracked = sortStrings([
      ...(seam.extraFiles ?? []),
      ...(seam.cache?.extraInputs ?? []),
    ]);
    for (const extra of extraTracked) {
      if (changedSet.has(extra)) {
        selectedSet.add(seam.id);
        reasons.push({
          kind: "changed-extra-file",
          detail: `extra tracked file changed: ${extra}`,
          file: extra,
        });
      }
    }
    for (const info of perSeamAnchors.get(seam.id) ?? []) {
      const { anchorSpec, closureFiles, hopFiles, resolved } = info;
      if (baseCtx !== undefined) {
        const baseTarget = resolveSymbolAnchor({
          ctx: baseCtx,
          file: anchorSpec.file,
          symbol: anchorSpec.symbol,
          seamId: seam.id,
          explicitLang: anchorSpec.language,
        });
        if (Result.isFailure(baseTarget)) {
          selectedSet.add(seam.id);
          reasons.push({
            kind: resolved.moved ? "moved-symbol" : "changed-symbol",
            detail: `symbol ${anchorSpec.symbol} newly added or relocated in ${resolved.resolvedFile}`,
            file: resolved.resolvedFile,
            symbol: anchorSpec.symbol,
          });
          continue;
        }
        const baseGraphErrs = validateTransitiveGraph({
          ctx: baseCtx,
          rootFile: anchorSpec.file,
          seamId: seam.id,
          explicitLang: anchorSpec.language,
        });
        const baseClosure =
          baseGraphErrs.length === 0
            ? computeSymbolClosure({
                ctx: baseCtx,
                target: baseTarget.success,
                seamId: seam.id,
              })
            : undefined;
        if (
          baseClosure === undefined ||
          baseClosure.digest !== resolved.symbolDigest
        ) {
          selectedSet.add(seam.id);
          reasons.push({
            kind: resolved.moved ? "moved-symbol" : "changed-symbol",
            detail: `symbol closure changed for ${anchorSpec.symbol} at ${resolved.resolvedFile}`,
            file: resolved.resolvedFile,
            symbol: anchorSpec.symbol,
          });
        }
      } else {
        const touchedClosure = Arr.filter(closureFiles, (f) =>
          changedSet.has(f)
        );
        const touchedHops = Arr.filter(hopFiles, (f) => changedSet.has(f));
        if (changedSet.has(resolved.resolvedFile)) {
          selectedSet.add(seam.id);
          reasons.push({
            kind: resolved.moved ? "moved-symbol" : "changed-symbol",
            detail: `defining file changed for ${anchorSpec.symbol}: ${resolved.resolvedFile}`,
            file: resolved.resolvedFile,
            symbol: anchorSpec.symbol,
          });
        } else if (touchedClosure.length > 0 || touchedHops.length > 0) {
          const hitFile =
            touchedClosure[0] ?? touchedHops[0] ?? resolved.resolvedFile;
          selectedSet.add(seam.id);
          reasons.push({
            kind: "changed-import",
            detail: `transitive dependency changed: ${hitFile}`,
            file: hitFile,
            symbol: anchorSpec.symbol,
          });
        }
      }
    }
  }
  for (let changedFix = true; changedFix;) {
    changedFix = false;
    for (const seam of manifest.seams) {
      if (selectedSet.has(seam.id)) continue;
      for (const dep of seam.dependsOn ?? []) {
        if (selectedSet.has(dep)) {
          selectedSet.add(seam.id);
          perSeamReasons.get(seam.id)?.push({
            kind: "upstream-seam",
            detail: `upstream seam selected: ${dep}`,
          });
          changedFix = true;
          break;
        }
      }
    }
  }
  const orderedIds = Result.isSuccess(dagRes)
    ? dagRes.success.order
    : sortStrings(Arr.map(manifest.seams, (s) => s.id));
  const selectedSeams = Arr.filter(orderedIds, (id) => selectedSet.has(id));
  const skippedSeams = Arr.filter(orderedIds, (id) => !selectedSet.has(id));
  const entries: ReadonlyArray<SeamScopeEntry> = Arr.map(orderedIds, (id) => {
    const anchors = perSeamAnchors.get(id) ?? [];
    const seam = manifest.seams.find((s) => s.id === id);
    const trans = sortStrings([
      ...Arr.flatMap(anchors, (a) => a.closureFiles),
      ...(seam?.extraFiles ?? []),
      ...(seam?.cache?.extraInputs ?? []),
      ...(manifest.globalInvalidators ?? []),
    ]);
    return {
      seamId: id,
      selected: selectedSet.has(id),
      resolvedAnchors: Arr.map(anchors, (a) => a.resolved),
      transitiveFiles: trans,
      reasons: perSeamReasons.get(id) ?? [],
    };
  });
  const body = {
    schemaVersion: SEAM_RUNNER_SCHEMA_VERSION,
    ok: true,
    fullRun,
    changedFiles: changed,
    selectedSeams,
    skippedSeams,
    entries,
    violations: [] as ReadonlyArray<SeamScopeViolation>,
  };
  return {
    ...body,
    scopeDigest: sha256Digest(canonicalJson(["proofseam:seam-scope/1", body])),
  };
};
