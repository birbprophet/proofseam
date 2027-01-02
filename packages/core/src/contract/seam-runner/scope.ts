import * as Arr from "effect/Array";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import { canonicalJson } from "../receipt.ts";
import { type Sha256Digest, sha256Digest } from "../text.ts";
import {
  parseLeanModule,
  parseRustModule,
  resolveLeanImport,
  resolveRustImport,
} from "./graph-lang.ts";
import {
  type ParsedModuleInfo,
  parseTsModule,
  resolveTsImport,
  type SymbolDeclInfo,
} from "./graph-ts.ts";
import {
  MAX_SEAM_REEXPORT_HOPS,
  type ResolvedSeamAnchor,
  SEAM_RUNNER_SCHEMA_VERSION,
  type SeamAnchorLanguage,
  type SeamDefinition,
  type SeamRunnerManifest,
  type SeamScopeEntry,
  type SeamScopeReport,
  type SeamScopeViolation,
  type SeamSelectionReason,
  sortStrings,
} from "./schema.ts";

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

export const detectAnchorLanguage = (input: {
  readonly file: string;
  readonly explicit?: SeamAnchorLanguage | undefined;
}): SeamAnchorLanguage | undefined => {
  const { explicit, file } = input;
  if (explicit !== undefined) return explicit;
  if (Str.endsWith(".lean")(file)) return "lean";
  if (Str.endsWith(".rs")(file)) return "rust";
  if (/\.(?:[cm]?[jt]sx?)$/u.test(file)) return "ts";
  return undefined;
};

interface ResolvedSymbolTarget {
  readonly file: string;
  readonly symbol: string;
  readonly decl: SymbolDeclInfo;
  readonly hopFiles: ReadonlyArray<string>;
}

interface GraphContext {
  readonly files: ReadonlyMap<string, string>;
  readonly knownFiles: ReadonlySet<string>;
  readonly externalRoots: ReadonlySet<string>;
  readonly parsed: Map<string, ParsedModuleInfo>;
  readonly parseErrors: Map<string, SeamScopeViolation>;
  readonly resolvedEdges: Map<string, Map<string, string | null>>;
}

const makeGraphCtx = (
  files: ReadonlyMap<string, string>,
  externalRoots: ReadonlySet<string>
): GraphContext => ({
  files,
  knownFiles: new Set(files.keys()),
  externalRoots,
  parsed: new Map(),
  parseErrors: new Map(),
  resolvedEdges: new Map(),
});

const parseFile = (
  ctx: GraphContext,
  file: string,
  explicitLang?: SeamAnchorLanguage
): Result.Result<ParsedModuleInfo, SeamScopeViolation> => {
  const cached = ctx.parsed.get(file);
  if (cached !== undefined) return Result.succeed(cached);
  const prevErr = ctx.parseErrors.get(file);
  if (prevErr !== undefined) return Result.fail(prevErr);
  const src = ctx.files.get(file);
  if (src === undefined) {
    const v: SeamScopeViolation = {
      code: "missing-source-file",
      seamId: null,
      file,
      symbol: null,
      message: `Missing source file in graph: ${file}`,
    };
    ctx.parseErrors.set(file, v);
    return Result.fail(v);
  }
  const lang = detectAnchorLanguage({ file, explicit: explicitLang });
  if (lang === undefined) {
    const v: SeamScopeViolation = {
      code: "unparseable-source",
      seamId: null,
      file,
      symbol: null,
      message: `Unsupported source language for ${file}`,
    };
    ctx.parseErrors.set(file, v);
    return Result.fail(v);
  }
  let res: ReturnType<typeof parseTsModule>;
  if (lang === "ts") res = parseTsModule({ file, source: src });
  else if (lang === "lean") res = parseLeanModule({ file, source: src });
  else res = parseRustModule({ file, source: src });
  if (Result.isFailure(res)) {
    const v: SeamScopeViolation = {
      code: res.failure.code,
      seamId: null,
      file,
      symbol: null,
      message: res.failure.message,
    };
    ctx.parseErrors.set(file, v);
    return Result.fail(v);
  }
  ctx.parsed.set(file, res.success);
  return Result.succeed(res.success);
};

const resolveImportSpec = (
  ctx: GraphContext,
  mod: ParsedModuleInfo,
  specifier: string
): Result.Result<string | null, SeamScopeViolation> => {
  const existing = ctx.resolvedEdges.get(mod.file)?.get(specifier);
  if (existing !== undefined) return Result.succeed(existing);
  let r: Result.Result<string | null, string>;
  if (mod.language === "ts") {
    r = resolveTsImport({
      fromFile: mod.file,
      specifier,
      knownFiles: ctx.knownFiles,
    });
  } else if (mod.language === "lean") {
    r = resolveLeanImport({
      fromFile: mod.file,
      moduleName: specifier,
      knownFiles: ctx.knownFiles,
      externalRoots: ctx.externalRoots,
    });
  } else {
    r = resolveRustImport({
      fromFile: mod.file,
      specifier,
      knownFiles: ctx.knownFiles,
      externalRoots: ctx.externalRoots,
    });
  }
  if (Result.isFailure(r)) {
    return Result.fail({
      code: "unresolved-import",
      seamId: null,
      file: mod.file,
      symbol: null,
      message: r.failure,
    });
  }
  let map = ctx.resolvedEdges.get(mod.file);
  if (map === undefined) {
    map = new Map<string, string | null>();
    ctx.resolvedEdges.set(mod.file, map);
  }
  map.set(specifier, r.success);
  return Result.succeed(r.success);
};

const validateTransitiveGraph = (
  ctx: GraphContext,
  rootFile: string,
  seamId: string,
  explicitLang?: SeamAnchorLanguage
): ReadonlyArray<SeamScopeViolation> => {
  const violations: Array<SeamScopeViolation> = [];
  const seen = new Set<string>();
  const queue: Array<readonly [string, SeamAnchorLanguage | undefined]> = [
    [rootFile, explicitLang],
  ];
  while (queue.length > 0) {
    const next = queue.pop();
    if (next === undefined) break;
    const [file, lang] = next;
    if (seen.has(file)) continue;
    seen.add(file);
    const modRes = parseFile(ctx, file, lang);
    if (Result.isFailure(modRes)) {
      violations.push({ ...modRes.failure, seamId });
      continue;
    }
    const mod = modRes.success;
    for (const spec of mod.imports) {
      const target = resolveImportSpec(ctx, mod, spec);
      if (Result.isFailure(target)) {
        violations.push({ ...target.failure, seamId });
        continue;
      }
      if (target.success !== null && !seen.has(target.success)) {
        queue.push([target.success, undefined]);
      }
    }
  }
  return violations;
};

const resolveSymbolAnchor = (
  ctx: GraphContext,
  file: string,
  symbol: string,
  seamId: string,
  explicitLang?: SeamAnchorLanguage,
  visited: ReadonlySet<string> = new Set(),
  hops: ReadonlyArray<string> = []
): Result.Result<ResolvedSymbolTarget, SeamScopeViolation> => {
  const visitKey = `${file}#${symbol}`;
  if (visited.has(visitKey) || hops.length > MAX_SEAM_REEXPORT_HOPS) {
    return Result.fail({
      code: "reexport-cycle",
      seamId,
      file,
      symbol,
      message: `Re-export cycle while resolving ${symbol} from ${file}`,
    });
  }
  const modRes = parseFile(ctx, file, explicitLang);
  if (Result.isFailure(modRes))
    return Result.fail({ ...modRes.failure, seamId, symbol });
  const mod = modRes.success;
  const nextVisited = new Set(visited);
  nextVisited.add(visitKey);
  const nextHops = [...hops, file];
  const exported = mod.exports.get(symbol);
  if (exported !== undefined) {
    return Result.succeed({
      file,
      symbol: exported.localName,
      decl: exported,
      hopFiles: nextHops,
    });
  }
  const reexp = mod.reexports.get(symbol);
  if (reexp !== undefined) {
    const targetRes = resolveImportSpec(ctx, mod, reexp.specifier);
    if (Result.isFailure(targetRes))
      return Result.fail({ ...targetRes.failure, seamId, symbol });
    if (targetRes.success === null) {
      return Result.fail({
        code: "unresolved-symbol-anchor",
        seamId,
        file,
        symbol,
        message: `Symbol ${symbol} re-exports external package ${reexp.specifier} in ${file}`,
      });
    }
    return resolveSymbolAnchor(
      ctx,
      targetRes.success,
      reexp.importedName,
      seamId,
      undefined,
      nextVisited,
      nextHops
    );
  }
  const starMatches: Array<ResolvedSymbolTarget> = [];
  for (const spec of mod.starReexports) {
    const targetRes = resolveImportSpec(ctx, mod, spec);
    if (Result.isFailure(targetRes))
      return Result.fail({ ...targetRes.failure, seamId, symbol });
    if (targetRes.success === null) continue;
    const sub = resolveSymbolAnchor(
      ctx,
      targetRes.success,
      symbol,
      seamId,
      undefined,
      nextVisited,
      nextHops
    );
    if (Result.isSuccess(sub)) {
      const already = Arr.some(
        starMatches,
        (m) => m.file === sub.success.file && m.symbol === sub.success.symbol
      );
      if (!already) starMatches.push(sub.success);
    } else if (sub.failure.code === "reexport-cycle") {
      return Result.fail(sub.failure);
    }
  }
  if (starMatches.length === 1 && starMatches[0] !== undefined)
    return Result.succeed(starMatches[0]);
  if (starMatches.length > 1) {
    return Result.fail({
      code: "ambiguous-symbol-anchor",
      seamId,
      file,
      symbol,
      message: `Ambiguous symbol ${symbol} in ${file}: defined in ${Arr.join(
        Arr.map(starMatches, (m) => m.file),
        ", "
      )}`,
    });
  }
  if (hops.length === 0) {
    const localOnly = mod.localDecls.get(symbol);
    if (localOnly !== undefined) {
      return Result.succeed({
        file,
        symbol: localOnly.localName,
        decl: localOnly,
        hopFiles: nextHops,
      });
    }
  }
  return Result.fail({
    code: "unresolved-symbol-anchor",
    seamId,
    file,
    symbol,
    message: `Symbol ${symbol} not found in ${file}`,
  });
};

const computeSymbolClosure = (
  ctx: GraphContext,
  target: ResolvedSymbolTarget,
  seamId: string
): {
  readonly digest: Sha256Digest;
  readonly files: ReadonlyArray<string>;
} => {
  const visitedFiles = new Set<string>([target.file]);
  const visitedNodes = new Set<string>();
  const digestNode = (
    file: string,
    symbol: string,
    decl: SymbolDeclInfo
  ): Sha256Digest => {
    const nodeKey = `${file}#${symbol}`;
    if (visitedNodes.has(nodeKey)) return sha256Digest(`cycle:${symbol}`);
    visitedNodes.add(nodeKey);
    visitedFiles.add(file);
    const mod = ctx.parsed.get(file);
    if (mod === undefined) return decl.astDigest;
    const depDigests: Array<readonly [string, Sha256Digest]> = [];
    for (const seSpec of mod.sideEffectImports) {
      const seTarget = resolveImportSpec(ctx, mod, seSpec);
      if (Result.isSuccess(seTarget) && seTarget.success !== null) {
        visitedFiles.add(seTarget.success);
        const content = ctx.files.get(seTarget.success) ?? "";
        depDigests.push([`side-effect:${seSpec}`, sha256Digest(content)]);
      }
    }
    for (const ref of decl.referencedIdents) {
      const localDep = mod.localDecls.get(ref);
      if (localDep !== undefined && localDep.localName !== symbol) {
        depDigests.push([
          `local:${localDep.localName}`,
          digestNode(file, localDep.localName, localDep),
        ]);
        continue;
      }
      const impRef = mod.symbolImports.get(ref);
      if (impRef !== undefined) {
        const impFileRes = resolveImportSpec(ctx, mod, impRef.specifier);
        if (Result.isSuccess(impFileRes)) {
          if (impFileRes.success === null) {
            depDigests.push([
              `ext:${impRef.specifier}#${impRef.importedName}`,
              sha256Digest(`ext:${impRef.specifier}#${impRef.importedName}`),
            ]);
          } else if (impRef.importedName === "*") {
            visitedFiles.add(impFileRes.success);
            const raw = ctx.files.get(impFileRes.success) ?? "";
            depDigests.push([`ns:${ref}`, sha256Digest(raw)]);
          } else {
            const sub = resolveSymbolAnchor(
              ctx,
              impFileRes.success,
              impRef.importedName,
              seamId
            );
            if (Result.isSuccess(sub)) {
              depDigests.push([
                `imp:${impRef.importedName}`,
                digestNode(
                  sub.success.file,
                  sub.success.symbol,
                  sub.success.decl
                ),
              ]);
            }
          }
        }
        continue;
      }
      if (mod.language === "lean") {
        for (const impSpec of mod.imports) {
          const impFileRes = resolveImportSpec(ctx, mod, impSpec);
          if (Result.isSuccess(impFileRes) && impFileRes.success !== null) {
            const sub = resolveSymbolAnchor(
              ctx,
              impFileRes.success,
              ref,
              seamId
            );
            if (Result.isSuccess(sub)) {
              depDigests.push([
                `lean:${sub.success.symbol}`,
                digestNode(
                  sub.success.file,
                  sub.success.symbol,
                  sub.success.decl
                ),
              ]);
              break;
            }
          }
        }
      }
    }
    visitedNodes.delete(nodeKey);
    return sha256Digest(
      canonicalJson([
        "proofseam:symbol-closure/1",
        symbol,
        decl.astDigest,
        mod.moduleInitDigest,
        depDigests,
      ])
    );
  };
  const digest = digestNode(target.file, target.symbol, target.decl);
  return { digest, files: sortStrings(visitedFiles) };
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
  const headCtx = makeGraphCtx(headFiles, extRoots);
  const baseCtx =
    baseFiles === undefined ? undefined : makeGraphCtx(baseFiles, extRoots);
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
      const graphViolations = validateTransitiveGraph(
        headCtx,
        anchor.file,
        seam.id,
        anchor.language
      );
      violations.push(...graphViolations);
      if (graphViolations.length > 0) continue;
      const targetRes = resolveSymbolAnchor(
        headCtx,
        anchor.file,
        anchor.symbol,
        seam.id,
        anchor.language
      );
      if (Result.isFailure(targetRes)) {
        violations.push(targetRes.failure);
        continue;
      }
      const target = targetRes.success;
      const closure = computeSymbolClosure(headCtx, target, seam.id);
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
        const baseTarget = resolveSymbolAnchor(
          baseCtx,
          anchorSpec.file,
          anchorSpec.symbol,
          seam.id,
          anchorSpec.language
        );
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
        const baseGraphErrs = validateTransitiveGraph(
          baseCtx,
          anchorSpec.file,
          seam.id,
          anchorSpec.language
        );
        const baseClosure =
          baseGraphErrs.length === 0
            ? computeSymbolClosure(baseCtx, baseTarget.success, seam.id)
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
