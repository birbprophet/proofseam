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
  type SeamAnchorLanguage,
  type SeamScopeViolation,
  sortStrings,
} from "./schema.ts";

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

export const makeGraphCtx = (input: {
  readonly files: ReadonlyMap<string, string>;
  readonly externalRoots: ReadonlySet<string>;
}): GraphContext => ({
  files: input.files,
  knownFiles: new Set(input.files.keys()),
  externalRoots: input.externalRoots,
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

export const validateTransitiveGraph = (input: {
  readonly ctx: GraphContext;
  readonly rootFile: string;
  readonly seamId: string;
  readonly explicitLang?: SeamAnchorLanguage | undefined;
}): ReadonlyArray<SeamScopeViolation> => {
  const { ctx, explicitLang, rootFile, seamId } = input;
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

const resolveSymbolAnchorRec = (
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
    return resolveSymbolAnchorRec(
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
    const sub = resolveSymbolAnchorRec(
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

export const resolveSymbolAnchor = (input: {
  readonly ctx: GraphContext;
  readonly file: string;
  readonly symbol: string;
  readonly seamId: string;
  readonly explicitLang?: SeamAnchorLanguage | undefined;
}): Result.Result<ResolvedSymbolTarget, SeamScopeViolation> =>
  resolveSymbolAnchorRec(
    input.ctx,
    input.file,
    input.symbol,
    input.seamId,
    input.explicitLang
  );

export const computeSymbolClosure = (input: {
  readonly ctx: GraphContext;
  readonly target: ResolvedSymbolTarget;
  readonly seamId: string;
}): {
  readonly digest: Sha256Digest;
  readonly files: ReadonlyArray<string>;
} => {
  const { ctx, seamId, target } = input;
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
            const sub = resolveSymbolAnchorRec(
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
            const sub = resolveSymbolAnchorRec(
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
