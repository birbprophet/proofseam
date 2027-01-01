import * as Arr from "effect/Array";
import * as Str from "effect/String";

import { canonicalJson } from "./receipt.ts";
import {
  JS_TS_COLLAPSE_STEMS,
  JS_TS_FILE_EXT_RE,
  type ProductionEntrypointRecord,
  type RealEntrypointFinding,
  realEntrypointSchemaOps,
  RUST_FILE_EXT_RE,
  type SeamEntrypointContract,
  type SeamExecutionTrace,
} from "./real-entrypoint-audit-schema.ts";
import { kit } from "./text.ts";

const addTargetQualifiers = (i: {
  readonly contract: SeamEntrypointContract;
  readonly rustCollapseStems: ReadonlySet<string>;
  readonly add: (segs: ReadonlyArray<string>) => void;
}): void => {
  const { contract, rustCollapseStems, add } = i;
  const rawParts = Str.split("/")(contract.modulePath);
  const lastRawPart = rawParts[rawParts.length - 1] ?? "";
  const isRustModule =
    contract.target === "rust" || RUST_FILE_EXT_RE.test(lastRawPart);
  const isJsTsModule =
    !isRustModule &&
    (contract.target === "ts" || JS_TS_FILE_EXT_RE.test(lastRawPart));
  let collapseStems: ReadonlySet<string> | undefined = undefined;
  if (isRustModule) collapseStems = rustCollapseStems;
  else if (isJsTsModule) collapseStems = JS_TS_COLLAPSE_STEMS;
  const noExtParts = Arr.map(rawParts, (seg, idx) =>
    idx === rawParts.length - 1
      ? realEntrypointSchemaOps.stripCodeExt(seg)
      : seg
  );
  const srcIdx = noExtParts.lastIndexOf("src");
  const crateOrPkg = srcIdx > 0 ? noExtParts[srcIdx - 1] : undefined;
  const afterSrc = srcIdx >= 0 ? noExtParts.slice(srcIdx + 1) : noExtParts;
  const subMods: Array<string> = [...afterSrc];
  if (
    collapseStems !== undefined &&
    subMods.length > 0 &&
    collapseStems.has(subMods[subMods.length - 1] ?? "")
  )
    subMods.pop();
  const lastPart = noExtParts[noExtParts.length - 1];
  const fileStem =
    lastPart !== undefined &&
    (collapseStems === undefined || !collapseStems.has(lastPart))
      ? lastPart
      : undefined;

  const artParts = Str.split("/")(contract.artifactPath);
  const artLast = artParts[artParts.length - 1];
  const artStem =
    artLast !== undefined
      ? realEntrypointSchemaOps.stripCodeExt(artLast)
      : undefined;

  if (contract.target === "rust") {
    if (crateOrPkg !== undefined)
      add(
        Arr.map([crateOrPkg, ...subMods], (s) =>
          realEntrypointSchemaOps.normalizeSeg(s, "rust")
        )
      );
    else if (subMods.length > 0)
      add(
        Arr.map(subMods, (s) => realEntrypointSchemaOps.normalizeSeg(s, "rust"))
      );
  } else if (contract.target === "wasm") {
    if (crateOrPkg !== undefined) {
      add(
        Arr.map([crateOrPkg, ...subMods], (s) =>
          realEntrypointSchemaOps.normalizeSeg(s, "wasm")
        )
      );
      add([realEntrypointSchemaOps.normalizeSeg(crateOrPkg, "wasm")]);
    } else if (subMods.length > 0) {
      add(
        Arr.map(subMods, (s) => realEntrypointSchemaOps.normalizeSeg(s, "wasm"))
      );
    }
    if (artStem !== undefined && artStem !== "")
      add([realEntrypointSchemaOps.normalizeSeg(artStem, "wasm")]);
  } else if (contract.target === "ffi") {
    if (crateOrPkg !== undefined) {
      add(
        Arr.map([crateOrPkg, ...subMods], (s) =>
          realEntrypointSchemaOps.normalizeSeg(s, "ffi")
        )
      );
      add([realEntrypointSchemaOps.normalizeSeg(crateOrPkg, "ffi")]);
    }
    if (artStem !== undefined && artStem !== "") {
      add([realEntrypointSchemaOps.normalizeSeg(artStem, "ffi")]);
      if (Str.startsWith("lib")(artStem) && artStem.length > 3)
        add([
          realEntrypointSchemaOps.normalizeSeg(Str.slice(3)(artStem), "ffi"),
        ]);
    }
  } else {
    if (crateOrPkg !== undefined && subMods.length > 0)
      add([crateOrPkg, ...subMods]);
    if (subMods.length > 0) add(subMods);
    if (fileStem !== undefined) add([fileStem]);
  }
};

const indexSeams = (
  seams: ReadonlyArray<SeamEntrypointContract>,
  findings: Array<RealEntrypointFinding>
): Map<string, SeamEntrypointContract> => {
  const seamsByKey = new Map<string, SeamEntrypointContract>();
  const sortedSeams = kit.sortBy(seams, (s) =>
    canonicalJson([
      s.seam,
      s.target,
      s.symbol,
      s.modulePath,
      s.artifactPath,
      s.expectedArtifactDigest,
      s.minVectors ?? null,
    ])
  );
  for (const s of sortedSeams) {
    const sName = Str.trim(s.seam) === "" ? "<seam>" : s.seam;
    const sym = Str.trim(s.symbol) === "" ? "<symbol>" : s.symbol;
    const art = Str.trim(s.artifactPath) === "" ? "<artifact>" : s.artifactPath;
    if (
      Str.trim(s.seam) === "" ||
      Str.trim(s.symbol) === "" ||
      !realEntrypointSchemaOps.isNormalizedPath(s.modulePath) ||
      !realEntrypointSchemaOps.isNormalizedPath(s.artifactPath)
    ) {
      findings.push({
        seam: sName,
        target: s.target,
        symbol: sym,
        artifactPath: art,
        actualCallee: null,
        code: "malformed-declaration",
        message: `Malformed seam declaration for ${sName}/${sym}`,
      });
      continue;
    }
    const key = realEntrypointSchemaOps.seamKey(s.seam, s.target, s.symbol);
    if (seamsByKey.has(key)) {
      findings.push({
        seam: s.seam,
        target: s.target,
        symbol: s.symbol,
        artifactPath: s.artifactPath,
        actualCallee: null,
        code: "duplicate-declaration",
        message: `Duplicate seam contract declaration for (${s.seam}, ${s.target}, ${s.symbol})`,
      });
      continue;
    }
    seamsByKey.set(key, s);
  }
  return seamsByKey;
};

const indexTraces = (i: {
  readonly traces: ReadonlyArray<SeamExecutionTrace>;
  readonly seamsByKey: ReadonlyMap<string, SeamEntrypointContract>;
  readonly detectStubMarker: (text: string) => string | undefined;
  readonly findings: Array<RealEntrypointFinding>;
}): Map<string, Array<SeamExecutionTrace>> => {
  const { traces, seamsByKey, detectStubMarker, findings } = i;
  const tracesBySeamKey = new Map<string, Array<SeamExecutionTrace>>();
  const sortedTraces = kit.sortBy(traces, (t) =>
    canonicalJson([
      t.seam,
      t.target,
      t.symbol,
      t.artifactPath,
      t.artifactDigest,
      t.actualCallee,
      t.actualModulePath ?? null,
      t.calleeChain === undefined ? null : [...t.calleeChain],
      t.status,
      t.executedVectors,
      t.errorMarker ?? null,
      t.shadowedByLocalHelper ?? null,
    ])
  );
  for (const t of sortedTraces) {
    const k = realEntrypointSchemaOps.seamKey(t.seam, t.target, t.symbol);
    if (!seamsByKey.has(k)) {
      const calleeMarker =
        t.actualCallee === null ? undefined : detectStubMarker(t.actualCallee);
      findings.push({
        seam: Str.trim(t.seam) === "" ? "<trace>" : t.seam,
        target: t.target,
        symbol: Str.trim(t.symbol) === "" ? "<symbol>" : t.symbol,
        artifactPath:
          Str.trim(t.artifactPath) === "" ? "<artifact>" : t.artifactPath,
        actualCallee: t.actualCallee,
        code:
          t.status === "stubbed" || calleeMarker !== undefined
            ? "stubbed-callee"
            : "undeclared-seam-trace",
        message: `Execution trace references undeclared seam (${t.seam}, ${t.target}, ${t.symbol})`,
      });
      continue;
    }
    const list = tracesBySeamKey.get(k) ?? [];
    list.push(t);
    tracesBySeamKey.set(k, list);
  }
  return tracesBySeamKey;
};

const checkSeamContractAndInventory = (i: {
  readonly contract: SeamEntrypointContract;
  readonly inventoryByExact: ReadonlyMap<string, ProductionEntrypointRecord>;
  readonly inventoryByTargetSymbol: ReadonlyMap<
    string,
    ReadonlyArray<ProductionEntrypointRecord>
  >;
  readonly matchedInventoryKeys: Set<string>;
  readonly detectStubMarker: (text: string) => string | undefined;
  readonly checkInventoryStubAndAlias: (
    seamName: string,
    record: ProductionEntrypointRecord,
    findings: Array<RealEntrypointFinding>
  ) => void;
  readonly findings: Array<RealEntrypointFinding>;
}): ProductionEntrypointRecord | undefined => {
  const {
    contract,
    inventoryByExact,
    inventoryByTargetSymbol,
    matchedInventoryKeys,
    detectStubMarker,
    checkInventoryStubAndAlias,
    findings,
  } = i;
  const seamStubMarker =
    detectStubMarker(contract.symbol) ??
    detectStubMarker(contract.modulePath) ??
    detectStubMarker(contract.artifactPath);
  if (seamStubMarker !== undefined)
    findings.push({
      seam: contract.seam,
      target: contract.target,
      symbol: contract.symbol,
      artifactPath: contract.artifactPath,
      actualCallee: contract.symbol,
      code: "stubbed-callee",
      message: `Declared seam ${contract.seam} binds to stub/placeholder marker "${seamStubMarker}"`,
    });

  if (
    realEntrypointSchemaOps.isTestOnlyPath(contract.artifactPath) ||
    realEntrypointSchemaOps.isTestOnlyPath(contract.modulePath)
  )
    findings.push({
      seam: contract.seam,
      target: contract.target,
      symbol: contract.symbol,
      artifactPath: contract.artifactPath,
      actualCallee: contract.modulePath,
      code: "synthetic-implementation",
      message: `Declared seam ${contract.seam} points to a synthetic/test-only path`,
    });

  if (!realEntrypointSchemaOps.isValidDigest(contract.expectedArtifactDigest))
    findings.push({
      seam: contract.seam,
      target: contract.target,
      symbol: contract.symbol,
      artifactPath: contract.artifactPath,
      actualCallee: null,
      code: "missing-artifact-digest",
      message: `Declared seam ${contract.seam} is missing a valid sha256 expectedArtifactDigest`,
    });

  const exactInv = inventoryByExact.get(
    realEntrypointSchemaOps.inventoryKey(
      contract.target,
      contract.symbol,
      contract.artifactPath
    )
  );
  const fallbackInv =
    exactInv ??
    inventoryByTargetSymbol.get(
      canonicalJson([contract.target, contract.symbol])
    )?.[0];

  if (fallbackInv === undefined) {
    findings.push({
      seam: contract.seam,
      target: contract.target,
      symbol: contract.symbol,
      artifactPath: contract.artifactPath,
      actualCallee: null,
      code: "missing-entrypoint",
      message: `Declared production entrypoint ${contract.symbol} (${contract.target}) is absent from production inventory`,
    });
  } else {
    matchedInventoryKeys.add(
      realEntrypointSchemaOps.inventoryKey(
        fallbackInv.target,
        fallbackInv.symbol,
        fallbackInv.artifactPath
      )
    );
    checkInventoryStubAndAlias(contract.seam, fallbackInv, findings);
    if (fallbackInv.artifactPath !== contract.artifactPath)
      findings.push({
        seam: contract.seam,
        target: contract.target,
        symbol: contract.symbol,
        artifactPath: fallbackInv.artifactPath,
        actualCallee: fallbackInv.symbol,
        code: "artifact-path-mismatch",
        message: `Inventory artifactPath ${canonicalJson(fallbackInv.artifactPath)} does not match declared ${canonicalJson(contract.artifactPath)}`,
      });
    if (fallbackInv.modulePath !== contract.modulePath)
      findings.push({
        seam: contract.seam,
        target: contract.target,
        symbol: contract.symbol,
        artifactPath: fallbackInv.artifactPath,
        actualCallee: fallbackInv.modulePath,
        code: "module-path-mismatch",
        message: `Inventory modulePath ${canonicalJson(fallbackInv.modulePath)} does not match declared ${canonicalJson(contract.modulePath)}`,
      });
    if (!realEntrypointSchemaOps.isValidDigest(fallbackInv.artifactDigest))
      findings.push({
        seam: contract.seam,
        target: contract.target,
        symbol: contract.symbol,
        artifactPath: fallbackInv.artifactPath,
        actualCallee: fallbackInv.symbol,
        code: "missing-artifact-digest",
        message: `Production inventory entry ${contract.symbol} is missing a valid sha256 artifactDigest`,
      });
    else if (
      realEntrypointSchemaOps.isValidDigest(contract.expectedArtifactDigest) &&
      fallbackInv.artifactDigest !== contract.expectedArtifactDigest
    )
      findings.push({
        seam: contract.seam,
        target: contract.target,
        symbol: contract.symbol,
        artifactPath: fallbackInv.artifactPath,
        actualCallee: fallbackInv.symbol,
        code: "artifact-digest-mismatch",
        message: `Inventory artifactDigest ${fallbackInv.artifactDigest} does not match declared ${contract.expectedArtifactDigest}`,
      });
  }

  return fallbackInv;
};

const checkCalleeChainHop = (i: {
  readonly hop: string;
  readonly detectStubMarker: (text: string) => string | undefined;
  readonly shadowQualifierTokens: ReadonlySet<string>;
  readonly push: (
    code: RealEntrypointFinding["code"],
    message: string,
    actualCallee?: string | null
  ) => void;
}): boolean => {
  const { hop, detectStubMarker, shadowQualifierTokens, push } = i;
  const hopMarker = detectStubMarker(hop);
  if (hopMarker !== undefined) {
    push(
      "aliased-stub",
      `Execution calleeChain routes through stubbed/aliased hop ${canonicalJson(hop)} ("${hopMarker}")`,
      hop
    );
    return false;
  }
  if (realEntrypointSchemaOps.isTestOnlyPath(hop)) {
    push(
      "synthetic-implementation",
      `Execution calleeChain routes through test-only hop ${canonicalJson(hop)}`,
      hop
    );
    return false;
  }
  const { qualifier: hopQual } = realEntrypointSchemaOps.splitCallee(hop);
  if (hopQual !== "") {
    const hopShadow = Arr.findFirst(
      realEntrypointSchemaOps.splitIdentifierTokens(hopQual),
      (t) => shadowQualifierTokens.has(t)
    );
    if (hopShadow._tag === "Some") {
      push(
        "shadowed-entrypoint",
        `Execution calleeChain hop ${canonicalJson(hop)} routes through local/helper qualifier "${hopShadow.value}"`,
        hop
      );
      return false;
    }
  }
  return true;
};

const indexInventoryEntry = (i: {
  readonly r: ProductionEntrypointRecord;
  readonly inventoryByExact: Map<string, ProductionEntrypointRecord>;
  readonly inventoryByTargetSymbol: Map<
    string,
    Array<ProductionEntrypointRecord>
  >;
  readonly duplicateInventoryRecords: Array<ProductionEntrypointRecord>;
  readonly findings: Array<RealEntrypointFinding>;
}): void => {
  const {
    r,
    inventoryByExact,
    inventoryByTargetSymbol,
    duplicateInventoryRecords,
    findings,
  } = i;
  const sym = Str.trim(r.symbol) === "" ? "<symbol>" : r.symbol;
  const art = Str.trim(r.artifactPath) === "" ? "<artifact>" : r.artifactPath;
  if (
    Str.trim(r.symbol) === "" ||
    !realEntrypointSchemaOps.isNormalizedPath(r.modulePath) ||
    !realEntrypointSchemaOps.isNormalizedPath(r.artifactPath)
  ) {
    findings.push({
      seam: "<inventory>",
      target: r.target,
      symbol: sym,
      artifactPath: art,
      actualCallee: null,
      code: "malformed-declaration",
      message: `Malformed production inventory record for ${sym}`,
    });
    return;
  }
  const exKey = realEntrypointSchemaOps.inventoryKey(
    r.target,
    r.symbol,
    r.artifactPath
  );
  if (inventoryByExact.has(exKey)) {
    findings.push({
      seam: "<inventory>",
      target: r.target,
      symbol: r.symbol,
      artifactPath: r.artifactPath,
      actualCallee: null,
      code: "duplicate-declaration",
      message: `Duplicate production inventory entry for (${r.target}, ${r.symbol}, ${r.artifactPath})`,
    });
    duplicateInventoryRecords.push(r);
    return;
  }
  inventoryByExact.set(exKey, r);
  const tsKey = canonicalJson([r.target, r.symbol]);
  const list = inventoryByTargetSymbol.get(tsKey) ?? [];
  list.push(r);
  inventoryByTargetSymbol.set(tsKey, list);
};

const reportUnmatchedInventoryRecord = (i: {
  readonly record: ProductionEntrypointRecord;
  readonly checkInventoryStubAndAlias: (
    seamName: string,
    record: ProductionEntrypointRecord,
    findings: Array<RealEntrypointFinding>
  ) => void;
  readonly findings: Array<RealEntrypointFinding>;
}): void => {
  const { record, checkInventoryStubAndAlias, findings } = i;
  checkInventoryStubAndAlias("<inventory>", record, findings);
  if (!realEntrypointSchemaOps.isValidDigest(record.artifactDigest))
    findings.push({
      seam: "<inventory>",
      target: record.target,
      symbol: record.symbol,
      artifactPath: record.artifactPath,
      actualCallee: record.symbol,
      code: "missing-artifact-digest",
      message: `Production inventory entry ${record.symbol} is missing a valid sha256 artifactDigest`,
    });
  findings.push({
    seam: "<inventory>",
    target: record.target,
    symbol: record.symbol,
    artifactPath: record.artifactPath,
    actualCallee: null,
    code: "unexercised-entrypoint",
    message: `Declared ${record.target} production inventory entrypoint ${record.symbol} is not covered by any seam contract or execution trace`,
  });
};

const reportDuplicateInventoryRecord = (i: {
  readonly dup: ProductionEntrypointRecord;
  readonly checkInventoryStubAndAlias: (
    seamName: string,
    record: ProductionEntrypointRecord,
    findings: Array<RealEntrypointFinding>
  ) => void;
  readonly findings: Array<RealEntrypointFinding>;
}): void => {
  const { dup, checkInventoryStubAndAlias, findings } = i;
  checkInventoryStubAndAlias("<inventory>", dup, findings);
  if (!realEntrypointSchemaOps.isValidDigest(dup.artifactDigest))
    findings.push({
      seam: "<inventory>",
      target: dup.target,
      symbol: dup.symbol,
      artifactPath: dup.artifactPath,
      actualCallee: dup.symbol,
      code: "missing-artifact-digest",
      message: `Duplicate production inventory entry ${dup.symbol} is missing a valid sha256 artifactDigest`,
    });
};

export const realEntrypointHelperOps = {
  addTargetQualifiers,
  indexSeams,
  indexTraces,
  checkSeamContractAndInventory,
  checkCalleeChainHop,
  indexInventoryEntry,
  reportUnmatchedInventoryRecord,
  reportDuplicateInventoryRecord,
};
