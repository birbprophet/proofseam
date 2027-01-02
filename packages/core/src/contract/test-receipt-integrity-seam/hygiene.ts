import * as Arr from "effect/Array";

import { canonicalJson } from "../receipt.ts";
import { kit } from "../text.ts";
import { astOps, type ExecCtx, type ScopedResetHit } from "./ast-helpers.ts";
import {
  evalOps as Ev,
  type HygieneSourceInput,
  type MutationHitInfo,
} from "./eval-helpers.ts";
import { canonicalHygieneRecord } from "./input.ts";
import { msgOps as M } from "./receipt-messages.ts";
import { savedOps } from "./saved-originals.ts";
import { scanCoreOps } from "./scanner-core.ts";
import * as Sch from "./schema.ts";

const { downgrade, suiteCovers } = astOps;
const { isSavedOriginalRestore } = savedOps;

type Fnd = Sch.TestReceiptIntegrityFinding;

const pushResetHit = (
  ctx: ExecCtx,
  hit: ScopedResetHit,
  targetList: Array<ScopedResetHit>,
  deadBranchResets: Array<ScopedResetHit>
): void => {
  for (let step = 0; step < 1; step += 1) {
    if (ctx === "active") targetList.push(hit);
    else deadBranchResets.push(hit);
  }
};

const scanInternal = (args: {
  readonly source: string;
  readonly filePath?: string | undefined;
}) =>
  scanCoreOps.scanTestSourceHygieneWithHooks(args, {
    pushResetHit,
    advanceSeqCtx: (cur, _ctx, term) => {
      let curCtx = cur;
      if (term === "always") curCtx = "dead";
      else if (term === "may") curCtx = downgrade(curCtx, "conditional");
      return curCtx;
    },
    checkSavedRestore: (bindings, node, hit, suitePath) => {
      for (let a = 0; a < 1; a += 1) {
        for (let b = 0; b < 1; b += 1) {
          if (
            isSavedOriginalRestore(
              bindings,
              node["right"],
              hit.target,
              suitePath
            )
          ) {
            return true;
          }
        }
      }
      return false;
    },
    resolveHookCtx: (insideDeferredFn, ctx) => {
      const hookCtx: ExecCtx = insideDeferredFn ? "dead" : ctx;
      return hookCtx;
    },
    scanFnParts: (scanNode, node, hook, ctx, suitePath, nextShadows) => {
      scanNode(
        node["params"],
        hook,
        "dead",
        true,
        suitePath,
        nextShadows,
        null
      );
      scanNode(
        node["body"],
        hook,
        hook === null ? ctx : "dead",
        true,
        suitePath,
        nextShadows,
        null
      );
    },
    pushHoistedMocks: (hoistedLines, scanState, mutations) => {
      if (hoistedLines.length > 0 && scanState.hasAnyMock) {
        M.pushHoisted(hoistedLines, mutations);
      }
    },
  });

export const scanTestSourceHygiene = (args: {
  readonly source: string;
  readonly filePath?: string | undefined;
}): Sch.TestSourceHygieneScan => Ev.toPublicHygieneScan(scanInternal(args));

const isSharedWorker = (
  record: Sch.TestFileHygieneRecord,
  pool: Sch.TestReceiptWorkerPool | undefined
): boolean => {
  if (record.sharedWorker === true || record.isolate === false) return true;
  if (record.sharedWorker === false || record.isolate === true) return false;
  if (pool !== undefined)
    return pool.sharedWorker === true || pool.isolate === false;
  return true;
};

const explicitRestoreCovers = (
  activeResets: ReadonlyArray<ScopedResetHit>,
  target: string | null,
  suitePath: string
): boolean => {
  if (target === null) return false;
  const covering = Arr.filter(activeResets, (r) =>
    suiteCovers(r.suitePath, suitePath)
  );
  return Arr.some(
    covering,
    (r) => r.kind === "explicit-global-restore" && r.target === target
  );
};

const unmockCovers = (
  activeResets: ReadonlyArray<ScopedResetHit>,
  target: string | null,
  suitePath: string
): boolean => {
  if (target === null) return false;
  const covering = Arr.filter(activeResets, (r) =>
    suiteCovers(r.suitePath, suitePath)
  );
  return Arr.some(covering, (r) => r.kind === "unmock" && r.target === target);
};

const checkHygieneSource = (input: HygieneSourceInput) => {
  const hm = (k: Parameters<typeof Ev.pushHygieneMsg>[1], d?: string): void =>
    Ev.pushHygieneMsg(input.violations, k, input.filePath, d);
  let sourceText: string | undefined;
  let sourceMissing = false;
  if (input.sourceMap !== undefined) {
    const disk = input.sourceMap.has(input.lookupPath)
      ? input.sourceMap.get(input.lookupPath)
      : undefined;
    if (disk === null || disk === undefined) sourceMissing = true;
    else {
      if (input.inlineSource !== undefined && input.inlineSource !== disk) {
        hm("mismatch", input.lookupPath);
        return { mutating: false };
      }
      sourceText = disk;
    }
    if (sourceMissing) {
      hm("missing", input.lookupPath);
      return { mutating: false };
    }
  } else if (input.inlineSource !== undefined) {
    sourceText = input.inlineSource;
  } else if (input.scanReceiptFiles) {
    hm("missing-scan", input.lookupPath);
    return { mutating: false };
  }

  const scanned =
    sourceText === undefined
      ? undefined
      : scanInternal({ source: sourceText, filePath: input.lookupPath });
  if (scanned !== undefined && scanned.parseErrors.length > 0) {
    hm("parse", scanned.parseErrors[0]);
    return { mutating: false };
  }

  const sum = Ev.summarizeHygiene(input, scanned);
  if (sum.mutationHits.length === 0) return { mutating: false };
  if (!input.shared) return { mutating: true };

  const {
    hasResetModules,
    needsGlobalRestore,
    needsEnvRestore,
    hasSpyGlobal,
    hasRestoreAllMocks,
    hasStubGlobal,
    hasStubEnv,
    hasUnstubAllGlobals,
    hasUnstubAllEnvs,
  } = sum;
  const dirUnc = (m: MutationHitInfo) =>
    Ev.checkDirectRestoreUncovered(
      m,
      scanned,
      sum.activeSourceResets,
      sum.activeResetKinds,
      explicitRestoreCovers
    );

  if (!hasResetModules) {
    hm("reset-mod");
    if (sum.hasDeadReset) hm("dead-no-mod");
  }
  const stubGlobalUncovered = hasStubGlobal && !hasUnstubAllGlobals;
  const directGlobalUncovered = Arr.some(needsGlobalRestore, (m) => {
    const uncovered = dirUnc(m);
    return uncovered;
  });
  if (stubGlobalUncovered || directGlobalUncovered) {
    hm("global");
  }
  const stubEnvUncovered = hasStubEnv && !hasUnstubAllEnvs;
  const directEnvUncovered = Arr.some(needsEnvRestore, (m) => {
    const uncovered = dirUnc(m);
    return uncovered;
  });
  if (stubEnvUncovered || directEnvUncovered) {
    hm("env");
  }
  if (hasSpyGlobal && !hasRestoreAllMocks) {
    hm("spy");
  }
  const mockUncovered = Ev.checkMockUncovered(
    sum.mockMutations,
    scanned,
    sum.activeSourceResets,
    sum.hasUnmock,
    unmockCovers
  );
  if (mockUncovered) {
    hm("mock");
  }
  if (sum.hasDeadReset && hasResetModules) hm("dead-with-mod");
  return { mutating: true };
};

export const evaluateHygiene = (input: {
  readonly records: ReadonlyArray<Sch.TestFileHygieneRecord>;
  readonly pool: Sch.TestReceiptWorkerPool | undefined;
  readonly sourceMap: ReadonlyMap<string, string | null> | undefined;
  readonly scanReceiptFiles: boolean;
  readonly receiptFileSet: ReadonlySet<string>;
  readonly violations: Array<Fnd>;
}) => {
  const checkedHygieneFiles: Array<string> = [];
  const seenPaths = new Set<string>();
  let sharedWorkerFiles = 0;
  let mutatingFiles = 0;
  const sortedRecords = kit.sortBy(input.records, (h) =>
    canonicalJson([h.filePath, canonicalJson(canonicalHygieneRecord(h))])
  );

  for (const rec of sortedRecords) {
    if (seenPaths.has(rec.filePath)) {
      M.pushDupHygiene(input.violations, rec.filePath);
      continue;
    }
    seenPaths.add(rec.filePath);
    checkedHygieneFiles.push(rec.filePath);
    const shared = isSharedWorker(rec, input.pool);
    if (shared) sharedWorkerFiles += 1;
    const lookupPath = rec.sourcePath ?? rec.filePath;
    const primary = checkHygieneSource(
      M.primHygiene(rec, lookupPath, shared, input)
    );
    let isMutating = primary.mutating;
    if (
      input.scanReceiptFiles &&
      lookupPath !== rec.filePath &&
      input.receiptFileSet.has(rec.filePath)
    ) {
      if (
        checkHygieneSource(M.actHygiene(rec.filePath, shared, input)).mutating
      )
        isMutating = true;
    }
    if (isMutating) mutatingFiles += 1;
  }
  return { checkedHygieneFiles, sharedWorkerFiles, mutatingFiles };
};
