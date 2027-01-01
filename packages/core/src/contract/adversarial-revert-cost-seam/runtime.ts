import * as Arr from "effect/Array";
import * as Result from "effect/Result";

import { isNonBlankWellFormed, type SeamRec } from "../seam-value.ts";
import { type BfsHooks, bfsOps, type ScheduleHooks } from "./bfs-schedule.ts";
import {
  hubOps,
  type PolicyKind,
  sourcePathsHelper,
  type VerdictBody,
} from "./hub-helpers.ts";
import { lexerOps, type StripHooks } from "./lexer.ts";
import {
  type BfsResult,
  type BreachInfo,
  checkGlobalOverflows,
  type ConcreteAction,
  type MachineState,
  type ModelConfig,
  modelOps,
  type ScheduleResult,
} from "./model.ts";
import {
  type AdversarialRevertCostSource,
  type AdversarialRevertCostTargetKind,
  canonicalSourceSpecKey,
  type FindingShape,
  type InputShape,
  type RevertCostFaultSchedule,
  type RevertCostObservedAmount,
  sealVerdict,
  sortStrings,
  type SourceSpecShape,
  type VerdictShape,
} from "./schema.ts";

const { runBfsLoop, runScheduleLoop } = bfsOps;
const {
  canAdmitNonReserveCheck,
  canAdmitPrelude,
  computeSourcesDigestHelper,
  decodeInputJsonHelper,
  evaluateSeamHelper,
  evaluateSeamWithSourcesHelper,
  finishSettleState,
  makeCapBreach,
  makeOverflowSumBreach,
  makeRefuseBody,
  pushDuplicateSourcePathViolations,
  pushMalformedSourceViolations,
  pushPolicyFinding,
  runEvaluateDecoded,
  verifySingleSourceSpec,
} = hubOps;
const { containsSymbolInStripped, runStripCommentsAndStrings } = lexerOps;
const {
  bigMax,
  checkIdentityBaseOverflows,
  replayWitnessActions,
  subClamp,
} = modelOps;

type DecodeErr = { readonly message: string };

export interface HubHooks {
  readonly decodeInput: (u: unknown) => Result.Result<InputShape, DecodeErr>;
  readonly checkRawSourcesBounds: (
    sources: ReadonlyArray<AdversarialRevertCostSource>
  ) => string | null;
  readonly computeInputDigest: (input: InputShape) => string;
  readonly digestSourceContent: (content: string) => string;
  readonly buildVerdict: (body: VerdictBody) => VerdictShape;
  readonly hasTrailingUnicodeEscape: (s: string, pos: number) => boolean;
  readonly stripHooks: StripHooks;
  readonly canAdmit: (
    cfg: ModelConfig,
    state: MachineState,
    idIdx: number,
    isRetry: boolean
  ) => boolean;
  readonly applySettle: (
    cfg: ModelConfig,
    state: MachineState,
    txIdx: number,
    ok: boolean
  ) => MachineState | null;
  readonly checkInvariant: (
    cfg: ModelConfig,
    state: MachineState
  ) => BreachInfo | null;
  readonly fmtAmount: (n: bigint) => RevertCostObservedAmount;
  readonly verifyWitnessReplay: (
    cfg: ModelConfig,
    actions: ReadonlyArray<ConcreteAction>,
    expected: BreachInfo
  ) => boolean;
  readonly isStepLimitExceeded: BfsHooks["isStepLimitExceeded"];
  readonly isStateLimitExceeded: BfsHooks["isStateLimitExceeded"];
  readonly resolveScheduleIdentity: ScheduleHooks["resolveScheduleIdentity"];
  readonly checkRetryAllowed: ScheduleHooks["checkRetryAllowed"];
  readonly validateSuppliedSources: (
    sources: ReadonlyArray<AdversarialRevertCostSource>,
    violations: Array<FindingShape>
  ) => boolean;
  readonly verifySources: (
    specs: ReadonlyArray<SourceSpecShape>,
    sources: ReadonlyArray<AdversarialRevertCostSource>,
    violations: Array<FindingShape>,
    strip: (content: string, target: AdversarialRevertCostTargetKind) => string
  ) => void;
  readonly checkStructuralPolicy: (
    cfg: ModelConfig,
    violations: Array<FindingShape>
  ) => void;
  readonly checkDupIds: (
    uniqueIds: ReadonlyArray<string>,
    sortedRawIds: ReadonlyArray<string>,
    violations: Array<FindingShape>
  ) => void;
  readonly runMixedBfs: (
    cfg: ModelConfig,
    revWitnessLen: number | null,
    checkedSchedules: Array<string>,
    runModelBfs: (
      cfg: ModelConfig,
      allowSuccess: boolean,
      maxDepthCap?: number
    ) => BfsResult,
    onResult: (res: BfsResult) => void
  ) => void;
}

const createSeamRuntime = (h: HubHooks) => {
  const stripCommentsAndStrings = (
    content: string,
    target: AdversarialRevertCostTargetKind
  ): string => runStripCommentsAndStrings(content, target, h.stripHooks);

  const runModelBfs = (
    cfg: ModelConfig,
    allowSuccess: boolean,
    maxDepthCap?: number
  ): BfsResult =>
    runBfsLoop(cfg, allowSuccess, maxDepthCap, {
      canAdmit: h.canAdmit,
      applySettle: h.applySettle,
      checkInvariant: h.checkInvariant,
      verifyWitnessReplay: h.verifyWitnessReplay,
      fmtAmount: h.fmtAmount,
      isStepLimitExceeded: h.isStepLimitExceeded,
      isStateLimitExceeded: h.isStateLimitExceeded,
    });

  const replaySchedule = (
    cfg: ModelConfig,
    schedule: RevertCostFaultSchedule,
    idIndexMap: ReadonlyMap<string, number>,
    violations: Array<FindingShape>
  ): ScheduleResult =>
    runScheduleLoop(cfg, schedule, idIndexMap, violations, {
      canAdmit: h.canAdmit,
      applySettle: h.applySettle,
      checkInvariant: h.checkInvariant,
      fmtAmount: h.fmtAmount,
      resolveScheduleIdentity: h.resolveScheduleIdentity,
      checkRetryAllowed: h.checkRetryAllowed,
    });

  const computeSourcesDigest = (
    sources: ReadonlyArray<AdversarialRevertCostSource>
  ) => computeSourcesDigestHelper(sources, h.digestSourceContent);

  const refuseWithSeamId = (message: string, seamId: string): VerdictShape =>
    h.buildVerdict(makeRefuseBody(message, seamId));

  const evaluateDecoded = (
    input: InputShape,
    sources?: ReadonlyArray<AdversarialRevertCostSource>
  ): VerdictShape =>
    runEvaluateDecoded(input, sources, {
      computeInputDigest: h.computeInputDigest,
      computeSourcesDigest,
      checkDupIds: h.checkDupIds,
      validateSources: h.validateSuppliedSources,
      verifySources: (specs, srcs, viols) =>
        h.verifySources(specs, srcs, viols, stripCommentsAndStrings),
      checkPolicy: h.checkStructuralPolicy,
      runBfs: runModelBfs,
      runMixedBfs: (cfg, revWitnessLen, checkedSchedules, onResult) =>
        h.runMixedBfs(
          cfg,
          revWitnessLen,
          checkedSchedules,
          runModelBfs,
          onResult
        ),
      replaySchedule,
      fmtAmount: h.fmtAmount,
      buildVerdict: h.buildVerdict,
    });

  return {
    decodeInputJson: (raw: string) => decodeInputJsonHelper(raw, h.decodeInput),
    computeSourcesDigest,
    sourcePaths: sourcePathsHelper,
    refuse: (message: string) => refuseWithSeamId(message, "<input>"),
    evaluate: (raw: unknown) =>
      evaluateSeamHelper(raw, h.decodeInput, refuseWithSeamId, evaluateDecoded),
    evaluateWithSources: (input: {
      readonly input: unknown;
      readonly sources: ReadonlyArray<AdversarialRevertCostSource>;
    }) =>
      evaluateSeamWithSourcesHelper(
        input,
        h.checkRawSourcesBounds,
        h.decodeInput,
        refuseWithSeamId,
        evaluateDecoded
      ),
  };
};

type SrcBoundKind =
  | "arr"
  | "count"
  | "obj"
  | "pathType"
  | "pathLen"
  | "contentType"
  | "contentLen";

const srcBoundErr = (
  kind: SrcBoundKind,
  val: number,
  cap?: number
): string => {
  if (kind === "arr") return "Sources must be an array";
  if (kind === "count")
    return `Sources count ${String(val)} exceeds raw cap ${String(cap)}`;
  if (kind === "obj") return `Source entry ${String(val)} must be an object`;
  if (kind === "pathType")
    return `Source entry ${String(val)} path must be a string`;
  if (kind === "pathLen")
    return `Source entry ${String(val)} path length exceeds cap ${String(cap)}`;
  if (kind === "contentType")
    return `Source entry ${String(val)} content must be a string or null`;
  return `Source entry ${String(val)} content length ${String(cap)} exceeds cap 1048576`;
};

const schedRetryErr = (
  scheduleId: string,
  i: number,
  identity: string | undefined
): FindingShape => ({
  code: "malformed-schedule-event",
  schedule: scheduleId,
  ...(identity === undefined ? {} : { identity }),
  message: `Retry event ${String(i)} in schedule ${scheduleId} for ${identity ?? ""} requires prior spend and available retry budget`,
});

const isUnicode4Escape = (
  s: string,
  pos: number,
  isHex: (ch: string | undefined) => boolean
): boolean =>
  pos >= 6 &&
  s[pos - 6] === "\\" &&
  s[pos - 5] === "u" &&
  isHex(s[pos - 4]) &&
  isHex(s[pos - 3]) &&
  isHex(s[pos - 2]) &&
  isHex(s[pos - 1]);

export const REFUND_POLICY_MSG =
  "settle(ok: false) refunds per-identity daily cap spend, erasing previously accumulated spend";

const schedUnknownIdErr = (
  scheduleId: string,
  i: number,
  identity: string | undefined
): string =>
  `Event ${String(i)} in schedule ${scheduleId} references unknown identity ${identity ?? ""}`;

const scanLineCommentLoop = (
  content: string,
  n: number,
  isFfi: boolean,
  isTs: boolean,
  isSlashLineComment: boolean,
  startIdx: number,
  pushBlank: (ch: string | undefined) => void,
  isLineTerm: (ch: string | undefined) => boolean,
  isFfiCont: (
    isFfi: boolean,
    isSlashLineComment: boolean,
    c: string | undefined,
    content: string,
    i: number
  ) => boolean
): number => {
  pushBlank(content[startIdx]);
  pushBlank(content[startIdx + 1]);
  let i = startIdx + 2;
  while (i < n) {
    const c = content[i];
    if (isFfiCont(isFfi, isSlashLineComment, c, content, i)) {
      pushBlank(c);
      if (content[i + 1] === "\r" && content[i + 2] === "\n") {
        pushBlank("\r");
        pushBlank("\n");
        i += 3;
      } else {
        pushBlank("\n");
        i += 2;
      }
      continue;
    }
    if (c === "\n" || c === "\r" || (isTs && isLineTerm(c))) break;
    pushBlank(c);
    i += 1;
  }
  return i;
};

export interface SourceValidationAcc {
  ok: boolean;
  malformedPathCount: number;
  readonly malformedContentPaths: Set<string>;
  malformedContentAnonCount: number;
  readonly seenPaths: Set<string>;
  readonly duplicatePaths: Set<string>;
}

const newSourceValidationAcc = (): SourceValidationAcc => ({
  ok: true,
  malformedPathCount: 0,
  malformedContentPaths: new Set(),
  malformedContentAnonCount: 0,
  seenPaths: new Set(),
  duplicatePaths: new Set(),
});

const settleIdentities = (
  state: MachineState,
  txIdIdx: number,
  txReserved: bigint,
  releaseRes: boolean,
  workerCost: bigint,
  computeTracked: (trackedSpent: bigint) => bigint,
  subClamp: (a: bigint, b: bigint) => bigint
) =>
  Arr.map(state.identities, (id, idx) => {
    if (idx !== txIdIdx) return id;
    return {
      actualCost: id.actualCost + workerCost,
      trackedSpent: computeTracked(id.trackedSpent),
      reserved: releaseRes ? subClamp(id.reserved, txReserved) : id.reserved,
      inFlight: id.inFlight - 1,
      retries: id.retries,
    };
  });

const checkSrcItemPrelude = (s: unknown, i: number): string | null => {
  if (typeof s !== "object" || s === null || Array.isArray(s))
    return srcBoundErr("obj", i);
  const rec = s as { readonly path?: unknown; readonly content?: unknown };
  if (typeof rec.path !== "string") return srcBoundErr("pathType", i);
  if (rec.content !== null && typeof rec.content !== "string")
    return srcBoundErr("contentType", i);
  return null;
};

const breachRestMatch = (
  actual: BreachInfo,
  expected: BreachInfo
): boolean =>
  actual.identity === expected.identity &&
  actual.observedCost === expected.observedCost &&
  actual.limitCost === expected.limitCost &&
  actual.epoch === expected.epoch;

const idCapBreach = (
  name: string,
  actualCost: bigint,
  cfg: ModelConfig,
  epoch: number
): BreachInfo =>
  makeCapBreach(
    "per-identity-daily-cost-exceeded",
    name,
    epoch,
    actualCost,
    cfg.caps.maxDailyCostPerIdentity
  );

const globalBudgetBreach = (
  cfg: ModelConfig,
  state: MachineState
): BreachInfo =>
  makeCapBreach(
    "global-daily-budget-exceeded",
    undefined,
    state.epoch,
    state.actualWorkerSpent,
    cfg.caps.globalDailyBudget
  );

const globalDrainBreach = (
  cfg: ModelConfig,
  state: MachineState
): BreachInfo =>
  makeCapBreach(
    "global-drain-cap-exceeded",
    undefined,
    state.epoch,
    state.actualWorkerSpent,
    cfg.caps.maxGlobalDailyDrain
  );

const recordValidPath = (acc: SourceValidationAcc, p: string): void => {
  if (acc.seenPaths.has(p)) acc.duplicatePaths.add(p);
  acc.seenPaths.add(p);
};

const recordMalformedContent = (
  acc: SourceValidationAcc,
  p: string,
  pathWellFormed: boolean
): void => {
  acc.ok = false;
  if (pathWellFormed) acc.malformedContentPaths.add(p);
  else acc.malformedContentAnonCount += 1;
};

const sealFromBody = (
  body: VerdictBody,
  schemaVersion: VerdictShape["schemaVersion"],
  accepted: boolean,
  violations: ReadonlyArray<FindingShape>
): VerdictShape =>
  sealVerdict({
    schemaVersion,
    seamId: isNonBlankWellFormed(body.seamId) ? body.seamId : "<input>",
    accepted,
    inputDigest: body.inputDigest,
    sourcesDigest: body.sourcesDigest,
    checkedIdentities: sortStrings(Arr.dedupe(body.checkedIdentities)),
    checkedSchedules: sortStrings(Arr.dedupe(body.checkedSchedules)),
    totals: body.totals,
    shortestCounterexample: body.shortestCounterexample,
    counterexampleTruncated: body.counterexampleTruncated,
    violations,
  });

const makePolicyPusher = (
  cfg: ModelConfig,
  violations: Array<FindingShape>
) => {
  const maxWorkerCost = bigMax(
    cfg.pricing.workerRevertCost,
    cfg.pricing.workerSuccessCost
  );
  const revLimit = String(
    cfg.pricing.workerRevertCost > 0n
      ? cfg.pricing.workerRevertCost
      : maxWorkerCost
  );
  const push = (k: PolicyKind): void =>
    pushPolicyFinding(violations, k, cfg, maxWorkerCost, revLimit);
  return { maxWorkerCost, revLimit, push };
};

const isBraceUnicodeTail = (
  s: string,
  j: number,
  hexCount: number
): boolean =>
  hexCount > 0 &&
  j >= 2 &&
  s[j] === "{" &&
  s[j - 1] === "u" &&
  s[j - 2] === "\\";

const scanSourcesBounds = (
  sources: ReadonlyArray<AdversarialRevertCostSource>,
  checkItem: (s: SeamRec, i: number) => string | null
): string | null => {
  for (let i = 0; i < sources.length; i += 1) {
    const s: unknown = sources[i];
    if (typeof s !== "object" || s === null || Array.isArray(s))
      return srcBoundErr("obj", i);
    const preErr = checkSrcItemPrelude(s, i);
    if (preErr !== null) return preErr;
    const itemErr = checkItem(s as SeamRec, i);
    if (itemErr !== null) return itemErr;
  }
  return null;
};

const runCheckInvariant = (
  cfg: ModelConfig,
  state: MachineState,
  checkIdSum: (
    id: MachineState["identities"][number],
    name: string
  ) => BreachInfo | null,
  checkIdCap: (
    id: MachineState["identities"][number],
    name: string
  ) => BreachInfo | null,
  checkGlobal: () => BreachInfo | null
): BreachInfo | null => {
  for (let idx = 0; idx < state.identities.length; idx += 1) {
    const id = state.identities[idx];
    const name = cfg.identityIds[idx];
    if (id === undefined || name === undefined) continue;
    const base = checkIdentityBaseOverflows(id, name, state.epoch);
    if (base !== null) return base;
    const sum = checkIdSum(id, name);
    if (sum !== null) return sum;
  }
  const gOv = checkGlobalOverflows(state);
  if (gOv !== null) return gOv;
  for (let idx = 0; idx < state.identities.length; idx += 1) {
    const id = state.identities[idx];
    const name = cfg.identityIds[idx];
    if (id === undefined || name === undefined) continue;
    const cap = checkIdCap(id, name);
    if (cap !== null) return cap;
  }
  return checkGlobal();
};

const verifySourceSpecList = (
  specs: ReadonlyArray<SourceSpecShape>,
  sources: ReadonlyArray<AdversarialRevertCostSource>,
  violations: Array<FindingShape>,
  strip: (content: string, target: AdversarialRevertCostTargetKind) => string,
  hasTrailingUnicodeEscape: (s: string, pos: number) => boolean
): void => {
  const sourceMap = new Map(
    Arr.map(sources, (s) => [s.path, s.content] as const)
  );
  const strippedCache = new Map<string, string>();
  const hooks = {
    strip,
    contains: (stripped: string, sym: string) =>
      containsSymbolInStripped(stripped, sym, hasTrailingUnicodeEscape),
  };
  for (const spec of specs) {
    verifySingleSourceSpec(spec, sourceMap, strippedCache, violations, hooks);
  }
};

const refundRest = (limitCost: string) => ({
  schedule: "<policy>" as const,
  observedCost: "0",
  limitCost,
  message: REFUND_POLICY_MSG,
});

const finishSettleWithId = (
  state: MachineState,
  txIdx: number,
  tx: MachineState["inFlightTxs"][number],
  rel: boolean,
  wCost: bigint,
  trackedGlobalSpent: bigint,
  computeId: (init: bigint) => bigint
): MachineState =>
  finishSettleState(
    state,
    txIdx,
    tx.reserved,
    rel,
    wCost,
    trackedGlobalSpent,
    settleIdentities(
      state,
      tx.idIdx,
      tx.reserved,
      rel,
      wCost,
      computeId,
      subClamp
    )
  );

const finishValidateSources = (
  acc: SourceValidationAcc,
  violations: Array<FindingShape>
): void => {
  pushMalformedSourceViolations(
    acc.malformedPathCount,
    acc.malformedContentPaths,
    acc.malformedContentAnonCount,
    violations
  );
};

export type { PolicyKind, VerdictBody };

export const runtimeOps = {
  admitPre: canAdmitPrelude,
  breachEq: breachRestMatch,
  createSeamRuntime,
  dupSrcs: pushDuplicateSourcePathViolations,
  endSettle: finishSettleWithId,
  endValSrc: finishValidateSources,
  gBud: globalBudgetBreach,
  gDrain: globalDrainBreach,
  idCap: idCapBreach,
  isU4: isUnicode4Escape,
  isUTail: isBraceUnicodeTail,
  lineLoop: scanLineCommentLoop,
  nonRes: canAdmitNonReserveCheck,
  ovBreach: makeOverflowSumBreach,
  polPush: makePolicyPusher,
  recBad: recordMalformedContent,
  recPath: recordValidPath,
  refundRest,
  replayActs: replayWitnessActions,
  retryErr: schedRetryErr,
  runInv: runCheckInvariant,
  scanSrcs: scanSourcesBounds,
  seal: sealFromBody,
  sErr: srcBoundErr,
  specKey: canonicalSourceSpecKey,
  srcAcc: newSourceValidationAcc,
  unkIdMsg: schedUnknownIdErr,
  verifySpecs: verifySourceSpecList,
};
