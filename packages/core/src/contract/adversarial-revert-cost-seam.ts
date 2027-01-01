import * as Arr from "effect/Array";
import * as Option from "effect/Option";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { evalOps } from "./adversarial-revert-cost-seam/evaluate-helpers.ts";
import * as Lex from "./adversarial-revert-cost-seam/lexer.ts";
import * as Mod from "./adversarial-revert-cost-seam/model.ts";
import {
  runtimeOps as Rt,
  type VerdictBody,
} from "./adversarial-revert-cost-seam/runtime.ts";
import * as Sch from "./adversarial-revert-cost-seam/schema.ts";
import {
  isNonBlankWellFormed,
  NonBlankWellFormedString as NB,
} from "./seam-value.ts";
import { isConfinedPath } from "./source-glob.ts";
import { parseStrictJson } from "./strict-json.ts";
import {
  decodeStrict,
  digestOf,
  type Sha256Digest as H,
  kit,
  sha256Digest,
} from "./text.ts";

export {
  ADVERSARIAL_REVERT_COST_SCHEMA_VERSION,
  AdversarialRevertCostGuardRole,
  AdversarialRevertCostLimits,
  type AdversarialRevertCostSource,
  AdversarialRevertCostTargetKind,
  AdversarialRevertCostTotals,
  AdversarialRevertCostViolationCode,
  CrossEpochSettlementMode,
  DEFAULT_REVERT_COST_LIMITS,
  EpochRolloverResetMode,
  GlobalRevertEffect,
  MAX_REVERT_COST_DUPLICATE_DIAGNOSTICS,
  MAX_REVERT_COST_EPOCHS,
  MAX_REVERT_COST_IDENTITIES,
  MAX_REVERT_COST_IN_FLIGHT,
  MAX_REVERT_COST_RAW_IDENTITIES,
  MAX_REVERT_COST_RAW_SCHEDULES,
  MAX_REVERT_COST_RETRIES,
  MAX_REVERT_COST_SCHEDULE_EVENTS,
  MAX_REVERT_COST_SCHEDULES,
  MAX_REVERT_COST_SOURCE_CHARS,
  MAX_REVERT_COST_SOURCE_PATH_LENGTH,
  MAX_REVERT_COST_SOURCE_SPECS,
  MAX_REVERT_COST_SOURCES,
  MAX_REVERT_COST_STATES,
  MAX_REVERT_COST_STEPS,
  MAX_REVERT_COST_SYMBOL_LENGTH,
  MAX_REVERT_COST_TOTAL_DIAGNOSTICS,
  MAX_REVERT_COST_WITNESS_STEPS,
  PerIdentityRevertEffect,
  RevertCostFaultSchedule,
  RevertCostObservedAmount,
  RevertCostScheduleAction,
  RevertCostScheduleEvent,
  RevertCostWitnessStep,
  RevertReservationMode,
  RevertRetryAccounting,
  RevertSettlementPolicy,
} from "./adversarial-revert-cost-seam/schema.ts";

const {
  ADVERSARIAL_REVERT_COST_SCHEMA_VERSION,
  MAX_REVERT_COST_SOURCE_CHARS,
  MAX_REVERT_COST_SOURCE_PATH_LENGTH,
  MAX_REVERT_COST_SOURCES,
  MAX_REVERT_COST_TOTAL_DIAGNOSTICS,
  MAX_U128,
  MAX_U128_DIGITS,
  PATH_PART,
  UINT_RE,
  sortStrings,
} = Sch;
const { isAsciiHex, isTsLineTerminator } = Lex;
const { bigMax, canRetry, subClamp } = Mod.modelOps;

export const RevertCostUnsignedAmount = NB.check(
  S.makeFilter((s: string) => {
    if (s.length > MAX_U128_DIGITS) return "amount exceeds u128 maximum";
    if (!UINT_RE.test(s)) return "amount must be a canonical unsigned integer";
    return BigInt(s) <= MAX_U128 || "amount exceeds u128 maximum";
  })
);
export type RevertCostUnsignedAmount = typeof RevertCostUnsignedAmount.Type;

export const RevertCostRepoPath = NB.check(
  S.makeFilter((p: string) => {
    if (p.length > MAX_REVERT_COST_SOURCE_PATH_LENGTH)
      return `path length must not exceed ${String(MAX_REVERT_COST_SOURCE_PATH_LENGTH)} characters`;
    return (
      (isConfinedPath(p) &&
        Arr.every(Str.split("/")(p), (part) => PATH_PART.test(part))) ||
      "path must be a normalized repo-relative file"
    );
  })
);
export type RevertCostRepoPath = typeof RevertCostRepoPath.Type;

export const {
  AdversarialRevertCostSourceSpec,
  RevertCostPricing,
  AdversarialRevertCostCaps,
  AdversarialRevertCostInput,
  AdversarialRevertCostFinding,
  AdversarialRevertCostVerdict,
} = Sch.schemaOps.createAnchoredSchemas(
  RevertCostUnsignedAmount,
  RevertCostRepoPath
);
export type AdversarialRevertCostSourceSpec =
  typeof AdversarialRevertCostSourceSpec.Type;
export type RevertCostPricing = typeof RevertCostPricing.Type;
export type AdversarialRevertCostCaps = typeof AdversarialRevertCostCaps.Type;
export type AdversarialRevertCostInput = typeof AdversarialRevertCostInput.Type;
export type AdversarialRevertCostFinding =
  typeof AdversarialRevertCostFinding.Type;
export type AdversarialRevertCostVerdict =
  typeof AdversarialRevertCostVerdict.Type;

export const decodeAdversarialRevertCostInput = decodeStrict(
  AdversarialRevertCostInput
);

export const computeAdversarialRevertCostInputDigest = (
  input: AdversarialRevertCostInput
): H =>
  Sch.schemaOps.buildInputDigestPayload(
    input,
    {
      schemaVersion: input.schemaVersion,
      identities: sortStrings(input.identities),
    }.identities
  );

type Src = Sch.AdversarialRevertCostSource;
type Fnd = AdversarialRevertCostFinding;
type Cfg = Mod.ModelConfig;
type St = Mod.MachineState;
type RevertCostObservedAmount = Sch.RevertCostObservedAmount;

const fmtAmount = (n: bigint): RevertCostObservedAmount => String(n);

const checkRawSourcesBounds = (sources: ReadonlyArray<Src>) => {
  const e = Rt.sErr;
  if (!Arr.isArray(sources)) return e("arr", 0);
  if (sources.length > MAX_REVERT_COST_SOURCES) {
    return e("count", sources.length, MAX_REVERT_COST_SOURCES);
  }
  return Rt.scanSrcs(sources, (s, i) => {
    if (typeof s["path"] !== "string") return e("pathType", i);
    if (s["path"].length > MAX_REVERT_COST_SOURCE_PATH_LENGTH) {
      return e("pathLen", i, MAX_REVERT_COST_SOURCE_PATH_LENGTH);
    }
    if (
      typeof s["content"] === "string" &&
      s["content"].length > MAX_REVERT_COST_SOURCE_CHARS
    ) {
      return e("contentLen", i, s["content"].length);
    }
    return null;
  });
};

const digestSourceContent = (content: string): H => {
  if (content.isWellFormed()) return sha256Digest(content);
  const units: Array<number> = [];
  for (let idx = 0; idx < content.length; idx += 1) {
    units.push(Option.getOrElse(Str.charCodeAt(idx)(content), () => -1));
  }
  return digestOf("adversarial-revert-cost-malformed-utf16/1", units);
};

const buildVerdict = (body: VerdictBody) => {
  const sortedViolations = kit.sortBy(body.violations, Sch.findingSortKey);
  const violations =
    sortedViolations.length > MAX_REVERT_COST_TOTAL_DIAGNOSTICS
      ? Arr.take(MAX_REVERT_COST_TOTAL_DIAGNOSTICS)(sortedViolations)
      : sortedViolations;
  const accepted = violations.length === 0;
  const sealed = {
    schemaVersion: ADVERSARIAL_REVERT_COST_SCHEMA_VERSION,
    accepted,
  };
  return Rt.seal(body, sealed.schemaVersion, sealed.accepted, violations);
};

const hasTrailingUnicodeEscape = (s: string, pos: number) => {
  if (Rt.isU4(s, pos, isAsciiHex)) return true;
  if (pos >= 4 && s[pos - 1] === "}") {
    let j = pos - 2;
    let hexCount = 0;
    while (j >= 0 && isAsciiHex(s[j])) {
      hexCount += 1;
      j -= 1;
    }
    return Rt.isUTail(s, j, hexCount);
  }
  return false;
};

const hasSameLineRegexClose = (content: string, start: number) => {
  let j = start;
  let inCharClass = false;
  while (j < content.length) {
    const c = content[j];
    if (c === "\\" && j + 1 < content.length) {
      if (isTsLineTerminator(content[j + 1])) return false;
      j += 2;
      continue;
    }
    if (isTsLineTerminator(c)) return false;
    if (inCharClass) {
      if (c === "]") inCharClass = false;
      j += 1;
      continue;
    }
    if (c === "[") inCharClass = true;
    else if (c === "/") return true;
    j += 1;
  }
  return false;
};

const admitCheckCost = (cfg: Cfg) => {
  const { settlement, pricing } = cfg;
  if (settlement.reservationMode === "reserve-before-submit") {
    return {
      idCost: pricing.reservationAmount,
      globalCost: pricing.reservationAmount,
    };
  }
  if (settlement.reservationMode === "debit-on-settle") {
    return {
      idCost: bigMax(
        pricing.identityRevertCharge,
        pricing.identitySuccessCharge
      ),
      globalCost: bigMax(pricing.workerRevertCost, pricing.workerSuccessCost),
    };
  }
  return { idCost: 0n, globalCost: 0n };
};

const canAdmit = (cfg: Cfg, state: St, idIdx: number, isRetry: boolean) => {
  const pre = Rt.admitPre(cfg, state, idIdx, isRetry);
  if (pre === null) return false;
  const { id, effectiveIdTracked } = pre;
  const { settlement, caps } = cfg;
  const checks = admitCheckCost(cfg);
  const m = settlement.reservationMode;
  const nr = Rt.nonRes;
  if (settlement.perIdentityCapEnforcedOnAdmit) {
    if (m === "reserve-before-submit") {
      if (
        effectiveIdTracked + id.reserved + checks.idCost >
        caps.maxDailyCostPerIdentity
      ) {
        return false;
      }
    } else if (
      !nr(m, effectiveIdTracked, checks.idCost, caps.maxDailyCostPerIdentity)
    )
      return false;
  }
  if (settlement.globalCapEnforcedOnAdmit) {
    if (m === "reserve-before-submit") {
      if (
        state.trackedGlobalSpent + state.globalReserved + checks.globalCost >
        caps.globalDailyBudget
      ) {
        return false;
      }
    } else if (
      !nr(
        m,
        state.trackedGlobalSpent,
        checks.globalCost,
        caps.globalDailyBudget
      )
    )
      return false;
  }
  return true;
};

const applySettle = (cfg: Cfg, state: St, txIdx: number, ok: boolean) => {
  const tx = state.inFlightTxs[txIdx];
  if (tx === undefined) return null;
  const { pricing, settlement } = cfg;
  const rel = ok || settlement.releaseReservationOnRevert;
  const wCost = ok ? pricing.workerSuccessCost : pricing.workerRevertCost;
  const dropStale =
    tx.epoch !== state.epoch &&
    settlement.crossEpochSettlement === "drop-stale";

  let trackedGlobalSpent = state.trackedGlobalSpent;
  if (!dropStale) {
    if (ok) {
      trackedGlobalSpent += pricing.workerSuccessCost;
    } else if (settlement.globalOnRevert === "charge") {
      trackedGlobalSpent += pricing.workerRevertCost;
    } else if (settlement.globalOnRevert === "refund") {
      trackedGlobalSpent = subClamp(
        trackedGlobalSpent,
        pricing.workerRevertCost
      );
    }
  }
  const computeId = (init: bigint): bigint => {
    let trackedSpent = init;
    if (!dropStale) {
      if (ok) {
        trackedSpent += pricing.identitySuccessCharge;
      } else if (settlement.perIdentityOnRevert === "retain") {
        trackedSpent += pricing.identityRevertCharge;
      } else if (settlement.perIdentityOnRevert === "refund")
        trackedSpent = subClamp(trackedSpent, pricing.identityRevertCharge);
      else trackedSpent = 0n;
    }
    return trackedSpent;
  };
  return Rt.endSettle(
    state,
    txIdx,
    tx,
    rel,
    wCost,
    trackedGlobalSpent,
    computeId
  );
};

const checkInvariant = (cfg: Cfg, state: St) =>
  Rt.runInv(
    cfg,
    state,
    (id, n) => {
      if (id.trackedSpent + id.reserved > MAX_U128) {
        return Rt.ovBreach(n, state.epoch, id.trackedSpent + id.reserved);
      }
      return null;
    },
    (id, n) => {
      if (id.actualCost > cfg.caps.maxDailyCostPerIdentity) {
        return Rt.idCap(n, id.actualCost, cfg, state.epoch);
      }
      return null;
    },
    () => {
      if (state.actualWorkerSpent > cfg.caps.globalDailyBudget) {
        return Rt.gBud(cfg, state);
      }
      if (state.actualWorkerSpent > cfg.caps.maxGlobalDailyDrain) {
        return Rt.gDrain(cfg, state);
      }
      return null;
    }
  );

const validateSuppliedSources = (
  sources: ReadonlyArray<Src>,
  violations: Array<Fnd>
) => {
  const acc = Rt.srcAcc();
  for (const s of sources) {
    if (!s.path.isWellFormed()) {
      acc.malformedPathCount += 1;
      acc.ok = false;
    } else Rt.recPath(acc, s.path);
    if (s.content !== null && !s.content.isWellFormed()) {
      Rt.recBad(acc, s.path, isNonBlankWellFormed(s.path));
    }
  }
  Rt.endValSrc(acc, violations);
  const { duplicatePaths } = acc;
  if (duplicatePaths.size > 0) {
    acc.ok = false;
    Rt.dupSrcs(duplicatePaths, violations);
  }
  return acc.ok;
};

const verifySources = (
  specs: ReadonlyArray<AdversarialRevertCostSourceSpec>,
  sources: ReadonlyArray<Src>,
  violations: Array<Fnd>,
  strip: (c: string, t: Sch.AdversarialRevertCostTargetKind) => string
) => {
  const checkedSpecs = new Set<string>();
  const list: Array<AdversarialRevertCostSourceSpec> = [];
  for (const spec of specs) {
    const specKey = Rt.specKey(spec);
    if (checkedSpecs.has(specKey)) continue;
    checkedSpecs.add(specKey);
    list.push(spec);
  }
  Rt.verifySpecs(list, sources, violations, strip, hasTrailingUnicodeEscape);
};

const checkStructuralPolicy = (cfg: Cfg, violations: Array<Fnd>) => {
  const { pricing, settlement, epochs } = cfg;
  const { maxWorkerCost, revLimit, push: p } = Rt.polPush(cfg, violations);
  if (pricing.workerSuccessCost === 0n && pricing.workerRevertCost === 0n) {
    p("vacuous");
    return;
  }
  if (settlement.perIdentityOnRevert === "reset-to-zero") {
    p("reset");
  } else if (settlement.perIdentityOnRevert === "refund") {
    violations.push({
      code: "per-identity-revert-refund",
      ...Rt.refundRest(revLimit),
    });
  } else if (pricing.identityRevertCharge < pricing.workerRevertCost) {
    p("undercharged-id");
  }
  if (
    settlement.globalOnRevert === "refund" ||
    (pricing.workerRevertCost > 0n && settlement.globalOnRevert !== "charge")
  ) {
    p("undercharged-global");
  }
  if (settlement.retryAccounting !== "accumulate") {
    p("retry");
  }
  if (
    !settlement.perIdentityCapEnforcedOnAdmit ||
    !settlement.globalCapEnforcedOnAdmit
  ) {
    p("admit");
  }
  if (
    (settlement.reservationMode !== "reserve-before-submit" &&
      settlement.maxConcurrentInFlight > 1) ||
    (settlement.reservationMode === "reserve-before-submit" &&
      pricing.reservationAmount < maxWorkerCost)
  ) {
    p("reserve");
  }
  if (epochs > 1 && settlement.epochRolloverResets !== "both") {
    p("rollover");
  }
  if (epochs > 1 && settlement.crossEpochSettlement === "drop-stale") {
    p("cross-epoch");
  }
};

const checkDupIds = (
  uniqueIds: ReadonlyArray<string>,
  sortedRawIds: ReadonlyArray<string>,
  violations: Array<Fnd>
) => {
  if (uniqueIds.length !== sortedRawIds.length) {
    evalOps.pushDuplicateIdentityViolations(sortedRawIds, violations);
  }
};

const shouldScanTsRegex = (
  isTs: boolean,
  ch: string | undefined,
  regexAllowed: boolean,
  sawLineTerminator: boolean,
  content: string,
  i: number
): boolean => {
  if (i >= 0) {
    if (
      isTs &&
      ch === "/" &&
      (regexAllowed ||
        (sawLineTerminator && hasSameLineRegexClose(content, i + 1)))
    ) {
      return true;
    }
  }
  return false;
};

const runtime = Rt.createSeamRuntime({
  decodeInput: decodeAdversarialRevertCostInput,
  computeInputDigest: computeAdversarialRevertCostInputDigest,
  checkRawSourcesBounds,
  digestSourceContent,
  buildVerdict,
  hasTrailingUnicodeEscape,
  canAdmit,
  applySettle,
  checkInvariant,
  fmtAmount,
  validateSuppliedSources,
  verifySources,
  checkStructuralPolicy,
  checkDupIds,
  stripHooks: {
    scanLineComment: (c0, n, isFfi, isTs, isSlashLineComment, s, pb) =>
      Rt.lineLoop(
        c0,
        n,
        isFfi,
        isTs,
        isSlashLineComment,
        s,
        pb,
        isTsLineTerminator,
        (_f, _s, c, src, i) =>
          isFfi &&
          isSlashLineComment &&
          c === "\\" &&
          (src[i + 1] === "\n" || (src[i + 1] === "\r" && src[i + 2] === "\n"))
      ),
    scanBlockComment: (content, n, isRustLike, isTs, s, pb, onTerm) => {
      let i = s;
      const adv2 = (): void => {
        pb(content[i]);
        pb(content[i + 1]);
        i += 2;
      };
      adv2();
      let depth = 1;
      let sawLineTerminator = false;
      while (i < n && depth > 0) {
        if (isRustLike && content[i] === "/" && content[i + 1] === "*") {
          depth += 1;
          adv2();
        } else if (content[i] === "*" && content[i + 1] === "/") {
          depth -= 1;
          adv2();
        } else {
          if (isTs && isTsLineTerminator(content[i])) {
            sawLineTerminator = true;
          }
          pb(content[i]);
          i += 1;
        }
      }
      if (sawLineTerminator) onTerm();
      return i;
    },
    shouldScanTsRegex,
    scanDoubleQuote: (content, n, isRustLike, s, pushBlank) => {
      pushBlank(content[s]);
      let i = s + 1;
      while (i < n) {
        const c = content[i];
        if (c === "\\" && i + 1 < n) {
          pushBlank(c);
          if (content[i + 1] === "\r" && content[i + 2] === "\n") {
            pushBlank("\r");
            pushBlank("\n");
            i += 3;
          } else {
            pushBlank(content[i + 1]);
            i += 2;
          }
          continue;
        }
        if (c === '"') {
          pushBlank(c);
          i += 1;
          break;
        }
        pushBlank(c);
        i += 1;
        if (!isRustLike && (c === "\n" || c === "\r")) break;
      }
      return i;
    },
  },
  verifyWitnessReplay: (cfg, actions, expected) => {
    const st = Rt.replayActs(cfg, actions, canAdmit, applySettle);
    const actual = st === null ? null : checkInvariant(cfg, st);
    return (
      actual !== null &&
      actual.code === expected.code &&
      Rt.breachEq(actual, expected)
    );
  },
  isStepLimitExceeded: (cfg, nextDepth) => {
    if (nextDepth >= 0) {
      if (nextDepth > cfg.limits.maxSteps) {
        return true;
      }
    }
    return false;
  },
  isStateLimitExceeded: (cfg, visited) => {
    if (visited.size >= 0) {
      if (visited.size >= cfg.limits.maxStates) {
        return true;
      }
    }
    return false;
  },
  resolveScheduleIdentity: (sc, ev, i, map, violations) => {
    const idIdx = ev.identity === undefined ? undefined : map.get(ev.identity);
    if (idIdx === undefined) {
      violations.push({
        code: "unknown-schedule-identity",
        schedule: sc.id,
        ...(ev.identity === undefined ? {} : { identity: ev.identity }),
        message: Rt.unkIdMsg(sc.id, i, ev.identity),
      });
      return undefined;
    }
    return idIdx;
  },
  checkRetryAllowed: (cfg, st, sc, ev, i, idIdx, isRetry, viols) => {
    const idState = st.identities[idIdx];
    if (i >= 0) {
      if (isRetry && (idState === undefined || !canRetry(cfg, idState))) {
        viols.push(Rt.retryErr(sc.id, i, ev.identity));
        return false;
      }
    }
    return true;
  },
  runMixedBfs: (cfg, revWitnessLen, checkedSchedules, runModelBfs, onRes) => {
    if (cfg.epochs > 0) {
      if (revWitnessLen === null) {
        checkedSchedules.push("adversary-mixed-fault");
        const mixedRes = runModelBfs(cfg, true);
        onRes(mixedRes);
      } else if (revWitnessLen > 2) {
        checkedSchedules.push("adversary-mixed-fault");
        const mixedRes = runModelBfs(cfg, true, revWitnessLen - 1);
        onRes(mixedRes);
      }
    }
  },
});

export const decodeAdversarialRevertCostInputJson = runtime.decodeInputJson;
export const computeAdversarialRevertCostSourcesDigest =
  runtime.computeSourcesDigest;
export const adversarialRevertCostSourcePaths = runtime.sourcePaths;
export const refuseAdversarialRevertCost = runtime.refuse;
export const evaluateAdversarialRevertCostSeam = runtime.evaluate;
export const evaluateAdversarialRevertCostSeamWithSources =
  runtime.evaluateWithSources;

export const evaluateAdversarialRevertCostSeamJson = (
  raw: string
): AdversarialRevertCostVerdict => {
  const parsed = parseStrictJson(raw);
  if (Result.isFailure(parsed))
    return refuseAdversarialRevertCost(parsed.failure.message);
  return evaluateAdversarialRevertCostSeam(parsed.success);
};
