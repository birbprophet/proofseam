import {
  type ConservationOutflowFinding,
  type ConservationTransition,
  coSchemaOps,
  type FindingContext,
  type ParsedPolicy,
  type ParsedState,
  type PoolAccountingState,
} from "./conservation-outflow-schema.ts";
import { canonicalJson } from "./receipt.ts";

const { checkedAdd, rawPoolOf } = coSchemaOps;

type ParseUintFn = (
  raw: string,
  ctx: FindingContext,
  account: string,
  push: (f: ConservationOutflowFinding) => void
) => bigint | undefined;

const parseState = (
  state: PoolAccountingState,
  ctx: FindingContext,
  push: (f: ConservationOutflowFinding) => void,
  parseUint: ParseUintFn
): ParsedState | undefined => {
  const vault = parseUint(state.vault, ctx, "vault", push);
  const trackedVault = parseUint(state.trackedVault, ctx, "trackedVault", push);
  const hardReserve = parseUint(state.hardReserve, ctx, "hardReserve", push);
  const owed = parseUint(state.owed, ctx, "owed", push);
  const fees = parseUint(state.fees, ctx, "fees", push);
  const peakPayout = parseUint(state.peakPayout, ctx, "peakPayout", push);
  const cuts = parseUint(state.cuts, ctx, "cuts", push);
  const totalStakes = parseUint(state.totalStakes, ctx, "totalStakes", push);
  const sponsorVault =
    state.sponsorVault === undefined
      ? undefined
      : parseUint(state.sponsorVault, ctx, "sponsorVault", push);
  const rawPool = rawPoolOf(state);
  const lp =
    rawPool === undefined ? 0n : parseUint(rawPool.lp, ctx, "lp", push);
  const supply =
    rawPool === undefined ? 0n : parseUint(rawPool.supply, ctx, "supply", push);
  if (
    vault === undefined ||
    trackedVault === undefined ||
    hardReserve === undefined ||
    owed === undefined ||
    fees === undefined ||
    peakPayout === undefined ||
    cuts === undefined ||
    totalStakes === undefined ||
    (state.sponsorVault !== undefined && sponsorVault === undefined) ||
    lp === undefined ||
    supply === undefined
  )
    return undefined;
  return {
    vault,
    trackedVault,
    hardReserve,
    owed,
    fees,
    peakPayout,
    cuts,
    totalStakes,
    sponsorVault,
    pool: rawPool === undefined ? undefined : { ...rawPool, lp, supply },
  };
};

const parsePolicy = (
  policy: {
    readonly rollingWindowMs: number;
    readonly perWalletSlotOutflowCap: string;
    readonly globalSlotOutflowCap: string;
    readonly perWalletSlotOpCap: number;
    readonly globalSlotOpCap: number;
    readonly perWalletRollingOutflowCap: string;
    readonly globalRollingOutflowCap: string;
    readonly perWalletRollingOpCap: number;
    readonly globalRollingOpCap: number;
    readonly perWalletUtcDayOutflowCap?: string | undefined;
    readonly globalUtcDayOutflowCap?: string | undefined;
    readonly sponsorPerWalletSlotCap?: string | undefined;
    readonly sponsorGlobalSlotCap?: string | undefined;
    readonly sponsorPerWalletRollingCap?: string | undefined;
    readonly sponsorGlobalRollingCap?: string | undefined;
  },
  push: (f: ConservationOutflowFinding) => void,
  parseUint: ParseUintFn
): ParsedPolicy | undefined => {
  const ctx: FindingContext = {
    opIndex: -1,
    slot: 0,
    timestampMs: 0,
    actor: "<policy>",
  };
  const opt = (val: string | undefined, name: string) =>
    val === undefined ? undefined : parseUint(val, ctx, name, push);
  const perWalletSlotOutflowCap = parseUint(
    policy.perWalletSlotOutflowCap,
    ctx,
    "policy.perWalletSlotOutflowCap",
    push
  );
  const globalSlotOutflowCap = parseUint(
    policy.globalSlotOutflowCap,
    ctx,
    "policy.globalSlotOutflowCap",
    push
  );
  const perWalletRollingOutflowCap = parseUint(
    policy.perWalletRollingOutflowCap,
    ctx,
    "policy.perWalletRollingOutflowCap",
    push
  );
  const globalRollingOutflowCap = parseUint(
    policy.globalRollingOutflowCap,
    ctx,
    "policy.globalRollingOutflowCap",
    push
  );
  const perWalletUtcDayOutflowCap = opt(
    policy.perWalletUtcDayOutflowCap,
    "policy.perWalletUtcDayOutflowCap"
  );
  const globalUtcDayOutflowCap = opt(
    policy.globalUtcDayOutflowCap,
    "policy.globalUtcDayOutflowCap"
  );
  const sponsorPerWalletSlotCap = opt(
    policy.sponsorPerWalletSlotCap,
    "policy.sponsorPerWalletSlotCap"
  );
  const sponsorGlobalSlotCap = opt(
    policy.sponsorGlobalSlotCap,
    "policy.sponsorGlobalSlotCap"
  );
  const sponsorPerWalletRollingCap = opt(
    policy.sponsorPerWalletRollingCap,
    "policy.sponsorPerWalletRollingCap"
  );
  const sponsorGlobalRollingCap = opt(
    policy.sponsorGlobalRollingCap,
    "policy.sponsorGlobalRollingCap"
  );
  if (
    perWalletSlotOutflowCap === undefined ||
    globalSlotOutflowCap === undefined ||
    perWalletRollingOutflowCap === undefined ||
    globalRollingOutflowCap === undefined ||
    (policy.perWalletUtcDayOutflowCap !== undefined &&
      perWalletUtcDayOutflowCap === undefined) ||
    (policy.globalUtcDayOutflowCap !== undefined &&
      globalUtcDayOutflowCap === undefined) ||
    (policy.sponsorPerWalletSlotCap !== undefined &&
      sponsorPerWalletSlotCap === undefined) ||
    (policy.sponsorGlobalSlotCap !== undefined &&
      sponsorGlobalSlotCap === undefined) ||
    (policy.sponsorPerWalletRollingCap !== undefined &&
      sponsorPerWalletRollingCap === undefined) ||
    (policy.sponsorGlobalRollingCap !== undefined &&
      sponsorGlobalRollingCap === undefined)
  )
    return undefined;
  return {
    rollingWindowMs: policy.rollingWindowMs,
    perWalletSlotOutflowCap,
    globalSlotOutflowCap,
    perWalletSlotOpCap: policy.perWalletSlotOpCap,
    globalSlotOpCap: policy.globalSlotOpCap,
    perWalletRollingOutflowCap,
    globalRollingOutflowCap,
    perWalletRollingOpCap: policy.perWalletRollingOpCap,
    globalRollingOpCap: policy.globalRollingOpCap,
    perWalletUtcDayOutflowCap,
    globalUtcDayOutflowCap,
    sponsorPerWalletSlotCap,
    sponsorGlobalSlotCap,
    sponsorPerWalletRollingCap,
    sponsorGlobalRollingCap,
  };
};

const checkMonotonic = (
  op: ConservationTransition,
  prevSlot: number | undefined,
  prevTimestampMs: number | undefined,
  ctx: FindingContext,
  push: (f: ConservationOutflowFinding) => void
): void => {
  if (prevSlot !== undefined && op.slot < prevSlot)
    push({
      ...ctx,
      account: "slot",
      expected: `>= ${String(prevSlot)}`,
      actual: String(op.slot),
      excess: String(prevSlot - op.slot),
      code: "non-monotonic-slot",
      message: `Transition slot ${String(op.slot)} regressed below prior slot ${String(prevSlot)}`,
    });
  if (prevTimestampMs !== undefined && op.timestampMs < prevTimestampMs)
    push({
      ...ctx,
      account: "timestampMs",
      expected: `>= ${String(prevTimestampMs)}`,
      actual: String(op.timestampMs),
      excess: String(prevTimestampMs - op.timestampMs),
      code: "non-monotonic-timestamp",
      message: `Transition timestamp ${String(op.timestampMs)} regressed below prior timestamp ${String(prevTimestampMs)}`,
    });
};

const parseTransitionFields = (
  op: ConservationTransition,
  ctx: FindingContext,
  push: (f: ConservationOutflowFinding) => void,
  parseUint: ParseUintFn
) => {
  const inflow = parseUint(op.inflow ?? "0", ctx, "inflow", push);
  const outflow = parseUint(op.outflow ?? "0", ctx, "outflow", push);
  const sponsorInflow = parseUint(
    op.sponsorInflow ?? "0",
    ctx,
    "sponsorInflow",
    push
  );
  const sponsorOutflow = parseUint(
    op.sponsorOutflow ?? "0",
    ctx,
    "sponsorOutflow",
    push
  );
  const expectedOutflow =
    op.expectedOutflow === undefined
      ? undefined
      : parseUint(op.expectedOutflow, ctx, "expectedOutflow", push);
  const shares =
    op.shares === undefined
      ? undefined
      : parseUint(op.shares, ctx, "shares", push);
  const fairBid =
    op.fairBid === undefined
      ? undefined
      : parseUint(op.fairBid, ctx, "fairBid", push);
  const after = parseState(op.after, ctx, push, parseUint);
  if (
    inflow === undefined ||
    outflow === undefined ||
    sponsorInflow === undefined ||
    sponsorOutflow === undefined ||
    (op.expectedOutflow !== undefined && expectedOutflow === undefined) ||
    (op.shares !== undefined && shares === undefined) ||
    (op.fairBid !== undefined && fairBid === undefined) ||
    after === undefined
  )
    return undefined;
  return {
    inflow,
    outflow,
    sponsorInflow,
    sponsorOutflow,
    expectedOutflow,
    shares,
    fairBid,
    after,
  };
};

const checkDonateVaultCore = (args: {
  readonly prev: ParsedState;
  readonly after: ParsedState;
  readonly inflow: bigint;
  readonly outflow: bigint;
  readonly sponsorInflow: bigint;
  readonly sponsorOutflow: bigint;
  readonly ctx: FindingContext;
  readonly push: (f: ConservationOutflowFinding) => void;
}): void => {
  const {
    prev,
    after,
    inflow,
    outflow,
    sponsorInflow,
    sponsorOutflow,
    ctx,
    push,
  } = args;
  if (inflow === 0n)
    push({
      ...ctx,
      account: "vault",
      expected: "> 0",
      actual: "0",
      excess: "0",
      code: "invalid-amount",
      message: "External vault donation must have positive inflow",
    });
  if (outflow > 0n || sponsorInflow > 0n || sponsorOutflow > 0n)
    push({
      ...ctx,
      account: "vault",
      expected: "0",
      actual: (outflow + sponsorInflow + sponsorOutflow).toString(),
      excess: (outflow + sponsorInflow + sponsorOutflow).toString(),
      code: "donated-vault-accounting-drift",
      message: "External vault donation must not emit vault or sponsor flows",
    });
  const expectedVault = checkedAdd(prev.vault, inflow, ctx, "vault", push);
  if (expectedVault !== undefined && after.vault !== expectedVault)
    push({
      ...ctx,
      account: "vault",
      expected: expectedVault.toString(),
      actual: after.vault.toString(),
      excess: (after.vault > expectedVault
        ? after.vault - expectedVault
        : expectedVault - after.vault
      ).toString(),
      code: "conservation-violation",
      message: "Vault balance after donation did not match prev.vault + inflow",
    });
  if (
    after.trackedVault !== prev.trackedVault ||
    after.hardReserve !== prev.hardReserve ||
    after.owed !== prev.owed ||
    after.fees !== prev.fees ||
    after.peakPayout !== prev.peakPayout ||
    after.cuts !== prev.cuts ||
    after.totalStakes !== prev.totalStakes
  )
    push({
      ...ctx,
      account: "trackedVault",
      expected: canonicalJson([
        prev.trackedVault.toString(),
        prev.hardReserve.toString(),
        prev.owed.toString(),
        prev.fees.toString(),
        prev.peakPayout.toString(),
        prev.cuts.toString(),
        prev.totalStakes.toString(),
      ]),
      actual: canonicalJson([
        after.trackedVault.toString(),
        after.hardReserve.toString(),
        after.owed.toString(),
        after.fees.toString(),
        after.peakPayout.toString(),
        after.cuts.toString(),
        after.totalStakes.toString(),
      ]),
      excess: "0",
      code: "donated-vault-accounting-drift",
      message:
        "External vault donation corrupted tracked vault or reserve accounting",
    });
};

const checkTrackedAndKindConservation = (args: {
  readonly op: ConservationTransition;
  readonly prev: ParsedState;
  readonly after: ParsedState;
  readonly inflow: bigint;
  readonly outflow: bigint;
  readonly expectedOutflow: bigint | undefined;
  readonly account: string;
  readonly ctx: FindingContext;
  readonly push: (f: ConservationOutflowFinding) => void;
}): void => {
  const {
    op,
    prev,
    after,
    inflow,
    outflow,
    expectedOutflow,
    account,
    ctx,
    push,
  } = args;
  const trackedPlusIn = checkedAdd(
    prev.trackedVault,
    inflow,
    ctx,
    "trackedVault",
    push
  );
  if (trackedPlusIn !== undefined) {
    if (trackedPlusIn < outflow)
      push({
        ...ctx,
        account: "trackedVault",
        expected: `<= ${trackedPlusIn.toString()}`,
        actual: outflow.toString(),
        excess: (outflow - trackedPlusIn).toString(),
        code: "conservation-violation",
        message: "Outflow exceeds tracked vault balance",
      });
    else {
      const expectedTracked = trackedPlusIn - outflow;
      if (after.trackedVault < expectedTracked)
        push({
          ...ctx,
          account: "trackedVault",
          expected: expectedTracked.toString(),
          actual: after.trackedVault.toString(),
          excess: (expectedTracked - after.trackedVault).toString(),
          code: "rounding-dust-leak",
          message:
            "Unaccounted tracked vault balance loss or rounding dust leak",
        });
      else if (after.trackedVault > expectedTracked)
        push({
          ...ctx,
          account: "trackedVault",
          expected: expectedTracked.toString(),
          actual: after.trackedVault.toString(),
          excess: (after.trackedVault - expectedTracked).toString(),
          code: "conservation-violation",
          message: "Tracked vault balance inflated above exact conservation",
        });
    }
  }
  if (expectedOutflow !== undefined && outflow > expectedOutflow)
    push({
      ...ctx,
      account,
      expected: expectedOutflow.toString(),
      actual: outflow.toString(),
      excess: (outflow - expectedOutflow).toString(),
      code: "rounding-dust-leak",
      message: "Actual outflow exceeded exact integer expectedOutflow",
    });
  if (op.kind === "claim") {
    if (outflow > prev.owed)
      push({
        ...ctx,
        account: "owed",
        expected: `<= ${prev.owed.toString()}`,
        actual: outflow.toString(),
        excess: (outflow - prev.owed).toString(),
        code: "conservation-violation",
        message: "Claim outflow exceeds owed liability balance",
      });
    else if (after.owed !== prev.owed - outflow)
      push({
        ...ctx,
        account: "owed",
        expected: (prev.owed - outflow).toString(),
        actual: after.owed.toString(),
        excess: (after.owed > prev.owed - outflow
          ? after.owed - (prev.owed - outflow)
          : prev.owed - outflow - after.owed
        ).toString(),
        code: "conservation-violation",
        message: "Claim did not decrement owed liability by exact outflow",
      });
  }
  if (op.kind === "withdrawFee") {
    if (outflow > prev.fees)
      push({
        ...ctx,
        account: "fees",
        expected: `<= ${prev.fees.toString()}`,
        actual: outflow.toString(),
        excess: (outflow - prev.fees).toString(),
        code: "conservation-violation",
        message: "Fee withdrawal outflow exceeds accrued fees balance",
      });
    else if (after.fees !== prev.fees - outflow)
      push({
        ...ctx,
        account: "fees",
        expected: (prev.fees - outflow).toString(),
        actual: after.fees.toString(),
        excess: (after.fees > prev.fees - outflow
          ? after.fees - (prev.fees - outflow)
          : prev.fees - outflow - after.fees
        ).toString(),
        code: "conservation-violation",
        message:
          "Fee withdrawal did not decrement accrued fees by exact outflow",
      });
  }
};

export const coEvalOps = {
  parseState,
  parsePolicy,
  checkMonotonic,
  parseTransitionFields,
  checkDonateVaultCore,
  checkTrackedAndKindConservation,
};
