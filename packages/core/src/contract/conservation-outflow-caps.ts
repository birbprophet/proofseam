import * as Arr from "effect/Array";

import {
  type ConservationOutflowFinding,
  coSchemaOps,
  type FindingContext,
  type ParsedPolicy,
  type RecordedOutflowEvent,
} from "./conservation-outflow-schema.ts";

const { sumBigInt } = coSchemaOps;

const checkSlotCaps = (
  event: RecordedOutflowEvent,
  history: ReadonlyArray<RecordedOutflowEvent>,
  policy: ParsedPolicy,
  ctx: FindingContext,
  account: string,
  push: (f: ConservationOutflowFinding) => void
) => {
  const slotGlobal = Arr.filter(history, (e) => e.slot === event.slot);
  const slotWallet = Arr.filter(slotGlobal, (e) => e.actor === event.actor);
  const slotWalletOutflow = sumBigInt(Arr.map(slotWallet, (e) => e.outflow));
  const slotGlobalOutflow = sumBigInt(Arr.map(slotGlobal, (e) => e.outflow));
  if (slotWalletOutflow > policy.perWalletSlotOutflowCap)
    push({
      ...ctx,
      account,
      expected: policy.perWalletSlotOutflowCap.toString(),
      actual: slotWalletOutflow.toString(),
      excess: (slotWalletOutflow - policy.perWalletSlotOutflowCap).toString(),
      code: "per-wallet-slot-outflow-exceeded",
      message: `Wallet ${event.actor} exceeded single-slot outflow cap at slot ${String(event.slot)}`,
    });
  if (slotGlobalOutflow > policy.globalSlotOutflowCap)
    push({
      ...ctx,
      account,
      expected: policy.globalSlotOutflowCap.toString(),
      actual: slotGlobalOutflow.toString(),
      excess: (slotGlobalOutflow - policy.globalSlotOutflowCap).toString(),
      code: "global-slot-outflow-exceeded",
      message: `Global single-slot outflow cap exceeded at slot ${String(event.slot)}`,
    });
  if (slotWallet.length > policy.perWalletSlotOpCap)
    push({
      ...ctx,
      account,
      expected: String(policy.perWalletSlotOpCap),
      actual: String(slotWallet.length),
      excess: String(slotWallet.length - policy.perWalletSlotOpCap),
      code: "per-wallet-slot-op-cap-exceeded",
      message: `Wallet ${event.actor} exceeded single-slot outflow op cap at slot ${String(event.slot)}`,
    });
  if (slotGlobal.length > policy.globalSlotOpCap)
    push({
      ...ctx,
      account,
      expected: String(policy.globalSlotOpCap),
      actual: String(slotGlobal.length),
      excess: String(slotGlobal.length - policy.globalSlotOpCap),
      code: "global-slot-op-cap-exceeded",
      message: `Global single-slot outflow op cap exceeded at slot ${String(event.slot)}`,
    });
  return { slotGlobal, slotWallet };
};

const checkRollingAndSponsorCaps = (args: {
  readonly event: RecordedOutflowEvent;
  readonly history: ReadonlyArray<RecordedOutflowEvent>;
  readonly windowGlobal: ReadonlyArray<RecordedOutflowEvent>;
  readonly slotGlobal: ReadonlyArray<RecordedOutflowEvent>;
  readonly slotWallet: ReadonlyArray<RecordedOutflowEvent>;
  readonly policy: ParsedPolicy;
  readonly ctx: FindingContext;
  readonly account: string;
  readonly push: (f: ConservationOutflowFinding) => void;
  readonly onWalletRollingExceed: (
    walletSpansMidnight: boolean,
    dayWalletOutflow: bigint,
    rollingWalletOutflow: bigint,
    excess: string
  ) => void;
}): void => {
  const {
    event,
    history,
    windowGlobal,
    slotGlobal,
    slotWallet,
    policy,
    ctx,
    account,
    push,
    onWalletRollingExceed,
  } = args;
  const windowWallet = Arr.filter(windowGlobal, (e) => e.actor === event.actor);
  const dayGlobal = Arr.filter(history, (e) => e.utcDay === event.utcDay);
  const dayWallet = Arr.filter(dayGlobal, (e) => e.actor === event.actor);

  const rollingWalletOutflow = sumBigInt(
    Arr.map(windowWallet, (e) => e.outflow)
  );
  const rollingGlobalOutflow = sumBigInt(
    Arr.map(windowGlobal, (e) => e.outflow)
  );
  const dayWalletOutflow = sumBigInt(Arr.map(dayWallet, (e) => e.outflow));
  const dayGlobalOutflow = sumBigInt(Arr.map(dayGlobal, (e) => e.outflow));
  const walletSpansMidnight = Arr.some(
    windowWallet,
    (e) => e.utcDay < event.utcDay
  );
  const globalSpansMidnight = Arr.some(
    windowGlobal,
    (e) => e.utcDay < event.utcDay
  );

  if (rollingWalletOutflow > policy.perWalletRollingOutflowCap) {
    const excess = (
      rollingWalletOutflow - policy.perWalletRollingOutflowCap
    ).toString();
    push({
      ...ctx,
      account,
      expected: policy.perWalletRollingOutflowCap.toString(),
      actual: rollingWalletOutflow.toString(),
      excess,
      code: "per-wallet-rolling-outflow-exceeded",
      message: `Wallet ${event.actor} exceeded rolling-window outflow cap`,
    });
    onWalletRollingExceed(
      walletSpansMidnight,
      dayWalletOutflow,
      rollingWalletOutflow,
      excess
    );
  }
  if (rollingGlobalOutflow > policy.globalRollingOutflowCap) {
    const excess = (
      rollingGlobalOutflow - policy.globalRollingOutflowCap
    ).toString();
    push({
      ...ctx,
      account,
      expected: policy.globalRollingOutflowCap.toString(),
      actual: rollingGlobalOutflow.toString(),
      excess,
      code: "global-rolling-outflow-exceeded",
      message: "Global rolling-window outflow cap exceeded",
    });
    if (
      globalSpansMidnight &&
      dayGlobalOutflow <= policy.globalRollingOutflowCap
    )
      push({
        ...ctx,
        account,
        expected: policy.globalRollingOutflowCap.toString(),
        actual: rollingGlobalOutflow.toString(),
        excess,
        code: "utc-midnight-straddle-outflow-exceeded",
        message:
          "Global outflow triggered UTC-midnight rolling-window double-spend",
      });
  }
  if (windowWallet.length > policy.perWalletRollingOpCap)
    push({
      ...ctx,
      account,
      expected: String(policy.perWalletRollingOpCap),
      actual: String(windowWallet.length),
      excess: String(windowWallet.length - policy.perWalletRollingOpCap),
      code: "per-wallet-rolling-op-cap-exceeded",
      message: `Wallet ${event.actor} exceeded rolling-window outflow op cap`,
    });
  if (windowGlobal.length > policy.globalRollingOpCap)
    push({
      ...ctx,
      account,
      expected: String(policy.globalRollingOpCap),
      actual: String(windowGlobal.length),
      excess: String(windowGlobal.length - policy.globalRollingOpCap),
      code: "global-rolling-op-cap-exceeded",
      message: "Global rolling-window outflow op cap exceeded",
    });
  if (
    policy.perWalletUtcDayOutflowCap !== undefined &&
    dayWalletOutflow > policy.perWalletUtcDayOutflowCap
  )
    push({
      ...ctx,
      account,
      expected: policy.perWalletUtcDayOutflowCap.toString(),
      actual: dayWalletOutflow.toString(),
      excess: (dayWalletOutflow - policy.perWalletUtcDayOutflowCap).toString(),
      code: "per-wallet-utc-day-outflow-exceeded",
      message: `Wallet ${event.actor} exceeded UTC-day outflow cap`,
    });
  if (
    policy.globalUtcDayOutflowCap !== undefined &&
    dayGlobalOutflow > policy.globalUtcDayOutflowCap
  )
    push({
      ...ctx,
      account,
      expected: policy.globalUtcDayOutflowCap.toString(),
      actual: dayGlobalOutflow.toString(),
      excess: (dayGlobalOutflow - policy.globalUtcDayOutflowCap).toString(),
      code: "global-utc-day-outflow-exceeded",
      message: "Global UTC-day outflow cap exceeded",
    });

  const slotWalletSponsor = sumBigInt(
    Arr.map(slotWallet, (e) => e.sponsorOutflow)
  );
  const slotGlobalSponsor = sumBigInt(
    Arr.map(slotGlobal, (e) => e.sponsorOutflow)
  );
  const rollingWalletSponsor = sumBigInt(
    Arr.map(windowWallet, (e) => e.sponsorOutflow)
  );
  const rollingGlobalSponsor = sumBigInt(
    Arr.map(windowGlobal, (e) => e.sponsorOutflow)
  );
  const dayWalletSponsor = sumBigInt(
    Arr.map(dayWallet, (e) => e.sponsorOutflow)
  );
  const dayGlobalSponsor = sumBigInt(
    Arr.map(dayGlobal, (e) => e.sponsorOutflow)
  );

  if (
    policy.sponsorPerWalletSlotCap !== undefined &&
    slotWalletSponsor > policy.sponsorPerWalletSlotCap
  )
    push({
      ...ctx,
      account: "sponsorVault",
      expected: policy.sponsorPerWalletSlotCap.toString(),
      actual: slotWalletSponsor.toString(),
      excess: (slotWalletSponsor - policy.sponsorPerWalletSlotCap).toString(),
      code: "sponsor-outflow-cap-exceeded",
      message: `Wallet ${event.actor} exceeded per-slot sponsor outflow cap`,
    });
  if (
    policy.sponsorGlobalSlotCap !== undefined &&
    slotGlobalSponsor > policy.sponsorGlobalSlotCap
  )
    push({
      ...ctx,
      account: "sponsorVault",
      expected: policy.sponsorGlobalSlotCap.toString(),
      actual: slotGlobalSponsor.toString(),
      excess: (slotGlobalSponsor - policy.sponsorGlobalSlotCap).toString(),
      code: "sponsor-outflow-cap-exceeded",
      message: "Global per-slot sponsor outflow cap exceeded",
    });
  if (
    policy.sponsorPerWalletRollingCap !== undefined &&
    rollingWalletSponsor > policy.sponsorPerWalletRollingCap
  ) {
    const excess = (
      rollingWalletSponsor - policy.sponsorPerWalletRollingCap
    ).toString();
    push({
      ...ctx,
      account: "sponsorVault",
      expected: policy.sponsorPerWalletRollingCap.toString(),
      actual: rollingWalletSponsor.toString(),
      excess,
      code: "sponsor-outflow-cap-exceeded",
      message: `Wallet ${event.actor} exceeded rolling-window sponsor outflow cap`,
    });
    if (
      walletSpansMidnight &&
      dayWalletSponsor <= policy.sponsorPerWalletRollingCap
    )
      push({
        ...ctx,
        account: "sponsorVault",
        expected: policy.sponsorPerWalletRollingCap.toString(),
        actual: rollingWalletSponsor.toString(),
        excess,
        code: "utc-midnight-straddle-outflow-exceeded",
        message: `Wallet ${event.actor} triggered UTC-midnight rolling-window sponsor drain`,
      });
  }
  if (
    policy.sponsorGlobalRollingCap !== undefined &&
    rollingGlobalSponsor > policy.sponsorGlobalRollingCap
  ) {
    const excess = (
      rollingGlobalSponsor - policy.sponsorGlobalRollingCap
    ).toString();
    push({
      ...ctx,
      account: "sponsorVault",
      expected: policy.sponsorGlobalRollingCap.toString(),
      actual: rollingGlobalSponsor.toString(),
      excess,
      code: "sponsor-outflow-cap-exceeded",
      message: "Global rolling-window sponsor outflow cap exceeded",
    });
    if (
      globalSpansMidnight &&
      dayGlobalSponsor <= policy.sponsorGlobalRollingCap
    )
      push({
        ...ctx,
        account: "sponsorVault",
        expected: policy.sponsorGlobalRollingCap.toString(),
        actual: rollingGlobalSponsor.toString(),
        excess,
        code: "utc-midnight-straddle-outflow-exceeded",
        message:
          "Global sponsor outflow triggered UTC-midnight rolling-window drain",
      });
  }
};

export const coCapsOps = {
  checkSlotCaps,
  checkRollingAndSponsorCaps,
};
