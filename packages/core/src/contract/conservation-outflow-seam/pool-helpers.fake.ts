import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";

import type { Tape } from "../../tape-replay.fake.ts";
import {
  BASE_MIDNIGHT_MS,
  basePolicy,
  toRawState,
  type Input,
  type SimState,
  type State,
  type Transition,
} from "./fixtures.fake.ts";

export interface PoolSim extends SimState {
  readonly lp: bigint;
  readonly supply: bigint;
  readonly era: number;
  readonly paused: boolean;
  readonly haircut: C.HaircutCurve;
}

export const toRawPool = (s: PoolSim): State => ({
  ...toRawState(s),
  lp: s.lp.toString(),
  supply: s.supply.toString(),
  era: s.era,
  paused: s.paused,
  haircut: s.haircut,
});

export const poolBase = (overrides?: Partial<PoolSim>): PoolSim => {
  const s: PoolSim = {
    vault: 0n,
    trackedVault: 0n,
    hardReserve: 7_500n,
    owed: 500n,
    fees: 100n,
    peakPayout: 7_000n,
    cuts: 500n,
    totalStakes: 5_000n,
    sponsorVault: 1_000n,
    lp: 2_500n,
    supply: 7_000n,
    era: 1,
    paused: false,
    haircut: { startBps: 5000, maxRateBps: 2000 },
    ...overrides,
  };
  const backing = s.lp + s.hardReserve + s.owed + s.fees;
  return {
    ...s,
    vault: overrides?.vault ?? backing,
    trackedVault: overrides?.trackedVault ?? backing,
  };
};

export const NO_BOOK = {
  hardReserve: 0n,
  peakPayout: 0n,
  cuts: 0n,
  totalStakes: 0n,
} as const;

export type PoolOp = Omit<
  Transition,
  "slot" | "timestampMs" | "actor" | "after"
>;

const poolInput = (
  initial: State,
  steps: ReadonlyArray<readonly [PoolOp, State]>
): Input => ({
  schemaVersion: C.CONSERVATION_OUTFLOW_SCHEMA_VERSION,
  initialState: initial,
  policy: basePolicy({
    perWalletSlotOpCap: 50,
    globalSlotOpCap: 50,
    perWalletRollingOpCap: 50,
    globalRollingOpCap: 50,
  }),
  transitions: Arr.map(steps, ([op, after], i) => ({
    ...op,
    slot: 1_000 + i,
    timestampMs: BASE_MIDNIGHT_MS + 1_000 * (i + 1),
    actor: "PoolActor",
    after,
  })),
});

const poolStep = (
  op: PoolOp,
  before: Partial<PoolSim>,
  change: (s: PoolSim) => Partial<PoolSim>
): Input => {
  const prev = poolBase(before);
  return poolInput(toRawPool(prev), [
    [op, toRawPool({ ...prev, ...change(prev) })],
  ]);
};

const pay = (s: PoolSim, amount: bigint) => ({
  vault: s.vault - amount,
  trackedVault: s.trackedVault - amount,
});

const receive = (s: PoolSim, amount: bigint) => pay(s, -amount);

export const genPoolScenario = (t: Tape): Input => {
  let st = poolBase({
    ...NO_BOOK,
    lp: 0n,
    supply: 0n,
    owed: 0n,
    fees: 0n,
    era: t.int(0, 3),
  });
  const initial = toRawPool(st);
  const steps: Array<readonly [PoolOp, State]> = [];
  const go = (op: PoolOp, change: Partial<PoolSim>) => {
    st = { ...st, ...change };
    steps.push([op, toRawPool(st)]);
  };
  const deposit = (amount: bigint, declare: boolean) => {
    const minted =
      st.supply === 0n
        ? amount
        : (amount * st.supply) / (st.lp + st.hardReserve);
    go(
      {
        kind: "deposit",
        inflow: amount.toString(),
        ...(declare ? { shares: minted.toString() } : {}),
      },
      {
        ...receive(st, amount),
        lp: st.lp + amount,
        supply: st.supply + minted,
      }
    );
  };
  deposit(BigInt(t.int(20_000, 90_000)), true);
  const stake = BigInt(t.int(1_000, 5_000));
  const reserve = stake + BigInt(t.int(6_000, 15_000));
  go(
    { kind: "open", inflow: stake.toString() },
    {
      ...receive(st, stake),
      lp: st.lp + stake - reserve,
      hardReserve: reserve,
      peakPayout: reserve - 200n,
      cuts: 200n,
      totalStakes: stake,
    }
  );
  go({ kind: "setPaused" }, { paused: true });
  const early = BigInt(t.int(1_000, 5_000));
  const earlyPaid = (early * st.lp) / st.supply;
  go(
    { kind: "exit", shares: early.toString() },
    {
      lp: st.lp - earlyPaid,
      supply: st.supply - early,
      owed: st.owed + earlyPaid,
    }
  );
  go({ kind: "setPaused" }, { paused: false });
  const startBps = t.int(0, 9_999);
  go(
    { kind: "setHaircut" },
    {
      haircut: {
        startBps,
        maxRateBps: t.int(0, Math.min(9_999, 10_000 - startBps)),
      },
    }
  );
  const donated = BigInt(t.int(1, 900));
  go(
    { kind: "donateVault", inflow: donated.toString() },
    { vault: st.vault + donated }
  );
  deposit(BigInt(t.int(1_000, 9_000)), false);
  const base = st.lp + st.hardReserve;
  const used = (st.hardReserve * 10_000n) / base;
  const start = BigInt(st.haircut.startBps);
  const rate =
    used > start
      ? (BigInt(st.haircut.maxRateBps) * (used - start)) / (10_000n - start)
      : 0n;
  const fairBid = BigInt(t.int(100, 60_000));
  const net = fairBid - (fairBid * rate) / 10_000n;
  const available = st.lp + st.hardReserve - 200n;
  const bid = net < available ? net : available;
  const credited = t.int(0, 1) === 1;
  go(
    {
      kind: "cashOut",
      fairBid: fairBid.toString(),
      ...(credited ? {} : { outflow: bid.toString() }),
    },
    {
      ...NO_BOOK,
      ...(credited ? { owed: st.owed + bid } : pay(st, bid)),
      lp: available - bid,
      fees: st.fees + 200n,
    }
  );
  const claimed = st.owed;
  go(
    { kind: "claim", outflow: claimed.toString() },
    { ...pay(st, claimed), owed: 0n }
  );
  if (st.lp > 0n) {
    const lost = st.lp;
    go(
      { kind: "open", inflow: "0" },
      { lp: 0n, hardReserve: lost, peakPayout: lost }
    );
    go(
      { kind: "settle", outflow: lost.toString() },
      { ...pay(st, lost), ...NO_BOOK }
    );
  }
  go({ kind: "restart" }, { supply: 0n, era: st.era + 1 });
  deposit(BigInt(t.int(1, 9_000)), true);
  go(
    { kind: "exit", shares: st.supply.toString() },
    { lp: 0n, supply: 0n, owed: st.owed + st.lp }
  );
  return poolInput(initial, steps);
};

export const RESTART_BASE = { ...NO_BOOK, lp: 0n } as const;
export const CASH_OUT: PoolOp = {
  kind: "cashOut",
  fairBid: "1000",
  outflow: "900",
};
const cashOut =
  (paid: bigint, credited = 0n) =>
  (s: PoolSim) => ({
    ...pay(s, paid),
    ...NO_BOOK,
    lp: s.lp + 7_000n - paid - credited,
    fees: s.fees + 500n,
    owed: s.owed + credited,
  });
const deposited = (amount: bigint, minted: bigint) => (s: PoolSim) => ({
  ...receive(s, amount),
  lp: s.lp + amount,
  supply: s.supply + minted,
});
const exited = (paid: bigint, burned: bigint) => (s: PoolSim) => ({
  lp: s.lp - paid,
  supply: s.supply - burned,
  owed: s.owed + paid,
});
export const still = () => ({});

export const poolStart = (overrides: Partial<PoolSim>): Input =>
  poolInput(toRawPool(poolBase(overrides)), []);

const withoutFields = (
  op: PoolOp,
  fields: ReadonlyArray<keyof State>,
  side: "both" | "after"
): Input => {
  const strip = (s: State): State => {
    const copy = { ...s };
    for (const field of fields) Reflect.deleteProperty(copy, field);
    return copy;
  };
  const raw = toRawPool(poolBase());
  return poolInput(side === "both" ? strip(raw) : raw, [[op, strip(raw)]]);
};

export const POOL_FIELDS = [
  "lp",
  "supply",
  "era",
  "paused",
  "haircut",
] as const;

export const captureOrphanedLp = (): Input => {
  const initial = poolBase({
    ...NO_BOOK,
    lp: 100n,
    supply: 0n,
    owed: 0n,
    fees: 0n,
  });
  const deposit = {
    ...initial,
    ...receive(initial, 1n),
    lp: 101n,
    supply: 1n,
  };
  const exit = { ...deposit, lp: 0n, supply: 0n, owed: 101n };
  const claim = { ...exit, ...pay(exit, 101n), owed: 0n };
  return poolInput(toRawPool(initial), [
    [{ kind: "deposit", inflow: "1", shares: "1" }, toRawPool(deposit)],
    [{ kind: "exit", shares: "1" }, toRawPool(exit)],
    [{ kind: "claim", outflow: "101" }, toRawPool(claim)],
  ]);
};

const blockedUnderSurplus = (op: PoolOp, paused: boolean): Input =>
  poolStep({ ...op, blocked: true }, { paused, vault: 10_700n }, still);

export const POOL_ACCEPTED: ReadonlyArray<readonly [string, Input]> = [
  ...Arr.map(
    ["open", "cashOut", "deposit"] as const,
    (kind) =>
      [`pausedBlock:${kind}`, blockedUnderSurplus({ kind }, true)] as const
  ),
  ["exactOfferedBid", poolStep(CASH_OUT, {}, cashOut(900n))],
  [
    "creditedOfferedBid",
    poolStep({ kind: "cashOut", fairBid: "1000" }, {}, cashOut(0n, 900n)),
  ],
  [
    "roundedDownMint",
    poolStep({ kind: "deposit", inflow: "999" }, {}, deposited(999n, 699n)),
  ],
  [
    "roundedDownExit",
    poolStep({ kind: "exit", shares: "999" }, {}, exited(356n, 999n)),
  ],
  [
    "pausedExit",
    poolStep(
      { kind: "exit", shares: "999" },
      { paused: true },
      exited(356n, 999n)
    ),
  ],
  [
    "slopeOneCurve",
    poolStart({ haircut: { startBps: 5000, maxRateBps: 5000 } }),
  ],
];

export const poolOps = {
  blockedUnderSurplus,
  cashOut,
  deposited,
  exited,
  pay,
  poolInput,
  poolStep,
  receive,
  withoutFields,
};
