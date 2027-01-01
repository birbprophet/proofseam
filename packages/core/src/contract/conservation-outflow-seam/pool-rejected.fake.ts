import type * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";

import { MAX_U128, type Input } from "./fixtures.fake.ts";
import {
  captureOrphanedLp,
  CASH_OUT,
  NO_BOOK,
  POOL_FIELDS,
  poolBase,
  type PoolOp,
  poolOps,
  type PoolSim,
  poolStart,
  RESTART_BASE,
  still,
  toRawPool,
} from "./pool-helpers.fake.ts";

const {
  blockedUnderSurplus,
  cashOut,
  deposited,
  exited,
  pay,
  poolInput,
  poolStep,
  receive,
  withoutFields,
} = poolOps;

export const POOL_REJECTED: ReadonlyArray<
  readonly [string, Input, ReadonlyArray<string>]
> = [
  [
    "fourthBucketInsolvent",
    poolStart({ vault: 10_599n, trackedVault: 10_599n }),
    ["trackedVault:donation-subsidized-insolvency", "vault:solvency-violation"],
  ],
  [
    "fourthBucketDonationSubsidized",
    poolStart({ trackedVault: 10_599n }),
    ["trackedVault:donation-subsidized-insolvency"],
  ],
  [
    "fourthBucketOverflow",
    poolStart({ lp: MAX_U128, vault: MAX_U128, trackedVault: MAX_U128 }),
    ["lp+hardReserve+owed+fees:integer-overflow"],
  ],
  [
    "steepCurve",
    poolStart({ haircut: { startBps: 9999, maxRateBps: 9999 } }),
    ["haircut:invalid-haircut-curve"],
  ],
  [
    "slopeJustAboveOne",
    poolStart({ haircut: { startBps: 5000, maxRateBps: 5001 } }),
    ["haircut:invalid-haircut-curve"],
  ],
  [
    "startAtCeiling",
    poolStart({ haircut: { startBps: 10_000, maxRateBps: 0 } }),
    ["haircut:invalid-haircut-curve"],
  ],
  [
    "fullRateCurve",
    poolStart({ haircut: { startBps: 0, maxRateBps: 10_000 } }),
    ["haircut:invalid-haircut-curve"],
  ],
  [
    "setSteepHaircut",
    poolStep({ kind: "setHaircut" }, {}, () => ({
      haircut: { startBps: 9999, maxRateBps: 9999 },
    })),
    ["haircut:invalid-haircut-curve"],
  ],
  [
    "overOfferedByOne",
    poolStep({ ...CASH_OUT, outflow: "901" }, {}, cashOut(901n)),
    ["offeredBid:cash-out-over-offered"],
  ],
  [
    "overOfferedThroughOwed",
    poolStep(CASH_OUT, {}, cashOut(900n, 1n)),
    ["offeredBid:cash-out-over-offered"],
  ],
  [
    "bidBeyondAvailableLiquidity",
    poolStep(
      { kind: "cashOut", fairBid: "90000", outflow: "9501" },
      {},
      (s) => ({ ...cashOut(9_501n)(s), lp: 0n })
    ),
    [
      "buckets:pool-conservation-violation",
      "offeredBid:cash-out-over-offered",
      "trackedVault:donation-subsidized-insolvency",
      "vault:solvency-violation",
    ],
  ],
  [
    "zeroBid",
    poolStep({ kind: "cashOut", fairBid: "1000" }, {}, cashOut(0n)),
    ["bid:invalid-pool-transition"],
  ],
  [
    "curveWithoutFairBid",
    poolStep({ kind: "cashOut", outflow: "900" }, {}, cashOut(900n)),
    ["fairBid:invalid-pool-transition"],
  ],
  [
    "cashOutRaisesReserve",
    poolStep(CASH_OUT, {}, (s) => ({
      ...pay(s, 900n),
      hardReserve: s.hardReserve + 1n,
      lp: s.lp - 901n,
    })),
    ["available:invalid-pool-transition"],
  ],
  [
    "cashOutDrainsOwed",
    poolStep(CASH_OUT, {}, (s) => ({
      ...cashOut(900n)(s),
      owed: s.owed - 1n,
      lp: s.lp + 6_101n,
    })),
    ["available:invalid-pool-transition"],
  ],
  [
    "cashOutDrainsFees",
    poolStep(CASH_OUT, {}, (s) => ({
      ...pay(s, 900n),
      fees: s.fees - 1n,
      lp: s.lp - 899n,
    })),
    ["available:invalid-pool-transition"],
  ],
  ...Arr.map(
    [
      ["open", { kind: "open" }, still],
      ["cashOut", CASH_OUT, cashOut(900n)],
      ["deposit", { kind: "deposit", inflow: "1000" }, deposited(1_000n, 700n)],
    ] satisfies ReadonlyArray<
      readonly [string, PoolOp, (s: PoolSim) => Partial<PoolSim>]
    >,
    ([name, op, change]) =>
      [
        `paused:${name}`,
        poolStep(op, { paused: true }, change),
        ["paused:paused-operation"],
      ] as const
  ),
  [
    "overMintedByOne",
    poolStep({ kind: "deposit", inflow: "999" }, {}, deposited(999n, 700n)),
    ["supply:share-conservation-violation"],
  ],
  [
    "overDeclaredMint",
    poolStep(
      { kind: "deposit", inflow: "999", shares: "700" },
      {},
      deposited(999n, 699n)
    ),
    ["shares:share-conservation-violation"],
  ],
  [
    "dustDepositMintsNothing",
    poolStep({ kind: "deposit", inflow: "1" }, {}, deposited(1n, 0n)),
    ["minted:invalid-pool-transition"],
  ],
  [
    "depositIntoEmptyRound",
    poolStep(
      { kind: "deposit", inflow: "50" },
      RESTART_BASE,
      deposited(50n, 0n)
    ),
    ["minted:invalid-pool-transition"],
  ],
  [
    "depositSkimmedToFees",
    poolStep({ kind: "deposit", inflow: "1000" }, {}, (s) => ({
      ...deposited(1_000n, 700n)(s),
      lp: s.lp + 999n,
      fees: s.fees + 1n,
    })),
    ["fees:pool-conservation-violation", "lp:pool-conservation-violation"],
  ],
  [
    "exitOverpaidByOne",
    poolStep({ kind: "exit", shares: "999" }, {}, exited(357n, 999n)),
    ["lp:pool-conservation-violation", "owed:pool-conservation-violation"],
  ],
  [
    "exitWithoutBurn",
    poolStep({ kind: "exit", shares: "999" }, {}, exited(356n, 0n)),
    ["supply:share-conservation-violation"],
  ],
  [
    "exitPaysVaultDirectly",
    poolStep({ kind: "exit", shares: "999", outflow: "356" }, {}, (s) => ({
      ...exited(356n, 999n)(s),
      ...pay(s, 356n),
    })),
    [
      "flow:invalid-pool-transition",
      "trackedVault:donation-subsidized-insolvency",
      "vault:solvency-violation",
    ],
  ],
  [
    "exitBeyondSupply",
    poolStep({ kind: "exit", shares: "7001" }, {}, still),
    ["shares:invalid-pool-transition"],
  ],
  [
    "exitZeroShares",
    poolStep({ kind: "exit", shares: "0" }, {}, still),
    ["shares:invalid-pool-transition"],
  ],
  [
    "exitWithoutShares",
    poolStep({ kind: "exit" }, {}, still),
    ["shares:invalid-pool-transition"],
  ],
  [
    "exitDustPaysNothing",
    poolStep({ kind: "exit", shares: "2" }, {}, exited(0n, 2n)),
    ["exitPaid:invalid-pool-transition"],
  ],
  [
    "exitWholeSupplyUnderReserve",
    poolStep({ kind: "exit", shares: "7000" }, {}, exited(2_500n, 7_000n)),
    ["supply:invalid-pool-transition", "supply:unbacked-supply"],
  ],
  ...Arr.map(
    [
      ["reserved", { lp: 0n }, ["supply:unbacked-supply"]],
      ["liquid", NO_BOOK, ["supply:unbacked-supply"]],
      ["unissued", { ...RESTART_BASE, supply: 0n }, []],
    ] satisfies ReadonlyArray<
      readonly [string, Partial<PoolSim>, ReadonlyArray<string>]
    >,
    ([name, before, extra]) =>
      [
        `restartNonEmptyRound:${name}`,
        poolStep({ kind: "restart" }, before, (s) => ({
          supply: 0n,
          era: s.era + 1,
        })),
        ["emptyRound:invalid-pool-transition", ...extra],
      ] as const
  ),
  ...Arr.map(
    [0, 1, 3],
    (era) =>
      [
        `restartEra:${String(era)}`,
        poolStep({ kind: "restart" }, RESTART_BASE, () => ({
          supply: 0n,
          era,
        })),
        ["era:era-violation"],
      ] as const
  ),
  [
    "restartKeepsStaleShares",
    poolStep({ kind: "restart" }, RESTART_BASE, (s) => ({ era: s.era + 1 })),
    ["supply:share-conservation-violation"],
  ],
  [
    "openMovesGovernance",
    poolStep({ kind: "open" }, {}, () => ({
      supply: 7_001n,
      era: 2,
      paused: true,
      haircut: { startBps: 5000, maxRateBps: 1999 },
    })),
    [
      "era:era-violation",
      "haircut:governance-drift",
      "paused:governance-drift",
      "supply:share-conservation-violation",
    ],
  ],
  [
    "setPausedSmugglesHaircut",
    poolStep({ kind: "setPaused" }, {}, () => ({
      paused: true,
      haircut: { startBps: 0, maxRateBps: 0 },
    })),
    ["haircut:governance-drift"],
  ],
  [
    "setHaircutSmugglesUnpause",
    poolStep({ kind: "setHaircut" }, { paused: true }, () => ({
      paused: false,
      haircut: { startBps: 0, maxRateBps: 0 },
    })),
    ["paused:governance-drift"],
  ],
  [
    "settleMintsOwedFromSlack",
    poolStep(
      { kind: "settle" },
      { vault: 11_000n, trackedVault: 11_000n },
      (s) => ({ owed: s.owed + 1n })
    ),
    ["buckets:pool-conservation-violation"],
  ],
  [
    "openReleasesReserve",
    poolStep({ kind: "open" }, { peakPayout: 6_000n }, (s) => ({
      lp: s.lp + 10n,
      hardReserve: s.hardReserve - 10n,
    })),
    ["hardReserve:pool-conservation-violation"],
  ],
  [
    "openReleasesReserveBehindStake",
    poolStep({ kind: "open", inflow: "50" }, { peakPayout: 6_000n }, (s) => ({
      ...receive(s, 50n),
      lp: s.lp + 51n,
      hardReserve: s.hardReserve - 1n,
    })),
    ["hardReserve:pool-conservation-violation"],
  ],
  [
    "openPaysLpOut",
    poolStep({ kind: "open", outflow: "50" }, {}, (s) => ({
      ...pay(s, 50n),
      lp: s.lp - 50n,
    })),
    ["flow:invalid-pool-transition"],
  ],
  [
    "voidPaysReserveOut",
    poolStep({ kind: "void", outflow: "50" }, {}, (s) => ({
      ...pay(s, 50n),
      hardReserve: s.hardReserve - 50n,
      peakPayout: s.peakPayout - 50n,
    })),
    ["flow:invalid-pool-transition"],
  ],
  ...Arr.flatMap(["settle", "void"] as const, (kind) =>
    Arr.map(
      ["owed", "fees", "lp"] as const,
      (bucket) =>
        [
          `externalInflow:${kind}:${bucket}`,
          poolStep({ kind, inflow: "10" }, {}, (s) => ({
            ...receive(s, 10n),
            [bucket]: s[bucket] + 10n,
          })),
          ["flow:invalid-pool-transition"],
        ] as const
    )
  ),
  [
    "cashOutTakesInflow",
    poolStep({ ...CASH_OUT, inflow: "10" }, {}, (s) => ({
      ...cashOut(900n)(s),
      ...pay(s, 890n),
      lp: s.lp + 6_110n,
    })),
    ["flow:invalid-pool-transition"],
  ],
  [
    "mintPricedOnLpOnly",
    poolStep(
      { kind: "deposit", inflow: "1000" },
      {},
      deposited(1_000n, 2_800n)
    ),
    ["supply:share-conservation-violation"],
  ],
  ...Arr.map(
    [
      ["settle", ["released"]],
      ["void", ["released"]],
      ["open", ["owed"]],
      ["withdrawFee", ["lp", "owed"]],
      ["closeAta", ["lp", "owed"]],
    ] satisfies ReadonlyArray<
      readonly [C.ConservationOpKind, ReadonlyArray<string>]
    >,
    ([kind, accounts]) =>
      [
        `drainsLpToOwed:${kind}`,
        poolStep({ kind }, {}, (s) => ({ lp: 0n, owed: s.owed + s.lp })),
        Arr.map(accounts, (a) => `${a}:pool-conservation-violation`),
      ] as const
  ),
  [
    "claimMovesLpToFees",
    poolStep({ kind: "claim", outflow: "500" }, {}, (s) => ({
      ...pay(s, 500n),
      owed: 0n,
      lp: 0n,
      fees: s.fees + s.lp,
    })),
    ["fees:pool-conservation-violation", "lp:pool-conservation-violation"],
  ],
  [
    "donationReachesLp",
    poolStep({ kind: "donateVault", inflow: "5" }, {}, (s) => ({
      vault: s.vault + 5n,
      lp: s.lp + 1n,
      trackedVault: s.trackedVault,
    })),
    [
      "lp:donated-vault-accounting-drift",
      "trackedVault:donation-subsidized-insolvency",
    ],
  ],
  [
    "blockedOpMovesEra",
    poolStep({ kind: "settle", blocked: true }, {}, () => ({ era: 2 })),
    ["vault:conservation-violation"],
  ],
  [
    "termsOnWrongKind",
    poolStep({ kind: "settle", fairBid: "1" }, {}, still),
    ["terms:invalid-pool-transition"],
  ],
  [
    "sharesOnWrongKind",
    poolStep({ kind: "settle", shares: "1" }, {}, still),
    ["terms:invalid-pool-transition"],
  ],
  [
    "malformedTerms",
    poolStep({ kind: "exit", shares: "1.5" }, {}, still),
    ["shares:invalid-amount"],
  ],
  [
    "negativeLp",
    poolInput({ ...toRawPool(poolBase()), lp: "-1" }, []),
    ["lp:negative-amount"],
  ],
  [
    "exitZeroSupply",
    poolStep(
      { kind: "exit", shares: "1" },
      { ...RESTART_BASE, supply: 0n },
      still
    ),
    ["shares:invalid-pool-transition"],
  ],
  [
    "exitPaysFromVaultSlack",
    poolStep(
      { kind: "exit", shares: "999", outflow: "356" },
      { vault: 11_000n, trackedVault: 11_000n },
      (s) => ({ ...exited(356n, 999n)(s), ...pay(s, 356n) })
    ),
    ["flow:invalid-pool-transition"],
  ],
  [
    "donationMovesLpWithinSlack",
    poolStep(
      { kind: "donateVault", inflow: "5" },
      { vault: 11_000n, trackedVault: 11_000n },
      (s) => ({ vault: s.vault + 5n, lp: s.lp + 1n })
    ),
    ["lp:donated-vault-accounting-drift"],
  ],
  [
    "overOfferedAtFullUtilization",
    poolStep({ ...CASH_OUT, outflow: "801" }, { lp: 0n }, cashOut(801n)),
    ["offeredBid:cash-out-over-offered"],
  ],
  [
    "cashOutOmitsFairBidAndDrainsPool",
    poolStep({ kind: "cashOut" }, {}, (s) => ({
      ...NO_BOOK,
      lp: 0n,
      owed: s.owed + s.lp + s.hardReserve,
    })),
    ["fairBid:invalid-pool-transition"],
  ],
  [
    "zeroSupplyOwnsLp",
    poolStart({ ...NO_BOOK, lp: 100n, supply: 0n }),
    ["supply:unbacked-supply"],
  ],
  [
    "zeroSupplyOwnsReserve",
    poolStart({ lp: 0n, supply: 0n }),
    ["supply:unbacked-supply"],
  ],
  [
    "firstDepositCapturesOrphanedLp",
    captureOrphanedLp(),
    ["supply:unbacked-supply"],
  ],
  [
    "pausedClaimStillLocked",
    blockedUnderSurplus({ kind: "claim" }, true),
    ["vault:donated-vault-lock"],
  ],
  [
    "unpausedOpenClaimsPauseReason",
    blockedUnderSurplus({ kind: "open", blockReason: "paused" }, false),
    ["vault:donated-vault-lock"],
  ],
  ...Arr.map(
    POOL_FIELDS,
    (field) =>
      [
        `missing:${field}`,
        withoutFields({ kind: "settle" }, [field], "both"),
        ["pool:incomplete-pool-state"],
      ] as const
  ),
  ...Arr.map(
    POOL_FIELDS,
    (field) =>
      [
        `dropped:${field}`,
        withoutFields({ kind: "settle" }, [field], "after"),
        ["pool:incomplete-pool-state"],
      ] as const
  ),
  ...Arr.map(
    POOL_FIELDS,
    (field) =>
      [
        `alone:${field}`,
        withoutFields(
          { kind: "settle" },
          Arr.filter(POOL_FIELDS, (other) => other !== field),
          "both"
        ),
        ["pool:incomplete-pool-state"],
      ] as const
  ),
  [
    "poolDroppedMidTrace",
    withoutFields({ kind: "settle" }, POOL_FIELDS, "after"),
    ["pool:incomplete-pool-state"],
  ],
  ...Arr.map(
    [
      { kind: "deposit", inflow: "0" },
      { kind: "exit" },
      { kind: "restart" },
      { kind: "setPaused" },
      { kind: "setHaircut" },
      { kind: "settle", shares: "1" },
      { kind: "cashOut", fairBid: "1" },
      { kind: "restart", blocked: true },
    ] satisfies ReadonlyArray<PoolOp>,
    (op) =>
      [
        `legacyTraceWith:${JSON.stringify(op)}`,
        withoutFields(op, POOL_FIELDS, "both"),
        ["pool:incomplete-pool-state"],
      ] as const
  ),
];
