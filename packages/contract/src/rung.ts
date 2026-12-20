import { dual } from "effect/Function";
import * as S from "effect/Schema";

import type { TrustStatus } from "./trust.ts";

export const ASSURANCE_RUNGS = [
  "Differential",
  "SMT-Bounded",
  "Kernel-Proven",
] as const;
export const AssuranceRung = S.Literals(ASSURANCE_RUNGS);
export type AssuranceRung = typeof AssuranceRung.Type;

const RUNG_RANK = {
  Differential: 1,
  "SMT-Bounded": 2,
  "Kernel-Proven": 3,
} as const satisfies Record<AssuranceRung, number>;

export const RUNG_TRUST_FLOOR = {
  Differential: "reviewed",
  "SMT-Bounded": "enforced",
  "Kernel-Proven": "proved",
} as const satisfies Record<AssuranceRung, TrustStatus>;

export const rungRank = (rung: AssuranceRung): number => RUNG_RANK[rung];

export const satisfiesRung: {
  (required: AssuranceRung): (actual: AssuranceRung) => boolean;
  (actual: AssuranceRung, required: AssuranceRung): boolean;
} = dual(
  2,
  (actual: AssuranceRung, required: AssuranceRung): boolean =>
    RUNG_RANK[actual] >= RUNG_RANK[required]
);
