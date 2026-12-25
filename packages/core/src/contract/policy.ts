import * as Arr from "effect/Array";
import * as Order from "effect/Order";
import * as S from "effect/Schema";

import {
  digestOf,
  Pos,
  Sha256Digest as H,
  strictlySortedStrings,
  WellFormedString as NE,
} from "./text.ts";

const { Struct: St, Array: A, Literals: Lit, makeFilter: F } = S;

export const SandboxMode = Lit(["strict", "auto", "off"]);
export type SandboxMode = typeof SandboxMode.Type;
export const NonVacuityMode = Lit(["refute-vacuous", "require-witness"]);
export type NonVacuityMode = typeof NonVacuityMode.Type;

const PolicyLeanDep = St({
  root: NE,
  sha256: S.NullOr(H),
  meta: S.Boolean,
});
const PolicyFields = {
  maxTcbLoc: Pos,
  leanDeps: A(PolicyLeanDep),
  sandboxMode: SandboxMode,
  allowAxioms: A(NE),
  vacuityMode: NonVacuityMode,
};
const PolicyParams = St(PolicyFields);
type PolicyParams = typeof PolicyParams.Type;

const digestParams = (p: PolicyParams): H =>
  digestOf("verification-policy/1", [
    p.maxTcbLoc,
    Arr.map(p.leanDeps, (d) => [d.root, d.sha256, d.meta]),
    p.sandboxMode,
    [...p.allowAxioms],
    p.vacuityMode,
  ]);

export const VerificationPolicy = St({
  ...PolicyFields,
  policyDigest: H,
}).check(
  F((p) => {
    if (!strictlySortedStrings(Arr.map(p.leanDeps, (d) => d.root)))
      return "policy leanDeps must be sorted and unique";
    if (!strictlySortedStrings(p.allowAxioms))
      return "policy allowAxioms must be sorted and unique";
    return (
      p.policyDigest === digestParams(p) ||
      "policyDigest does not match the policy"
    );
  })
);
export type VerificationPolicy = typeof VerificationPolicy.Type;

export const makeVerificationPolicy = (
  params: PolicyParams
): VerificationPolicy => {
  const canonical: PolicyParams = {
    maxTcbLoc: params.maxTcbLoc,
    leanDeps: Arr.sortWith(params.leanDeps, (d) => d.root, Order.String),
    sandboxMode: params.sandboxMode,
    allowAxioms: Arr.sort(Arr.dedupe(params.allowAxioms), Order.String),
    vacuityMode: params.vacuityMode,
  };
  return { ...canonical, policyDigest: digestParams(canonical) };
};

const SANDBOX_RANK: Readonly<Record<SandboxMode, number>> = {
  off: 0,
  auto: 1,
  strict: 2,
};
const VACUITY_RANK: Readonly<Record<NonVacuityMode, number>> = {
  "refute-vacuous": 0,
  "require-witness": 1,
};

export const policyWeakenings = ({
  base,
  head,
}: {
  readonly base: VerificationPolicy | undefined;
  readonly head: VerificationPolicy | undefined;
}): ReadonlyArray<string> => {
  if (base === undefined || head === undefined)
    return [
      ...(base === undefined ? ["Base receipt records no policy"] : []),
      ...(head === undefined ? ["Head receipt records no policy"] : []),
    ];
  if (base.policyDigest === head.policyDigest) return [];
  const out: Array<string> = [];
  if (SANDBOX_RANK[head.sandboxMode] < SANDBOX_RANK[base.sandboxMode])
    out.push(
      `Sandbox mode weakened from ${base.sandboxMode} to ${head.sandboxMode}`
    );
  if (VACUITY_RANK[head.vacuityMode] < VACUITY_RANK[base.vacuityMode])
    out.push(
      `Vacuity mode weakened from ${base.vacuityMode} to ${head.vacuityMode}`
    );
  for (const axiom of head.allowAxioms)
    if (!base.allowAxioms.includes(axiom))
      out.push(`Axiom ${axiom} is newly allowed`);
  for (const dep of head.leanDeps)
    if (
      !Arr.some(
        base.leanDeps,
        (d) =>
          d.root === dep.root && d.sha256 === dep.sha256 && d.meta === dep.meta
      )
    )
      out.push(`Dependency root ${dep.root} is new or has another pin`);
  return out;
};
