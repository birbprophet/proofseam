import { createHash } from "node:crypto";

import type * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";

export type Receipt = Omit<C.VerificationReceipt, "hmacSha256">;

const present = (name: string, value: unknown) =>
  value === undefined ? [] : [[name, value]];

const TOOLS = ["proofseam-kcheck", "nanoda", "con-leche", "lean"] as const;

const provenanceParts = (p: C.ReceiptProvenance) => [
  "provenance",
  p.gitSha,
  p.gitDirty,
  p.cliFlags,
  p.unitDigest,
  Arr.flatMap(TOOLS, (name) => present(name, p.toolBinaryDigests[name])),
  ...present("vcSetDigest", p.vcSetDigest),
  ...present("solverVersion", p.solverVersion),
];

const vacuityPart = (v: C.TheoremVacuityOutcome) => [
  v.name,
  v.hypothesisCount,
  v.status,
  v.witnessTheorem ?? "",
];

export const referencePremiseTag = (
  premises: ReadonlyArray<C.SurvivingPremise>
): string => {
  const rows = Arr.map(premises, (p) => [p.binder, p.statement, p.digest]);
  const body = JSON.stringify(["proofseam:surviving-premises/1", rows]);
  const digest = createHash("sha256").update(body, "utf8").digest("hex");
  return premises.length === 0
    ? "premises=0"
    : `premises=${String(premises.length)}(sha256:${digest})`;
};

const premiseParts = (claims: Receipt["claims"]) => {
  const rows = Arr.flatMap(claims, ({ name, premises }) =>
    premises === undefined
      ? []
      : [
          [
            name,
            referencePremiseTag(premises),
            Arr.map(premises, (p) => [p.binder, p.statement, p.digest]),
          ],
        ]
  );
  return rows.length === 0 ? [] : [["premises", rows]];
};

export const referenceDigest = (r: Receipt): string => {
  const body = JSON.stringify([
    "proofseam:verification-receipt/1",
    r.moduleName,
    r.specHash,
    r.backend,
    r.toolchain,
    r.tcbLoc,
    r.deBruijnBudgetLoc,
    r.theoremCount,
    Arr.map(r.claims, (c) => [c.name, c.status, c.evidence]),
    ...present("rung", r.rung),
    ...present("mode", r.mode),
    ...present("vacuity", r.vacuity && Arr.map(r.vacuity, vacuityPart)),
    ...premiseParts(r.claims),
    ...present("forbiddenDecls", r.forbiddenDecls),
    ...(r.reusedOleans
      ? [
          [
            "reusedOleans",
            r.reusedOleans.modules,
            r.reusedOleans.sha256,
            Arr.map(r.reusedOleans.metaRoots, (m) => [m.root, m.sha256]),
          ],
        ]
      : []),
    ...present("policy", r.policy?.policyDigest),
    ...(r.provenance ? [provenanceParts(r.provenance)] : []),
  ]);
  return `sha256:${createHash("sha256").update(body, "utf8").digest("hex")}`;
};
