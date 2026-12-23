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
    ...(r.provenance ? [provenanceParts(r.provenance)] : []),
  ]);
  return `sha256:${createHash("sha256").update(body, "utf8").digest("hex")}`;
};
