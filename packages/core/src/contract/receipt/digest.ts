import * as Arr from "effect/Array";
import * as Order from "effect/Order";
import * as S from "effect/Schema";

import { Sha256Digest as H, digestOf } from "../text.ts";
import {
  SurfaceClaim,
  premisesEvidence,
  premiseRows,
  ReceiptProvenance,
  TOOL_BINARY_NAMES,
  VerificationReceipt,
} from "./verification.ts";

const claimOrder = Order.Tuple([Order.String, Order.String, Order.String]);
const vacuityOrder = Order.Tuple([
  Order.String,
  Order.Number,
  Order.String,
  Order.String,
]);
const premiseOrder = Order.mapInput(
  Order.Tuple([Order.String, Order.String]),
  ([name, tag]: readonly [string, string, S.Json]) => [name, tag] as const
);
const premisesPart = (
  claims: ReadonlyArray<SurfaceClaim>
): ReadonlyArray<S.Json> => {
  const rows = Arr.flatMap(claims, ({ name, premises }) =>
    premises === undefined
      ? []
      : [[name, premisesEvidence(premises), premiseRows(premises)] as const]
  );
  return rows.length === 0 ? [] : [["premises", Arr.sort(rows, premiseOrder)]];
};
const provenancePart = (p: ReceiptProvenance): ReadonlyArray<S.Json> => [
  "provenance",
  p.gitSha,
  p.gitDirty,
  p.cliFlags,
  p.unitDigest,
  Arr.flatMap(
    TOOL_BINARY_NAMES,
    (name): ReadonlyArray<readonly [string, H]> => {
      const digest = p.toolBinaryDigests[name];
      return digest === undefined ? [] : [[name, digest]];
    }
  ),
  ...(p.vcSetDigest === undefined ? [] : [["vcSetDigest", p.vcSetDigest]]),
  ...(p.solverVersion === undefined
    ? []
    : [["solverVersion", p.solverVersion]]),
];
export const receiptDigest = (r: VerificationReceipt) =>
  digestOf("verification-receipt/1", [
    r.moduleName,
    r.specHash,
    r.backend,
    r.toolchain,
    r.tcbLoc,
    r.deBruijnBudgetLoc,
    r.theoremCount,
    Arr.sort(
      Arr.map(r.claims, (c) => [c.name, c.status, c.evidence] as const),
      claimOrder
    ),
    ...(r.rung === undefined ? [] : [["rung", r.rung]]),
    ...(r.mode === undefined ? [] : [["mode", r.mode]]),
    ...(r.vacuity === undefined
      ? []
      : [
          [
            "vacuity",
            Arr.sort(
              Arr.map(
                r.vacuity,
                (v) =>
                  [
                    v.name,
                    v.hypothesisCount,
                    v.status,
                    v.witnessTheorem ?? "",
                  ] as const
              ),
              vacuityOrder
            ),
          ],
        ]),
    ...premisesPart(r.claims),
    ...(r.forbiddenDecls === undefined
      ? []
      : [["forbiddenDecls", r.forbiddenDecls]]),
    ...(r.reusedOleans === undefined
      ? []
      : [
          [
            "reusedOleans",
            r.reusedOleans.modules,
            r.reusedOleans.sha256,
            Arr.map(r.reusedOleans.metaRoots, (m) => [m.root, m.sha256]),
          ],
        ]),
    ...(r.policy === undefined ? [] : [["policy", r.policy.policyDigest]]),
    ...(r.provenance === undefined ? [] : [provenancePart(r.provenance)]),
  ]);
