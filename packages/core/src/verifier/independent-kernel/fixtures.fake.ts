import * as C from "@proofseam/core/contract";
import type * as IK from "@proofseam/core/verifier/independent-kernel";
import type * as Q from "@proofseam/core/verifier/nanoda-quorum";

export const h = C.sha256Digest;

export const HDR =
  '{"meta":{"exporter":{"name":"lean4export","version":"3.1.0"},"format":{"version":"3.1.0"},"lean":{"githash":"611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9","version":"4.36.0"}}}\n';

export const bind = (payload: string): Q.LeanExportArtifact => ({
  payload,
  expectedDigest: h(payload),
});

export const validExport = (name: string): Q.LeanExportArtifact =>
  bind(
    `${HDR}{"in":1,"str":{"pre":0,"str":"${name}"}}\n{"il":1,"succ":0}\n{"ie":0,"sort":0}\n{"ie":1,"sort":1}\n{"def":{"all":[1],"hints":"abbrev","levelParams":[],"name":1,"safety":"safe","type":1,"value":0}}\n`
  );

export const FORBIDDEN_AXIOMS = [
  "sorryAx",
  "Lean.ofReduceBool",
  "Lean.ofReduceNat",
  "Lean.trustCompiler",
  "Custom.forgedAx",
] as const;

export const REQUIRED = [
  { kernelId: "nanoda-1", kernelFamily: "nanoda", toolchain: "lean" },
  { kernelId: "con-leche-1", kernelFamily: "con-leche", toolchain: "lean" },
] as const;

export const kcheckChecker = (
  command: string
): IK.IndependentKernelBinaryChecker => ({
  kind: "proofseam-kcheck",
  kernelId: "kcheck-1",
  kernelFamily: "proofseam-kcheck",
  command,
});

export const peers = ["nanoda", "con-leche", "con-ron"] as const;

const outputFor = (kind: (typeof peers)[number], n: string) =>
  kind === "nanoda"
    ? `Checked ${n} declarations with no errors\n`
    : `${kind}: accepted ${n} declarations (--verified)\n`;

export const independentKernelOps = { outputFor };
