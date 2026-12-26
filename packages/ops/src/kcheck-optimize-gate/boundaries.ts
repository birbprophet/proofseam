import { findAeneasTools } from "@proofseam/core/realize/rust-toolchain";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";

import {
  checkPureModules,
  extractPureModules,
  readPureSources,
  type RealizeReport,
} from "./realize.ts";

export interface RealizeResult {
  readonly ok: boolean;
  readonly status: "unavailable" | "unverified" | "rejected" | "verified";
  readonly reason: string;
  readonly charonPath: string | null;
  readonly aeneasPath: string | null;
  readonly structure?: RealizeReport | undefined;
  readonly extraction?: RealizeReport | undefined;
}

export const evaluateRealizeStatus = (input: {
  readonly charonPath?: string | undefined;
  readonly aeneasPath?: string | undefined;
  readonly leanPaths?: ReadonlyArray<string> | undefined;
}): RealizeResult => {
  const charonPath = input.charonPath ?? null;
  const aeneasPath = input.aeneasPath ?? null;
  const leanCount = input.leanPaths?.length ?? 0;
  if (charonPath === null || aeneasPath === null || leanCount === 0)
    return {
      ok: false,
      status: "unavailable",
      reason: "Charon/Aeneas toolchain unavailable; --realize fails closed",
      charonPath,
      aeneasPath,
    };
  return {
    ok: false,
    status: "unverified",
    reason:
      "Charon/Aeneas extraction runner not configured for proofseam-kcheck-core",
    charonPath,
    aeneasPath,
  };
};

const failedChecks = (report: RealizeReport): ReadonlyArray<string> =>
  Arr.map(
    Arr.filter(report.checks, (c) => !c.ok),
    (c) => `${c.name}: ${c.detail}`
  );

export const settleRealizeResult = (input: {
  readonly tools: RealizeResult;
  readonly structure: RealizeReport;
  readonly extraction?: RealizeReport | undefined;
}): RealizeResult => {
  const { extraction, structure, tools } = input;
  if (!structure.ok)
    return {
      ...tools,
      ok: false,
      status: "rejected",
      reason: Arr.join(failedChecks(structure), "; "),
      structure,
    };
  if (tools.status !== "unverified" || extraction === undefined)
    return { ...tools, ok: false, structure };
  if (!extraction.ok)
    return {
      ...tools,
      ok: false,
      status: "rejected",
      reason: Arr.join(failedChecks(extraction), "; "),
      structure,
      extraction,
    };
  return {
    ...tools,
    ok: true,
    status: "verified",
    reason:
      "level, policy, and nat extract through Charon; contracted functions translate through Aeneas and pass the Lean kernel",
    structure,
    extraction,
  };
};

export const runRealizeCheck = async (
  rootDir: string
): Promise<RealizeResult> => {
  const found = findAeneasTools({ workspaceRoot: rootDir });
  const tools = evaluateRealizeStatus({
    charonPath: found?.charon,
    aeneasPath: found?.aeneas,
    leanPaths: found?.leanPaths,
  });
  const structure = checkPureModules({ sources: readPureSources(rootDir) });
  const extraction =
    structure.ok && tools.status === "unverified"
      ? await Effect.runPromise(extractPureModules({ rootDir }))
      : undefined;
  return settleRealizeResult({ tools, structure, extraction });
};
