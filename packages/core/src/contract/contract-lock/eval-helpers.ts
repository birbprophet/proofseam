import * as Arr from "effect/Array";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { WellFormedString as NE, strict } from "../text.ts";
import { parseWorkflowYaml } from "../workflow-yaml.ts";
import {
  canonicalizeKeys,
  graphOps,
  isJsonObj,
  isUnknownObj,
  manifestTooLargeMessage,
} from "./graph-limits.ts";
import {
  buildContractVerdict,
  type ContractLockFinding,
  type ContractLockVerdict,
  findingOrder,
  GITHUB_PERMISSION_SCOPES,
  PERM_RANK,
  type PermissionMap,
  permRank,
} from "./schema.ts";

const { graphLimitError, hasOwn, manifestSizeExceeded } = graphOps;

const invalidVerdict = (
  target: string,
  message: string,
  baseManifestDigest?: string
): ContractLockVerdict =>
  buildContractVerdict({
    ...(baseManifestDigest === undefined ? {} : { baseManifestDigest }),
    checkedWorkflows: [],
    checkedInvariants: [],
    violations: [{ code: "invalid-manifest", target, message }],
  });

const invalidVerdictWithFindings = (
  violations: ReadonlyArray<ContractLockFinding>,
  baseManifestDigest?: string
): ContractLockVerdict =>
  buildContractVerdict({
    ...(baseManifestDigest === undefined ? {} : { baseManifestDigest }),
    checkedWorkflows: [],
    checkedInvariants: [],
    violations,
  });

const checkPermissionsString = (input: {
  readonly raw: string;
  readonly upperBound: PermissionMap;
  readonly target: string;
  readonly scopeLabel: string;
  readonly violations: Array<ContractLockFinding>;
}): void => {
  if (input.raw === "write-all") {
    for (const scope of GITHUB_PERMISSION_SCOPES) {
      if (permRank(input.upperBound[scope]) < PERM_RANK.write) {
        input.violations.push({
          code: "permission-escalation",
          target: input.target,
          detail: `${input.scopeLabel}:${scope}`,
          message: `${input.scopeLabel} uses write-all exceeding maxPermissions[${scope}]=${input.upperBound[scope] ?? "none"}`,
        });
        return;
      }
    }
    return;
  }
  if (input.raw === "read-all") {
    for (const scope of GITHUB_PERMISSION_SCOPES) {
      if (permRank(input.upperBound[scope]) < PERM_RANK.read) {
        input.violations.push({
          code: "permission-escalation",
          target: input.target,
          detail: `${input.scopeLabel}:${scope}`,
          message: `${input.scopeLabel} uses read-all exceeding maxPermissions[${scope}]=${input.upperBound[scope] ?? "none"}`,
        });
        return;
      }
    }
    return;
  }
  input.violations.push({
    code: "invalid-permissions",
    target: input.target,
    detail: input.scopeLabel,
    message: `${input.scopeLabel} has invalid permissions shorthand: ${input.raw}`,
  });
};

const parseWorkflowDoc = (
  path: string,
  target: string,
  rawYaml: string | undefined,
  violations: Array<ContractLockFinding>
): S.JsonObject | null => {
  if (rawYaml === undefined) {
    violations.push({
      code: "workflow-missing",
      target,
      message: `Locked workflow file missing: ${path}`,
    });
    return null;
  }
  const parsed = parseWorkflowYaml(rawYaml);
  if (Result.isFailure(parsed)) {
    violations.push({
      code: "workflow-parse-error",
      target,
      detail: parsed.failure.code,
      message: `Failed to parse workflow ${path} at line ${String(parsed.failure.line)}: ${parsed.failure.message}`,
    });
    return null;
  }
  const doc = parsed.success;
  if (!isJsonObj(doc)) {
    violations.push({
      code: "workflow-parse-error",
      target,
      message: `Workflow ${path} root must be a YAML mapping`,
    });
    return null;
  }
  return doc;
};

const governanceEntryValidationFindings = <T, I>(
  rawManifest: unknown,
  lockSchema: S.Codec<T, I>,
  targetLabel = "<manifest>"
): ReadonlyArray<ContractLockFinding> => {
  if (!isUnknownObj(rawManifest) || !Rec.has(rawManifest, "governanceFiles"))
    return [];
  const entries = rawManifest["governanceFiles"];
  if (entries === undefined) return [];
  if (!Arr.isArray(entries)) {
    return [
      {
        code: "invalid-manifest",
        target: targetLabel,
        message: "governanceFiles must be an array",
      },
    ];
  }
  const findings: Array<ContractLockFinding> = [];
  for (const entry of entries) {
    const decoded = S.decodeUnknownResult(lockSchema)(
      canonicalizeKeys(entry),
      strict
    );
    if (Result.isFailure(decoded)) {
      const entryPath =
        isUnknownObj(entry) &&
        typeof entry["path"] === "string" &&
        S.is(NE)(entry["path"])
          ? entry["path"]
          : targetLabel;
      findings.push({
        code: "invalid-manifest",
        target: entryPath,
        message: `Invalid governanceFiles entry: ${decoded.failure.message}`,
      });
    }
  }
  return Arr.dedupeWith(
    Arr.sort(findings, findingOrder),
    (a: ContractLockFinding, b: ContractLockFinding) =>
      a.code === b.code &&
      a.target === b.target &&
      a.detail === b.detail &&
      a.message === b.message
  );
};

type DiffPrecheckResult<T> =
  | { readonly ok: true; readonly value: T }
  | { readonly ok: false; readonly verdict: ContractLockVerdict };

const precheckManifestForDiff = <T, I>(args: {
  readonly raw: unknown;
  readonly label: string;
  readonly target: string;
  readonly baseDigest?: string;
  readonly hasForbidden: (v: unknown) => boolean;
  readonly govFindings: (
    v: unknown,
    t: string
  ) => ReadonlyArray<ContractLockFinding>;
  readonly schema: S.Codec<T, I>;
}): DiffPrecheckResult<T> => {
  const err = graphLimitError(args.raw, args.label);
  if (err !== undefined)
    return {
      ok: false,
      verdict: invalidVerdict(args.target, err, args.baseDigest),
    };
  if (args.hasForbidden(args.raw))
    return {
      ok: false,
      verdict: invalidVerdict(
        args.target,
        `${args.label} contains forbidden key`,
        args.baseDigest
      ),
    };
  if (manifestSizeExceeded(args.raw))
    return {
      ok: false,
      verdict: invalidVerdict(
        args.target,
        manifestTooLargeMessage(args.label),
        args.baseDigest
      ),
    };
  const gov = args.govFindings(args.raw, args.target);
  if (gov.length > 0)
    return {
      ok: false,
      verdict: invalidVerdictWithFindings(gov, args.baseDigest),
    };
  const dec = S.decodeUnknownResult(args.schema)(
    canonicalizeKeys(args.raw),
    strict
  );
  if (Result.isFailure(dec))
    return {
      ok: false,
      verdict: invalidVerdict(
        args.target,
        `Invalid ${Str.startsWith("base")(Str.toLowerCase(args.label)) ? "base" : "head"} ContractLockManifest: ${dec.failure.message}`,
        args.baseDigest
      ),
    };
  return { ok: true, value: dec.success };
};

const precheckGateInputJson = (
  parsed: unknown,
  hasForbiddenGateInput: (v: unknown) => boolean,
  govFindings: (v: unknown, t: string) => ReadonlyArray<ContractLockFinding>
): ContractLockVerdict | null => {
  const inputGraphError = graphLimitError(parsed, "Contract-lock gate input");
  if (inputGraphError !== undefined)
    return invalidVerdict("<input>", inputGraphError);
  if (hasForbiddenGateInput(parsed))
    return invalidVerdict(
      "<input>",
      "Contract-lock gate input contains forbidden key"
    );
  if (isJsonObj(parsed)) {
    const rawManifest = hasOwn(parsed, "manifest")
      ? parsed["manifest"]
      : undefined;
    if (manifestSizeExceeded(rawManifest))
      return invalidVerdict("<manifest>", manifestTooLargeMessage());
    const manifestGovernance = govFindings(rawManifest, "<manifest>");
    if (manifestGovernance.length > 0)
      return invalidVerdictWithFindings(manifestGovernance);
    if (hasOwn(parsed, "baseManifest")) {
      const rawBase = parsed["baseManifest"];
      if (rawBase !== undefined && manifestSizeExceeded(rawBase))
        return invalidVerdict(
          "<base-manifest>",
          manifestTooLargeMessage("Base ContractLockManifest")
        );
      const baseGovernance = govFindings(rawBase, "<base-manifest>");
      if (baseGovernance.length > 0)
        return invalidVerdictWithFindings(baseGovernance);
    }
  }
  return null;
};

const checkNonAnchoredWorkflowDiff = (
  bw: {
    readonly id: string;
    readonly path: string;
    readonly requireExplicitWorkflowPermissions: boolean;
    readonly requireExplicitJobPermissions: boolean;
    readonly allowedLocalActions?: boolean | undefined;
    readonly requireCancelInProgress?: boolean | string | undefined;
    readonly maxPermissions: PermissionMap;
    readonly jobMaxPermissions?:
      | Rec.ReadonlyRecord<string, PermissionMap>
      | undefined;
  },
  hw: {
    readonly path: string;
    readonly requireExplicitWorkflowPermissions: boolean;
    readonly requireExplicitJobPermissions: boolean;
    readonly allowedLocalActions?: boolean | undefined;
    readonly requireCancelInProgress?: boolean | string | undefined;
    readonly maxPermissions: PermissionMap;
    readonly jobMaxPermissions?:
      | Rec.ReadonlyRecord<string, PermissionMap>
      | undefined;
  },
  checkPermMono: (input: {
    readonly base: PermissionMap;
    readonly head: PermissionMap;
    readonly target: string;
    readonly label: string;
    readonly violations: Array<ContractLockFinding>;
  }) => void,
  violations: Array<ContractLockFinding>
): void => {
  if (hw.path !== bw.path)
    violations.push({
      code: "workflow-lock-weakened",
      target: bw.id,
      message: `Locked workflow path changed for ${bw.id}: ${bw.path} -> ${hw.path}`,
    });
  if (
    bw.requireExplicitWorkflowPermissions &&
    !hw.requireExplicitWorkflowPermissions
  )
    violations.push({
      code: "workflow-lock-weakened",
      target: bw.id,
      message: `requireExplicitWorkflowPermissions weakened for ${bw.id}`,
    });
  if (bw.requireExplicitJobPermissions && !hw.requireExplicitJobPermissions)
    violations.push({
      code: "workflow-lock-weakened",
      target: bw.id,
      message: `requireExplicitJobPermissions weakened for ${bw.id}`,
    });
  if (bw.allowedLocalActions === false && hw.allowedLocalActions !== false)
    violations.push({
      code: "workflow-lock-weakened",
      target: bw.id,
      message: `allowedLocalActions weakened from false for ${bw.id}`,
    });
  checkPermMono({
    base: bw.maxPermissions,
    head: hw.maxPermissions,
    target: bw.id,
    label: "maxPermissions",
    violations,
  });
  const jobIds = new Set<string>([
    ...Rec.keys(bw.jobMaxPermissions ?? {}),
    ...Rec.keys(hw.jobMaxPermissions ?? {}),
  ]);
  for (const jobId of jobIds) {
    checkPermMono({
      base:
        bw.jobMaxPermissions !== undefined &&
        Rec.has(bw.jobMaxPermissions, jobId)
          ? (bw.jobMaxPermissions[jobId] ?? bw.maxPermissions)
          : bw.maxPermissions,
      head:
        hw.jobMaxPermissions !== undefined &&
        Rec.has(hw.jobMaxPermissions, jobId)
          ? (hw.jobMaxPermissions[jobId] ?? hw.maxPermissions)
          : hw.maxPermissions,
      target: bw.id,
      label: `jobMaxPermissions.${jobId}`,
      violations,
    });
  }
  if (
    bw.requireCancelInProgress !== undefined &&
    hw.requireCancelInProgress !== bw.requireCancelInProgress
  )
    violations.push({
      code: "workflow-lock-weakened",
      target: bw.id,
      message: `requireCancelInProgress changed for ${bw.id}`,
    });
};

const checkObservedDuplicateInvariants = (
  observed: ReadonlyArray<{ readonly id: string }>,
  violations: Array<ContractLockFinding>
): void => {
  const seen = new Set<string>();
  for (const o of observed) {
    if (seen.has(o.id)) {
      violations.push({
        code: "duplicate-observed-invariant",
        target: o.id,
        message: `Duplicate observed invariant entry: ${o.id}`,
      });
    }
    seen.add(o.id);
  }
};

const checkGovStatusNonDigest = (
  path: string,
  observedStatus:
    | { readonly status: "present"; readonly sha256: string }
    | { readonly status: "missing" }
    | {
        readonly status: "symlink-escape";
        readonly message?: string | undefined;
      }
    | { readonly status: "unreadable"; readonly message?: string | undefined }
    | { readonly status: "oversized"; readonly message?: string | undefined }
    | undefined,
  violations: Array<ContractLockFinding>
): boolean => {
  if (observedStatus === undefined || observedStatus.status === "missing") {
    violations.push({
      code: "governance-file-missing",
      target: path,
      message: `Locked governance file missing: ${path}`,
    });
    return true;
  }
  if (observedStatus.status === "symlink-escape") {
    violations.push({
      code: "governance-symlink-escape",
      target: path,
      message:
        observedStatus.message ??
        `Locked governance file traverses symlink or escapes root: ${path}`,
    });
    return true;
  }
  if (observedStatus.status === "unreadable") {
    violations.push({
      code: "governance-file-unreadable",
      target: path,
      message:
        observedStatus.message ?? `Locked governance file unreadable: ${path}`,
    });
    return true;
  }
  if (observedStatus.status === "oversized") {
    violations.push({
      code: "governance-file-oversized",
      target: path,
      message:
        observedStatus.message ??
        `Locked governance file exceeds size cap: ${path}`,
    });
    return true;
  }
  return false;
};

export const evalOps = {
  checkGovStatusNonDigest,
  checkNonAnchoredWorkflowDiff,
  checkObservedDuplicateInvariants,
  checkPermissionsString,
  governanceEntryValidationFindings,
  invalidVerdict,
  invalidVerdictWithFindings,
  parseWorkflowDoc,
  precheckGateInputJson,
  precheckManifestForDiff,
};
