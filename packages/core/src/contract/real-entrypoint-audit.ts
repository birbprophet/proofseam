import * as Arr from "effect/Array";
import * as Predicate from "effect/Predicate";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { realEntrypointHelperOps } from "./real-entrypoint-audit-helpers.ts";
import {
  AuditFindingTarget,
  COMPACT_SUBSTRING_MARKERS,
  EntrypointTargetKind,
  ProductionEntrypointRecord,
  REAL_ENTRYPOINT_AUDIT_SCHEMA_VERSION,
  RealEntrypointAuditInput,
  RealEntrypointAuditVerdict,
  RealEntrypointFinding,
  realEntrypointSchemaOps,
  RealEntrypointViolationCode,
  SeamEntrypointContract,
  SeamExecutionStatus,
  SeamExecutionTrace,
  SHADOW_QUALIFIER_TOKENS,
  STUB_SINGLE_TOKENS,
} from "./real-entrypoint-audit-schema.ts";
import { canonicalJson } from "./receipt.ts";
import { parseStrictJson } from "./strict-json.ts";
import { kit, strict } from "./text.ts";

export {
  AuditFindingTarget,
  EntrypointTargetKind,
  ProductionEntrypointRecord,
  REAL_ENTRYPOINT_AUDIT_SCHEMA_VERSION,
  RealEntrypointAuditInput,
  RealEntrypointAuditVerdict,
  RealEntrypointFinding,
  RealEntrypointViolationCode,
  SeamEntrypointContract,
  SeamExecutionStatus,
  SeamExecutionTrace,
};

const FORBIDDEN_KEYS = new Set(["__proto__", "constructor", "prototype"]);

const STUB_PHRASES: ReadonlyArray<ReadonlyArray<string>> = [
  ["not", "built", "yet"],
  ["not", "yet", "built"],
  ["not", "implemented"],
  ["no", "op"],
  ["to", "do"],
  ["test", "only"],
  ["test", "double"],
  ["dry", "run"],
  ["in", "memory", "fake"],
];

const TODO_BENIGN_RE =
  /(?:mastodon|(?:auto|proto|photo|crypto)(?:doc|domain|download)|to(?:double|domain|doc|down))/gu;

export const detectStubMarker = (text: string): string | undefined => {
  const tokens = realEntrypointSchemaOps.splitIdentifierTokens(text);
  for (const token of tokens) if (STUB_SINGLE_TOKENS.has(token)) return token;
  for (const phrase of STUB_PHRASES) {
    if (tokens.length < phrase.length) continue;
    for (let i = 0; i <= tokens.length - phrase.length; i += 1) {
      let all = true;
      for (let j = 0; j < phrase.length; j += 1) {
        if (tokens[i + j] !== phrase[j]) {
          all = false;
          break;
        }
      }
      if (all) return Arr.join(phrase, "-");
    }
  }
  const compact = Arr.join(tokens, "");
  if (compact !== "") {
    for (const [needle, label] of COMPACT_SUBSTRING_MARKERS) {
      if (Str.includes(needle)(compact)) return label;
    }
    if (/shim(?!mer)/u.test(compact)) return "shim";
    if (Str.includes("noop")(Str.replace(/snoop/gu, "")(compact)))
      return "noop";
  }
  for (const token of tokens) {
    if (Str.includes("todo")(Str.replace(TODO_BENIGN_RE, "")(token)))
      return "todo";
  }
  return undefined;
};

const isTestOnlyPath = (p: string): boolean =>
  realEntrypointSchemaOps.isTestOnlyPath(p);

const normalizeQualifierSegments = (
  raw: string,
  target: EntrypointTargetKind
): ReadonlyArray<string> | undefined =>
  realEntrypointSchemaOps.normalizeQualifierSegments(raw, target);

const RUST_COLLAPSE_STEMS = new Set(["lib", "main", "mod"]);

const allowedCalleeQualifiers = (
  contract: SeamEntrypointContract
): ReadonlySet<string> => {
  const allowed = new Set<string>();
  const add = (segs: ReadonlyArray<string>) => {
    if (segs.length > 0) allowed.add(Arr.join(segs, "::"));
  };
  const modNorm = normalizeQualifierSegments(
    contract.modulePath,
    contract.target
  );
  if (modNorm !== undefined) add(modNorm);
  if (contract.target !== "rust") {
    const artNorm = normalizeQualifierSegments(
      contract.artifactPath,
      contract.target
    );
    if (artNorm !== undefined) add(artNorm);
  }
  realEntrypointHelperOps.addTargetQualifiers({
    contract,
    rustCollapseStems: RUST_COLLAPSE_STEMS,
    add,
  });
  return allowed;
};

const hasForbiddenKeyDeep = (value: unknown, depth = 0): string | undefined => {
  if (depth > 64 || value === null || typeof value !== "object")
    return undefined;
  if (Arr.isArray(value)) {
    for (const item of value) {
      const hit = hasForbiddenKeyDeep(item, depth + 1);
      if (hit !== undefined) return hit;
    }
    return undefined;
  }
  if (!Predicate.isObject(value)) return undefined;
  for (const [key, child] of Rec.toEntries(value)) {
    if (FORBIDDEN_KEYS.has(key)) return key;
    const hit = hasForbiddenKeyDeep(child, depth + 1);
    if (hit !== undefined) return hit;
  }
  return undefined;
};

const checkInventoryStubAndAlias = (
  seamName: string,
  record: ProductionEntrypointRecord,
  findings: Array<RealEntrypointFinding>
): void => {
  const push = (
    code: RealEntrypointViolationCode,
    actualCallee: string | null,
    message: string
  ) =>
    findings.push({
      seam: seamName,
      target: record.target,
      symbol: record.symbol || "<symbol>",
      artifactPath: record.artifactPath || "<artifact>",
      actualCallee,
      code,
      message,
    });

  if (record.isTestOnly === true)
    push(
      "synthetic-implementation",
      record.resolvedOriginSymbol ?? record.symbol,
      `Production inventory entry ${record.symbol} is marked test-only`
    );

  if (isTestOnlyPath(record.artifactPath) || isTestOnlyPath(record.modulePath))
    push(
      "synthetic-implementation",
      record.resolvedOriginPath ?? record.modulePath,
      `Production entrypoint ${record.symbol} points to a test-only or synthetic path`
    );

  if (record.implementationMarker !== undefined) {
    const marker = detectStubMarker(record.implementationMarker);
    if (marker !== undefined)
      push(
        "stubbed-callee",
        record.implementationMarker,
        `Production entrypoint ${record.symbol} carries stub marker "${marker}"`
      );
  }

  const directMarker =
    detectStubMarker(record.symbol) ??
    detectStubMarker(record.modulePath) ??
    detectStubMarker(record.artifactPath);
  if (directMarker !== undefined)
    push(
      "stubbed-callee",
      record.symbol,
      `Production entrypoint ${record.symbol} matches stub/placeholder marker "${directMarker}"`
    );

  if (record.resolvedOriginPath !== undefined) {
    const originPathMarker = detectStubMarker(record.resolvedOriginPath);
    if (
      originPathMarker !== undefined ||
      isTestOnlyPath(record.resolvedOriginPath)
    )
      push(
        "aliased-stub",
        record.resolvedOriginPath,
        `Entrypoint ${record.symbol} re-exports from stub or test-only origin ${record.resolvedOriginPath}`
      );
  }

  if (record.resolvedOriginSymbol !== undefined) {
    const originSymMarker = detectStubMarker(record.resolvedOriginSymbol);
    if (originSymMarker !== undefined)
      push(
        "aliased-stub",
        record.resolvedOriginSymbol,
        `Entrypoint ${record.symbol} aliases stub symbol ${record.resolvedOriginSymbol} ("${originSymMarker}")`
      );
  }

  for (const hop of record.exportChain ?? []) {
    const hopMarker = detectStubMarker(hop);
    if (hopMarker !== undefined || isTestOnlyPath(hop)) {
      push(
        "aliased-stub",
        hop,
        `Entrypoint ${record.symbol} export chain routes through stub or test-only hop ${canonicalJson(hop)}`
      );
      break;
    }
  }
};

const checkTrace = (
  contract: SeamEntrypointContract,
  inventoryRecord: ProductionEntrypointRecord | undefined,
  trace: SeamExecutionTrace,
  findings: Array<RealEntrypointFinding>
): boolean => {
  const push = (
    code: RealEntrypointViolationCode,
    message: string,
    actualCallee: string | null = trace.actualCallee
  ) =>
    findings.push({
      seam: contract.seam,
      target: contract.target,
      symbol: contract.symbol,
      artifactPath: trace.artifactPath || contract.artifactPath || "<artifact>",
      actualCallee,
      code,
      message,
    });

  let clean = true;

  if (trace.status === "skipped") {
    clean = false;
    push(
      "target-skipped",
      `Required ${contract.target} entrypoint ${contract.symbol} was skipped`
    );
  } else if (trace.status === "stubbed") {
    clean = false;
    push(
      "stubbed-callee",
      `Seam ${contract.seam} reported stubbed execution for ${contract.symbol}`
    );
  } else if (trace.status !== "executed") {
    clean = false;
    push(
      "trace-not-executed",
      `Seam ${contract.seam} execution status is ${trace.status}, not executed`
    );
  }

  const requiredVectors = contract.minVectors ?? 1;
  if (trace.executedVectors < requiredVectors) {
    clean = false;
    push(
      "zero-executed-vectors",
      `Seam ${contract.seam} executed ${String(trace.executedVectors)} vectors for ${contract.symbol} (minimum ${String(requiredVectors)})`
    );
  }

  if (trace.errorMarker !== undefined) {
    const errMarker = detectStubMarker(trace.errorMarker);
    if (errMarker !== undefined) {
      clean = false;
      push(
        "stubbed-callee",
        `Seam ${contract.seam} errorMarker "${trace.errorMarker}" indicates stubbed builder ("${errMarker}")`,
        trace.errorMarker
      );
    }
  }

  if (!realEntrypointSchemaOps.isValidDigest(trace.artifactDigest)) {
    clean = false;
    push(
      "missing-artifact-digest",
      `Execution trace for ${contract.symbol} is missing a valid sha256 artifactDigest`
    );
  } else {
    if (
      realEntrypointSchemaOps.isValidDigest(contract.expectedArtifactDigest) &&
      trace.artifactDigest !== contract.expectedArtifactDigest
    ) {
      clean = false;
      push(
        "artifact-digest-mismatch",
        `Execution trace artifactDigest ${trace.artifactDigest} does not match declared ${contract.expectedArtifactDigest}`
      );
    }
    if (
      inventoryRecord !== undefined &&
      realEntrypointSchemaOps.isValidDigest(inventoryRecord.artifactDigest) &&
      trace.artifactDigest !== inventoryRecord.artifactDigest
    ) {
      clean = false;
      push(
        "artifact-digest-mismatch",
        `Execution trace artifactDigest ${trace.artifactDigest} does not match inventory ${inventoryRecord.artifactDigest}`
      );
    }
  }

  if (trace.artifactPath !== contract.artifactPath) {
    clean = false;
    push(
      "artifact-path-mismatch",
      `Execution trace artifactPath ${canonicalJson(trace.artifactPath)} does not match declared ${canonicalJson(contract.artifactPath)}`
    );
  }

  if (isTestOnlyPath(trace.artifactPath)) {
    clean = false;
    push(
      "synthetic-implementation",
      `Execution trace artifactPath ${canonicalJson(trace.artifactPath)} points to a synthetic or test-only artifact`
    );
  }

  if (
    trace.actualModulePath === undefined ||
    trace.actualModulePath !== contract.modulePath
  ) {
    clean = false;
    push(
      "module-path-mismatch",
      `Execution trace modulePath ${canonicalJson(trace.actualModulePath ?? null)} does not match declared ${canonicalJson(contract.modulePath)}`
    );
  }

  if (
    trace.actualModulePath !== undefined &&
    isTestOnlyPath(trace.actualModulePath)
  ) {
    clean = false;
    push(
      "synthetic-implementation",
      `Execution trace actualModulePath ${canonicalJson(trace.actualModulePath)} is test-only`
    );
  }

  if (trace.shadowedByLocalHelper === true) {
    clean = false;
    push(
      "shadowed-entrypoint",
      `Production entrypoint ${contract.symbol} was shadowed by a local helper`
    );
  }

  if (trace.actualCallee === null || Str.trim(trace.actualCallee) === "") {
    clean = false;
    push(
      "shadowed-entrypoint",
      `Execution trace for ${contract.symbol} recorded no actualCallee`
    );
  } else {
    const calleeMarker = detectStubMarker(trace.actualCallee);
    if (calleeMarker !== undefined) {
      clean = false;
      push(
        "stubbed-callee",
        `Actual callee ${canonicalJson(trace.actualCallee)} invokes stub/placeholder marker "${calleeMarker}"`
      );
    }
    if (isTestOnlyPath(trace.actualCallee)) {
      clean = false;
      push(
        "synthetic-implementation",
        `Actual callee ${canonicalJson(trace.actualCallee)} points to a test-only implementation`
      );
    }
    const { qualifier, leaf } = realEntrypointSchemaOps.splitCallee(
      trace.actualCallee
    );
    if (leaf !== contract.symbol) {
      clean = false;
      push(
        "shadowed-entrypoint",
        `Actual callee ${canonicalJson(trace.actualCallee)} does not invoke declared symbol ${canonicalJson(contract.symbol)}`
      );
    } else if (qualifier === "") {
      if (contract.target !== "ffi") {
        clean = false;
        push(
          "module-path-mismatch",
          `Actual callee ${canonicalJson(trace.actualCallee)} omits required ${contract.target} module/crate qualifier for ${canonicalJson(contract.modulePath)}`
        );
      }
    } else {
      const qualTokens =
        realEntrypointSchemaOps.splitIdentifierTokens(qualifier);
      const shadowTok = Arr.findFirst(qualTokens, (t) =>
        SHADOW_QUALIFIER_TOKENS.has(t)
      );
      if (shadowTok._tag === "Some") {
        clean = false;
        push(
          "shadowed-entrypoint",
          `Actual callee ${canonicalJson(trace.actualCallee)} routes through local/helper qualifier "${shadowTok.value}"`
        );
      } else {
        const qualSegs = realEntrypointSchemaOps.normalizeQualifierSegments(
          qualifier,
          contract.target
        );
        const allowed = allowedCalleeQualifiers(contract);
        if (
          qualSegs === undefined ||
          qualSegs.length === 0 ||
          !allowed.has(Arr.join(qualSegs, "::"))
        ) {
          clean = false;
          push(
            "module-path-mismatch",
            `Actual callee ${canonicalJson(trace.actualCallee)} qualifier ${canonicalJson(qualifier)} does not match declared module/crate for ${canonicalJson(contract.modulePath)}`
          );
        }
      }
    }
  }

  for (const hop of trace.calleeChain ?? []) {
    if (
      !realEntrypointHelperOps.checkCalleeChainHop({
        hop,
        detectStubMarker,
        shadowQualifierTokens: SHADOW_QUALIFIER_TOKENS,
        push,
      })
    ) {
      clean = false;
      break;
    }
  }

  return clean;
};

export const evaluateRealEntrypointAudit = (
  raw: RealEntrypointAuditInput
): RealEntrypointAuditVerdict => {
  const forbidden = hasForbiddenKeyDeep(raw);
  if (forbidden !== undefined)
    return realEntrypointSchemaOps.refuse(
      `Disallowed prototype key in input: ${forbidden}`
    );
  const decoded = S.decodeResult(RealEntrypointAuditInput)(raw, strict);
  if (Result.isFailure(decoded))
    return realEntrypointSchemaOps.refuse(decoded.failure.message);
  const input = decoded.success;
  const findings: Array<RealEntrypointFinding> = [];

  if (input.seams.length === 0)
    findings.push({
      seam: "<seams>",
      target: "<input>",
      symbol: "<seams>",
      artifactPath: "<seams>",
      actualCallee: null,
      code: "empty-seams",
      message: "Declared seam contract list is empty",
    });

  if (input.inventory.length === 0)
    findings.push({
      seam: "<inventory>",
      target: "<input>",
      symbol: "<inventory>",
      artifactPath: "<inventory>",
      actualCallee: null,
      code: "empty-inventory",
      message: "Production entrypoint inventory is empty",
    });

  if (input.traces.length === 0)
    findings.push({
      seam: "<traces>",
      target: "<input>",
      symbol: "<traces>",
      artifactPath: "<traces>",
      actualCallee: null,
      code: "empty-traces",
      message: "Execution/conformance traces list is empty",
    });

  const seamsByKey = realEntrypointHelperOps.indexSeams(input.seams, findings);

  const inventoryByExact = new Map<string, ProductionEntrypointRecord>();
  const inventoryByTargetSymbol = new Map<
    string,
    Array<ProductionEntrypointRecord>
  >();
  const duplicateInventoryRecords: Array<ProductionEntrypointRecord> = [];
  const sortedInventory = kit.sortBy(input.inventory, (r) =>
    canonicalJson([
      r.target,
      r.symbol,
      r.artifactPath,
      r.modulePath,
      r.artifactDigest,
      r.resolvedOriginPath ?? null,
      r.resolvedOriginSymbol ?? null,
      r.exportChain === undefined ? null : [...r.exportChain],
      r.implementationMarker ?? null,
      r.isTestOnly ?? null,
    ])
  );
  for (const r of sortedInventory) {
    realEntrypointHelperOps.indexInventoryEntry({
      r,
      inventoryByExact,
      inventoryByTargetSymbol,
      duplicateInventoryRecords,
      findings,
    });
  }

  const tracesBySeamKey = realEntrypointHelperOps.indexTraces({
    traces: input.traces,
    seamsByKey,
    detectStubMarker,
    findings,
  });

  const auditedSeams: Array<string> = [];
  const exercisedSymbols: Array<string> = [];
  const matchedInventoryKeys = new Set<string>();
  let totalExecutedVectors = 0;

  for (const [, contract] of seamsByKey) {
    auditedSeams.push(contract.seam);
    const fallbackInv = realEntrypointHelperOps.checkSeamContractAndInventory({
      contract,
      inventoryByExact,
      inventoryByTargetSymbol,
      matchedInventoryKeys,
      detectStubMarker,
      checkInventoryStubAndAlias,
      findings,
    });
    const traces =
      tracesBySeamKey.get(
        realEntrypointSchemaOps.seamKey(
          contract.seam,
          contract.target,
          contract.symbol
        )
      ) ?? [];
    if (traces.length === 0) {
      findings.push({
        seam: contract.seam,
        target: contract.target,
        symbol: contract.symbol,
        artifactPath: contract.artifactPath,
        actualCallee: null,
        code: "unexercised-entrypoint",
        message: `Declared ${contract.target} production entrypoint ${contract.symbol} was not exercised by any trace`,
      });
      continue;
    }

    let anyClean = false;
    for (const trace of traces) {
      const ok = checkTrace(contract, fallbackInv, trace, findings);
      if (ok) {
        anyClean = true;
        totalExecutedVectors += trace.executedVectors;
      }
    }
    if (anyClean && fallbackInv !== undefined)
      exercisedSymbols.push(`${contract.target}:${contract.symbol}`);
  }

  for (const [exKey, record] of inventoryByExact) {
    if (matchedInventoryKeys.has(exKey)) continue;
    realEntrypointHelperOps.reportUnmatchedInventoryRecord({
      record,
      checkInventoryStubAndAlias,
      findings,
    });
  }

  for (const dup of duplicateInventoryRecords) {
    realEntrypointHelperOps.reportDuplicateInventoryRecord({
      dup,
      checkInventoryStubAndAlias,
      findings,
    });
  }

  return realEntrypointSchemaOps.buildVerdict({
    auditedSeams,
    exercisedSymbols,
    totalExecutedVectors,
    findings,
  });
};

export const evaluateRealEntrypointAuditJson = (
  raw: string
): RealEntrypointAuditVerdict => {
  const parsed = parseStrictJson(raw);
  if (Result.isFailure(parsed))
    return realEntrypointSchemaOps.refuse(parsed.failure.message);
  const forbidden = hasForbiddenKeyDeep(parsed.success);
  if (forbidden !== undefined)
    return realEntrypointSchemaOps.refuse(
      `Disallowed prototype key in input JSON: ${forbidden}`
    );
  const decoded = S.decodeUnknownResult(RealEntrypointAuditInput)(
    parsed.success,
    strict
  );
  return Result.isFailure(decoded)
    ? realEntrypointSchemaOps.refuse(
        `Invalid real-entrypoint-audit input: ${decoded.failure.message}`
      )
    : evaluateRealEntrypointAudit(decoded.success);
};
