import * as Arr from "effect/Array";
import * as Order from "effect/Order";
import * as Rec from "effect/Record";
import * as R from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import type { SeamRec } from "../seam-value.ts";
import { parseStrictJson } from "../strict-json.ts";
import { evaluateCapabilityIsolationSeam } from "./capability-isolation.ts";
import { evaluateCrossLangSchemaSeam } from "./cross-lang-schema.ts";
import { evaluateResourceRegistrySeam } from "./resource-registry.ts";
import {
  ARCH_SEAMS_SCHEMA_VERSION,
  type ArchSeamFinding,
  type ArchSeamKind,
  type ArchSeamOutcome,
  ArchSeamsEnvelopeInput,
  type ArchSeamsManifest,
  type ArchSeamSource,
  type ArchSeamsVerdict,
  type ArchSeamViolationCode,
  type CapabilityRuntimeProbeResult,
  canonicalArchManifestDigest,
  computeArchSeamsSourcesDigest,
  computeArchSeamsVerdictDigest,
  FORBIDDEN_ARCH_KEYS,
  MAX_ARCH_SEAM_FORBIDDEN_SCAN_NODES,
  MAX_ARCH_SEAM_SOURCE_CHARS,
  MAX_ARCH_SEAM_SOURCES,
  type ObservedAssetFile,
  refuseArchSeams,
  sortStrings,
  type SpockTraceObservation,
  type TwinReceiptObservation,
} from "./schema.ts";
import { evaluateSpecCodeTwinSeam } from "./spec-code-twin.ts";
import { parseArchSeamsToml } from "./toml.ts";
import { evaluateWorkflowFfiSeam } from "./workflow-ffi.ts";

const isPlainObj = (v: unknown): v is SeamRec =>
  typeof v === "object" && v !== null && !Arr.isArray(v);

const findForbiddenKeys = (root: unknown): ReadonlyArray<string> => {
  const found = new Set<string>();
  const stack: Array<unknown> = [root];
  let visited = 0;
  while (stack.length > 0 && visited < MAX_ARCH_SEAM_FORBIDDEN_SCAN_NODES) {
    const cur = stack.pop();
    visited += 1;
    if (Arr.isArray(cur)) {
      for (const item of cur) stack.push(item);
    } else if (isPlainObj(cur)) {
      for (const key of Rec.keys(cur)) {
        if (FORBIDDEN_ARCH_KEYS.has(key)) found.add(key);
        stack.push(cur[key]);
      }
    }
  }
  return sortStrings([...found]);
};

export const decodeArchSeamsEnvelope = (
  raw: unknown
): R.Result<ArchSeamsEnvelopeInput, string> => {
  const forbidden = findForbiddenKeys(raw);
  if (forbidden.length > 0) {
    return R.fail(`Forbidden prototype key(s): ${Arr.join(forbidden, ", ")}`);
  }
  const decoded = S.decodeUnknownResult(ArchSeamsEnvelopeInput)(raw, {
    onExcessProperty: "error",
  });
  return R.mapError(decoded, (e) => e.message);
};

export const decodeArchSeamsEnvelopeJson = (
  raw: string
): R.Result<ArchSeamsEnvelopeInput, string> => {
  const parsed = parseStrictJson(raw);
  if (R.isFailure(parsed)) return R.fail(parsed.failure.message);
  return decodeArchSeamsEnvelope(parsed.success);
};

export const archSeamsSourcePaths = (
  manifest: ArchSeamsManifest
): ReadonlyArray<string> => {
  const paths = new Set<string>();
  for (const s of manifest.specCodeTwins) {
    paths.add(s.spec);
    paths.add(s.code);
    paths.add(s.twin_test_path);
    paths.add(s.trace);
  }
  for (const s of manifest.crossLangSchemas) {
    for (const b of s.bindings) paths.add(b.path);
  }
  for (const s of manifest.capabilityIsolations) {
    paths.add(s.entry);
    for (const m of s.modules ?? []) paths.add(m);
  }
  for (const s of manifest.resourceRegistries) {
    for (const r of s.resources ?? []) {
      for (const f of r.read_files) paths.add(f);
      for (const f of r.write_files) paths.add(f);
      for (const f of r.erasure_files) paths.add(f);
    }
    for (const u of s.outcome_unions ?? []) {
      paths.add(u.definition_file);
      for (const f of u.adapter_files) paths.add(f);
    }
  }
  for (const s of manifest.workflowFfis) {
    for (const w of s.workflow_filters?.workflows ?? []) paths.add(w);
    if (s.ffi !== undefined) {
      paths.add(s.ffi.manifest);
      for (const b of s.ffi.bindings) paths.add(b.path);
    }
    if (s.assets !== undefined) {
      paths.add(s.assets.manifest);
    }
  }
  return sortStrings([...paths]);
};

export interface EvaluateArchSeamsOptions {
  readonly toml: string;
  readonly sources: ReadonlyArray<ArchSeamSource>;
  readonly observedCommits?: Readonly<Record<string, string>> | undefined;
  readonly twinReceipts?: ReadonlyArray<TwinReceiptObservation> | undefined;
  readonly spockTraces?: ReadonlyArray<SpockTraceObservation> | undefined;
  readonly runtimeProbes?:
    | ReadonlyArray<CapabilityRuntimeProbeResult>
    | undefined;
  readonly observedAssets?: ReadonlyArray<ObservedAssetFile> | undefined;
  readonly allowTraceDiff?: boolean | undefined;
}

const findingOrder: Order.Order<ArchSeamFinding> = Order.mapInput(
  Order.String,
  (f: ArchSeamFinding) =>
    `${f.seamKind ?? ""}\0${f.seamName}\0${f.code}\0${f.target ?? ""}\0${f.message}`
);

const outcomeOrder: Order.Order<ArchSeamOutcome> = Order.mapInput(
  Order.String,
  (o: ArchSeamOutcome) => `${o.seamKind}\0${o.seamName}`
);

export const evaluateArchSeamsWithSources = (
  input: EvaluateArchSeamsOptions
): ArchSeamsVerdict => {
  const parsed = parseArchSeamsToml({
    source: input.toml,
    allowTraceDiff: input.allowTraceDiff === true,
    allowEmpty: false,
  });
  if (R.isFailure(parsed)) {
    let code: ArchSeamViolationCode = "invalid-toml";
    if (parsed.failure.code === "duplicate") code = "duplicate-seam-name";
    else if (
      parsed.failure.code === "section" &&
      Str.includes("at least one architectural seam")(parsed.failure.message)
    )
      code = "empty-manifest";
    return refuseArchSeams({ message: parsed.failure.message, code });
  }
  const manifest = parsed.success;
  const inputDigest = canonicalArchManifestDigest(manifest);

  if (input.sources.length > MAX_ARCH_SEAM_SOURCES) {
    return refuseArchSeams({
      message: `Sources count ${String(input.sources.length)} exceeds limit ${String(MAX_ARCH_SEAM_SOURCES)}`,
      code: "oversized-source",
    });
  }

  const violations: Array<ArchSeamFinding> = [];
  const sourceMap = new Map<string, string | null>();
  const seenPaths = new Set<string>();
  const dupPaths = new Set<string>();
  const sortedSources = Arr.sort(
    input.sources,
    Order.mapInput(Order.String, (s: ArchSeamSource) => s.path)
  );
  for (const s of sortedSources) {
    if (seenPaths.has(s.path)) {
      dupPaths.add(s.path);
      violations.push({
        code: "duplicate-source-path",
        seamName: "<sources>",
        target: s.path,
        message: `Duplicate source path supplied: ${s.path}`,
      });
      continue;
    }
    seenPaths.add(s.path);
    if (s.content !== null && s.content.length > MAX_ARCH_SEAM_SOURCE_CHARS) {
      violations.push({
        code: "oversized-source",
        seamName: "<sources>",
        target: s.path,
        message: `Source ${s.path} exceeds maximum character budget (${String(MAX_ARCH_SEAM_SOURCE_CHARS)})`,
      });
      sourceMap.set(s.path, null);
      continue;
    }
    sourceMap.set(s.path, s.content);
  }
  for (const dup of dupPaths) sourceMap.delete(dup);

  const sourcesDigest = computeArchSeamsSourcesDigest(sortedSources);
  const commitMap = new Map<string, string>(
    Rec.toEntries(input.observedCommits ?? {})
  );
  const assetMap = new Map<string, ObservedAssetFile>(
    Arr.map(input.observedAssets ?? [], (a) => [a.path, a] as const)
  );
  const twinReceipts = input.twinReceipts ?? [];
  const spockTraces = input.spockTraces ?? [];
  const runtimeProbes = input.runtimeProbes ?? [];

  const outcomes: Array<ArchSeamOutcome> = [];
  const recordSeam = (
    seamKind: ArchSeamKind,
    seamName: string,
    seamFindings: ReadonlyArray<ArchSeamFinding>
  ): void => {
    violations.push(...seamFindings);
    outcomes.push({
      seamKind,
      seamName,
      ok: seamFindings.length === 0,
      violationCount: seamFindings.length,
    });
  };

  const declNameOrder: Order.Order<{ readonly name: string }> = Order.mapInput(
    Order.String,
    (d) => d.name
  );

  for (const decl of Arr.sort(manifest.specCodeTwins, declNameOrder)) {
    recordSeam(
      "spec-code-twin",
      decl.name,
      evaluateSpecCodeTwinSeam({
        decl,
        sourceMap,
        observedCommits: commitMap,
        twinReceipts,
        spockTraces,
      })
    );
  }

  for (const decl of Arr.sort(manifest.crossLangSchemas, declNameOrder)) {
    recordSeam(
      "cross-lang-schema",
      decl.name,
      evaluateCrossLangSchemaSeam({ decl, sourceMap })
    );
  }

  for (const decl of Arr.sort(manifest.capabilityIsolations, declNameOrder)) {
    recordSeam(
      "capability-isolation",
      decl.name,
      evaluateCapabilityIsolationSeam({ decl, sourceMap, runtimeProbes })
    );
  }

  for (const decl of Arr.sort(manifest.resourceRegistries, declNameOrder)) {
    recordSeam(
      "resource-registry",
      decl.name,
      evaluateResourceRegistrySeam({ decl, sourceMap })
    );
  }

  for (const decl of Arr.sort(manifest.workflowFfis, declNameOrder)) {
    recordSeam(
      "workflow-ffi",
      decl.name,
      evaluateWorkflowFfiSeam({ decl, sourceMap, observedAssets: assetMap })
    );
  }

  const sortedOutcomes = Arr.sort(outcomes, outcomeOrder);
  const sortedViolations = Arr.sort(violations, findingOrder);
  const checkedSources = sortStrings(
    Arr.filter([...sourceMap.entries()], ([, c]) => c !== null).map(([p]) => p)
  );
  const passedSeams = Arr.filter(sortedOutcomes, (o) => o.ok).length;
  const failedSeams = sortedOutcomes.length - passedSeams;
  const totals = {
    seams: sortedOutcomes.length,
    passedSeams,
    failedSeams,
    checkedSources: checkedSources.length,
  };
  const accepted = sortedViolations.length === 0 && totals.seams > 0;

  return {
    schemaVersion: ARCH_SEAMS_SCHEMA_VERSION,
    accepted,
    inputDigest,
    sourcesDigest,
    seams: sortedOutcomes,
    checkedSources,
    totals,
    violations: sortedViolations,
    verdictDigest: computeArchSeamsVerdictDigest({
      accepted,
      inputDigest,
      sourcesDigest,
      seams: sortedOutcomes,
      checkedSources,
      totals,
      violations: sortedViolations,
    }),
  };
};

export const evaluateArchSeamsEnvelope = (input: {
  readonly raw: unknown;
  readonly external?: {
    readonly sources?: ReadonlyArray<ArchSeamSource>;
    readonly observedCommits?: Readonly<Record<string, string>>;
    readonly twinReceipts?: ReadonlyArray<TwinReceiptObservation>;
    readonly spockTraces?: ReadonlyArray<SpockTraceObservation>;
    readonly runtimeProbes?: ReadonlyArray<CapabilityRuntimeProbeResult>;
    readonly observedAssets?: ReadonlyArray<ObservedAssetFile>;
  };
}): ArchSeamsVerdict => {
  const { raw, external } = input;
  const decoded = decodeArchSeamsEnvelope(raw);
  if (R.isFailure(decoded)) {
    return refuseArchSeams({
      message: `Invalid arch-seams input: ${decoded.failure}`,
    });
  }
  const env = decoded.success;
  if (external?.sources !== undefined && env.sources !== undefined) {
    return refuseArchSeams({
      message:
        "Cannot supply inline sources together with external disk sources",
    });
  }
  const sources: ReadonlyArray<ArchSeamSource> =
    external?.sources ??
    Arr.map(env.sources ?? [], (s) => ({ path: s.path, content: s.content }));
  return evaluateArchSeamsWithSources({
    toml: env.toml,
    sources,
    observedCommits: external?.observedCommits ?? env.observedCommits,
    twinReceipts: external?.twinReceipts ?? env.twinReceipts,
    spockTraces: external?.spockTraces ?? env.spockTraces,
    runtimeProbes: external?.runtimeProbes ?? env.runtimeProbes,
    observedAssets: external?.observedAssets ?? env.observedAssets,
    allowTraceDiff: true,
  });
};

export const evaluateArchSeamsJson = (raw: string): ArchSeamsVerdict => {
  const parsed = parseStrictJson(raw);
  if (R.isFailure(parsed)) {
    return refuseArchSeams({
      message: `Invalid arch-seams JSON: ${parsed.failure.message}`,
    });
  }
  return evaluateArchSeamsEnvelope({ raw: parsed.success });
};
