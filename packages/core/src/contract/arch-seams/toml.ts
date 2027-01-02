import * as Arr from "effect/Array";
import * as Rec from "effect/Record";
import * as R from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";
import * as Toml from "smol-toml";

import type { SeamRec } from "../seam-value.ts";
import {
  ARCH_SEAM_TOML_SECTIONS,
  type ArchSeamsManifest,
  CapabilityIsolationSeamDecl,
  CrossLangSchemaSeamDecl,
  FORBIDDEN_ARCH_KEYS,
  LEGACY_JSON_SETTINGS,
  MAX_ARCH_SEAM_ENTRIES,
  MAX_ARCH_SEAM_FORBIDDEN_SCAN_NODES,
  MAX_ARCH_SEAM_TOML_CHARS,
  ResourceRegistrySeamDecl,
  SpecCodeTwinSeamDecl,
  WorkflowFfiSeamDecl,
} from "./schema.ts";

export interface ArchTomlError {
  readonly code: "syntax" | "setting" | "section" | "schema" | "duplicate";
  readonly field?: string;
  readonly message: string;
}

const ARCH_SECTION_SET: ReadonlySet<string> = new Set<string>(
  ARCH_SEAM_TOML_SECTIONS
);

const isPlainRec = (v: unknown): v is SeamRec =>
  typeof v === "object" &&
  v !== null &&
  !Arr.isArray(v) &&
  !(v instanceof Date);

const scanTreeSafety = (root: unknown): string | undefined => {
  const stack: Array<unknown> = [root];
  let visited = 0;
  while (stack.length > 0) {
    const cur = stack.pop();
    visited += 1;
    if (visited > MAX_ARCH_SEAM_FORBIDDEN_SCAN_NODES)
      return "TOML structure exceeds maximum node budget";
    if (typeof cur === "bigint")
      return "TOML integer exceeds safe number precision";
    if (
      typeof cur === "number" &&
      (!Number.isFinite(cur) || Object.is(cur, -0))
    )
      return "TOML number must be a finite non-negative-zero value";
    if (cur instanceof Date)
      return "TOML date/time literals are not supported in architectural seam declarations";
    if (Arr.isArray(cur)) {
      for (const item of cur) stack.push(item);
    } else if (isPlainRec(cur)) {
      for (const key of Rec.keys(cur)) {
        if (FORBIDDEN_ARCH_KEYS.has(key))
          return `Forbidden key in TOML declaration: ${key}`;
        stack.push(cur[key]);
      }
    }
  }
  return undefined;
};

const decodeSectionArray = <T extends { readonly name: string }>(input: {
  readonly section: string;
  readonly raw: unknown;
  readonly decode: (raw: unknown) => R.Result<T, { readonly message: string }>;
  readonly seenNames: Set<string>;
}): R.Result<ReadonlyArray<T>, ArchTomlError> => {
  if (!Arr.isArray(input.raw) || input.raw.length === 0) {
    return R.fail({
      code: "section",
      field: input.section,
      message: `Expected non-empty [[${input.section}]] array of tables`,
    });
  }
  if (input.raw.length > MAX_ARCH_SEAM_ENTRIES) {
    return R.fail({
      code: "schema",
      field: input.section,
      message: `[[${input.section}]] exceeds maximum entry limit (${String(MAX_ARCH_SEAM_ENTRIES)})`,
    });
  }
  const decoded: Array<T> = [];
  for (let i = 0; i < input.raw.length; i += 1) {
    const res = input.decode(input.raw[i]);
    if (R.isFailure(res)) {
      return R.fail({
        code: "schema",
        field: input.section,
        message: `${input.section}[${String(i)}]: ${res.failure.message}`,
      });
    }
    const item = res.success;
    if (input.seenNames.has(item.name)) {
      return R.fail({
        code: "duplicate",
        field: input.section,
        message: `Duplicate architectural seam name: ${item.name}`,
      });
    }
    input.seenNames.add(item.name);
    decoded.push(item);
  }
  return R.succeed(decoded);
};

export const archSeamNamesFromManifest = (
  manifest: ArchSeamsManifest
): ReadonlyArray<string> => [
  ...Arr.map(manifest.specCodeTwins, (d) => d.name),
  ...Arr.map(manifest.crossLangSchemas, (d) => d.name),
  ...Arr.map(manifest.capabilityIsolations, (d) => d.name),
  ...Arr.map(manifest.resourceRegistries, (d) => d.name),
  ...Arr.map(manifest.workflowFfis, (d) => d.name),
];

export const hasAnyArchSeam = (manifest: ArchSeamsManifest): boolean =>
  manifest.specCodeTwins.length > 0 ||
  manifest.crossLangSchemas.length > 0 ||
  manifest.capabilityIsolations.length > 0 ||
  manifest.resourceRegistries.length > 0 ||
  manifest.workflowFfis.length > 0;

const decSpecTwin = (raw: unknown) =>
  S.decodeUnknownResult(SpecCodeTwinSeamDecl)(raw, {
    onExcessProperty: "error",
  });
const decCrossLang = (raw: unknown) =>
  S.decodeUnknownResult(CrossLangSchemaSeamDecl)(raw, {
    onExcessProperty: "error",
  });
const decCapIso = (raw: unknown) =>
  S.decodeUnknownResult(CapabilityIsolationSeamDecl)(raw, {
    onExcessProperty: "error",
  });
const decResReg = (raw: unknown) =>
  S.decodeUnknownResult(ResourceRegistrySeamDecl)(raw, {
    onExcessProperty: "error",
  });
const decWfFfi = (raw: unknown) =>
  S.decodeUnknownResult(WorkflowFfiSeamDecl)(raw, {
    onExcessProperty: "error",
  });

export const parseArchSeamsToml = (input: {
  readonly source: string;
  readonly allowTraceDiff?: boolean;
  readonly allowEmpty?: boolean;
}): R.Result<ArchSeamsManifest, ArchTomlError> => {
  const { source } = input;
  if (source.length > MAX_ARCH_SEAM_TOML_CHARS) {
    return R.fail({
      code: "syntax",
      message: `proofseam.toml exceeds maximum size (${String(MAX_ARCH_SEAM_TOML_CHARS)} chars)`,
    });
  }
  if (!source.isWellFormed() || Str.includes("\0")(source)) {
    return R.fail({
      code: "syntax",
      message: "proofseam.toml contains NUL or ill-formed UTF-16",
    });
  }
  const parsed = R.try({
    try: () =>
      Toml.parse(source, {
        unsafeKeyBehaviour: "throw",
        integersAsBigInt: "asNeeded",
        maxDepth: 16,
      }),
    catch: (e): ArchTomlError => {
      if (e instanceof Toml.TomlError) {
        return {
          code: "syntax",
          message: `proofseam.toml:${String(e.line)}:${String(e.column)}: ${e.message}`,
        };
      }
      return {
        code: "syntax",
        message: e instanceof Error ? e.message : String(e),
      };
    },
  });
  if (R.isFailure(parsed)) return R.fail(parsed.failure);
  const root = parsed.success;
  const safetyErr = scanTreeSafety(root);
  if (safetyErr !== undefined) {
    return R.fail({ code: "schema", message: safetyErr });
  }
  const allowTraceDiff = input.allowTraceDiff === true;
  for (const key of Rec.keys(root)) {
    if (LEGACY_JSON_SETTINGS.has(key)) {
      return R.fail({
        code: "setting",
        field: key,
        message: `${key} belongs in proofseam.json`,
      });
    }
    if (
      (key === "trace-diff" ||
        key === "seam-mutation" ||
        key === "proof-claim") &&
      allowTraceDiff
    )
      continue;
    if (!ARCH_SECTION_SET.has(key)) {
      return R.fail({
        code: "section",
        field: key,
        message: `unknown section ${key}`,
      });
    }
  }
  const seenNames = new Set<string>();
  const specCodeTwins: R.Result<
    ReadonlyArray<SpecCodeTwinSeamDecl>,
    ArchTomlError
  > = Rec.has(root, "spec-code-twin")
    ? decodeSectionArray({
        section: "spec-code-twin",
        raw: root["spec-code-twin"],
        decode: decSpecTwin,
        seenNames,
      })
    : R.succeed([]);
  if (R.isFailure(specCodeTwins)) return R.fail(specCodeTwins.failure);

  const crossLangSchemas: R.Result<
    ReadonlyArray<CrossLangSchemaSeamDecl>,
    ArchTomlError
  > = Rec.has(root, "cross-lang-schema")
    ? decodeSectionArray({
        section: "cross-lang-schema",
        raw: root["cross-lang-schema"],
        decode: decCrossLang,
        seenNames,
      })
    : R.succeed([]);
  if (R.isFailure(crossLangSchemas)) return R.fail(crossLangSchemas.failure);

  const capabilityIsolations: R.Result<
    ReadonlyArray<CapabilityIsolationSeamDecl>,
    ArchTomlError
  > = Rec.has(root, "capability-isolation")
    ? decodeSectionArray({
        section: "capability-isolation",
        raw: root["capability-isolation"],
        decode: decCapIso,
        seenNames,
      })
    : R.succeed([]);
  if (R.isFailure(capabilityIsolations))
    return R.fail(capabilityIsolations.failure);

  const resourceRegistries: R.Result<
    ReadonlyArray<ResourceRegistrySeamDecl>,
    ArchTomlError
  > = Rec.has(root, "resource-registry")
    ? decodeSectionArray({
        section: "resource-registry",
        raw: root["resource-registry"],
        decode: decResReg,
        seenNames,
      })
    : R.succeed([]);
  if (R.isFailure(resourceRegistries))
    return R.fail(resourceRegistries.failure);

  const workflowFfis: R.Result<
    ReadonlyArray<WorkflowFfiSeamDecl>,
    ArchTomlError
  > = Rec.has(root, "workflow-ffi")
    ? decodeSectionArray({
        section: "workflow-ffi",
        raw: root["workflow-ffi"],
        decode: decWfFfi,
        seenNames,
      })
    : R.succeed([]);
  if (R.isFailure(workflowFfis)) return R.fail(workflowFfis.failure);

  const manifest: ArchSeamsManifest = {
    specCodeTwins: specCodeTwins.success,
    crossLangSchemas: crossLangSchemas.success,
    capabilityIsolations: capabilityIsolations.success,
    resourceRegistries: resourceRegistries.success,
    workflowFfis: workflowFfis.success,
  };
  if (input.allowEmpty !== true && !hasAnyArchSeam(manifest)) {
    return R.fail({
      code: "section",
      message:
        "proofseam.toml must declare at least one architectural seam section",
    });
  }
  return R.succeed(manifest);
};
