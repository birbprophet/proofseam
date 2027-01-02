import * as path from "node:path";

import * as A from "effect/Array";
import * as Rec from "effect/Record";
import * as R from "effect/Result";

import {
  ARCH_SEAM_TOML_SECTIONS,
  archSeamNamesFromManifest,
  parseArchSeamsToml,
  parseStrictJson,
  PROOFSEAM_CONFIG_FILE,
} from "../contract/index.ts";
import { readUtf8Strict } from "../strict-utf8.ts";
import { errMsg, isRec, lst } from "./proc.ts";
import {
  type Declaration,
  readTraceDeclarations,
} from "./trace-declaration.ts";

export const PROOFSEAM_TOML_FILE = "proofseam.toml";
const DECLARED_TOML_SECTIONS = new Set<string>([
  "trace-diff",
  "seam-mutation",
  "proof-claim",
  ...ARCH_SEAM_TOML_SECTIONS,
]);

export interface ConfigPairError {
  readonly code: "config" | "io" | "usage";
  readonly message: string;
}

export interface ConfigPairDeclarations {
  readonly traceDiffs: ReadonlyArray<Declaration>;
  readonly archSeams: ReadonlyArray<string>;
}

const readRegular = (file: string): R.Result<string, ConfigPairError> => {
  const st = lst(file);
  if (!st || !st.isFile())
    return R.fail({
      code: "config",
      message: `Config is not a regular file: ${file}`,
    });
  return R.try({
    try: () => readUtf8Strict(file),
    catch: (e) => ({
      code: "io" as const,
      message: `Config unreadable: ${file}: ${errMsg(e)}`,
    }),
  });
};

export const inspectConfigPairTexts = (input: {
  readonly tomlText: string;
  readonly jsonText?: string | undefined;
}): R.Result<ConfigPairDeclarations, ConfigPairError> => {
  const parsedToml = readTraceDeclarations(input.tomlText);
  let declarations: ReadonlyArray<Declaration> = [];
  let archSeams: ReadonlyArray<string> = [];
  if (R.isFailure(parsedToml)) {
    const err = parsedToml.failure;
    if (err.code === "section" && err.field === "coverage")
      return R.fail({
        code: "config",
        message: "coverage belongs in proofseam.json",
      });
    const noDecls =
      err.code === "section" &&
      (err.reason === "missing [[trace-diff]]" ||
        err.reason === "expected [[trace-diff]] declarations");
    if (err.code === "section" && err.reason === "missing [[trace-diff]]") {
      const archOnly = parseArchSeamsToml({
        source: input.tomlText,
        allowTraceDiff: true,
        allowEmpty: false,
      });
      if (R.isSuccess(archOnly)) {
        archSeams = archSeamNamesFromManifest(archOnly.success);
      } else if (archOnly.failure.code !== "section") {
        return R.fail({ code: "config", message: archOnly.failure.message });
      } else {
        return R.fail({
          code: noDecls ? "usage" : "config",
          message: err.message,
        });
      }
    } else {
      return R.fail({
        code: noDecls ? "usage" : "config",
        message: err.message,
      });
    }
  } else {
    declarations = parsedToml.success;
    const archAlso = parseArchSeamsToml({
      source: input.tomlText,
      allowTraceDiff: true,
      allowEmpty: true,
    });
    if (R.isFailure(archAlso)) {
      return R.fail({ code: "config", message: archAlso.failure.message });
    }
    archSeams = archSeamNamesFromManifest(archAlso.success);
  }
  if (input.jsonText !== undefined) {
    const parsedJson = parseStrictJson(input.jsonText);
    const jsonVal: unknown = R.isSuccess(parsedJson)
      ? parsedJson.success
      : undefined;
    if (isRec(jsonVal)) {
      for (const key of Rec.keys(jsonVal))
        if (DECLARED_TOML_SECTIONS.has(key))
          return R.fail({
            code: "config",
            message: `${key} belongs in proofseam.toml`,
          });
      const traceChecks = jsonVal["traceChecks"];
      if (isRec(traceChecks) && A.isArray(traceChecks["diffs"])) {
        const names = new Set(A.map(declarations, (d) => d.name));
        for (const item of traceChecks["diffs"]) {
          if (isRec(item) && typeof item["seam"] === "string") {
            const seam = item["seam"];
            if (names.has(seam))
              return R.fail({
                code: "config",
                message: `trace-diff seam ${seam} is declared in both proofseam.json and proofseam.toml`,
              });
          }
        }
      }
    } else
      return R.fail({
        code: "config",
        message: R.isFailure(parsedJson)
          ? `Invalid proofseam.json: ${parsedJson.failure.message}`
          : "Invalid proofseam.json: expected JSON object",
      });
  }
  return R.succeed({ traceDiffs: declarations, archSeams });
};

export const validateConfigPairTexts = (input: {
  readonly tomlText: string;
  readonly jsonText?: string | undefined;
}): R.Result<ReadonlyArray<Declaration>, ConfigPairError> =>
  R.map(inspectConfigPairTexts(input), (d) => d.traceDiffs);

export const inspectConfigPairAt = (input: {
  readonly cwd: string;
  readonly jsonFile?: string | undefined;
  readonly tomlFile?: string | undefined;
}): R.Result<ConfigPairDeclarations | undefined, ConfigPairError> => {
  const candidates =
    input.tomlFile !== undefined
      ? [path.resolve(input.tomlFile)]
      : A.dedupe([
          path.resolve(input.cwd, PROOFSEAM_TOML_FILE),
          ...(input.jsonFile === undefined
            ? []
            : [
                path.resolve(path.dirname(input.jsonFile), PROOFSEAM_TOML_FILE),
              ]),
        ]);
  const existing = A.filter(candidates, (p) => lst(p) !== undefined);
  if (existing.length === 0) return R.succeed(undefined);
  const allTraceDiffs: Array<Declaration> = [];
  const allArchSeams: Array<string> = [];
  for (const tomlPath of existing) {
    const tomlRes = readRegular(tomlPath);
    if (R.isFailure(tomlRes)) return R.fail(tomlRes.failure);
    const jsonCandidates =
      input.jsonFile !== undefined
        ? [path.resolve(input.jsonFile)]
        : A.dedupe([
            path.resolve(input.cwd, PROOFSEAM_CONFIG_FILE),
            path.join(path.dirname(tomlPath), PROOFSEAM_CONFIG_FILE),
          ]);
    const existingJson = A.filter(jsonCandidates, (p) => lst(p) !== undefined);
    let decls: ConfigPairDeclarations = { traceDiffs: [], archSeams: [] };
    if (existingJson.length === 0) {
      const checked = inspectConfigPairTexts({ tomlText: tomlRes.success });
      if (R.isFailure(checked)) return checked;
      decls = checked.success;
    } else {
      for (const jsonPath of existingJson) {
        const jsonRes = readRegular(jsonPath);
        if (R.isFailure(jsonRes)) return R.fail(jsonRes.failure);
        const checked = inspectConfigPairTexts({
          tomlText: tomlRes.success,
          jsonText: jsonRes.success,
        });
        if (R.isFailure(checked)) return checked;
        decls = checked.success;
      }
    }
    allTraceDiffs.push(...decls.traceDiffs);
    allArchSeams.push(...decls.archSeams);
  }
  return R.succeed({ traceDiffs: allTraceDiffs, archSeams: allArchSeams });
};

export const validateConfigPairAt = (input: {
  readonly cwd: string;
  readonly jsonFile?: string | undefined;
  readonly tomlFile?: string | undefined;
}): R.Result<ReadonlyArray<Declaration> | undefined, ConfigPairError> =>
  R.map(inspectConfigPairAt(input), (d) => d?.traceDiffs);
