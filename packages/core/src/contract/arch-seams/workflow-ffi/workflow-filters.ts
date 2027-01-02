import * as Arr from "effect/Array";
import * as Rec from "effect/Record";
import * as R from "effect/Result";
import * as Str from "effect/String";

import type { SeamRec } from "../../seam-value.ts";
import { matchesSourceGlob } from "../../source-glob.ts";
import { parseWorkflowYaml } from "../../workflow-yaml.ts";
import type { ArchSeamFinding, WorkflowFiltersDecl } from "../schema.ts";

const isRec = (v: unknown): v is SeamRec =>
  typeof v === "object" && v !== null && !Arr.isArray(v);

const toProbeSample = (pattern: string): string =>
  Str.replaceAll(
    "**",
    "__ps_dir__/__ps_sub__"
  )(Str.replaceAll("*", "__ps_seg__")(Str.replaceAll("?", "x")(pattern)));

const matchesWorkflowPattern = (
  pattern: string,
  targetPath: string
): boolean => {
  const cleanPattern = Str.endsWith("/")(pattern) ? `${pattern}**` : pattern;
  if (matchesSourceGlob({ glob: cleanPattern, file: targetPath })) return true;
  const sample = toProbeSample(targetPath);
  if (
    sample !== targetPath &&
    matchesSourceGlob({ glob: cleanPattern, file: sample })
  )
    return true;
  return false;
};

const evaluateFilterList = (
  patterns: ReadonlyArray<string>,
  targetPath: string
): boolean => {
  let matched = false;
  for (const raw of patterns) {
    if (Str.startsWith("!")(raw)) {
      const inner = Str.slice(1)(raw);
      if (inner !== "" && matchesWorkflowPattern(inner, targetPath)) {
        matched = false;
      }
    } else if (matchesWorkflowPattern(raw, targetPath)) {
      matched = true;
    }
  }
  return matched;
};

const stringArray = (val: unknown): ReadonlyArray<string> | undefined => {
  if (!Arr.isArray(val)) return undefined;
  const out: Array<string> = [];
  for (const item of val) {
    if (typeof item !== "string") return undefined;
    out.push(item);
  }
  return out;
};

const extractTriggerMap = (
  onNode: unknown
): R.Result<ReadonlyMap<string, SeamRec | null>, string> => {
  const map = new Map<string, SeamRec | null>();
  if (onNode === undefined) {
    return R.fail("Workflow is missing 'on' trigger declaration");
  }
  if (typeof onNode === "string") {
    if (Str.trim(onNode) === "") {
      return R.fail("Workflow 'on' trigger name must be non-empty");
    }
    map.set(onNode, null);
    return R.succeed(map);
  }
  if (Arr.isArray(onNode)) {
    if (onNode.length === 0) {
      return R.fail("Workflow 'on' trigger array must not be empty");
    }
    for (const item of onNode) {
      if (typeof item !== "string" || Str.trim(item) === "") {
        return R.fail(
          "Workflow 'on' trigger array must contain only non-empty strings"
        );
      }
      map.set(item, null);
    }
    return R.succeed(map);
  }
  if (isRec(onNode)) {
    for (const key of Rec.keys(onNode)) {
      const v = onNode[key];
      if (v === null || v === undefined) {
        map.set(key, null);
      } else if (isRec(v)) {
        map.set(key, v);
      } else if (
        key === "schedule" &&
        Arr.isArray(v) &&
        v.length > 0 &&
        Arr.every(v, (item) => isRec(item))
      ) {
        map.set(key, null);
      } else {
        return R.fail(
          `Workflow trigger 'on.${key}' must be a mapping object or null`
        );
      }
    }
    return R.succeed(map);
  }
  return R.fail(
    "Workflow 'on' must be a trigger name, array of trigger names, or trigger mapping"
  );
};

export const evaluateWorkflowFilters = (input: {
  readonly wf: WorkflowFiltersDecl;
  readonly sourceMap: ReadonlyMap<string, string | null>;
  readonly push: (
    code: ArchSeamFinding["code"],
    message: string,
    target?: string
  ) => void;
}): void => {
  const { wf, sourceMap, push } = input;
  const reqTriggers = wf.required_triggers ?? ["pull_request", "push"];
  for (const wfPath of wf.workflows) {
    const raw = sourceMap.get(wfPath);
    if (raw === undefined || raw === null) {
      push("missing-source", `Missing workflow file: ${wfPath}`, wfPath);
      continue;
    }
    const parsed = parseWorkflowYaml(raw);
    if (R.isFailure(parsed) || !isRec(parsed.success)) {
      push(
        "invalid-workflow-yaml",
        `Invalid workflow YAML ${wfPath}: ${R.isFailure(parsed) ? parsed.failure.message : "expected mapping"}`,
        wfPath
      );
      continue;
    }
    const triggersRes = extractTriggerMap(parsed.success["on"]);
    if (R.isFailure(triggersRes)) {
      push(
        "invalid-workflow-yaml",
        `Invalid workflow triggers in ${wfPath}: ${triggersRes.failure}`,
        wfPath
      );
      continue;
    }
    const triggers = triggersRes.success;
    for (const trigger of reqTriggers) {
      if (!triggers.has(trigger)) {
        push(
          "workflow-trigger-missing",
          `Workflow ${wfPath} is missing required trigger '${trigger}'`,
          wfPath
        );
        continue;
      }
      const cfg = triggers.get(trigger);
      if (cfg === null || cfg === undefined) continue;
      const paths = Rec.has(cfg, "paths")
        ? stringArray(cfg["paths"])
        : undefined;
      const pathsIgnore = Rec.has(cfg, "paths-ignore")
        ? stringArray(cfg["paths-ignore"])
        : undefined;
      if (Rec.has(cfg, "paths") && paths === undefined) {
        push(
          "invalid-workflow-yaml",
          `Workflow ${wfPath} on.${trigger}.paths must be an array of strings`,
          wfPath
        );
        continue;
      }
      if (Rec.has(cfg, "paths-ignore") && pathsIgnore === undefined) {
        push(
          "invalid-workflow-yaml",
          `Workflow ${wfPath} on.${trigger}.paths-ignore must be an array of strings`,
          wfPath
        );
        continue;
      }
      for (const mutPath of wf.seam_mutating_paths) {
        if (paths !== undefined && !evaluateFilterList(paths, mutPath)) {
          push(
            "workflow-path-filter-gap",
            `Workflow ${wfPath} on.${trigger}.paths does not cover seam-mutating path '${mutPath}'`,
            wfPath
          );
        }
        if (
          pathsIgnore !== undefined &&
          evaluateFilterList(pathsIgnore, mutPath)
        ) {
          push(
            "workflow-path-ignored",
            `Workflow ${wfPath} on.${trigger}.paths-ignore excludes seam-mutating path '${mutPath}'`,
            wfPath
          );
        }
      }
      for (const forbidden of wf.forbid_ignored_paths ?? []) {
        if (
          pathsIgnore !== undefined &&
          evaluateFilterList(pathsIgnore, forbidden)
        ) {
          push(
            "workflow-path-ignored",
            `Workflow ${wfPath} on.${trigger}.paths-ignore excludes forbidden path '${forbidden}'`,
            wfPath
          );
        }
      }
    }
  }
};
