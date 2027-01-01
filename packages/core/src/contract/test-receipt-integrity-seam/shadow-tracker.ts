import * as Arr from "effect/Array";
import * as Rec from "effect/Record";

import {
  astOps,
  evalConstBool,
  isFunctionNode,
  isMetaKey,
  isRec,
} from "./ast-helpers.ts";
import type { GlobalOrMockMutationKind } from "./schema.ts";

const { pathsOverlap, strProp } = astOps;

export type ExitKind = "always" | "may" | "none";

const exitsBeyond = (
  node: unknown,
  caughtLabels: ReadonlySet<string>,
  catchesUnlabeled: boolean
): ExitKind => {
  if (Arr.isArray(node)) {
    let sawMay = false;
    for (const item of node) {
      const e = exitsBeyond(item, caughtLabels, catchesUnlabeled);
      if (e === "always") return "always";
      if (e === "may") sawMay = true;
    }
    return sawMay ? "may" : "none";
  }
  if (!isRec(node)) return "none";
  const t = node["type"];
  if (t === "ReturnStatement" || t === "ThrowStatement") return "always";
  if (t === "BreakStatement") {
    const label = strProp(node["label"], "name");
    if (label === null) return catchesUnlabeled ? "none" : "always";
    return caughtLabels.has(label) ? "none" : "always";
  }
  if (t === "ContinueStatement") {
    const label = strProp(node["label"], "name");
    if (label === null) return catchesUnlabeled ? "none" : "always";
    return caughtLabels.has(label) ? "none" : "always";
  }
  if (t === "BlockStatement") {
    return exitsBeyond(node["body"], caughtLabels, catchesUnlabeled);
  }
  if (t === "IfStatement") {
    const cond = evalConstBool(node["test"]);
    if (cond === true) {
      return exitsBeyond(node["consequent"], caughtLabels, catchesUnlabeled);
    }
    if (cond === false) {
      return node["alternate"] !== null && node["alternate"] !== undefined
        ? exitsBeyond(node["alternate"], caughtLabels, catchesUnlabeled)
        : "none";
    }
    const c = exitsBeyond(node["consequent"], caughtLabels, catchesUnlabeled);
    const a =
      node["alternate"] !== null && node["alternate"] !== undefined
        ? exitsBeyond(node["alternate"], caughtLabels, catchesUnlabeled)
        : "none";
    if (c === "always" && a === "always") return "always";
    if (c !== "none" || a !== "none") return "may";
    return "none";
  }
  if (t === "TryStatement") {
    const fin =
      node["finalizer"] !== null && node["finalizer"] !== undefined
        ? exitsBeyond(node["finalizer"], caughtLabels, catchesUnlabeled)
        : "none";
    if (fin === "always") return "always";
    const blk = exitsBeyond(node["block"], caughtLabels, catchesUnlabeled);
    const handler = node["handler"];
    let base: ExitKind = blk;
    if (isRec(handler)) {
      const hdl = exitsBeyond(handler["body"], caughtLabels, catchesUnlabeled);
      if (blk === "always" && hdl === "always") base = "always";
      else if (blk !== "none" || hdl !== "none") base = "may";
      else base = "none";
    }
    if (base === "none" && fin === "may") return "may";
    return base;
  }
  if (t === "SwitchStatement") {
    const cases = node["cases"];
    if (!Arr.isArray(cases)) return "none";
    for (const c of cases) {
      if (
        isRec(c) &&
        exitsBeyond(c["consequent"], caughtLabels, true) !== "none"
      ) {
        return "may";
      }
    }
    return "none";
  }
  if (
    t === "ForStatement" ||
    t === "ForInStatement" ||
    t === "ForOfStatement" ||
    t === "WhileStatement" ||
    t === "DoWhileStatement"
  ) {
    return exitsBeyond(node["body"], caughtLabels, true) !== "none"
      ? "may"
      : "none";
  }
  if (t === "LabeledStatement") {
    const label = strProp(node["label"], "name");
    if (label === null) {
      return exitsBeyond(node["body"], caughtLabels, catchesUnlabeled);
    }
    const nextCaught = new Set<string>(caughtLabels);
    nextCaught.add(label);
    return exitsBeyond(node["body"], nextCaught, catchesUnlabeled);
  }
  return "none";
};

const collectPatternNames = (
  pattern: unknown,
  out: Set<string>
): void => {
  if (Arr.isArray(pattern)) {
    for (const item of pattern) collectPatternNames(item, out);
    return;
  }
  if (!isRec(pattern)) return;
  const t = pattern["type"];
  if (t === "Identifier") {
    const name = strProp(pattern, "name");
    if (name !== null) out.add(name);
    return;
  }
  if (t === "AssignmentPattern") {
    collectPatternNames(pattern["left"], out);
    return;
  }
  if (t === "RestElement") {
    collectPatternNames(pattern["argument"], out);
    return;
  }
  if (t === "ArrayPattern") {
    collectPatternNames(pattern["elements"], out);
    return;
  }
  if (t === "ObjectPattern") {
    const props = pattern["properties"];
    if (Arr.isArray(props)) {
      for (const prop of props) {
        if (!isRec(prop)) continue;
        if (prop["type"] === "RestElement") {
          collectPatternNames(prop["argument"], out);
        } else {
          collectPatternNames(prop["value"], out);
        }
      }
    }
  }
};

const scanPatternTargets = (
  pattern: unknown,
  onTarget: (target: unknown) => void,
  onExpr: (expr: unknown) => void
): void => {
  if (Arr.isArray(pattern)) {
    for (const item of pattern) scanPatternTargets(item, onTarget, onExpr);
    return;
  }
  if (!isRec(pattern)) return;
  const t = pattern["type"];
  if (t === "MemberExpression" || t === "Identifier") {
    onTarget(pattern);
    return;
  }
  if (
    t === "ParenthesizedExpression" ||
    t === "TSAsExpression" ||
    t === "TSSatisfiesExpression" ||
    t === "TSNonNullExpression" ||
    t === "TSTypeAssertion"
  ) {
    scanPatternTargets(pattern["expression"], onTarget, onExpr);
    return;
  }
  if (t === "AssignmentPattern") {
    scanPatternTargets(pattern["left"], onTarget, onExpr);
    onExpr(pattern["right"]);
    return;
  }
  if (t === "RestElement") {
    scanPatternTargets(pattern["argument"], onTarget, onExpr);
    return;
  }
  if (t === "ArrayPattern") {
    scanPatternTargets(pattern["elements"], onTarget, onExpr);
    return;
  }
  if (t === "ObjectPattern") {
    const props = pattern["properties"];
    if (Arr.isArray(props)) {
      for (const prop of props) {
        if (!isRec(prop)) continue;
        if (prop["type"] === "RestElement") {
          scanPatternTargets(prop["argument"], onTarget, onExpr);
        } else {
          if (prop["computed"] === true) onExpr(prop["key"]);
          scanPatternTargets(prop["value"], onTarget, onExpr);
        }
      }
    }
  }
};

const collectHoistedShadows = (
  node: unknown,
  out: Set<string>
): void => {
  if (Arr.isArray(node)) {
    for (const item of node) collectHoistedShadows(item, out);
    return;
  }
  if (!isRec(node)) return;
  const t = node["type"];
  if (isFunctionNode(node)) {
    if (t === "FunctionDeclaration" && isRec(node["id"])) {
      const name = strProp(node["id"], "name");
      if (name !== null) out.add(name);
    }
    return;
  }
  if (t === "VariableDeclaration" && node["kind"] === "var") {
    const decls = node["declarations"];
    if (Arr.isArray(decls)) {
      for (const d of decls) {
        if (isRec(d)) collectPatternNames(d["id"], out);
      }
    }
    return;
  }
  if (t === "ClassDeclaration" || t === "ImportDeclaration") return;
  for (const k in node) {
    if (!isMetaKey(k) && Rec.has(node, k)) {
      collectHoistedShadows(node[k], out);
    }
  }
};

const collectDirectShadows = (
  stmts: ReadonlyArray<unknown>,
  isProgram: boolean
): Set<string> => {
  const out = new Set<string>();
  for (const stmt of stmts) {
    if (!isRec(stmt)) continue;
    const t = stmt["type"];
    if (isProgram && t === "ImportDeclaration") {
      const src = strProp(stmt["source"], "value");
      if (src !== "vitest" && stmt["importKind"] !== "type") {
        const specs = stmt["specifiers"];
        if (Arr.isArray(specs)) {
          for (const spec of specs) {
            if (!isRec(spec) || spec["importKind"] === "type") continue;
            const local = strProp(spec["local"], "name");
            if (local !== null) out.add(local);
          }
        }
      }
      continue;
    }
    if (t === "VariableDeclaration") {
      const decls = stmt["declarations"];
      if (Arr.isArray(decls)) {
        for (const d of decls) {
          if (isRec(d)) collectPatternNames(d["id"], out);
        }
      }
      continue;
    }
    if (t === "FunctionDeclaration" || t === "ClassDeclaration") {
      const name = strProp(stmt["id"], "name");
      if (name !== null) out.add(name);
      continue;
    }
    if (
      isProgram &&
      t === "ExportNamedDeclaration" &&
      isRec(stmt["declaration"])
    ) {
      const inner = stmt["declaration"];
      const it = inner["type"];
      if (it === "VariableDeclaration" && Arr.isArray(inner["declarations"])) {
        for (const d of inner["declarations"]) {
          if (isRec(d)) collectPatternNames(d["id"], out);
        }
      } else if (it === "FunctionDeclaration" || it === "ClassDeclaration") {
        const name = strProp(inner["id"], "name");
        if (name !== null) out.add(name);
      }
    }
  }
  return out;
};

const mergeShadows = (
  base: ReadonlySet<string>,
  extra: ReadonlySet<string>
): ReadonlySet<string> => {
  if (extra.size === 0) return base;
  if (base.size === 0) return extra;
  const next = new Set<string>(base);
  for (const name of extra) next.add(name);
  return next;
};

export interface SavedOriginalInfo {
  readonly target: string;
  readonly pos: number;
  readonly suitePath: string;
}

export interface BindingTracker {
  readonly savedOriginals: Map<string, SavedOriginalInfo>;
  readonly poisoned: Set<string>;
  readonly declaredCount: Map<string, number>;
  readonly firstMutations: Map<string, number>;
  wildGlobalMutatedAt: number | undefined;
  wildEnvMutatedAt: number | undefined;
}

const recordMutationAt = (
  tracker: BindingTracker,
  kind: GlobalOrMockMutationKind,
  target: string | null,
  pos: number
): void => {
  if (
    kind === "global-assign" ||
    kind === "global-define" ||
    kind === "vi-stub-global"
  ) {
    if (target === null) {
      if (
        tracker.wildGlobalMutatedAt === undefined ||
        pos < tracker.wildGlobalMutatedAt
      ) {
        tracker.wildGlobalMutatedAt = pos;
      }
      return;
    }
  } else if (kind === "process-env-assign" || kind === "vi-stub-env") {
    if (target === null) {
      if (
        tracker.wildEnvMutatedAt === undefined ||
        pos < tracker.wildEnvMutatedAt
      ) {
        tracker.wildEnvMutatedAt = pos;
      }
      return;
    }
  } else {
    return;
  }
  const prev = tracker.firstMutations.get(target);
  if (prev === undefined || pos < prev) {
    tracker.firstMutations.set(target, pos);
  }
};

const isMutatedBeforeOrAt = (
  tracker: BindingTracker,
  kind: "global-assign" | "process-env-assign",
  target: string,
  pos: number
): boolean => {
  const wild =
    kind === "process-env-assign"
      ? tracker.wildEnvMutatedAt
      : tracker.wildGlobalMutatedAt;
  if (wild !== undefined && wild <= pos) return true;
  for (const [mutTarget, mutPos] of tracker.firstMutations) {
    if (mutPos <= pos && pathsOverlap(mutTarget, target)) return true;
  }
  return false;
};

const poisonBinding = (tracker: BindingTracker, name: string): void => {
  tracker.savedOriginals.delete(name);
  tracker.poisoned.add(name);
};

const poisonPattern = (
  tracker: BindingTracker,
  pattern: unknown
): void => {
  const names = new Set<string>();
  collectPatternNames(pattern, names);
  for (const name of names) poisonBinding(tracker, name);
};

const recordBindingCandidate = (
  tracker: BindingTracker,
  name: string,
  hit: {
    readonly kind: "global-assign" | "process-env-assign";
    readonly target: string | null;
  } | null,
  pos: number,
  suitePath: string
): void => {
  if (tracker.poisoned.has(name) || hit === null || hit.target === null) {
    poisonBinding(tracker, name);
    return;
  }
  if (tracker.savedOriginals.has(name)) {
    poisonBinding(tracker, name);
    return;
  }
  if (isMutatedBeforeOrAt(tracker, hit.kind, hit.target, pos)) {
    poisonBinding(tracker, name);
    return;
  }
  tracker.savedOriginals.set(name, { target: hit.target, pos, suitePath });
};

export const shadowOps = {
  collectDirectShadows,
  collectHoistedShadows,
  collectPatternNames,
  exitsBeyond,
  isMutatedBeforeOrAt,
  mergeShadows,
  poisonBinding,
  poisonPattern,
  recordBindingCandidate,
  recordMutationAt,
  scanPatternTargets,
};
