import * as Arr from "effect/Array";
import * as Rec from "effect/Record";
import * as Str from "effect/String";

import {
  astOps,
  isFunctionNode,
  isMetaKey,
  isRec,
  type ScopedResetHit,
  targetOfGlobalMember,
  unwrapExpr,
  type VitestAliases,
} from "./ast-helpers.ts";
import type { GlobalOrMockMutationKind } from "./schema.ts";
import { type BindingTracker, shadowOps } from "./shadow-tracker.ts";

const {
  formatStaticPath,
  hookKindOf,
  isDescribeCall,
  isGlobalOrEnvObjectCall,
  pathsOverlap,
  propKeyName,
  strProp,
  suiteCovers,
  viMethodOf,
} = astOps;
const {
  collectDirectShadows,
  collectHoistedShadows,
  collectPatternNames,
  mergeShadows,
  poisonBinding,
  poisonPattern,
  recordBindingCandidate,
  recordMutationAt,
  scanPatternTargets,
} = shadowOps;

const collectSavedOriginals = (
  body: ReadonlyArray<unknown>,
  aliases: VitestAliases
): BindingTracker => {
  const tracker: BindingTracker = {
    savedOriginals: new Map(),
    poisoned: new Set(),
    declaredCount: new Map(),
    firstMutations: new Map(),
    wildGlobalMutatedAt: undefined,
    wildEnvMutatedAt: undefined,
  };
  let seq = 0;
  let nextSuiteId = 0;
  const nextPos = (): number => {
    const p = seq;
    seq += 1;
    return p;
  };

  const progShadows = new Set<string>();
  for (const n of collectDirectShadows(body, true)) progShadows.add(n);
  collectHoistedShadows(body, progShadows);

  const walk = (
    node: unknown,
    insideHook: boolean,
    suitePath: string,
    shadowed: ReadonlySet<string>
  ): void => {
    if (Arr.isArray(node)) {
      for (const item of node) walk(item, insideHook, suitePath, shadowed);
      return;
    }
    if (!isRec(node)) return;
    const t = node["type"];

    if (t === "BlockStatement") {
      const stmts = Arr.isArray(node["body"]) ? node["body"] : [];
      const localShadows = collectDirectShadows(stmts, false);
      walk(stmts, insideHook, suitePath, mergeShadows(shadowed, localShadows));
      return;
    }

    if (
      t === "ImportSpecifier" ||
      t === "ImportDefaultSpecifier" ||
      t === "ImportNamespaceSpecifier"
    ) {
      const local = strProp(node["local"], "name");
      if (local !== null) poisonBinding(tracker, local);
      return;
    }

    if (t === "VariableDeclarator") {
      const id = node["id"];
      const init = node["init"];
      if (init !== null && init !== undefined) {
        walk(init, insideHook, suitePath, shadowed);
      }
      if (isRec(id) && id["type"] === "Identifier") {
        const name = strProp(id, "name");
        if (name !== null) {
          const count = (tracker.declaredCount.get(name) ?? 0) + 1;
          tracker.declaredCount.set(name, count);
          if (count > 1 || insideHook) {
            poisonBinding(tracker, name);
          } else if (init !== null && init !== undefined) {
            const hit = targetOfGlobalMember(init);
            if (hit !== null && hit.target !== null) {
              recordBindingCandidate(tracker, name, hit, nextPos(), suitePath);
            } else {
              poisonBinding(tracker, name);
            }
          }
        }
      } else {
        poisonPattern(tracker, id);
      }
      return;
    }

    if (t === "AssignmentExpression") {
      const left = node["left"];
      const right = node["right"];
      walk(right, insideHook, suitePath, shadowed);
      const pos = nextPos();
      if (isRec(left) && left["type"] === "Identifier") {
        const name = strProp(left, "name");
        if (name !== null) {
          const hit =
            node["operator"] === "=" ? targetOfGlobalMember(right) : null;
          if (!insideHook && hit !== null && hit.target !== null) {
            recordBindingCandidate(tracker, name, hit, pos, suitePath);
          } else {
            poisonBinding(tracker, name);
          }
        }
      } else {
        scanPatternTargets(
          left,
          (tgt) => {
            if (isRec(tgt) && tgt["type"] === "Identifier") {
              const name = strProp(tgt, "name");
              if (name !== null) poisonBinding(tracker, name);
            } else {
              const hit = targetOfGlobalMember(tgt);
              if (hit !== null)
                recordMutationAt(tracker, hit.kind, hit.target, pos);
            }
          },
          (expr) => {
            walk(expr, insideHook, suitePath, shadowed);
          }
        );
      }
      return;
    }

    if (t === "ForInStatement" || t === "ForOfStatement") {
      const left = node["left"];
      const pos = nextPos();
      if (isRec(left) && left["type"] !== "VariableDeclaration") {
        scanPatternTargets(
          left,
          (tgt) => {
            if (isRec(tgt) && tgt["type"] === "Identifier") {
              const name = strProp(tgt, "name");
              if (name !== null) poisonBinding(tracker, name);
            } else {
              const hit = targetOfGlobalMember(tgt);
              if (hit !== null)
                recordMutationAt(tracker, hit.kind, hit.target, pos);
            }
          },
          (expr) => {
            walk(expr, insideHook, suitePath, shadowed);
          }
        );
      } else {
        walk(left, insideHook, suitePath, shadowed);
      }
      walk(node["right"], insideHook, suitePath, shadowed);
      walk(node["body"], insideHook, suitePath, shadowed);
      return;
    }

    if (t === "UpdateExpression") {
      const arg = node["argument"];
      if (isRec(arg) && arg["type"] === "Identifier") {
        const name = strProp(arg, "name");
        if (name !== null) poisonBinding(tracker, name);
      } else {
        const hit = targetOfGlobalMember(arg);
        if (hit !== null)
          recordMutationAt(tracker, hit.kind, hit.target, nextPos());
      }
      walk(arg, insideHook, suitePath, shadowed);
      return;
    }

    if (t === "UnaryExpression" && node["operator"] === "delete") {
      const hit = targetOfGlobalMember(node["argument"]);
      if (hit !== null)
        recordMutationAt(tracker, hit.kind, hit.target, nextPos());
      walk(node["argument"], insideHook, suitePath, shadowed);
      return;
    }

    if (t === "CatchClause") {
      const paramNames = new Set<string>();
      collectPatternNames(node["param"], paramNames);
      for (const name of paramNames) poisonBinding(tracker, name);
      walk(
        node["body"],
        insideHook,
        suitePath,
        mergeShadows(shadowed, paramNames)
      );
      return;
    }

    if (t === "CallExpression") {
      const callee = node["callee"];
      const args = Arr.isArray(node["arguments"]) ? node["arguments"] : [];
      const detectedHook = hookKindOf(callee, aliases, shadowed);
      if (detectedHook !== null && !insideHook && args.length > 0) {
        for (let i = 0; i < args.length; i += 1) {
          walk(args[i], i === 0 ? true : insideHook, suitePath, shadowed);
        }
        return;
      }
      if (
        isDescribeCall(callee, aliases, shadowed) &&
        !insideHook &&
        args.length >= 2
      ) {
        walk(callee, insideHook, suitePath, shadowed);
        const childSuite = `${suitePath}/${String(nextSuiteId)}`;
        nextSuiteId += 1;
        for (let i = 0; i < args.length; i += 1) {
          walk(
            args[i],
            insideHook,
            i === args.length - 1 ? childSuite : suitePath,
            shadowed
          );
        }
        return;
      }
      const viMethod = viMethodOf(callee, aliases, shadowed);
      if (viMethod === "stubGlobal" || viMethod === "stubEnv") {
        const key = propKeyName(args[0], true);
        const kind: GlobalOrMockMutationKind =
          viMethod === "stubGlobal" ? "vi-stub-global" : "vi-stub-env";
        const target =
          key === null
            ? null
            : formatStaticPath(
                viMethod === "stubGlobal" ? "globalThis" : "process.env",
                [key]
              );
        recordMutationAt(tracker, kind, target, nextPos());
      } else {
        const objHit = isGlobalOrEnvObjectCall(callee, args);
        if (objHit !== null) {
          recordMutationAt(tracker, objHit.kind, objHit.target, nextPos());
        }
      }
      walk(callee, insideHook, suitePath, shadowed);
      for (const arg of args) walk(arg, insideHook, suitePath, shadowed);
      return;
    }

    if (isFunctionNode(node)) {
      const fnShadows = new Set<string>();
      if (isRec(node["id"]) && node["id"]["type"] === "Identifier") {
        const fnName = strProp(node["id"], "name");
        if (fnName !== null) {
          poisonBinding(tracker, fnName);
          fnShadows.add(fnName);
        }
      }
      collectPatternNames(node["params"], fnShadows);
      for (const name of fnShadows) poisonBinding(tracker, name);
      collectHoistedShadows(node["body"], fnShadows);
      const nextShadows = mergeShadows(shadowed, fnShadows);
      walk(node["params"], insideHook, suitePath, nextShadows);
      walk(node["body"], insideHook, suitePath, nextShadows);
      return;
    }

    for (const k in node) {
      if (!isMetaKey(k) && Rec.has(node, k)) {
        walk(node[k], insideHook, suitePath, shadowed);
      }
    }
  };

  walk(body, false, "", progShadows);
  return tracker;
};

const isSavedOriginalRestore = (
  tracker: BindingTracker,
  rhs: unknown,
  target: string | null,
  hookSuitePath: string = ""
): boolean => {
  if (target === null) return false;
  const inner = unwrapExpr(rhs);
  if (!isRec(inner) || inner["type"] !== "Identifier") return false;
  const name = strProp(inner, "name");
  if (name === null || tracker.poisoned.has(name)) return false;
  const saved = tracker.savedOriginals.get(name);
  if (saved === undefined || saved.target !== target) return false;
  return suiteCovers(saved.suitePath, hookSuitePath);
};

const invalidateRestoresForMutation = (
  resets: Array<ScopedResetHit>,
  kind: GlobalOrMockMutationKind,
  target: string | null,
  mutSuitePath: string,
  matchAnySuiteOverlap: boolean
): void => {
  for (let i = resets.length - 1; i >= 0; i -= 1) {
    const r = resets[i];
    if (r === undefined) continue;
    if (
      matchAnySuiteOverlap &&
      !suiteCovers(r.suitePath, mutSuitePath) &&
      !suiteCovers(mutSuitePath, r.suitePath)
    ) {
      continue;
    }
    let invalidated = false;
    if (
      r.kind === "explicit-global-restore" &&
      (kind === "global-assign" ||
        kind === "global-define" ||
        kind === "vi-stub-global")
    ) {
      if (target === null) {
        invalidated =
          r.target === null || Str.startsWith("globalThis")(r.target);
      } else {
        invalidated = r.target !== null && pathsOverlap(r.target, target);
      }
    } else if (
      r.kind === "explicit-global-restore" &&
      (kind === "process-env-assign" || kind === "vi-stub-env")
    ) {
      if (target === null) {
        invalidated =
          r.target === null || Str.startsWith("process.env")(r.target);
      } else {
        invalidated = r.target !== null && pathsOverlap(r.target, target);
      }
    } else if (r.kind === "unstub-all-globals" && kind === "vi-stub-global") {
      invalidated = true;
    } else if (r.kind === "unstub-all-envs" && kind === "vi-stub-env") {
      invalidated = true;
    } else if (r.kind === "restore-all-mocks" && kind === "vi-spy-global") {
      invalidated = true;
    } else if (
      r.kind === "unmock" &&
      (kind === "vi-mock" || kind === "vi-do-mock")
    ) {
      invalidated = target === null || r.target === target;
    }
    if (invalidated) {
      resets.splice(i, 1);
    }
  }
};

export const savedOps = {
  collectSavedOriginals,
  invalidateRestoresForMutation,
  isSavedOriginalRestore,
};
