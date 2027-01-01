import * as Arr from "effect/Array";

import {
  astOps,
  type AstVal,
  type ExecCtx,
  isFunctionNode,
  isGlobalObjectExpr,
  isProcessEnvExpr,
  isRec,
  lineOf,
  resetKindOfViMethod,
  type ScopedMutationHit,
  type ScopedResetHit,
  targetOfGlobalMember,
  unwrapExpr,
  type VitestAliases,
} from "./ast-helpers.ts";
import type {
  GlobalOrMockMutationKind,
  TeardownHookKind,
  TeardownResetKind,
} from "./schema.ts";
import { type BindingTracker, shadowOps } from "./shadow-tracker.ts";

const {
  formatStaticPath,
  hookKindOf,
  isDescribeCall,
  isGlobalOrEnvObjectCall,
  propKeyName,
  strProp,
  viMethodOf,
} = astOps;
const {
  collectHoistedShadows,
  collectPatternNames,
  mergeShadows,
  scanPatternTargets,
} = shadowOps;

export type ScanNodeFn = (
  node: unknown,
  hook: TeardownHookKind | null,
  ctx: ExecCtx,
  insideDeferredFn: boolean,
  suitePath: string,
  shadowed: ReadonlySet<string>,
  hookResets: Array<ScopedResetHit> | null
) => void;

export interface ScanHooks {
  readonly pushResetHit: (
    ctx: ExecCtx,
    hit: ScopedResetHit,
    targetList: Array<ScopedResetHit>,
    deadBranchResets: Array<ScopedResetHit>
  ) => void;
  readonly advanceSeqCtx: (
    curCtx: ExecCtx,
    ctx: ExecCtx,
    term: "always" | "may" | "none"
  ) => ExecCtx;
  readonly checkSavedRestore: (
    bindings: BindingTracker,
    node: Record<string, AstVal>,
    hit: {
      readonly kind: GlobalOrMockMutationKind;
      readonly target: string | null;
    },
    suitePath: string
  ) => boolean;
  readonly resolveHookCtx: (insideDeferredFn: boolean, ctx: ExecCtx) => ExecCtx;
  readonly scanFnParts: (
    scanNode: ScanNodeFn,
    node: Record<string, AstVal>,
    hook: TeardownHookKind | null,
    ctx: ExecCtx,
    suitePath: string,
    nextShadows: ReadonlySet<string>
  ) => void;
  readonly pushHoistedMocks: (
    hoistedLines: ReadonlyArray<number>,
    scanState: { hasAnyMock: boolean; nextSuiteId: number },
    mutations: Array<ScopedMutationHit>
  ) => void;
}

export interface ScanCtx {
  readonly aliases: VitestAliases;
  readonly bindings: BindingTracker;
  readonly activeResets: Array<ScopedResetHit>;
  readonly hoistedLines: Array<number>;
  readonly scanState: { hasAnyMock: boolean; nextSuiteId: number };
  readonly hooks: ScanHooks;
  readonly pushMutation: (
    kind: GlobalOrMockMutationKind,
    target: string | null,
    line: number,
    suitePath: string,
    hook: TeardownHookKind | null,
    ctx: ExecCtx,
    insideDeferredFn: boolean,
    hookResets: Array<ScopedResetHit> | null
  ) => void;
  readonly recordReset: (
    kind: TeardownResetKind,
    target: string | null,
    line: number,
    hook: TeardownHookKind | null,
    ctx: ExecCtx,
    suitePath: string,
    hookResets: Array<ScopedResetHit> | null
  ) => void;
  readonly scanNode: ScanNodeFn;
}

const scanMutationOrCallNode = (
  s: ScanCtx,
  node: Record<string, AstVal>,
  t: AstVal,
  line: number,
  hook: TeardownHookKind | null,
  ctx: ExecCtx,
  insideDeferredFn: boolean,
  suitePath: string,
  shadowed: ReadonlySet<string>,
  hookResets: Array<ScopedResetHit> | null
): boolean => {
  const {
    aliases,
    activeResets,
    hoistedLines,
    scanState,
    pushMutation,
    recordReset,
    scanNode,
  } = s;
  if (t === "AssignmentExpression") {
    const left = node["left"];
    const leftUnwrapped = unwrapExpr(left);
    if (
      isRec(leftUnwrapped) &&
      (leftUnwrapped["type"] === "MemberExpression" ||
        leftUnwrapped["type"] === "Identifier")
    ) {
      const hit = targetOfGlobalMember(leftUnwrapped);
      if (hit !== null) {
        const isValidRestore =
          hook !== null &&
          !insideDeferredFn &&
          node["operator"] === "=" &&
          s.hooks.checkSavedRestore(s.bindings, node, hit, suitePath);
        if (isValidRestore) {
          recordReset(
            "explicit-global-restore",
            hit.target,
            line,
            hook,
            ctx,
            suitePath,
            hookResets
          );
        } else {
          pushMutation(
            hit.kind,
            hit.target,
            line,
            suitePath,
            hook,
            ctx,
            insideDeferredFn,
            hookResets
          );
        }
      }
      if (leftUnwrapped["type"] === "MemberExpression") {
        scanNode(
          leftUnwrapped["object"],
          hook,
          ctx,
          insideDeferredFn,
          suitePath,
          shadowed,
          hookResets
        );
        if (leftUnwrapped["computed"] === true) {
          scanNode(
            leftUnwrapped["property"],
            hook,
            ctx,
            insideDeferredFn,
            suitePath,
            shadowed,
            hookResets
          );
        }
      }
    } else {
      scanPatternTargets(
        left,
        (tgt) => {
          const hit = targetOfGlobalMember(tgt);
          if (hit !== null) {
            pushMutation(
              hit.kind,
              hit.target,
              lineOf(tgt),
              suitePath,
              hook,
              ctx,
              insideDeferredFn,
              hookResets
            );
          }
        },
        (expr) => {
          scanNode(
            expr,
            hook,
            ctx,
            insideDeferredFn,
            suitePath,
            shadowed,
            hookResets
          );
        }
      );
    }
    scanNode(
      node["right"],
      hook,
      ctx,
      insideDeferredFn,
      suitePath,
      shadowed,
      hookResets
    );
    return true;
  }

  if (t === "UpdateExpression") {
    const hit = targetOfGlobalMember(node["argument"]);
    if (hit !== null) {
      pushMutation(
        hit.kind,
        hit.target,
        line,
        suitePath,
        hook,
        ctx,
        insideDeferredFn,
        hookResets
      );
    }
    scanNode(
      node["argument"],
      hook,
      ctx,
      insideDeferredFn,
      suitePath,
      shadowed,
      hookResets
    );
    return true;
  }

  if (t === "UnaryExpression" && node["operator"] === "delete") {
    const hit = targetOfGlobalMember(node["argument"]);
    if (hit !== null) {
      if (hook !== null && !insideDeferredFn && hit.target !== null) {
        recordReset(
          "explicit-global-restore",
          hit.target,
          line,
          hook,
          ctx,
          suitePath,
          hookResets
        );
      } else {
        pushMutation(
          hit.kind,
          hit.target,
          line,
          suitePath,
          hook,
          ctx,
          insideDeferredFn,
          hookResets
        );
      }
    }
    scanNode(
      node["argument"],
      hook,
      ctx,
      insideDeferredFn,
      suitePath,
      shadowed,
      hookResets
    );
    return true;
  }

  if (t === "CallExpression") {
    const callee = node["callee"];
    const args = Arr.isArray(node["arguments"]) ? node["arguments"] : [];

    const detectedHook = hookKindOf(callee, aliases, shadowed);
    if (detectedHook !== null && hook === null && args.length > 0) {
      const hookCtx: ExecCtx = s.hooks.resolveHookCtx(insideDeferredFn, ctx);
      const fn = args[0];
      if (isFunctionNode(fn) && isRec(fn)) {
        const fnShadows = new Set<string>();
        if (isRec(fn["id"]) && fn["id"]["type"] === "Identifier") {
          const fnName = strProp(fn["id"], "name");
          if (fnName !== null) fnShadows.add(fnName);
        }
        collectPatternNames(fn["params"], fnShadows);
        collectHoistedShadows(fn["body"], fnShadows);
        const nextShadows = mergeShadows(shadowed, fnShadows);
        const localHookResets: Array<ScopedResetHit> = [];
        scanNode(
          fn["params"],
          detectedHook,
          "dead",
          true,
          suitePath,
          nextShadows,
          null
        );
        scanNode(
          fn["body"],
          detectedHook,
          hookCtx,
          false,
          suitePath,
          nextShadows,
          localHookResets
        );
        for (const r of localHookResets) activeResets.push(r);
      } else {
        scanNode(fn, null, ctx, insideDeferredFn, suitePath, shadowed, null);
      }
      for (let i = 1; i < args.length; i += 1) {
        scanNode(
          args[i],
          null,
          ctx,
          insideDeferredFn,
          suitePath,
          shadowed,
          null
        );
      }
      return true;
    }

    if (
      isDescribeCall(callee, aliases, shadowed) &&
      hook === null &&
      args.length >= 2
    ) {
      scanNode(
        callee,
        hook,
        ctx,
        insideDeferredFn,
        suitePath,
        shadowed,
        hookResets
      );
      const childSuite = `${suitePath}/${String(scanState.nextSuiteId)}`;
      scanState.nextSuiteId += 1;
      for (let i = 0; i < args.length; i += 1) {
        const arg = args[i];
        if (i === args.length - 1 && isFunctionNode(arg) && isRec(arg)) {
          const fnShadows = new Set<string>();
          if (isRec(arg["id"]) && arg["id"]["type"] === "Identifier") {
            const fnName = strProp(arg["id"], "name");
            if (fnName !== null) fnShadows.add(fnName);
          }
          collectPatternNames(arg["params"], fnShadows);
          collectHoistedShadows(arg["body"], fnShadows);
          const nextShadows = mergeShadows(shadowed, fnShadows);
          scanNode(
            arg["params"],
            hook,
            "dead",
            true,
            childSuite,
            nextShadows,
            hookResets
          );
          scanNode(
            arg["body"],
            hook,
            ctx,
            insideDeferredFn,
            childSuite,
            nextShadows,
            hookResets
          );
        } else {
          scanNode(
            arg,
            hook,
            ctx,
            insideDeferredFn,
            suitePath,
            shadowed,
            hookResets
          );
        }
      }
      return true;
    }

    const viMethod = viMethodOf(callee, aliases, shadowed);
    if (viMethod !== null) {
      const resetKind = resetKindOfViMethod(viMethod);
      if (resetKind !== null) {
        const resetTarget =
          resetKind === "unmock" ? propKeyName(args[0], true) : null;
        recordReset(
          resetKind,
          resetTarget,
          line,
          insideDeferredFn ? null : hook,
          ctx,
          suitePath,
          hookResets
        );
      } else if (viMethod === "stubGlobal") {
        const target = propKeyName(args[0], true);
        pushMutation(
          "vi-stub-global",
          target === null ? null : formatStaticPath("globalThis", [target]),
          line,
          suitePath,
          hook,
          ctx,
          insideDeferredFn,
          hookResets
        );
      } else if (viMethod === "stubEnv") {
        const target = propKeyName(args[0], true);
        pushMutation(
          "vi-stub-env",
          target === null ? null : formatStaticPath("process.env", [target]),
          line,
          suitePath,
          hook,
          ctx,
          insideDeferredFn,
          hookResets
        );
      } else if (viMethod === "spyOn") {
        if (
          args.length > 0 &&
          (isGlobalObjectExpr(args[0]) || isProcessEnvExpr(args[0]))
        ) {
          const target = propKeyName(args[1], true);
          pushMutation(
            "vi-spy-global",
            target === null
              ? null
              : formatStaticPath(
                  isProcessEnvExpr(args[0]) ? "process.env" : "globalThis",
                  [target]
                ),
            line,
            suitePath,
            hook,
            ctx,
            insideDeferredFn,
            hookResets
          );
        }
      } else if (viMethod === "mock") {
        scanState.hasAnyMock = true;
        pushMutation(
          "vi-mock",
          propKeyName(args[0], true),
          line,
          suitePath,
          hook,
          ctx,
          insideDeferredFn,
          hookResets
        );
      } else if (viMethod === "doMock") {
        scanState.hasAnyMock = true;
        pushMutation(
          "vi-do-mock",
          propKeyName(args[0], true),
          line,
          suitePath,
          hook,
          ctx,
          insideDeferredFn,
          hookResets
        );
      } else if (viMethod === "hoisted") {
        hoistedLines.push(line);
      }
    }

    const objHit = isGlobalOrEnvObjectCall(callee, args);
    if (objHit !== null) {
      if (
        hook !== null &&
        !insideDeferredFn &&
        objHit.isDelete &&
        objHit.target !== null
      ) {
        recordReset(
          "explicit-global-restore",
          objHit.target,
          line,
          hook,
          ctx,
          suitePath,
          hookResets
        );
      } else {
        pushMutation(
          objHit.kind,
          objHit.target,
          line,
          suitePath,
          hook,
          ctx,
          insideDeferredFn,
          hookResets
        );
      }
    }

    scanNode(
      callee,
      hook,
      ctx,
      insideDeferredFn,
      suitePath,
      shadowed,
      hookResets
    );
    for (const arg of args) {
      scanNode(
        arg,
        hook,
        ctx,
        insideDeferredFn,
        suitePath,
        shadowed,
        hookResets
      );
    }
    return true;
  }
  return false;
};

export const scanCallsOps = {
  scanMutationOrCallNode,
};
