import { parse } from "@babel/parser";
import * as Arr from "effect/Array";
import * as Rec from "effect/Record";

import {
  astOps,
  collectVitestAliases,
  evalConstBool,
  type ExecCtx,
  type InternalHygieneScan,
  isDefinitelyNullish,
  isFunctionNode,
  isMetaKey,
  isRec,
  lineOf,
  parserOptionsFor,
  type ScopedMutationHit,
  type ScopedResetHit,
  targetOfGlobalMember,
} from "./ast-helpers.ts";
import { savedOps } from "./saved-originals.ts";
import { scanCallsOps, type ScanHooks } from "./scanner-calls.ts";
import type {
  GlobalOrMockMutationKind,
  TeardownHookKind,
  TeardownResetKind,
} from "./schema.ts";
import { shadowOps } from "./shadow-tracker.ts";

const { branchExecCtx, downgrade, strProp } = astOps;
const { collectSavedOriginals, invalidateRestoresForMutation } = savedOps;
const { scanMutationOrCallNode } = scanCallsOps;
const {
  collectDirectShadows,
  collectHoistedShadows,
  collectPatternNames,
  exitsBeyond,
  mergeShadows,
  scanPatternTargets,
} = shadowOps;

const EMPTY_LABELS: ReadonlySet<string> = new Set();

const scanTestSourceHygieneWithHooks = (
  args: {
    readonly source: string;
    readonly filePath?: string | undefined;
  },
  hooks: ScanHooks
): InternalHygieneScan => {
  const { source, filePath = "test.ts" } = args;
  let programBody: ReadonlyArray<unknown>;
  try {
    const parsed = parse(source, parserOptionsFor(filePath));
    programBody = parsed.program.body;
  } catch (e) {
    const msg = e instanceof Error ? e.message : String(e);
    return {
      parseErrors: [msg],
      mutations: [],
      activeResets: [],
      deadBranchResets: [],
      outsideTeardownResets: [],
    };
  }

  const aliases = collectVitestAliases(programBody);
  const bindings = collectSavedOriginals(programBody, aliases);
  const mutations: Array<ScopedMutationHit> = [];
  const activeResets: Array<ScopedResetHit> = [];
  const deadBranchResets: Array<ScopedResetHit> = [];
  const outsideTeardownResets: Array<ScopedResetHit> = [];
  const hoistedLines: Array<number> = [];
  const scanState = { hasAnyMock: false, nextSuiteId: 0 };

  const progShadows = new Set<string>();
  for (const n of collectDirectShadows(programBody, true)) progShadows.add(n);
  collectHoistedShadows(programBody, progShadows);

  const pushMutation = (
    kind: GlobalOrMockMutationKind,
    target: string | null,
    line: number,
    suitePath: string,
    hook: TeardownHookKind | null,
    ctx: ExecCtx,
    insideDeferredFn: boolean,
    hookResets: Array<ScopedResetHit> | null
  ): void => {
    mutations.push({ kind, target, line, suitePath });
    if (hook !== null && !insideDeferredFn && ctx !== "dead") {
      if (hookResets !== null) {
        invalidateRestoresForMutation(
          hookResets,
          kind,
          target,
          suitePath,
          false
        );
      }
      invalidateRestoresForMutation(
        activeResets,
        kind,
        target,
        suitePath,
        true
      );
    }
  };

  const recordReset = (
    kind: TeardownResetKind,
    target: string | null,
    line: number,
    hook: TeardownHookKind | null,
    ctx: ExecCtx,
    suitePath: string,
    hookResets: Array<ScopedResetHit> | null
  ): void => {
    const hit: ScopedResetHit = { kind, target, hook, line, suitePath };
    if (hook === null) {
      outsideTeardownResets.push(hit);
      return;
    }
    const targetList = hookResets ?? activeResets;
    hooks.pushResetHit(ctx, hit, targetList, deadBranchResets);
  };

  const scanNode = (
    node: unknown,
    hook: TeardownHookKind | null,
    ctx: ExecCtx,
    insideDeferredFn: boolean,
    suitePath: string,
    shadowed: ReadonlySet<string>,
    hookResets: Array<ScopedResetHit> | null
  ): void => {
    if (Arr.isArray(node)) {
      let curCtx: ExecCtx = ctx;
      for (let i = 0; i < node.length; i += 1) {
        const item = node[i];
        scanNode(
          item,
          hook,
          curCtx,
          insideDeferredFn,
          suitePath,
          shadowed,
          hookResets
        );
        const term = exitsBeyond(item, EMPTY_LABELS, false);
        curCtx = hooks.advanceSeqCtx(curCtx, ctx, term);
      }
      return;
    }
    if (!isRec(node)) return;
    const t = node["type"];
    const line = lineOf(node);

    if (t === "BlockStatement") {
      const stmts = Arr.isArray(node["body"]) ? node["body"] : [];
      const localShadows = collectDirectShadows(stmts, false);
      scanNode(
        stmts,
        hook,
        ctx,
        insideDeferredFn,
        suitePath,
        mergeShadows(shadowed, localShadows),
        hookResets
      );
      return;
    }

    if (t === "IfStatement") {
      scanNode(
        node["test"],
        hook,
        ctx,
        insideDeferredFn,
        suitePath,
        shadowed,
        hookResets
      );
      const cond = evalConstBool(node["test"]);
      const consCtx = branchExecCtx(cond, ctx, true);
      const altCtx = branchExecCtx(cond, ctx, false);
      scanNode(
        node["consequent"],
        hook,
        consCtx,
        insideDeferredFn,
        suitePath,
        shadowed,
        hookResets
      );
      if (node["alternate"] !== null && node["alternate"] !== undefined) {
        scanNode(
          node["alternate"],
          hook,
          altCtx,
          insideDeferredFn,
          suitePath,
          shadowed,
          hookResets
        );
      }
      return;
    }

    if (t === "ConditionalExpression") {
      scanNode(
        node["test"],
        hook,
        ctx,
        insideDeferredFn,
        suitePath,
        shadowed,
        hookResets
      );
      const cond = evalConstBool(node["test"]);
      const consCtx = branchExecCtx(cond, ctx, true);
      const altCtx = branchExecCtx(cond, ctx, false);
      scanNode(
        node["consequent"],
        hook,
        consCtx,
        insideDeferredFn,
        suitePath,
        shadowed,
        hookResets
      );
      scanNode(
        node["alternate"],
        hook,
        altCtx,
        insideDeferredFn,
        suitePath,
        shadowed,
        hookResets
      );
      return;
    }

    if (t === "LogicalExpression") {
      scanNode(
        node["left"],
        hook,
        ctx,
        insideDeferredFn,
        suitePath,
        shadowed,
        hookResets
      );
      const op = node["operator"];
      let rightCtx: ExecCtx = downgrade(ctx, "conditional");
      if (op === "&&") {
        const l = evalConstBool(node["left"]);
        if (l === false) rightCtx = downgrade(ctx, "dead");
        else if (l === true) rightCtx = ctx;
      } else if (op === "||") {
        const l = evalConstBool(node["left"]);
        if (l === true) rightCtx = downgrade(ctx, "dead");
        else if (l === false) rightCtx = ctx;
      } else if (op === "??") {
        const n = isDefinitelyNullish(node["left"]);
        if (n === false) rightCtx = downgrade(ctx, "dead");
        else if (n === true) rightCtx = ctx;
      }
      scanNode(
        node["right"],
        hook,
        rightCtx,
        insideDeferredFn,
        suitePath,
        shadowed,
        hookResets
      );
      return;
    }

    if (t === "TryStatement") {
      scanNode(
        node["block"],
        hook,
        downgrade(ctx, "conditional"),
        insideDeferredFn,
        suitePath,
        shadowed,
        hookResets
      );
      if (node["handler"] !== null && node["handler"] !== undefined) {
        scanNode(
          node["handler"],
          hook,
          downgrade(ctx, "conditional"),
          insideDeferredFn,
          suitePath,
          shadowed,
          hookResets
        );
      }
      if (node["finalizer"] !== null && node["finalizer"] !== undefined) {
        scanNode(
          node["finalizer"],
          hook,
          ctx,
          insideDeferredFn,
          suitePath,
          shadowed,
          hookResets
        );
      }
      return;
    }

    if (t === "CatchClause") {
      const paramNames = new Set<string>();
      collectPatternNames(node["param"], paramNames);
      scanNode(
        node["body"],
        hook,
        ctx,
        insideDeferredFn,
        suitePath,
        mergeShadows(shadowed, paramNames),
        hookResets
      );
      return;
    }

    if (t === "SwitchStatement") {
      scanNode(
        node["discriminant"],
        hook,
        ctx,
        insideDeferredFn,
        suitePath,
        shadowed,
        hookResets
      );
      const cases = node["cases"];
      if (Arr.isArray(cases)) {
        for (const c of cases) {
          scanNode(
            c,
            hook,
            downgrade(ctx, "conditional"),
            insideDeferredFn,
            suitePath,
            shadowed,
            hookResets
          );
        }
      }
      return;
    }

    if (
      t === "ForStatement" ||
      t === "ForInStatement" ||
      t === "ForOfStatement" ||
      t === "WhileStatement" ||
      t === "DoWhileStatement"
    ) {
      if (t === "WhileStatement" || t === "ForStatement") {
        const cond = evalConstBool(node["test"]);
        const bodyCtx =
          cond === false
            ? downgrade(ctx, "dead")
            : downgrade(ctx, "conditional");
        if (t === "ForStatement") {
          scanNode(
            node["init"],
            hook,
            ctx,
            insideDeferredFn,
            suitePath,
            shadowed,
            hookResets
          );
          scanNode(
            node["test"],
            hook,
            ctx,
            insideDeferredFn,
            suitePath,
            shadowed,
            hookResets
          );
          scanNode(
            node["update"],
            hook,
            bodyCtx,
            insideDeferredFn,
            suitePath,
            shadowed,
            hookResets
          );
        } else {
          scanNode(
            node["test"],
            hook,
            ctx,
            insideDeferredFn,
            suitePath,
            shadowed,
            hookResets
          );
        }
        scanNode(
          node["body"],
          hook,
          bodyCtx,
          insideDeferredFn,
          suitePath,
          shadowed,
          hookResets
        );
        return;
      }
      if (t === "ForInStatement" || t === "ForOfStatement") {
        const left = node["left"];
        if (isRec(left) && left["type"] !== "VariableDeclaration") {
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
        } else {
          scanNode(
            left,
            hook,
            ctx,
            insideDeferredFn,
            suitePath,
            shadowed,
            hookResets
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
        scanNode(
          node["body"],
          hook,
          downgrade(ctx, "conditional"),
          insideDeferredFn,
          suitePath,
          shadowed,
          hookResets
        );
        return;
      }
      scanNode(
        node["body"],
        hook,
        downgrade(ctx, "conditional"),
        insideDeferredFn,
        suitePath,
        shadowed,
        hookResets
      );
      scanNode(
        node["test"],
        hook,
        downgrade(ctx, "conditional"),
        insideDeferredFn,
        suitePath,
        shadowed,
        hookResets
      );
      return;
    }

    if (
      scanMutationOrCallNode(
        {
          aliases,
          bindings,
          activeResets,
          hoistedLines,
          scanState,
          hooks,
          pushMutation,
          recordReset,
          scanNode,
        },
        node,
        t,
        line,
        hook,
        ctx,
        insideDeferredFn,
        suitePath,
        shadowed,
        hookResets
      )
    ) {
      return;
    }

    if (isFunctionNode(node)) {
      const fnShadows = new Set<string>();
      if (isRec(node["id"]) && node["id"]["type"] === "Identifier") {
        const fnName = strProp(node["id"], "name");
        if (fnName !== null) fnShadows.add(fnName);
      }
      collectPatternNames(node["params"], fnShadows);
      collectHoistedShadows(node["body"], fnShadows);
      const nextShadows = mergeShadows(shadowed, fnShadows);
      hooks.scanFnParts(scanNode, node, hook, ctx, suitePath, nextShadows);
      return;
    }

    for (const k in node) {
      if (!isMetaKey(k) && Rec.has(node, k)) {
        scanNode(
          node[k],
          hook,
          ctx,
          insideDeferredFn,
          suitePath,
          shadowed,
          hookResets
        );
      }
    }
  };

  scanNode(programBody, null, "active", false, "", progShadows, null);

  hooks.pushHoistedMocks(hoistedLines, scanState, mutations);

  return {
    parseErrors: [],
    mutations,
    activeResets,
    deadBranchResets,
    outsideTeardownResets,
  };
};

export const scanCoreOps = {
  scanTestSourceHygieneWithHooks,
};
