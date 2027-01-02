import {
  applyImport,
  joinEffects,
  runBlock,
  runHoist,
  runSwitch,
} from "../obligation-helpers.ts";
import * as X from "../obligation-syntax.ts";
import type { AstNode, Effects, State, Val } from "../obligation-values.ts";
import * as V from "../obligation-values.ts";
import {
  type Env,
  type LoopTarget,
  type Runtime,
  sharedConst,
  sharedOps,
} from "./shared.ts";

const { MAX_EVAL_DEPTH, MAX_ROUNDS } = sharedConst;
const { adopt, importedApi } = sharedOps;
const NOTHING: Effects = { cells: new V.Marks(), roams: false };

const create = (rt: Runtime) => {
  const {
    cellOf,
    checkReturn,
    cloneState,
    closure,
    findings,
    fresh,
    index,
    lit,
    quietly,
    scoped,
    undef,
    unresolved,
    values,
  } = rt;
  const applyEffects: Runtime["applyEffects"] = (...args) =>
    rt.applyEffects(...args);
  const bindPattern: Runtime["bindPattern"] = (...args) =>
    rt.bindPattern(...args);
  const branch: Runtime["branch"] = (...args) => rt.branch(...args);
  const deadBranch: Runtime["deadBranch"] = (...args) => rt.deadBranch(...args);
  const declare: Runtime["declare"] = (...args) => rt.declare(...args);
  const escape: Runtime["escape"] = (...args) => rt.escape(...args);
  const evalClass: Runtime["evalClass"] = (...args) => rt.evalClass(...args);
  const evaluate: Runtime["evaluate"] = (...args) => rt.evaluate(...args);
  const exposeEverything: Runtime["exposeEverything"] = (...args) =>
    rt.exposeEverything(...args);
  const forget: Runtime["forget"] = (...args) => rt.forget(...args);
  const guardLoss: Runtime["guardLoss"] = (...args) => rt.guardLoss(...args);
  const invalidate: Runtime["invalidate"] = (...args) => rt.invalidate(...args);
  const joinStates: Runtime["joinStates"] = (...args) => rt.joinStates(...args);
  const makeScope: Runtime["makeScope"] = (...args) => rt.makeScope(...args);

  const havoc = (st: State, node: AstNode, mine: Effects): void => {
    const { names, keys } = index.mutatedWithin(node);
    st.vars.each((b) => {
      if (names.has(b.name)) st.vars.delete(b);
    });
    st.heap.each((v, seen) => {
      if (!seen.escaped || !V.holds(seen)) return;
      const cell = cellOf(st, v);
      for (const key of keys) forget(cell, key);
    });
    applyEffects(st, { ...mine, roams: false });
    st.roaming ||= mine.roams;
    if (X.suspends(node)) invalidate(st);
    st.dead = false;
  };
  const covers = (st: State, all: Effects, some: Effects): boolean => {
    let covered = all.roams || !some.roams;
    st.heap.eachMarked(some.cells, (v, _, gone) => {
      const known = all.cells.get(v);
      covered &&= known === true || known === gone;
    });
    return covered;
  };
  const checkpoint = () => {
    const [found, unsure] = [new Map(findings), new Map(unresolved)];
    const counts = [rt.live, rt.flagged] as const;
    return () => {
      findings.clear();
      unresolved.clear();
      for (const [node, f] of found) findings.set(node, f);
      for (const [node, f] of unsure) unresolved.set(node, f);
      [rt.live, rt.flagged] = counts;
    };
  };
  const collectGrown = (
    backEdges: ReadonlyArray<State>,
    entry: State
  ): Set<Val> => {
    const out = new Set<Val>();
    if (!rt.anyGrown) return out;
    for (const st of backEdges)
      st.heap.each((v, cell) => {
        if ((cell.grown ?? 0) > 0 && entry.heap.get(v) !== undefined)
          out.add(v);
      });
    return out;
  };
  const applyGrown = (st: State, grown: ReadonlySet<Val>): void => {
    for (const v of grown) {
      if (st.heap.get(v) === undefined) continue;
      const cell = cellOf(st, v);
      if ((cell.grown ?? 0) === 0) cell.grown = 1;
    }
  };
  const isDead = (s: State): boolean => s.dead;
  const loopExitKind = (
    s: State,
    bodyEnv: Env,
    update: unknown,
    test: unknown,
    isDoWhile: boolean,
    isQuiet: boolean
  ): "none" | "repeat" | "exit" => {
    if (isDead(s)) return "none";
    const run = (expr: unknown) =>
      isQuiet
        ? quietly(() => evaluate(s, bodyEnv, expr))
        : evaluate(s, bodyEnv, expr);
    if (X.isNode(update)) run(update);
    if (isDead(s)) return "none";
    if (isDoWhile && X.isNode(test)) {
      const truth = values.truth(run(test));
      if (truth === false) return "exit";
    }
    return "repeat";
  };
  const coversGrown = (
    all: ReadonlySet<Val>,
    some: ReadonlySet<Val>
  ): boolean => {
    for (const v of some) if (!all.has(v)) return false;
    return true;
  };
  const speculate = (
    st: State,
    run: (s: State) => {
      readonly backEdges: ReadonlyArray<State>;
      readonly fellThrough: boolean;
      readonly breaks: boolean;
    }
  ) => {
    const draft = cloneState(st);
    const [result, mine] = scoped(() => quietly(() => run(draft)));
    return [mine, collectGrown(result.backEdges, st)] as const;
  };
  const execLoop = (st: State, outer: Env, n: AstNode): void => {
    const env: Env = { scope: makeScope(outer.scope, n), frame: outer.frame };
    const type = X.typeOf(n);
    const { body, init, left, right, test, update } = n;
    if (type === "ForStatement" && X.isNode(init)) {
      if (X.typeOf(init) === "VariableDeclaration") {
        for (const name of X.declaredNames([init])) declare(env.scope, name);
        exec(st, env, init);
      } else evaluate(st, env, init);
    }
    const isEach = type === "ForInStatement" || type === "ForOfStatement";
    if (isEach) {
      const over = evaluate(st, env, right);
      const cell = st.heap.get(over);
      const empty =
        type === "ForOfStatement" &&
        over.tag === "obj" &&
        over.isArray &&
        cell?.complete === true &&
        cell.fields.size === 1 &&
        cell.fields.get("length") === lit(0);
      if (empty) {
        deadBranch(body);
        return;
      }
      escape(st, over);
    } else if (type !== "DoWhileStatement" && X.isNode(test)) {
      const entry = quietly(() => evaluate(cloneState(st), env, test));
      if (values.truth(entry) === false) {
        evaluate(st, env, test);
        deadBranch(body);
        return;
      }
    }
    const once = (s: State) => {
      const continues: Array<State> = [];
      const target: LoopTarget = {
        label: outer.label ?? null,
        continues,
        outer: outer.loop ?? null,
        breaks: false,
        continued: false,
      };
      const bodyEnv: Env = {
        scope: env.scope,
        frame: env.frame,
        label: undefined,
        inFinally: false,
        inSwitch: false,
        loop: target,
      };
      if (isEach && X.typeOf(left) === "VariableDeclaration") {
        for (const name of X.declaredNames([left])) declare(env.scope, name);
        for (const d of X.nodesOf(left, "declarations"))
          if (X.isNode(d)) bindPattern(s, bodyEnv, d["id"], fresh(), "declare");
      } else if (isEach) bindPattern(s, bodyEnv, left, fresh(), "assign");
      if (X.isNode(test) && type !== "DoWhileStatement")
        guardLoss(test, evaluate(s, bodyEnv, test), body, undefined);
      exec(s, bodyEnv, body);
      const backEdges: Array<State> = [];
      const isDoWhile = type === "DoWhileStatement";
      const mainExit = loopExitKind(s, bodyEnv, update, test, isDoWhile, false);
      let fellThrough = mainExit !== "none";
      if (mainExit === "repeat") backEdges.push(s);
      for (const c of continues) {
        const contExit = loopExitKind(
          c,
          bodyEnv,
          update,
          test,
          isDoWhile,
          true
        );
        if (contExit !== "none") fellThrough = true;
        if (contExit === "repeat") backEdges.push(c);
      }
      if (continues.length === 0 && target.continued) fellThrough = true;
      return { backEdges, fellThrough, breaks: target.breaks };
    };
    const guess = cloneState(st);
    havoc(guess, n, NOTHING);
    const exits = env.frame.exits.length;
    let [mine, grown] = speculate(guess, once);
    let lastExit = { fellThrough: true, breaks: false };
    for (let round = 0; ; round += 1) {
      env.frame.exits.length = exits;
      havoc(st, n, mine);
      if (round === MAX_ROUNDS) exposeEverything(st);
      applyGrown(st, grown);
      const undo = checkpoint();
      const [result, next] = scoped(() => once(cloneState(st)));
      lastExit = result;
      const nextGrown = collectGrown(result.backEdges, st);
      if (coversGrown(grown, nextGrown)) {
        if (round === MAX_ROUNDS || covers(st, mine, next)) break;
      } else if (round === MAX_ROUNDS) break;
      undo();
      mine = joinEffects({ a: mine, b: next });
      for (const v of nextGrown) grown.add(v);
    }
    const endless =
      !isEach &&
      (type === "ForStatement" && !X.isNode(test)
        ? true
        : test !== null &&
          test !== undefined &&
          values.truth(quietly(() => evaluate(cloneState(st), env, test))) ===
            true);
    st.dead = endless && X.isNode(body) && !X.breaksOut(body);
    if (
      (type === "DoWhileStatement" || endless) &&
      !lastExit.breaks &&
      (endless || !lastExit.fellThrough)
    )
      st.dead = true;
  };
  const execIf = (st: State, env: Env, n: AstNode): void => {
    const { alternate, consequent, test } = n;
    const outcome = evaluate(st, env, test);
    const known = values.truth(outcome);
    if (known === undefined) guardLoss(test, outcome, consequent, alternate);
    if (known !== undefined) {
      deadBranch(known ? alternate : consequent);
      const taken = known ? consequent : alternate;
      if (X.isNode(taken)) exec(st, env, taken);
      return;
    }
    branch(
      st,
      (s) => {
        exec(s, env, consequent);
        return undef;
      },
      (s) => {
        if (X.isNode(alternate)) exec(s, env, alternate);
        return undef;
      }
    );
  };
  const completes = (st: State, env: Env, n: AstNode): boolean => {
    st.dead = false;
    exec(st, env, n);
    return !st.dead;
  };
  const execTry = (st: State, outer: Env, n: AstNode): void => {
    const { block: body, finalizer, handler } = n;
    const { frame } = outer;
    let env: Env = X.leaves(finalizer)
      ? { ...outer, frame: { ...frame, predicate: false } }
      : outer;
    if (X.isNode(finalizer)) env = { ...env, inFinally: true };
    const before = cloneState(st);
    const start = frame.exits.length;
    const savedLive = rt.live;
    const [, mine] = scoped(() => exec(st, env, body));
    if (X.isNode(body)) havoc(before, body, mine);
    if (X.isNode(handler)) {
      rt.live = savedLive;
      const caught = cloneState(before);
      const scope = makeScope(env.scope, handler);
      const inner: Env = { ...env, scope };
      for (const name of X.patternNames(handler["param"])) declare(scope, name);
      bindPattern(caught, inner, handler["param"], fresh(), "declare");
      exec(caught, inner, handler["body"]);
      const [joined] = joinStates(st, caught);
      adopt(st, joined);
    }
    if (!X.isNode(finalizer)) return;
    for (const { state, value } of frame.exits.splice(start)) {
      const s = cloneState(state);
      if (completes(s, outer, finalizer)) frame.exits.push({ state: s, value });
    }
    const finBefore = rt.live;
    const finState = st.dead ? before : st;
    exec(finState, outer, finalizer);
    if (finState.dead && rt.live === finBefore) rt.live = savedLive;
  };
  const execSwitch = (st: State, env: Env, n: AstNode): void => {
    evaluate(st, env, n["discriminant"]);
    const inner: Env = {
      ...env,
      scope: makeScope(env.scope, n),
      inSwitch: true,
    };
    runSwitch({
      st,
      node: n,
      evaluate: (s, expr) => evaluate(s, inner, expr),
      hoist: (statements) => hoist(st, inner, statements),
      cloneState,
      scoped,
      joinStates,
      exec: (s, stmt) => exec(s, inner, stmt),
      havoc,
    });
  };
  const hoist = (
    st: State,
    env: Env,
    statements: ReadonlyArray<unknown>
  ): void =>
    runHoist({
      st,
      statements,
      declareName: (name) => st.vars.delete(declare(env.scope, name)),
      declareFn: (name, s) =>
        st.vars.set(declare(env.scope, name), closure(env, s)),
    });
  const block = (
    st: State,
    env: Env,
    statements: ReadonlyArray<unknown>
  ): void =>
    runBlock({
      st,
      statements,
      hoist: () => hoist(st, env, statements),
      deadBranch,
      exec: (s) => exec(st, env, s),
    });
  const execImport = (st: State, env: Env, n: AstNode): void =>
    applyImport({
      st,
      node: n,
      resolveApi: importedApi,
      bindApi: (local, path) =>
        st.vars.set(
          declare(env.scope, local),
          path === null ? fresh() : values.api(path)
        ),
    });
  const exec = (st: State, env: Env, raw: unknown): void => {
    if (!X.isNode(raw)) return;
    if (rt.evalDepth >= MAX_EVAL_DEPTH)
      throw new Error("Maximum AST depth exceeded");
    rt.evalDepth += 1;
    try {
      execNode(st, env, raw);
    } finally {
      rt.evalDepth -= 1;
    }
  };
  const execNode = (st: State, env: Env, n: AstNode): void => {
    switch (X.typeOf(n)) {
      case "ExpressionStatement":
        evaluate(st, env, n["expression"]);
        return;
      case "VariableDeclaration":
        for (const d of X.nodesOf(n, "declarations")) {
          if (!X.isNode(d)) continue;
          if (!X.isNode(d["init"]) && n["kind"] === "var") continue;
          const v = evaluate(st, env, d["init"]);
          if (!st.dead) bindPattern(st, env, d["id"], v, "declare");
        }
        return;
      case "ReturnStatement": {
        const value = X.isNode(n["argument"])
          ? evaluate(st, env, n["argument"])
          : undef;
        if (st.dead) return;
        if (env.frame.predicate) checkReturn(n["argument"]);
        env.frame.exits.push({ value, state: cloneState(st) });
        st.dead = true;
        return;
      }
      case "ThrowStatement":
        escape(st, evaluate(st, env, n["argument"]));
        rt.live += 1;
        st.dead = true;
        return;
      case "BreakStatement": {
        const name = X.isNode(n["label"]) ? X.textOf(n["label"], "name") : null;
        let target = env.loop ?? null;
        if (name !== null) {
          while (target !== null && target.label !== name)
            target = target.outer;
          if (target !== null) target.breaks = true;
        } else if (target !== null && env.inSwitch !== true)
          target.breaks = true;
        st.dead = true;
        return;
      }
      case "ContinueStatement": {
        const name = X.isNode(n["label"]) ? X.textOf(n["label"], "name") : null;
        let target = env.loop ?? null;
        while (target !== null && name !== null && target.label !== name)
          target = target.outer;
        if (target !== null) {
          target.continued = true;
          if (rt.anyGrown && env.inFinally !== true)
            target.continues.push(cloneState(st));
        }
        st.dead = true;
        return;
      }
      case "BlockStatement":
      case "TSModuleBlock":
        block(
          st,
          { ...env, scope: makeScope(env.scope, n) },
          X.nodesOf(n, "body")
        );
        return;
      case "IfStatement":
        execIf(st, env, n);
        return;
      case "ForStatement":
      case "ForInStatement":
      case "ForOfStatement":
      case "WhileStatement":
      case "DoWhileStatement":
        execLoop(st, env, n);
        return;
      case "LabeledStatement": {
        const before = cloneState(st);
        const bodyType = X.typeOf(n["body"]);
        const labeled =
          X.isNode(n["body"]) &&
          (bodyType === "ForStatement" ||
            bodyType === "ForInStatement" ||
            bodyType === "ForOfStatement" ||
            bodyType === "WhileStatement" ||
            bodyType === "DoWhileStatement")
            ? { ...env, label: X.textOf(n["label"], "name") }
            : env;
        const [, mine] = scoped(() => exec(st, labeled, n["body"]));
        if (X.isNode(n["body"])) havoc(before, n["body"], mine);
        adopt(st, before);
        return;
      }
      case "TryStatement":
        execTry(st, env, n);
        return;
      case "SwitchStatement":
        execSwitch(st, env, n);
        return;
      case "ClassDeclaration":
        evalClass(st, env, n);
        return;
      case "ImportDeclaration":
        execImport(st, env, n);
        return;
      case "ExportNamedDeclaration":
        exec(st, env, n["declaration"]);
        return;
      case "ExportDefaultDeclaration": {
        const { declaration } = n;
        if (X.typeOf(declaration) === "ClassDeclaration")
          exec(st, env, declaration);
        else if (X.isFunction(declaration)) closure(env, declaration);
        else evaluate(st, env, declaration);
        return;
      }
      case "TSExportAssignment":
        evaluate(st, env, n["expression"]);
        return;
      case "TSModuleDeclaration":
        exec(st, env, n["body"]);
        return;
      default:
        if (!X.isClassifiedObligationNode(n))
          unresolved.set(n, { kind: "unresolved", offset: X.startOf(n) });
    }
  };

  return { block, exec, havoc, hoist };
};

export const execOps = { create };
