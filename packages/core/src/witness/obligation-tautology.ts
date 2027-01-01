import * as A from "effect/Array";
import * as Order from "effect/Order";
import * as Str from "effect/String";

import { asJsNode } from "./ast-walker.ts";
import { parseSourceSync } from "./js-parse.ts";
import {
  applyEffectApi,
  canTriggerObligation,
  collectExportedFunctions,
  hasAnyCoercionKey,
  hasCallableCoercionHook,
} from "./obligation-helpers.ts";
import * as X from "./obligation-syntax.ts";
import { apiOps } from "./obligation-tautology/apis.ts";
import { callOps } from "./obligation-tautology/calls.ts";
import { envOps } from "./obligation-tautology/env.ts";
import { execOps } from "./obligation-tautology/exec.ts";
import { exprOps } from "./obligation-tautology/expr.ts";
import { functionOps } from "./obligation-tautology/functions.ts";
import { heapOps } from "./obligation-tautology/heap.ts";
import { obligationOps } from "./obligation-tautology/obligations.ts";
import {
  type AnalysisInput,
  type Args,
  type BudgetState,
  type Env,
  type Item,
  ObligationBudgetError,
  type ObligationFinding,
  type ObligationFindingKind,
  type Runtime,
  sharedConst,
  sharedOps,
} from "./obligation-tautology/shared.ts";
import {
  type AstNode,
  type Binding,
  type Cell,
  type Effects,
  type FnVal,
  makeValues,
  type State,
  type Val,
} from "./obligation-values.ts";
import * as V from "./obligation-values.ts";

export type {
  ObligationBudgetExhaustion,
  ObligationFinding,
  ObligationFindingKind,
} from "./obligation-tautology/shared.ts";

const {
  ARITY,
  ASSERTIONS,
  DEFAULT_WORK_LIMIT,
  GUARDS,
  MAX_INLINE,
  PROPERTIES,
  PURE_GLOBALS,
  RUNNERS,
} = sharedConst;

const TAPES = new Set(["checkTape", "checkTapeProof"]);
const OBLIGATIONS = new Set([...X.EXPLORERS, ...TAPES, ...PROPERTIES]);

const { copyCell, isComputed, makeFrame } = sharedOps;

const uninit = (): never => {
  throw new Error("uninitialized");
};

const runProgram = (
  program: AstNode,
  source: string,
  workLimit: number,
  copiesEagerly: boolean,
  budgetState: BudgetState,
  findings: Map<AstNode, ObligationFinding>,
  unresolved: Map<AstNode, ObligationFinding>
): void => {
  const values = makeValues((work) => charge(work));
  const { fresh, lit } = values;
  const undef = lit(undefined);
  const index = X.indexMutations(program);
  const exportedFns = collectExportedFunctions(program);
  const mayCoerce = hasAnyCoercionKey(index);
  const mayHook = hasCallableCoercionHook(index);
  const forwardedParams = new Map<Val, AstNode>();
  let activeExportedFn: AstNode | null = null;
  const globals = new Map<string, Val>();
  const operands = new Map<AstNode, readonly [Val, Val]>();
  const outcomes = new Map<AstNode, Val>();
  const shaped = new Set<Val>();
  const laden = new Set<Val>();
  let strange = false;
  const nestedWrites = new Map<Binding, boolean>();
  const laterMembers = new Map<AstNode, ReadonlySet<string | null>>();
  const ran = new Map<string, Effects>();
  const effRan = new Map<string, readonly [Val, Effects]>();
  const generic = new Set<string>();
  const executed = new Set<Val>();
  const specialized = new Set<Val>();
  const stack: Array<AstNode> = [];
  let touched = new V.Marks();
  let roamed = false;
  let wandered = false;
  let active = 0;
  let quiet = 0;
  let inlined = 0;
  let special = false;
  let live = 0;
  let flagged = 0;
  let steps = 0;
  let slots = 0;
  let anyGrown = false;
  let site: AstNode | null = null;

  const charge = (work: number) => {
    steps += work;
    if (steps > workLimit) {
      budgetState.hit = { steps, workLimit };
      budgetState.offset = site === null ? 0 : X.startOf(site);
      throw ObligationBudgetError.make({
        steps,
        workLimit,
        offset: budgetState.offset,
      });
    }
  };
  const cloneState = (st: State): State => {
    charge(1 + st.heap.size);
    st.vars.indexKeys(index.isWritten, charge);
    return V.copyState(st);
  };
  const record = (kind: ObligationFindingKind, node: AstNode) => {
    if (active === 0 || quiet > 0) return;
    flagged += 1;
    const into = kind === "unresolved" ? unresolved : findings;
    if (into.has(node)) return;
    into.set(node, { kind, offset: X.startOf(site ?? node) });
  };
  const touch = (v: Val, lost = false) => {
    touched.add(v, lost);
  };
  const scoped = <T>(run: () => T): readonly [T, Effects] => {
    const [outer, outerRoam, outerWander] = [touched, roamed, wandered];
    touched = new V.Marks();
    roamed = false;
    wandered = false;
    const out = run();
    const mine: Effects = { cells: touched, roams: roamed, wandered };
    touched = outer;
    touched.addAll(mine.cells);
    roamed ||= outerRoam;
    wandered ||= outerWander;
    return [out, mine];
  };
  const quietly = <T>(run: () => T): T => {
    quiet += 1;
    const out = run();
    quiet -= 1;
    return out;
  };

  const markShaped = (st: State, v: Val) => {
    shaped.add(v);
    strange ||= v.tag !== "obj" || cellOf(st, v).escaped;
  };
  const isShaped = (base: Val, cell: Cell, key: string | null): boolean => {
    if (shaped.has(base)) return true;
    if (base.tag !== "opaque" && base.tag !== "term")
      return strange && cell.escaped;
    if (strange || (base.roams && shaped.size > 0)) return true;
    return index.hasAccessor(isComputed(key) ? null : key);
  };
  const cellOf = (st: State, base: Val): Cell =>
    st.heap.own(base) ??
    st.heap.keep(base, V.emptyCell(values.isRoaming(base)));
  const closure = (env: Env, node: AstNode): FnVal => {
    const v = values.closure(node, env.scope);
    env.frame.created.push(v);
    if (special) specialized.add(v);
    return v;
  };
  const within = (run: () => void) => {
    active += 1;
    run();
    active -= 1;
  };

  const rt: Runtime = {
    values,
    fresh,
    lit,
    undef,
    source,
    findings,
    unresolved,
    copiesEagerly,
    index,
    exportedFns,
    mayCoerce,
    mayHook,
    forwardedParams,
    globals,
    operands,
    outcomes,
    shaped,
    laden,
    nestedWrites,
    laterMembers,
    ran,
    generic,
    executed,
    specialized,
    stack,
    get activeExportedFn() {
      return activeExportedFn;
    },
    set activeExportedFn(next) {
      activeExportedFn = next;
    },
    get strange() {
      return strange;
    },
    set strange(next) {
      strange = next;
    },
    get touched() {
      return touched;
    },
    set touched(next) {
      touched = next;
    },
    get roamed() {
      return roamed;
    },
    set roamed(next) {
      roamed = next;
    },
    get wandered() {
      return wandered;
    },
    set wandered(next) {
      wandered = next;
    },
    get active() {
      return active;
    },
    set active(next) {
      active = next;
    },
    get quiet() {
      return quiet;
    },
    set quiet(next) {
      quiet = next;
    },
    get inlined() {
      return inlined;
    },
    set inlined(next) {
      inlined = next;
    },
    get special() {
      return special;
    },
    set special(next) {
      special = next;
    },
    get live() {
      return live;
    },
    set live(next) {
      live = next;
    },
    get flagged() {
      return flagged;
    },
    set flagged(next) {
      flagged = next;
    },
    get slots() {
      return slots;
    },
    set slots(next) {
      slots = next;
    },
    get anyGrown() {
      return anyGrown;
    },
    set anyGrown(next) {
      anyGrown = next;
    },
    get site() {
      return site;
    },
    set site(next) {
      site = next;
    },
    charge,
    cloneState,
    record,
    touch,
    scoped,
    quietly,
    markShaped,
    isShaped,
    cellOf,
    closure,
    within,
    checkReturn: (argument) => checkReturn(argument),
    runPredicate: (st, v, args, predicate, call) =>
      runPredicate(st, v, args, predicate, call),
    applyApi: (st, env, path, call, items) =>
      applyApi(st, env, path, call, items),
    newObject: uninit,
    arrayOf: uninit,
    read: uninit,
    observe: uninit,
    access: uninit,
    hide: uninit,
    forget: uninit,
    isLocal: uninit,
    expose: uninit,
    exposeEverything: uninit,
    write: uninit,
    invalidate: uninit,
    applyEffects: uninit,
    escape: uninit,
    mayAct: uninit,
    isInertValue: uninit,
    deferredState: uninit,
    joinStates: uninit,
    makeScope: uninit,
    declare: uninit,
    readVar: uninit,
    globalVal: uninit,
    branch: uninit,
    deadBranch: uninit,
    dependsOnErased: uninit,
    guardLoss: uninit,
    placeOf: uninit,
    bindPattern: uninit,
    convert: uninit,
    memberKey: uninit,
    runFunction: uninit,
    merged: uninit,
    exposeDeep: uninit,
    runDeferred: uninit,
    runCallback: uninit,
    unknownCall: uninit,
    inline: uninit,
    isolated: uninit,
    deepSame: uninit,
    comparedBy: uninit,
    checkConjuncts: uninit,
    judge: uninit,
    runTape: uninit,
    runModel: uninit,
    literalChecks: uninit,
    cellFields: uninit,
    elementsOf: uninit,
    evalItems: uninit,
    variantsOf: uninit,
    isStated: uninit,
    isCallable: uninit,
    runObligation: uninit,
    runWrapper: uninit,
    reshape: uninit,
    copyFields: uninit,
    applyNamed: uninit,
    callOpaque: uninit,
    isTapeSpec: uninit,
    tentatively: uninit,
    evalTagged: uninit,
    evalCall: uninit,
    evalObject: uninit,
    evalArray: uninit,
    evalClass: uninit,
    evaluate: uninit,
    havoc: uninit,
    hoist: uninit,
    block: uninit,
    exec: uninit,
  };

  const heap = heapOps.create(rt);
  const envMod = envOps.create(rt);
  const fnMod = functionOps.create(rt);
  const obMod = obligationOps.create(rt);
  const apiMod = apiOps.create(rt);
  const callMod = callOps.create(rt);
  const exprMod = exprOps.create(rt);
  const execMod = execOps.create(rt);
  Object.assign(
    rt,
    heap,
    envMod,
    fnMod,
    obMod,
    apiMod,
    callMod,
    exprMod,
    execMod
  );

  const { applyEffects, deferredState, observe } = heap;
  const { declare, dependsOnErased, makeScope } = envMod;
  const {
    convert,
    merged,
    runCallback,
    runDeferred,
    runFunction,
    unknownCall,
  } = fnMod;
  const { checkConjuncts, judge } = obMod;
  const { copyFields, isCallable, isStated, reshape, runObligation } = apiMod;
  const { block } = execMod;

  const checkReturn = (argument: unknown) => {
    if (!checkConjuncts(argument, true, true, false))
      checkConjuncts(argument, true, true, false, true);
  };
  const runPredicate = (
    st: State,
    v: Val,
    args: Args,
    predicate: boolean,
    call: AstNode
  ): void => {
    if (v.tag === "choice") {
      for (const o of v.options) runPredicate(st, o, args, predicate, call);
      return;
    }
    if (v.tag === "wrapped") {
      runPredicate(st, v.body, args, false, call);
      return;
    }
    if (v.tag !== "fn") {
      record("unresolved", call);
      return;
    }
    if (stack.includes(v.node)) {
      record("unresolved", call);
      return;
    }
    const before = live;
    const found = flagged;
    const exits = runCallback(st, v, args, predicate);
    const { node } = v;
    if (
      live === before &&
      flagged === found &&
      node["generator"] !== true &&
      node["async"] !== true &&
      A.every(
        exits,
        ({ value }) =>
          value === undef ||
          (values.truth(value) === true &&
            (!predicate || values.isBoolean(value)))
      )
    )
      record("vacuous-property", node);
  };
  const applyApi = (
    st: State,
    env: Env,
    path: string,
    call: AstNode,
    items: ReadonlyArray<Item>
  ): Val | undefined => {
    const nodes = A.map(items, (item) => item.node);
    const vals = A.map(items, (item) => item.value);
    const [first = undef, second = undef] = vals;
    const open = A.some(items, (item) => item.open);
    const assertion = ASSERTIONS.get(path);
    if (open && (assertion !== undefined || GUARDS.has(path)))
      record("unresolved", call);
    if (open && RUNNERS.has(path)) within(() => record("unresolved", call));
    if (assertion !== undefined) {
      if (!isStated(items, ARITY[assertion])) return unknownCall(st, vals);
      judge(st, assertion, call, nodes, vals, false);
      if (assertion === "deep") for (const v of vals) observe(st, v, true);
      if (assertion === "equal" || assertion === "unlike")
        convert(st, first, second);
      return undef;
    }
    if (GUARDS.has(path) && !isStated(items, 1)) return unknownCall(st, vals);
    if (path === "expect")
      return values.expectation(
        first,
        X.isNode(nodes[0]) ? nodes[0] : undefined,
        false
      );
    if (OBLIGATIONS.has(path)) {
      within(() => runObligation(st, path, call, items));
      return unknownCall(st, vals);
    }
    if (path === "fc.pre") {
      if (values.truth(first) === false) record("vacuous-guard", call);
      else if (dependsOnErased(first)) record("unresolved", call);
      return undef;
    }
    if (X.EFFECT_FUNCTIONS.has(path)) {
      const body = A.findFirst(vals, isCallable);
      unknownCall(st, vals);
      return body._tag === "Some"
        ? values.wrapped(body.value)
        : values.api(path);
    }
    const effectOut = applyEffectApi({
      ctx: {
        active: () => active,
        quiet: () => quiet,
        live: () => live,
        setLive: (next) => {
          live = next;
        },
        inlined: () => inlined,
        setInlined: (next) => {
          inlined = next;
        },
        maxInline: MAX_INLINE,
        stack,
        undef,
        effRan,
        eff: values.eff,
        unknownCall,
        applyEffects,
        deferredState,
        runFunction,
        scoped,
        merged,
      },
      st,
      path,
      vals,
      first,
    });
    if (effectOut !== undefined) return effectOut;
    if (open) return undefined;
    if (PURE_GLOBALS.has(path) || Str.startsWith("Math.")(path))
      convert(st, ...vals);
    if (PURE_GLOBALS.has(path) && vals.length === 1)
      return values.coerce(path, first);
    if (Str.startsWith("Math.")(path) && path !== "Math.random")
      return A.some(vals, (v) => v.tag === "obj" || v.tag === "fn")
        ? fresh()
        : values.term(`call:${path}`, vals);
    if (path === "Object.is" && vals.length === 2) {
      operands.set(call, [first, second]);
      return values.sameValue(first, second);
    }
    if (X.RESHAPERS.has(path)) {
      const targets = values.optionsOf(first);
      const held = A.flatMap(targets, (o) => {
        const cell = cellOf(st, o);
        return o.tag === "obj" && !cell.escaped
          ? [...cell.fields.values()]
          : [o];
      });
      const before = cloneState(st);
      unknownCall(st, [...vals.slice(1), ...held], true);
      for (const o of targets) reshape(st, before, o);
      return Str.startsWith("Reflect.")(path) ? values.success() : first;
    }
    if (path === "Object.freeze") return first;
    if (path === "Object.assign" && first.tag === "obj") {
      for (const from of vals.slice(1)) copyFields(st, env, first, from);
      return first;
    }
    return undefined;
  };

  const scope = makeScope(null, program);
  const frame = makeFrame(false);
  const env: Env = { scope, frame };
  const st: State = {
    vars: new V.SlotMap((v) => v, copiesEagerly),
    heap: new V.SlotMap(copyCell, copiesEagerly),
    dead: false,
    roaming: false,
  };
  for (const name of X.hoistedVars(program))
    st.vars.set(declare(scope, name), undef);
  block(st, env, X.nodesOf(program, "body"));
  for (const fn of frame.created) if (!executed.has(fn)) runDeferred(st, fn);
};

const analyzeProgram = (
  input: AnalysisInput,
  budgetState: BudgetState,
  findings: Map<AstNode, ObligationFinding>,
  unresolved: Map<AstNode, ObligationFinding>
): ReadonlyArray<ObligationFinding> => {
  const {
    parsed,
    source,
    workLimit = DEFAULT_WORK_LIMIT,
    copiesEagerly = false,
  } = input;
  if (Number.isNaN(workLimit))
    return [{ kind: "unresolved", offset: 0, refusal: true }];
  if (parsed.internalFailure)
    return [{ kind: "unresolved", offset: 0, refusal: true }];
  if (parsed.errors.length > 0) return [{ kind: "unresolved", offset: 0 }];
  const program: AstNode = asJsNode({ ...parsed.program });
  const unhandled = X.findUnhandledObligationNodes(program);
  if (unhandled.length > 0)
    return A.sort(
      A.map(unhandled, (u): ObligationFinding => ({
        kind: "unresolved",
        offset: u.start ?? 0,
      })),
      Order.mapInput(Order.Number, (f: ObligationFinding) => f.offset)
    );
  if (!canTriggerObligation(program)) return [];
  runProgram(
    program,
    source,
    workLimit,
    copiesEagerly,
    budgetState,
    findings,
    unresolved
  );
  return [];
};

const captureFailure = (run: () => void): ReadonlyArray<ObligationFinding> => {
  try {
    run();
    return [];
  } catch {
    return [{ kind: "unresolved", offset: 0 }];
  }
};

export const analyzeObligations = (
  input: AnalysisInput
): ReadonlyArray<ObligationFinding> => {
  const findings = new Map<AstNode, ObligationFinding>();
  const unresolved = new Map<AstNode, ObligationFinding>();
  const budgetState: BudgetState = { hit: undefined, offset: 0 };
  let preflight: ReadonlyArray<ObligationFinding> = [];
  const aborted = captureFailure(() => {
    preflight = analyzeProgram(input, budgetState, findings, unresolved);
  });
  const failures = A.map(aborted, (failure): ObligationFinding =>
    budgetState.hit !== undefined
      ? { ...failure, offset: budgetState.offset, budget: budgetState.hit }
      : { ...failure, refusal: true }
  );
  return A.sort(
    [...preflight, ...failures, ...findings.values(), ...unresolved.values()],
    Order.mapInput(Order.Number, (f: ObligationFinding) => f.offset)
  );
};
export const detectTautologicalObligations = (input: {
  readonly filename: string;
  readonly source: string;
  readonly workLimit?: number | undefined;
  readonly copiesEagerly?: boolean | undefined;
}): ReadonlyArray<ObligationFinding> =>
  analyzeObligations({ ...input, parsed: parseSourceSync(input) });
