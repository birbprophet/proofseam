import { spawnSync } from "node:child_process";
import { existsSync, realpathSync } from "node:fs";
import { dirname, join } from "node:path";

import * as C from "@proofseam/core/contract";
import * as W from "@proofseam/core/witness/stateful-drift";
import * as A from "effect/Array";
import * as Cause from "effect/Cause";
import * as Config from "effect/Config";
import * as E from "effect/Effect";
import { FileSystem } from "effect/FileSystem";
import * as Num from "effect/Number";
import * as Order from "effect/Order";
import * as Rec from "effect/Record";
import * as S from "effect/Schema";
import * as Str from "effect/String";

const solver = `
import {readFileSync} from "node:fs";
import {init,killThreads} from "z3-solver";
const api = await init();
const z = new api.Context("drift");
const opt = new z.Optimize();
opt.set("timeout",Number(process.env.TIMEOUT)||4000);
opt.fromString(readFileSync(0,"utf8"));
const status = await opt.check();
if (status === "unknown") throw new Error("Z3 unknown");
const model = status === "sat" ? opt.model() : null;
const values = model && Array.from({length:Number(process.env.COUNT)},(_,i) =>
  Number(model.eval(z.Int.const("x"+i),true).value()));
await killThreads(api.em);
if (process.env.SPEC) {
  const {runSpockCheck} = await import("@milkenjoyer/formal/spock");
  const {NodeServices} = await import("@effect/platform-node");
  const E = await import("effect/Effect");
  const check = runSpockCheck({spec:process.env.SPEC,workers:1,noCache:true,timeoutSeconds:4});
  const result = await E.runPromise(E.provide(check,NodeServices.layer));
  if (result.status !== "ok" && result.status !== "invariant")
    throw new Error(result.message ?? result.status);
  if ((values?.[0] ?? -1) !== (result.status === "ok" ? -1 : result.trace.length-1))
    throw new Error("Spock and Z3 disagree");
}
console.log(JSON.stringify(values));`;

const DEFAULT_SOLVER_TIMEOUT_MS = 60_000;
const SOLVER_TIMEOUT_ENV = "PROOFSEAM_STATEFUL_DRIFT_TIMEOUT_MS";

class StatefulDriftCliError extends S.TaggedError<
  StatefulDriftCliError,
  { readonly brand: unique symbol }
>()("StatefulDriftCliError", {
  code: S.Literals([
    "config",
    "unsupported",
    "replay-mismatch",
    "missing-witness",
  ]),
  message: S.String,
}) {}

const driftError = (code: StatefulDriftCliError["code"], message: string) =>
  StatefulDriftCliError.make({ code, message });

const resolveSolverTimeoutMs = E.gen(function* () {
  const raw = yield* Config.String(SOLVER_TIMEOUT_ENV).pipe(
    Config.withDefault("")
  );
  const trimmed = Str.trim(raw);
  if (trimmed === "") return DEFAULT_SOLVER_TIMEOUT_MS;
  const parsed = Number(trimmed);
  if (!/^\d+$/.test(trimmed) || !Number.isSafeInteger(parsed) || parsed < 1)
    return yield* driftError("config", `Invalid ${SOLVER_TIMEOUT_ENV}: ${raw}`);
  return parsed;
});

const resolveFormalDir = () => {
  let dir = import.meta.dirname;
  for (;;) {
    for (const rel of [
      "node_modules/@milkenjoyer/formal/package.json",
      "@milkenjoyer/formal/package.json",
    ]) {
      const pkg = join(dir, rel);
      if (existsSync(pkg)) return dirname(realpathSync(pkg));
    }
    const parent = dirname(dir);
    if (parent === dir)
      throw new Error("Unable to resolve @milkenjoyer/formal");
    dir = parent;
  }
};

const solve = (
  constraints: string,
  count: number,
  example: S.Json,
  timeoutMs: number,
  spec = ""
) => {
  const declarations = A.join(
    A.makeBy(count, (i) => `(declare-const x${i} Int)`),
    "\n"
  );
  const run = spawnSync(
    process.execPath,
    ["--input-type=module", "-e", solver],
    {
      cwd: resolveFormalDir(),
      input: declarations + "\n" + constraints,
      encoding: "utf8",
      timeout: timeoutMs,
      env: {
        ...process.env,
        COUNT: String(count),
        SPEC: spec,
        TIMEOUT: String(timeoutMs),
      },
    }
  );
  if (run.status !== 0)
    throw new Error(
      `formal obstruction at ${C.canonicalJson(example)}: ${run.error?.message ?? run.stderr}`
    );
  const vector = S.Array(S.Int).check(S.isBetweenLength(count, count));
  return S.decodeSync(S.fromJsonString(S.NullOr(vector)))(run.stdout);
};

const Key = C.WellFormedString.check(S.makeFilter((k) => !(k in {})));
const Field = S.Union([W.Interval, S.NonEmptyArray(C.WellFormedText)]);
const Shape = S.Record(Key, Field).check(S.isBetweenProperties(1, 32));
const Migration = S.Struct({
  kind: S.Literal("migration"),
  seamId: C.WellFormedString,
  base: Shape,
  head: Shape,
  invariant: S.optionalKey(S.Record(Key, W.Interval)),
  offset: S.optionalKey(S.Record(Key, S.Int)),
});
const Input = S.Union([Migration, W.Aggregate]);
const schema = (fields: typeof Shape.Type) =>
  S.Struct(
    Rec.map(fields, (f) =>
      "min" in f
        ? S.Int.check(S.isBetween({ minimum: f.min, maximum: f.max }))
        : S.Literals(f)
    )
  );
const inside = (v: string, r: typeof W.Interval.Type) =>
  `(<= ${r.min} ${v} ${r.max})`;
const and = (terms: ReadonlyArray<string>) =>
  `(and true ${A.join(terms, " ")})`;

const migration = E.fnUntraced(function* (m: typeof Migration.Type) {
  const { base, head, invariant = {}, offset = {} } = m;
  const keys = A.sort(Rec.keys(base), Order.String);
  const fields = [...Rec.values(base), ...Rec.values(head)];
  const variants = A.flatMap(fields, (f) => ("min" in f ? [] : f));
  const labels = A.sort(A.dedupe(variants), Order.String);
  const tag = 1_000_000_001;
  const variable = (k: string) => `x${keys.indexOf(k) + 1}`;
  const smallest = Rec.map(base, (f) =>
    "min" in f
      ? Num.clamp(0, { minimum: f.min, maximum: f.max })
      : A.sort(f, Order.String)[0]
  );
  const unsupported = A.findFirst(
    [...Rec.keys(offset), ...Rec.keys(invariant)],
    (k) => {
      const field = base[k];
      return !field || !("min" in field);
    }
  );
  if (unsupported._tag === "Some")
    return yield* driftError(
      "unsupported",
      `unsupported arithmetic field ${unsupported.value} at ${C.canonicalJson(smallest)}`
    );
  const shifted = (k: string) => `(+ ${variable(k)} ${offset[k] ?? 0})`;
  const accepts = (fields: typeof Shape.Type, term = variable) =>
    and(
      A.map(Rec.toEntries(fields), ([k, f]) => {
        const x = term(k);
        return "min" in f
          ? inside(x, f)
          : `(or ${A.join(
              A.map(f, (v) => `(= ${x} ${tag + labels.indexOf(v)})`),
              " "
            )})`;
      })
    );
  const sameKeys =
    keys.length === Rec.keys(head).length &&
    A.every(keys, (k) => Rec.has(head, k));
  const unchanged = A.map(
    Rec.keys(offset),
    (k) => `(= ${shifted(k)} ${variable(k)})`
  );
  const safe = sameKeys
    ? and([accepts(head, shifted), accepts(invariant, shifted), ...unchanged])
    : "false";
  const widened = sameKeys
    ? `(and ${accepts(head)} (not ${accepts(base)}))`
    : "false";
  const minimize = A.map(
    keys,
    (k) => `(minimize (abs ${variable(k)}))(minimize ${variable(k)})`
  );
  const spec = {
    seamId: m.seamId,
    v1: schema(base),
    v2: schema(head),
    migrate: (s: Readonly<Record<string, number | string>>) =>
      Rec.map(s, (v, k) => (typeof v === "number" ? v + (offset[k] ?? 0) : v)),
    invariant: S.is(schema(invariant)),
  };
  const timeoutMs = yield* resolveSolverTimeoutMs;
  const hit = yield* W.checkMigration(spec);
  const values = solve(
    `(assert (or (and (= x0 0) ${accepts(base)} (not ${safe}))
      (and (= x0 1) ${widened}))) (minimize x0) ${A.join(minimize, " ")}`,
    keys.length + 1,
    hit ?? smallest,
    timeoutMs
  );
  if (values === null) {
    if (hit)
      return yield* driftError(
        "replay-mismatch",
        `Z3 missed ${C.canonicalJson(hit)}`
      );
    return undefined;
  }
  const input = Rec.fromEntries(
    A.map(keys, (k, i) => {
      const n = values[i + 1] ?? 0;
      return [k, labels[n - tag] ?? n] as const;
    })
  );
  return (
    W.inspectMigration(spec)(input) ??
    (yield* driftError(
      "replay-mismatch",
      `Z3 replay failed at ${C.canonicalJson(input)}`
    ))
  );
});

const aggregate = E.fnUntraced(function* (m: typeof W.Aggregate.Type) {
  const { initial, depth, head, base } = m;
  const edges = head.transitions;
  const lo = Math.max(base.invariant.min, head.invariant.min);
  const hi = Math.min(base.invariant.max, head.invariant.max);
  const steps = A.map(A.range(1, depth), (i) => {
    const choices = A.map(
      edges,
      (e) => `(and (= x${i} ${e.from}) (= x${i + 1} ${e.to}))`
    );
    return `(assert (ite (<= ${i} x0) (or false ${A.join(choices, " ")}) (= x${i} x${i + 1})))`;
  });
  const constraints = `(assert (= x1 ${initial}))(assert (<= 0 x0 ${depth}))
    ${depth === 0 ? "" : A.join(steps, "\n")}
    (assert (not (<= ${lo} x${depth + 1} ${hi})))(minimize x0)`;
  const actions = A.map(edges, (e) => `self.move(${e.from},${e.to}),`);
  const source = `struct State { n: Int, d: Int, }
impl State {
  action init() -> State { State { n: ${initial}, d: 0, } }
  action move(self, a: Int, b: Int) -> State {
    require(self.n == a && self.d < ${depth});
    State { n: b, d: self.d + 1, }
  }
  action next(self) -> State { any { ${A.join(actions, " ")} self.move(self.n,self.n), } }
  fn valid(self) -> Bool { self.n >= ${lo} && self.n <= ${hi} }
}
model drift { init = State::init; next = State::next; invariants = [State::valid]; deadlock = false; }`;
  const fs = yield* FileSystem;
  const dir = yield* fs.makeTempDirectoryScoped();
  const file = join(dir, "drift.spock");
  yield* fs.writeFileString(file, source);
  const timeoutMs = yield* resolveSolverTimeoutMs;
  const hit = W.traceDrift(m);
  const values = solve(constraints, depth + 2, hit ?? initial, timeoutMs, file);
  const length = hit?.kind === "trace" ? hit.events.length : 0;
  const reachable = hit && hit.property !== "invariant-domain";
  if ((values?.[0] ?? -1) !== (reachable ? length : -1))
    return yield* driftError(
      "replay-mismatch",
      `trace replay disagrees at ${C.canonicalJson(hit ?? initial)}`
    );
  return hit;
});

const digest = (value: S.Json) => C.sha256Digest(C.canonicalJson(value));
const verdict = (v: C.GateVerdictInput) => E.fromResult(C.makeGateVerdict(v));
const Integer = S.Int.check(
  S.isBetween({ minimum: -1_000_000_000, maximum: 1_000_000_000 })
);
const Transition = S.Struct({
  from: Integer,
  to: Integer,
  event: S.optionalKey(S.Json),
});
const fixTransition = (t: typeof Transition.Type) => ({
  from: t.from,
  to: t.to,
  event: t.event ?? "negative-control",
});
const MigrationPatch = S.Struct({
  kind: S.optionalKey(S.Literal("migration")),
  seamId: S.optionalKey(C.WellFormedString),
  base: S.optionalKey(Shape),
  head: S.optionalKey(Shape),
  invariant: S.optionalKey(S.Record(Key, W.Interval)),
  offset: S.optionalKey(S.Record(Key, S.Int)),
});
const MachinePatch = S.Struct({
  invariant: S.optionalKey(W.Interval),
  transitions: S.optionalKey(S.Array(Transition).check(S.isMaxLength(128))),
});
const AggregateControl = S.Struct({
  kind: S.optionalKey(S.Literal("aggregate")),
  seamId: S.optionalKey(C.WellFormedString),
  initial: S.optionalKey(Integer),
  depth: S.optionalKey(S.Int.check(S.isBetween({ minimum: 0, maximum: 32 }))),
  base: S.optionalKey(MachinePatch),
  head: S.optionalKey(MachinePatch),
  transition: S.optionalKey(Transition),
});
const AggregateControlInput = S.Union([AggregateControl, Transition]);
const isRec = (v: unknown): v is Record<string, unknown> =>
  typeof v === "object" && v !== null && !A.isArray(v);
const negativeControl = E.fnUntraced(function* (
  primary: typeof Input.Type,
  raw: unknown
) {
  if (primary.kind === "migration") {
    const c = yield* S.decodeUnknownEffect(MigrationPatch)(raw, {
      onExcessProperty: "error",
    });
    const invariant = c.invariant ?? primary.invariant;
    const offset = c.offset ?? primary.offset;
    return yield* S.decodeEffect(Migration)(
      {
        kind: "migration",
        seamId: c.seamId ?? primary.seamId,
        base: c.base ?? primary.base,
        head: c.head ?? primary.head,
        ...(invariant === undefined ? {} : { invariant }),
        ...(offset === undefined ? {} : { offset }),
      },
      { onExcessProperty: "error" }
    );
  }
  const c = yield* S.decodeUnknownEffect(AggregateControlInput)(raw, {
    onExcessProperty: "error",
  });
  if ("from" in c)
    return yield* S.decodeEffect(W.Aggregate)(
      {
        ...primary,
        head: {
          ...primary.head,
          transitions: [...primary.head.transitions, fixTransition(c)],
        },
      },
      { onExcessProperty: "error" }
    );
  const mergeMachine = (
    base: typeof primary.base,
    patch: typeof MachinePatch.Type | undefined
  ) => ({
    invariant: patch?.invariant ?? base.invariant,
    transitions: A.map(patch?.transitions ?? base.transitions, fixTransition),
  });
  const headTransitions = A.map(
    c.head?.transitions ?? primary.head.transitions,
    fixTransition
  );
  const transitions =
    c.transition === undefined
      ? headTransitions
      : [...headTransitions, fixTransition(c.transition)];
  return yield* S.decodeEffect(W.Aggregate)(
    {
      kind: "aggregate",
      seamId: c.seamId ?? primary.seamId,
      initial: c.initial ?? primary.initial,
      depth: c.depth ?? primary.depth,
      base: mergeMachine(primary.base, c.base),
      head: {
        invariant: c.head?.invariant ?? primary.head.invariant,
        transitions,
      },
    },
    { onExcessProperty: "error" }
  );
});
const evaluateOne = E.fnUntraced(function* (m: typeof Input.Type) {
  const hit =
    m.kind === "aggregate" ? yield* aggregate(m) : yield* migration(m);
  const solid = (side: "base" | "head") => {
    const boundary =
      m.kind === "aggregate"
        ? m[side].invariant
        : [
            Rec.map(m[side], (f) =>
              "min" in f ? f : A.sort(A.dedupe(f), Order.String)
            ),
            m.invariant ?? {},
          ];
    return C.solidSpecHash({
      moduleName: m.seamId,
      specSources: [{ path: m.kind, digest: digest(boundary) }],
      theorems: [],
    });
  };
  const pair = {
    baseSolidSpecHash: solid("base"),
    headSolidSpecHash: solid("head"),
  };
  if (pair.baseSolidSpecHash !== pair.headSolidSpecHash) {
    if (!hit)
      return yield* driftError(
        "missing-witness",
        "boundary change without witness"
      );
    return yield* verdict({
      verdict: "BOUNDARY_CHANGE",
      ...pair,
      witnesses: [hit],
    });
  }
  if (hit)
    return yield* verdict({
      verdict: "IMPL_VIOLATION",
      ...pair,
      counterexample: hit,
    });
  return yield* verdict({
    verdict: "PASS_SEALED",
    ...pair,
    manifestDigest: digest(m),
    rung: "SMT-Bounded",
    requiredRung: "SMT-Bounded",
  });
});
const evaluate = E.fnUntraced(function* (raw: unknown) {
  const control = isRec(raw) ? raw["negativeControl"] : undefined;
  const primary = isRec(raw) ? Rec.remove(raw, "negativeControl") : raw;
  const m = yield* S.decodeUnknownEffect(Input)(primary, {
    onExcessProperty: "error",
  });
  if (control === undefined) return yield* evaluateOne(m);
  const c = yield* negativeControl(m, control);
  const controlVerdict = yield* evaluateOne(c);
  if (controlVerdict.verdict === "PASS_SEALED")
    return yield* verdict({
      verdict: "VACUOUS_CHECK",
      reason: `negative control unexpectedly passed for ${m.seamId}`,
    });
  return yield* evaluateOne(m);
});

export const statefulDrift = (input: unknown) =>
  E.scoped(evaluate(input)).pipe(
    E.catchCause((cause) =>
      E.succeed(
        C.decideGate({
          infraError: Cause.pretty(cause),
          baseSolidSpecHash: digest(null),
          requiredRung: "SMT-Bounded",
        })
      )
    )
  );
