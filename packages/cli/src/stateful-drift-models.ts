import { join } from "node:path";

import * as C from "@proofseam/core/contract";
import * as W from "@proofseam/core/witness/stateful-drift";
import * as A from "effect/Array";
import * as E from "effect/Effect";
import { FileSystem } from "effect/FileSystem";
import * as Num from "effect/Number";
import * as Ord from "effect/Order";
import * as D from "effect/Record";
import * as S from "effect/Schema";

import { causeMsg, isRec } from "./cli-shared.ts";
import * as Runtime from "./runtime.ts";
import { type DriftErr, getTimeout, z3Ops } from "./stateful-drift-z3.ts";

const { err } = z3Ops;

type RunZ3Fn = <Err>(
  smt: string,
  count: number,
  timeoutMs: number,
  fail: (e: unknown) => Err
) => E.Effect<ReadonlyArray<number> | null, Err>;

const Key = C.WellFormedString.check(S.makeFilter((k) => !(k in {})));
const Field = S.Union([W.Interval, S.NonEmptyArray(C.WellFormedText)]);
const Shape = S.Record(Key, Field).check(S.isBetweenProperties(1, 32));
export const Mig = S.Struct({
  kind: S.Literal("migration"),
  seamId: C.WellFormedString,
  base: Shape,
  head: Shape,
  invariant: S.optionalKey(S.Record(Key, W.Interval)),
  offset: S.optionalKey(S.Record(Key, S.Int)),
});
export const Input = S.Union([
  Mig,
  W.Aggregate,
  W.KeyedIsolation,
  W.LatchedProperty,
]);

const toSchema = (fs: typeof Shape.Type) =>
  S.Struct(
    D.map(fs, (f) =>
      "min" in f
        ? S.Int.check(S.isBetween({ minimum: f.min, maximum: f.max }))
        : S.Literals(f)
    )
  );
const and = (ts: ReadonlyArray<string>) => `(and true ${A.join(ts, " ")})`;

export const dig = (v: S.Json) => C.sha256Digest(W.canonicalJsonSignedZero(v));
export const mkV = (v: C.GateVerdictInput) =>
  E.fromResult(C.makeGateVerdict(v));
const Int = S.Int.check(
  S.isBetween({ minimum: -1_000_000_000, maximum: 1_000_000_000 })
);
export const Tr = S.Struct({
  from: Int,
  to: Int,
  event: S.optionalKey(S.Json),
});
export const fixTr = (t: typeof Tr.Type) => ({
  from: t.from,
  to: t.to,
  event: t.event ?? "negative-control",
});
export const MigPatch = S.Struct({
  kind: S.optionalKey(S.Literal("migration")),
  seamId: S.optionalKey(C.WellFormedString),
  base: S.optionalKey(Shape),
  head: S.optionalKey(Shape),
  invariant: S.optionalKey(S.Record(Key, W.Interval)),
  offset: S.optionalKey(S.Record(Key, S.Int)),
});
export const MacPatch = S.Struct({
  invariant: S.optionalKey(W.Interval),
  transitions: S.optionalKey(S.Array(Tr).check(S.isMaxLength(128))),
});
export const AggCtrl = S.Struct({
  kind: S.optionalKey(S.Literal("aggregate")),
  seamId: S.optionalKey(C.WellFormedString),
  initial: S.optionalKey(Int),
  depth: S.optionalKey(S.Int.check(S.isBetween({ minimum: 0, maximum: 32 }))),
  base: S.optionalKey(MacPatch),
  head: S.optionalKey(MacPatch),
  transition: S.optionalKey(Tr),
});
export const KeyedCtrl = S.Struct({
  kind: S.optionalKey(S.Literal("keyed-isolation")),
  seamId: S.optionalKey(C.WellFormedString),
  keyMapPath: S.optionalKey(W.SafeDotPath),
  targetKeyPath: S.optionalKey(W.SafeDotPath),
  initialState: S.optionalKey(S.Json),
  steps: S.optionalKey(
    S.NonEmptyArray(W.KeyedIsolationStep).check(S.isMaxLength(256))
  ),
  step: S.optionalKey(W.KeyedIsolationStep),
});
export const LatchedCtrl = S.Struct({
  kind: S.optionalKey(S.Literal("latched-property")),
  seamId: S.optionalKey(C.WellFormedString),
  predicate: S.optionalKey(W.StatePredicate),
  projection: S.optionalKey(W.StateProjection),
  resetEvent: S.optionalKey(W.EventMatcher),
  initialState: S.optionalKey(S.Json),
  steps: S.optionalKey(
    S.NonEmptyArray(W.LatchedPropertyStep).check(S.isMaxLength(256))
  ),
  step: S.optionalKey(W.LatchedPropertyStep),
});
export const hasTopProtoKey = (raw: unknown): boolean =>
  isRec(raw) &&
  A.some(
    Object.getOwnPropertyNames(raw),
    (k) => k === "__proto__" || k === "constructor" || k === "prototype"
  );

const solve = E.fnUntraced(function* (
  runZ3: RunZ3Fn,
  constraints: string,
  count: number,
  ex: S.Json,
  timeoutMs: number,
  spec: string = ""
) {
  const decls = A.join(
    A.makeBy(count, (i) => `(declare-const x${i} Int)`),
    "\n"
  );
  const fail = (e: unknown): DriftErr =>
    err(
      "obstruction",
      `formal obstruction at ${C.canonicalJson(ex)}: ${causeMsg(e)}`
    );
  const raw = yield* runZ3(`${decls}\n${constraints}`, count, timeoutMs, fail);
  const vec = S.Array(S.Int).check(S.isBetweenLength(count, count));
  const values = yield* S.decodeEffect(S.NullOr(vec))(raw).pipe(
    E.mapError(fail)
  );
  if (spec !== "") {
    const { runSpockCheck } = yield* E.tryPromise({
      try: async () => {
        Runtime.resolveRuntime("@milkenjoyer/formal")(
          "@milkenjoyer/formal/spock"
        );
        const adapter = await import("@milkenjoyer/formal/spock");
        if (typeof adapter.runSpockCheck !== "function")
          throw Runtime.failure("@milkenjoyer/formal")("invalid spock exports");
        return adapter;
      },
      catch: (cause) => fail(Runtime.failure("@milkenjoyer/formal")(cause)),
    });
    const result = yield* runSpockCheck({
      spec,
      workers: 1,
      noCache: true,
      timeoutSeconds: 4,
    }).pipe(E.mapError(fail));
    if (result.status !== "ok" && result.status !== "invariant")
      return yield* fail(
        result._tag === "Error" ? result.message : result.status
      );
    if (
      (values?.[0] ?? -1) !==
      (result.status === "ok" ? -1 : result.trace.length - 1)
    )
      return yield* fail("Spock and Z3 disagree");
  }
  return values;
});

const runMig = E.fnUntraced(function* (runZ3: RunZ3Fn, m: typeof Mig.Type) {
  const { base, head, invariant = {}, offset = {} } = m;
  const keys = A.sort(D.keys(base), Ord.String);
  const labels = A.sort(
    A.dedupe(
      A.flatMap([...D.values(base), ...D.values(head)], (f) =>
        "min" in f ? [] : f
      )
    ),
    Ord.String
  );
  const tag = 1_000_000_001;
  const v = (k: string) => `x${keys.indexOf(k) + 1}`;
  const minVal = D.map(base, (f) =>
    "min" in f
      ? Num.clamp(0, { minimum: f.min, maximum: f.max })
      : A.sort(f, Ord.String)[0]
  );
  const unsup = A.findFirst(
    [...D.keys(offset), ...D.keys(invariant)],
    (k) => !base[k] || !("min" in base[k])
  );
  if (unsup._tag === "Some")
    return yield* err(
      "unsupported",
      `unsupported arithmetic field ${unsup.value} at ${C.canonicalJson(minVal)}`
    );
  const sh = (k: string) => `(+ ${v(k)} ${offset[k] ?? 0})`;
  const acc = (fs: typeof Shape.Type, term = v) =>
    and(
      A.map(D.toEntries(fs), ([k, f]) => {
        const x = term(k);
        return "min" in f
          ? `(<= ${f.min} ${x} ${f.max})`
          : `(or ${A.join(
              A.map(f, (val) => `(= ${x} ${tag + labels.indexOf(val)})`),
              " "
            )})`;
      })
    );
  const same =
    keys.length === D.keys(head).length && A.every(keys, (k) => D.has(head, k));
  const safe = same
    ? and([
        acc(head, sh),
        acc(invariant, sh),
        ...A.map(D.keys(offset), (k) => `(= ${sh(k)} ${v(k)})`),
      ])
    : "false";
  const widened = same ? `(and ${acc(head)} (not ${acc(base)}))` : "false";
  const min = A.join(
    A.map(keys, (k) => `(minimize (abs ${v(k)}))(minimize ${v(k)})`),
    " "
  );
  const spec = {
    seamId: m.seamId,
    v1: toSchema(base),
    v2: toSchema(head),
    migrate: (s: Readonly<Record<string, number | string>>) =>
      D.map(s, (val, k) =>
        typeof val === "number" ? val + (offset[k] ?? 0) : val
      ),
    invariant: S.is(toSchema(invariant)),
  };
  const timeoutMs = yield* getTimeout;
  const hit = yield* W.checkMigration(spec);
  const vals = yield* solve(
    runZ3,
    `(assert (or (and (= x0 0) ${acc(base)} (not ${safe})) (and (= x0 1) ${widened}))) (minimize x0) ${min}`,
    keys.length + 1,
    hit ?? minVal,
    timeoutMs
  );
  if (vals === null) {
    if (hit)
      return yield* err("replay-mismatch", `Z3 missed ${C.canonicalJson(hit)}`);
    return undefined;
  }
  const input = D.fromEntries(
    A.map(keys, (k, i) => {
      const n = vals[i + 1] ?? 0;
      return [k, labels[n - tag] ?? n] as const;
    })
  );
  return (
    W.inspectMigration(spec)(input) ??
    (yield* err(
      "replay-mismatch",
      `Z3 replay failed at ${C.canonicalJson(input)}`
    ))
  );
});

const runAgg = E.fnUntraced(function* (
  runZ3: RunZ3Fn,
  m: typeof W.Aggregate.Type
) {
  const { initial, depth, head, base } = m;
  const edges = head.transitions;
  const lo = Math.max(base.invariant.min, head.invariant.min);
  const hi = Math.min(base.invariant.max, head.invariant.max);
  const steps = A.map(A.range(1, depth), (i) => {
    const cs = A.map(
      edges,
      (e) => `(and (= x${i} ${e.from}) (= x${i + 1} ${e.to}))`
    );
    return `(assert (ite (<= ${i} x0) (or false ${A.join(cs, " ")}) (= x${i} x${i + 1})))`;
  });
  const q = `(assert (= x1 ${initial}))(assert (<= 0 x0 ${depth})) ${depth === 0 ? "" : A.join(steps, "\n")} (assert (not (<= ${lo} x${depth + 1} ${hi})))(minimize x0)`;
  const acts = A.join(
    A.map(edges, (e) => `self.move(${e.from},${e.to}),`),
    " "
  );
  const src = `struct State { n: Int, d: Int, }\nimpl State {\n  action init() -> State { State { n: ${initial}, d: 0, } }\n  action move(self, a: Int, b: Int) -> State {\n    require(self.n == a && self.d < ${depth});\n    State { n: b, d: self.d + 1, }\n  }\n  action next(self) -> State { any { ${acts} self.move(self.n,self.n), } }\n  fn valid(self) -> Bool { self.n >= ${lo} && self.n <= ${hi} }\n}\nmodel drift { init = State::init; next = State::next; invariants = [State::valid]; deadlock = false; }`;
  const fs = yield* FileSystem;
  const dir = yield* fs.makeTempDirectoryScoped();
  const file = join(dir, "drift.spock");
  yield* fs.writeFileString(file, src);
  const timeoutMs = yield* getTimeout;
  const hit = W.traceDrift(m);
  const vals = yield* solve(
    runZ3,
    q,
    depth + 2,
    hit ?? initial,
    timeoutMs,
    file
  );
  let exp = -1;
  if (hit && hit.property !== "invariant-domain")
    exp = hit.kind === "trace" ? hit.events.length : 0;
  if ((vals?.[0] ?? -1) !== exp)
    return yield* err(
      "replay-mismatch",
      `trace replay disagrees at ${C.canonicalJson(hit ?? initial)}`
    );
  return hit;
});

export const driftModelOps = {
  runAgg,
  runMig,
};
