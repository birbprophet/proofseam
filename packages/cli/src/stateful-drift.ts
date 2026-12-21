import { join } from "node:path";

import { runSpockCheck } from "@milkenjoyer/formal/spock";
import * as C from "@proofseam/core/contract";
import * as W from "@proofseam/core/witness/stateful-drift";
import * as A from "effect/Array";
import * as Cause from "effect/Cause";
import * as Cfg from "effect/Config";
import * as E from "effect/Effect";
import { FileSystem } from "effect/FileSystem";
import * as Num from "effect/Number";
import * as Ord from "effect/Order";
import * as D from "effect/Record";
import * as S from "effect/Schema";
import * as T from "effect/String";
import { init, killThreads } from "z3-solver";

import { causeMsg, isRec, STRICT } from "./cli-shared.ts";

interface EmbeddedFile extends Blob {
  readonly name?: string;
}
declare const Bun:
  | {
      readonly embeddedFiles?: ReadonlyArray<EmbeddedFile>;
    }
  | undefined;
let cachedZ3Wasm: Uint8Array | undefined;
const loadZ3Wasm = async (): Promise<Uint8Array | undefined> => {
  if (cachedZ3Wasm !== undefined) return cachedZ3Wasm;
  const files = typeof Bun !== "undefined" ? Bun.embeddedFiles : undefined;
  if (files === undefined) return undefined;
  for (const f of files) {
    if (
      f.name === "z3-built.wasm" ||
      (f.name !== undefined && T.endsWith("/z3-built.wasm")(f.name))
    ) {
      cachedZ3Wasm = new Uint8Array(await f.arrayBuffer());
      return cachedZ3Wasm;
    }
  }
  return undefined;
};

const TIMEOUT_ENV = "PROOFSEAM_STATEFUL_DRIFT_TIMEOUT_MS";
class DriftErr extends S.TaggedError<
  DriftErr,
  { readonly brand: unique symbol }
>()("StatefulDriftCliError", {
  code: S.Literals([
    "config",
    "unsupported",
    "replay-mismatch",
    "missing-witness",
    "obstruction",
  ]),
  message: S.String,
}) {}
const err = (code: DriftErr["code"], message: string) =>
  DriftErr.make({ code, message });
const getTimeout = E.gen(function* () {
  const raw = yield* Cfg.String(TIMEOUT_ENV).pipe(Cfg.withDefault(""));
  const s = T.trim(raw);
  if (s === "") return 60_000;
  const n = Number(s);
  if (!/^\d+$/.test(s) || !Number.isSafeInteger(n) || n < 1)
    return yield* err("config", `Invalid ${TIMEOUT_ENV}: ${raw}`);
  return n;
});
const runZ3 = (
  smt: string,
  count: number,
  timeoutMs: number,
  fail: (e: unknown) => DriftErr
) =>
  E.acquireUseRelease(
    E.tryPromise({
      try: async () => {
        const wasmBinary = await loadZ3Wasm();
        return init(wasmBinary === undefined ? {} : { wasmBinary });
      },
      catch: fail,
    }),
    (api) =>
      E.tryPromise({
        try: async () => {
          const z = new api.Context("drift");
          const opt = new z.Optimize();
          opt.set("timeout", timeoutMs > 0 ? timeoutMs : 4000);
          opt.fromString(smt);
          const status = await opt.check();
          if (status === "unknown") throw new Error("Z3 unknown");
          if (status !== "sat") return null;
          const model = opt.model();
          return A.makeBy(count, (i) => {
            const val = model.eval(z.Int.const(`x${i}`), true);
            if (!z.isIntVal(val))
              throw new Error(`Z3 returned non-integer for x${i}`);
            return Number(val.value());
          });
        },
        catch: fail,
      }),
    (api) =>
      E.tryPromise({
        try: () => killThreads(api.em),
        catch: fail,
      }).pipe(E.orElseSucceed(() => undefined))
  );
const solve = E.fnUntraced(function* (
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
  const fail = (e: unknown) =>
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

const Key = C.WellFormedString.check(S.makeFilter((k) => !(k in {})));
const Field = S.Union([W.Interval, S.NonEmptyArray(C.WellFormedText)]);
const Shape = S.Record(Key, Field).check(S.isBetweenProperties(1, 32));
const Mig = S.Struct({
  kind: S.Literal("migration"),
  seamId: C.WellFormedString,
  base: Shape,
  head: Shape,
  invariant: S.optionalKey(S.Record(Key, W.Interval)),
  offset: S.optionalKey(S.Record(Key, S.Int)),
});
const Input = S.Union([Mig, W.Aggregate]);
const toSchema = (fs: typeof Shape.Type) =>
  S.Struct(
    D.map(fs, (f) =>
      "min" in f
        ? S.Int.check(S.isBetween({ minimum: f.min, maximum: f.max }))
        : S.Literals(f)
    )
  );
const and = (ts: ReadonlyArray<string>) => `(and true ${A.join(ts, " ")})`;

const runMig = E.fnUntraced(function* (m: typeof Mig.Type) {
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

const runAgg = E.fnUntraced(function* (m: typeof W.Aggregate.Type) {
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
  const vals = yield* solve(q, depth + 2, hit ?? initial, timeoutMs, file);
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

const dig = (v: S.Json) => C.sha256Digest(C.canonicalJson(v));
const mkV = (v: C.GateVerdictInput) => E.fromResult(C.makeGateVerdict(v));
const Int = S.Int.check(
  S.isBetween({ minimum: -1_000_000_000, maximum: 1_000_000_000 })
);
const Tr = S.Struct({ from: Int, to: Int, event: S.optionalKey(S.Json) });
const fixTr = (t: typeof Tr.Type) => ({
  from: t.from,
  to: t.to,
  event: t.event ?? "negative-control",
});
const MigPatch = S.Struct({
  kind: S.optionalKey(S.Literal("migration")),
  seamId: S.optionalKey(C.WellFormedString),
  base: S.optionalKey(Shape),
  head: S.optionalKey(Shape),
  invariant: S.optionalKey(S.Record(Key, W.Interval)),
  offset: S.optionalKey(S.Record(Key, S.Int)),
});
const MacPatch = S.Struct({
  invariant: S.optionalKey(W.Interval),
  transitions: S.optionalKey(S.Array(Tr).check(S.isMaxLength(128))),
});
const AggCtrl = S.Struct({
  kind: S.optionalKey(S.Literal("aggregate")),
  seamId: S.optionalKey(C.WellFormedString),
  initial: S.optionalKey(Int),
  depth: S.optionalKey(S.Int.check(S.isBetween({ minimum: 0, maximum: 32 }))),
  base: S.optionalKey(MacPatch),
  head: S.optionalKey(MacPatch),
  transition: S.optionalKey(Tr),
});
const negCtrl = E.fnUntraced(function* (
  primary: typeof Input.Type,
  raw: unknown
) {
  if (primary.kind === "migration") {
    const c = yield* S.decodeUnknownEffect(MigPatch)(raw, STRICT);
    const inv = c.invariant ?? primary.invariant;
    const off = c.offset ?? primary.offset;
    return yield* S.decodeEffect(Mig)(
      {
        kind: "migration",
        seamId: c.seamId ?? primary.seamId,
        base: c.base ?? primary.base,
        head: c.head ?? primary.head,
        ...(inv === undefined ? {} : { invariant: inv }),
        ...(off === undefined ? {} : { offset: off }),
      },
      STRICT
    );
  }
  const c = yield* S.decodeUnknownEffect(S.Union([AggCtrl, Tr]))(raw, STRICT);
  if ("from" in c)
    return yield* S.decodeEffect(W.Aggregate)(
      {
        ...primary,
        head: {
          ...primary.head,
          transitions: [...primary.head.transitions, fixTr(c)],
        },
      },
      STRICT
    );
  const merge = (
    b: typeof primary.base,
    p: typeof MacPatch.Type | undefined
  ) => ({
    invariant: p?.invariant ?? b.invariant,
    transitions: A.map(p?.transitions ?? b.transitions, fixTr),
  });
  const h = merge(primary.head, c.head);
  return yield* S.decodeEffect(W.Aggregate)(
    {
      kind: "aggregate",
      seamId: c.seamId ?? primary.seamId,
      initial: c.initial ?? primary.initial,
      depth: c.depth ?? primary.depth,
      base: merge(primary.base, c.base),
      head:
        c.transition === undefined
          ? h
          : { ...h, transitions: [...h.transitions, fixTr(c.transition)] },
    },
    STRICT
  );
});
const evalOne = E.fnUntraced(function* (m: typeof Input.Type) {
  const hit = m.kind === "aggregate" ? yield* runAgg(m) : yield* runMig(m);
  const solid = (side: "base" | "head") =>
    C.solidSpecHash({
      moduleName: m.seamId,
      specSources: [
        {
          path: m.kind,
          digest: dig(
            m.kind === "aggregate"
              ? m[side].invariant
              : [
                  D.map(m[side], (f) =>
                    "min" in f ? f : A.sort(A.dedupe(f), Ord.String)
                  ),
                  m.invariant ?? {},
                ]
          ),
        },
      ],
      theorems: [],
    });
  const pair = {
    baseSolidSpecHash: solid("base"),
    headSolidSpecHash: solid("head"),
  };
  if (pair.baseSolidSpecHash !== pair.headSolidSpecHash)
    return hit
      ? yield* mkV({ verdict: "BOUNDARY_CHANGE", ...pair, witnesses: [hit] })
      : yield* err("missing-witness", "boundary change without witness");
  return hit
    ? yield* mkV({ verdict: "IMPL_VIOLATION", ...pair, counterexample: hit })
    : yield* mkV({
        verdict: "PASS_SEALED",
        ...pair,
        manifestDigest: dig(m),
        rung: "SMT-Bounded",
        requiredRung: "SMT-Bounded",
      });
});
const evalAll = E.fnUntraced(function* (raw: unknown) {
  const ctrl = isRec(raw) ? raw["negativeControl"] : undefined;
  const m = yield* S.decodeUnknownEffect(Input)(
    isRec(raw) ? D.remove(raw, "negativeControl") : raw,
    STRICT
  );
  if (ctrl === undefined) return yield* evalOne(m);
  const target = yield* negCtrl(m, ctrl);
  const cv = yield* evalOne(target);
  if (cv.verdict === "PASS_SEALED")
    return yield* mkV({
      verdict: "VACUOUS_CHECK",
      reason: `negative control unexpectedly passed for ${m.seamId}`,
    });
  return yield* evalOne(m);
});
export const statefulDrift = (input: unknown) =>
  E.scoped(evalAll(input)).pipe(
    E.catchCause((c) =>
      E.succeed(
        C.decideGate({
          infraError: Cause.pretty(c),
          baseSolidSpecHash: dig(null),
          requiredRung: "SMT-Bounded",
        })
      )
    )
  );
