import { Buffer } from "node:buffer";
import { randomUUID } from "node:crypto";
import * as fs from "node:fs";
import { availableParallelism } from "node:os";
import { basename, dirname, extname, join } from "node:path";

import * as C from "@proofseam/contract";
import * as Arr from "effect/Array";
import * as Clock from "effect/Clock";
import * as E from "effect/Effect";
import * as Num from "effect/Number";
import * as O from "effect/Option";
import * as Order from "effect/Order";
import * as Random from "effect/Random";
import * as Rec from "effect/Record";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { shrinkTaggedValue } from "./shrink.ts";
import type { WorkerHandle } from "./worker-process.ts";

type TV = C.TaggedValue;
type Ans = C.WorkerReply;
type Verdict = "agree" | "both_rejected" | "inconclusive" | C.DiscrepancyKind;
type QCheck = "pass" | "fail" | "inconclusive";
type Pair = {
  readonly left: WorkerHandle;
  readonly right: WorkerHandle;
  readonly checkQ?: "left" | "right" | "both";
};
type Mutant = {
  readonly targetPath: string;
  readonly search: string;
  readonly replace: string;
  readonly side: "left" | "right";
};
type HarnessCfg = Pair & {
  readonly probeInputs: ReadonlyArray<TV>;
  readonly fixtures: ReadonlyArray<
    {
      readonly file: string;
      readonly line: number;
      readonly verbatim: string;
    } & (
      | { readonly input: TV; readonly expected: TV }
      | { readonly input?: never; readonly expected?: never }
    )
  >;
  readonly verifyTargetInvocation: E.Effect<boolean>;
  readonly mutants?: ReadonlyArray<Mutant>;
  readonly mutantConcurrency?: number;
};
type CampaignCfg = Pair & {
  readonly inputs: ReadonlyArray<TV>;
  readonly maxShrinkAttempts?: number;
  readonly mutantKillRate?: number | null;
};
const both = <A>(a: E.Effect<A>, b: E.Effect<A>) =>
  E.all([a, b], { concurrency: 2 });
const seq = <A, B>(xs: ReadonlyArray<A>, f: (a: A) => E.Effect<B>) =>
  E.forEach(xs, f, { concurrency: 1 });
const enc = S.encodeSync(S.fromJsonString(S.Json));
const norm = (v: TV): S.Json => {
  if (v._tag === "list" || v._tag === "tuple")
    return [v._tag, ...Arr.map(v.value, norm)];
  if (v._tag !== "struct") return v._tag === "none" ? ["n"] : [v._tag, v.value];
  const ks = Arr.sort(Rec.keys(v.value), Order.String);
  return [
    "r",
    ...Arr.map(ks, (k) => [k, v.value[k] ? norm(v.value[k]) : null]),
  ];
};
const normA = (a: Ans): S.Json => (a._tag === "ok" ? ["ok", norm(a.value)] : a);
const canon = (a: Ans) => enc(normA(a));
const classify = (l: Ans, r: Ans, q: QCheck): Verdict => {
  const code = (a: Ans) => (a._tag === "err" ? a.code : undefined);
  const [lc, rc] = [code(l), code(r)];
  if (lc === "protocol_error" || rc === "protocol_error")
    return "protocol_error";
  if (lc === "rejected" || rc === "rejected")
    return lc === rc ? "both_rejected" : "refusal_asymmetry";
  if (l._tag === "err" && r._tag === "err")
    return lc === rc ? "agree" : "error_mismatch";
  if (l._tag === "err" || r._tag === "err") return "error_mismatch";
  if (canon(l) !== canon(r)) return "value_mismatch";
  if (q === "fail") return "postcondition_violation";
  if (q === "inconclusive") return "inconclusive";
  return "agree";
};
const runQ = (w: WorkerHandle, input: TV, output: TV): E.Effect<QCheck> =>
  E.map(w.send({ _tag: "check_q", input, output }), (a) => {
    if (a._tag === "ok" && a.value._tag === "bool")
      return a.value.value ? "pass" : "fail";
    return "inconclusive";
  });
const combineQ = (left: QCheck, right: QCheck): QCheck => {
  if (left === "fail" || right === "fail") return "fail";
  if (left === "inconclusive" || right === "inconclusive")
    return "inconclusive";
  return "pass";
};
const evalPair = (cfg: Pair, input: TV) =>
  E.gen(function* () {
    const req: C.WorkerRequest = { _tag: "eval", input };
    const [l, r] = yield* both(cfg.left.send(req), cfg.right.send(req));
    let q: QCheck = "pass";
    if (cfg.checkQ && l._tag === "ok" && r._tag === "ok") {
      if (cfg.checkQ === "both") {
        const [ql, qr] = yield* both(
          runQ(cfg.left, input, l.value),
          runQ(cfg.right, input, r.value)
        );
        q = combineQ(ql, qr);
      } else if (cfg.checkQ === "left") {
        q = yield* runQ(cfg.left, input, l.value);
      } else {
        q = yield* runQ(cfg.right, input, r.value);
      }
    }
    return { input, left: l, right: r, verdict: classify(l, r, q) };
  });
type Eval = E.Success<ReturnType<typeof evalPair>>;
const isDisc = (r: Eval): r is Eval & { readonly verdict: C.DiscrepancyKind } =>
  r.verdict !== "agree" &&
  r.verdict !== "both_rejected" &&
  r.verdict !== "inconclusive";
const isReal = (v: Verdict) =>
  v !== "both_rejected" &&
  v !== "refusal_asymmetry" &&
  v !== "protocol_error" &&
  v !== "inconclusive";
const isValue = S.is(C.TaggedValue);
const TvArr = S.Array(C.TaggedValue);
const ECHO = S.decodeSync(S.fromJsonString(TvArr))(`[
  {"_tag":"none"},
  {"_tag":"bool","value":true},
  {"_tag":"int","value":"-9007199254740993"},
  {"_tag":"int","value":"9007199254740993"},
  {"_tag":"str","value":"hi\\nλ"},
  {"_tag":"bytes","value":"00deadbeef"},
  {"_tag":"enum","value":"case"},
  {"_tag":"list","value":[{"_tag":"int","value":"0"},{"_tag":"str","value":""}]},
  {"_tag":"tuple","value":[{"_tag":"bool","value":false},{"_tag":"bytes","value":""}]},
  {"_tag":"struct","value":{"a":{"_tag":"int","value":"7"},"b":{"_tag":"none"}}}
]`);
const writeAll = (fd: number, buf: Buffer) => {
  for (let off = 0; off < buf.byteLength;) {
    const n = fs.writeSync(fd, buf, off, buf.byteLength - off, null);
    if (n === 0) throw new Error("short write");
    off += n;
  }
  fs.fsyncSync(fd);
};
const closeFd = (fd: number) =>
  E.try(() => fs.closeSync(fd)).pipe(E.orElseSucceed(() => undefined));
export const writeAtomicFile = (arg: {
  readonly path: string;
  readonly data: string | Buffer;
}) => {
  const { path, data } = arg;
  const tmp = join(dirname(path), `.${basename(path)}.${randomUUID()}.tmp`);
  const buf = typeof data === "string" ? Buffer.from(data) : data;
  return E.gen(function* () {
    yield* E.try(() => fs.mkdirSync(dirname(path), { recursive: true }));
    const fd = yield* E.try(() => fs.openSync(tmp, "wx"));
    yield* E.try(() => writeAll(fd, buf)).pipe(E.ensuring(closeFd(fd)));
    yield* E.try(() => fs.renameSync(tmp, path));
    return true;
  }).pipe(
    E.orElseSucceed(() => false),
    E.ensuring(E.sync(() => fs.rmSync(tmp, { force: true })))
  );
};
const readB = (p: string) =>
  E.try(() => fs.readFileSync(p)).pipe(E.orElseSucceed(() => undefined));
const badFixture = (list: HarnessCfg["fixtures"]) =>
  E.gen(function* () {
    if (list.length === 0) return "no fixtures";
    const errs = yield* seq(list, ({ file, line, verbatim }) =>
      E.map(
        E.try(() => fs.readFileSync(file, "utf8")).pipe(
          E.orElseSucceed(() => undefined)
        ),
        (raw) => {
          const ok = Number.isInteger(line) && line > 0 && fs.existsSync(file);
          const ln =
            raw === undefined ? undefined : Str.split(/\r?\n/u)(raw)[line - 1];
          return ok && verbatim && ln === verbatim
            ? undefined
            : `fixture ${file}:${String(line)}`;
        }
      )
    );
    return O.getOrUndefined(Arr.findFirst(errs, (x) => x !== undefined));
  });
type ControlGroup = {
  readonly source: Buffer;
  readonly text: string;
  readonly probes: ReadonlyArray<Eval>;
};
const groupKey = (side: Mutant["side"], targetPath: string) =>
  `${side}\0${targetPath}`;
const defaultMutantConcurrency = () =>
  Num.clamp(availableParallelism(), { minimum: 1, maximum: 4 });
const resolveMutantConcurrency = (n: number | undefined) =>
  n !== undefined && Number.isFinite(n) && n >= 1
    ? Math.floor(n)
    : defaultMutantConcurrency();
const nextHexWord = Random.nextIntBetween(0, 0x1_0000_0000, {
  halfOpen: true,
}).pipe(E.map((n) => Str.padStart(8, "0")(n.toString(16))));
const nextUuid = E.all([nextHexWord, nextHexWord, nextHexWord, nextHexWord], {
  concurrency: 1,
}).pipe(
  E.map(
    ([a, b, c, d]) =>
      `${a}-${Str.slice(0, 4)(b)}-${Str.slice(4)(b)}-${Str.slice(0, 4)(c)}-${Str.slice(4)(c)}${d}`
  )
);
const withTempTarget = <A, E1, R>(
  targetPath: string,
  data: string,
  use: (path: string) => E.Effect<A, E1, R>
) =>
  E.gen(function* () {
    const id = yield* nextUuid;
    const path = join(
      dirname(targetPath),
      `.proofseam-mutant-${id}${extname(targetPath)}`
    );
    const fd = yield* E.acquireRelease(
      E.try(() => fs.openSync(path, "wx", 0o600)),
      (handle) =>
        closeFd(handle).pipe(
          E.andThen(E.sync(() => fs.rmSync(path, { force: true })))
        )
    );
    yield* E.try(() => writeAll(fd, Buffer.from(data)));
    return yield* use(path);
  }).pipe(E.scoped);
const runControl = (
  cfg: HarnessCfg,
  side: Mutant["side"],
  targetPath: string,
  source: Buffer,
  text: string,
  baseline: ReadonlyArray<Eval>
): E.Effect<ControlGroup | undefined> => {
  const bind = cfg[side].withTarget;
  if (!bind) return E.undefined;
  return withTempTarget(targetPath, text, (path) =>
    E.gen(function* () {
      const worker = yield* bind(targetPath, path);
      if (!worker) return undefined;
      const pair = { ...cfg, [side]: worker };
      const control = yield* seq(cfg.probeInputs, (x) => evalPair(pair, x));
      if (sig(control) !== sig(baseline)) return undefined;
      const unchanged = yield* readB(targetPath);
      if (!unchanged?.equals(source)) return undefined;
      const probes = Arr.filter(
        control,
        (base) =>
          base.verdict === "agree" &&
          base.left._tag === "ok" &&
          base.right._tag === "ok"
      );
      return { source, text, probes };
    })
  ).pipe(E.orElseSucceed(() => undefined));
};
const replaceFirstLiteral = (
  text: string,
  search: string,
  replace: string
): string => {
  const idx = Str.indexOf(search)(text);
  if (O.isNone(idx)) return text;
  return `${Str.slice(0, idx.value)(text)}${replace}${Str.slice(idx.value + search.length)(text)}`;
};
const runMutantWithControl = (
  cfg: HarnessCfg,
  m: Mutant,
  group: ControlGroup | undefined
): E.Effect<boolean> => {
  const bind = cfg[m.side].withTarget;
  if (!bind || !group || !m.search) return E.succeed(false);
  const mutated = replaceFirstLiteral(group.text, m.search, m.replace);
  if (mutated === group.text) return E.succeed(false);
  return E.gen(function* () {
    const killed = yield* withTempTarget(m.targetPath, mutated, (path) =>
      E.gen(function* () {
        const worker = yield* bind(m.targetPath, path);
        if (!worker) return false;
        let index = 0;
        let hit = false;
        yield* E.whileLoop({
          while: () => !hit && index < group.probes.length,
          body: () => {
            const base = group.probes[index];
            if (!base) return E.void;
            return E.map(
              worker.send({ _tag: "eval", input: base.input }),
              (ans) => {
                const l = m.side === "left" ? ans : base.left;
                const r = m.side === "right" ? ans : base.right;
                const verdict = classify(l, r, "pass");
                if (
                  verdict !== "agree" &&
                  verdict !== "both_rejected" &&
                  verdict !== "protocol_error" &&
                  canon(base[m.side]) !== canon(ans)
                )
                  hit = true;
              }
            );
          },
          step: () => {
            index += 1;
          },
        });
        return hit;
      })
    );
    const unchanged = yield* readB(m.targetPath);
    if (!unchanged?.equals(group.source)) return false;
    return killed;
  }).pipe(E.orElseSucceed(() => false));
};
const runMutants = (
  cfg: HarnessCfg,
  mutants: ReadonlyArray<Mutant>,
  baseline: ReadonlyArray<Eval>
) =>
  E.gen(function* () {
    const grouped = new Map<
      string,
      {
        readonly side: Mutant["side"];
        readonly targetPath: string;
        readonly mutants: Array<Mutant>;
      }
    >();
    for (const m of mutants) {
      const key = groupKey(m.side, m.targetPath);
      const existing = grouped.get(key);
      if (existing) existing.mutants.push(m);
      else
        grouped.set(key, {
          side: m.side,
          targetPath: m.targetPath,
          mutants: [m],
        });
    }
    const controlEntries = yield* seq([...grouped.entries()], ([key, entry]) =>
      E.gen(function* () {
        if (!cfg[entry.side].withTarget) return [key, undefined] as const;
        const source = yield* readB(entry.targetPath);
        if (!source) return [key, undefined] as const;
        const text = source.toString("utf8");
        const hasValidMutant = Arr.some(
          entry.mutants,
          (m) =>
            m.search.length > 0 &&
            replaceFirstLiteral(text, m.search, m.replace) !== text
        );
        if (!hasValidMutant) return [key, undefined] as const;
        const control = yield* runControl(
          cfg,
          entry.side,
          entry.targetPath,
          source,
          text,
          baseline
        );
        return [key, control] as const;
      })
    );
    const controls = new Map<string, ControlGroup | undefined>(controlEntries);
    const concurrency = resolveMutantConcurrency(cfg.mutantConcurrency);
    return yield* E.forEach(
      mutants,
      (m) =>
        runMutantWithControl(
          cfg,
          m,
          controls.get(groupKey(m.side, m.targetPath))
        ),
      { concurrency }
    );
  });
const sig = (rs: ReadonlyArray<Eval>) =>
  enc(
    Arr.map(rs, (x) => [
      norm(x.input),
      normA(x.left),
      normA(x.right),
      x.verdict,
    ])
  );
export const runHarnessChecks = (
  cfg: HarnessCfg
): E.Effect<C.HarnessCheckReport> =>
  E.gen(function* () {
    const { left, right, probeInputs: ps, mutants = [] } = cfg;
    const t0 = yield* Clock.monotonicTimeNanos;
    const hits = yield* seq(ECHO, (value) => {
      const req: C.WorkerRequest = { _tag: "echo", value };
      const want = canon({ _tag: "ok", value });
      return E.map(
        both(left.send(req), right.send(req)),
        ([l, r]) => canon(l) === want && canon(r) === want
      );
    });
    const run = (xs: ReadonlyArray<TV>) => seq(xs, (x) => evalPair(cfg, x));
    const p1 = yield* run(ps);
    const p2 = yield* run(Arr.reverse(ps));
    yield* both(left.restart, right.restart);
    const p3 = yield* run(ps);
    const fixErr = yield* badFixture(cfg.fixtures);
    const examples = yield* seq(cfg.fixtures, ({ input, expected }) =>
      !isValue(input) || !isValue(expected)
        ? E.succeed(false)
        : E.map(
            evalPair(cfg, input),
            (r) =>
              r.verdict === "agree" &&
              canon(r.left) === canon({ _tag: "ok", value: expected })
          )
    );
    const fixtureOutput = examples.length > 0 && Arr.every(examples, Boolean);
    const targetInvocation = yield* cfg.verifyTargetInvocation;
    const real = Arr.filter(p1, (r) => isReal(r.verdict)).length;
    const acceptRate = O.getOrElse(Num.divide(real, ps.length), () => 0);
    const determinism =
      ps.length > 0 && sig(p1) === sig(Arr.reverse(p2)) && sig(p1) === sig(p3);
    const eligible =
      determinism &&
      targetInvocation &&
      fixtureOutput &&
      !fixErr &&
      Arr.every(hits, Boolean);
    const mRuns =
      eligible && mutants.length > 0 ? yield* runMutants(cfg, mutants, p1) : [];
    const kill = Arr.filter(mRuns, (k) => k).length;
    const plantedMutantsTotal = mutants.length;
    const mutantKillRate = O.getOrNull(Num.divide(kill, plantedMutantsTotal));
    const checks = {
      preflight: hits[0] === true,
      codecEcho: Arr.every(hits, Boolean),
      determinism,
      fixtureCitation: fixErr === undefined,
      targetInvocation,
      acceptanceRate: ps.length > 0 && acceptRate >= 0.5,
      mutantKill:
        plantedMutantsTotal > 0 &&
        mutantKillRate !== null &&
        mutantKillRate >= 0.95,
    };
    const failures = Arr.flatMap(Rec.toEntries(checks), ([k, ok]) =>
      ok ? [] : [k === "fixtureCitation" && fixErr ? fixErr : k]
    );
    if (!fixtureOutput) failures.push("fixtureOutput");
    const t1 = yield* Clock.monotonicTimeNanos;
    const durationMs = Number((t1 - t0) / 1_000_000n);
    return {
      ...checks,
      failures,
      acceptRate,
      mutantKillRate,
      plantedMutantsTotal,
      plantedMutantsKilled: kill,
      durationMs,
    };
  });
export const runDifferentialCampaign = (
  cfg: CampaignCfg
): E.Effect<C.DifferentialSummary> =>
  E.gen(function* () {
    const t0 = yield* Clock.monotonicTimeNanos;
    const res = yield* seq(cfg.inputs, (x) => evalPair(cfg, x));
    const bad = Arr.filter(res, isDisc);
    const inconclusive = Arr.filter(
      res,
      (r) => r.verdict === "inconclusive"
    ).length;
    const accepted = Arr.filter(res, (r) => isReal(r.verdict)).length;
    const agreed = Arr.filter(res, (r) => r.verdict === "agree").length;
    const uniq = Arr.dedupeWith(bad, (a, b) => a.verdict === b.verdict);
    const counterexamples = yield* seq(uniq, (f) =>
      E.gen(function* () {
        let [left, right] = [f.left, f.right];
        const predicate = (cand: TV) =>
          E.map(evalPair(cfg, cand), (out) => {
            if (out.verdict !== f.verdict) return false;
            [left, right] = [out.left, out.right];
            return true;
          });
        const sh = yield* shrinkTaggedValue({
          initial: f.input,
          maxAttempts: cfg.maxShrinkAttempts ?? 256,
          predicate,
        });
        return {
          kind: f.verdict,
          shrunk: sh.value,
          left,
          right,
          steps: sh.attempts,
        };
      })
    );
    return {
      total: cfg.inputs.length,
      accepted,
      agreed,
      discrepancies: bad.length,
      inconclusive,
      status: inconclusive > 0 ? "inconclusive" : "conclusive",
      acceptRate: O.getOrElse(Num.divide(accepted, cfg.inputs.length), () => 0),
      mutantKillRate: cfg.mutantKillRate ?? null,
      durationMs: Number(((yield* Clock.monotonicTimeNanos) - t0) / 1_000_000n),
      counterexamples,
    } satisfies C.DifferentialSummary;
  });
