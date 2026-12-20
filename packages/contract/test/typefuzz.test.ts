import { spawnSync } from "node:child_process";
import { mkdtempSync, realpathSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join, resolve } from "node:path";
import { fileURLToPath } from "node:url";

import { assert, describe, it } from "@effect/vitest";
import * as C from "@proofseam/contract";
import * as Arr from "effect/Array";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import * as H from "./helpers.ts";

const { h, must, ua } = H;
const { aiCand, aiVac, ie, J } = H.F;
type Cls = "ok" | "ill" | "ref" | "brand";
type Field = readonly [string, D];
type D =
  | { readonly t: "w" | "b" | "T" | "_" | "r" | "n" | "q" | "x" | "t" | "f" }
  | { readonly t: "lit"; readonly of: ReadonlyArray<string> }
  | { readonly t: "int"; readonly min: number; readonly max: number }
  | { readonly t: "dec"; readonly min: bigint; readonly max: bigint }
  | { readonly t: "arr"; readonly of: D; readonly ne: boolean }
  | { readonly t: "obj"; readonly f: ReadonlyArray<Field> }
  | { readonly t: "sum"; readonly k: string; readonly f: ReadonlyArray<Field> };
type M = { readonly v: unknown; readonly cls: Cls; readonly why: string };
type Obj = Readonly<Record<string, unknown>>;
type Put = (x: unknown) => unknown;

const parse = (g: string): D => {
  let i = 0;
  const take = (re: RegExp) => {
    const hit = re.exec(Str.slice(i)(g))?.[0] ?? "";
    i += hit.length;
    return hit;
  };
  const list = (end: string, tagKey?: string): ReadonlyArray<Field> => {
    const out: Array<Field> = [];
    while (i < g.length && g[i] !== end) {
      const key = take(/^[\w-]+/u);
      take(/^:/u);
      const d = node();
      const f: ReadonlyArray<Field> = d.t === "obj" ? d.f : [];
      const tag: Field = [tagKey ?? "_tag", { t: "lit", of: [key] }];
      out.push([key, tagKey !== undefined ? { t: "obj", f: [tag, ...f] } : d]);
      take(/^[,;]/u);
    }
    take(/^./u);
    return out;
  };
  const node = (): D => {
    const c = take(/^./u);
    if (c === "{") return { t: "obj", f: list("}") };
    if (c === "<") {
      const p = take(/^@\w+:/u);
      const k = p === "" ? "_tag" : Str.slice(1, -1)(p);
      return { t: "sum", k, f: list(">", k) };
    }
    if (c === "=")
      return { t: "lit", of: Str.split("|")(take(/^[^,;}\]>]+/u)) };
    if (c === "[")
      return { t: "arr", of: node(), ne: take(/^\]\+?/u) === "]+" };
    const [lo, hi = "9007199254740991"] = Str.split("~")(take(/^[\d~]*/u));
    const top = (1n << (BigInt(lo || "0") - (c === "s" ? 1n : 0n))) - 1n;
    if (c === "i") return { t: "int", min: Number(lo), max: Number(hi) };
    if (c === "u") return { t: "dec", min: 0n, max: top };
    if (c === "s") return { t: "dec", min: -top - 1n, max: top };
    if (c === "w" || c === "b" || c === "T" || c === "_") return { t: c };
    if (c === "r" || c === "n" || c === "q" || c === "x") return { t: c };
    if (c === "t" || c === "f") return { t: c };
    return assert.fail(`bad grammar ${g} at ${String(i)}`);
  };
  const d = node();
  assert.strictEqual(i, g.length, g);
  return d;
};

const TY = parse(
  "<scalar{kind:=bool|u16|u32|u64|u128|i64|i128};option{inner:T};list{item:T};struct{name:w};result{ok:T,err:w}>"
);
const isObj = (v: unknown): v is Obj =>
  typeof v === "object" && v !== null && !Arr.isArray(v);
const muts = (d: D, v: unknown, put: Put, at: string): ReadonlyArray<M> => {
  const m = (cls: Cls, why: string, x: unknown): M =>
    ({ v: put(x), cls, why: `${at} ${why}` }) as const;
  const refs = (whys: string, xs: ReadonlyArray<unknown>) =>
    Arr.zipWith(Str.split(" ")(whys), xs, (why, x) => m("ref", why, x));
  const s = typeof v === "string" ? v : "";
  const lone = `${s}\uD800`;
  const own = (): ReadonlyArray<M> => {
    switch (d.t) {
      case "r":
      case "n":
        return refs("< >", [-0.1, 1.1]);
      case "_":
        return [];
      case "q":
        return refs("pad negzero empty", [`0${s}`, "-0", ""]);
      case "x":
        return refs("upper odd", ["0A", "0"]);
      case "t":
        return refs("hi lo", [lone, `\uDC00${s}`]);
      case "f":
        return refs("nan inf", [Number.NaN, Number.POSITIVE_INFINITY]);
      case "T":
        return muts(TY, v, put, at);
      case "w":
        return refs("empty hi lo", ["", lone, `\uDC00${s}`]);
      case "b":
        return [m("ok", "alt", v !== true)];
      case "lit": {
        const alts = Arr.filter(d.of, (x) => x !== v).slice(0, 2);
        return [m("ill", "zz", "zz"), ...Arr.map(alts, (x) => m("ok", x, x))];
      }
      case "int":
        return refs("frac < >", [Number(v) + 0.5, d.min - 1, d.max + 1]);
      case "dec": {
        const edge = [String(d.max + 1n), String(d.min - 1n)];
        return refs("empty hi pad -0 > <", ["", lone, `0${s}`, "-0", ...edge]);
      }
      case "arr": {
        const xs = Arr.isArray(v) ? v : [];
        const empty = xs.length > 0 ? [m(d.ne ? "ill" : "ok", "[]", [])] : [];
        const head = Arr.flatMap(Arr.take(xs, 1), (x) =>
          muts(d.of, x, (y) => put([y, ...xs.slice(1)]), `${at}[0]`)
        );
        return [...empty, ...head];
      }
      case "sum": {
        const tag = isObj(v) ? v[d.k] : undefined;
        const tags = Arr.map(d.f, ([k]) => k);
        assert.include(tags, tag, at);
        return Arr.flatMap(d.f, ([k, f]) =>
          k === tag ? muts(f, v, put, at) : []
        );
      }
      case "obj": {
        const o = isObj(v) ? v : {};
        const fields = Arr.flatMap(d.f, ([k, f]) => [
          m("ill", `drop ${k}`, Rec.remove(k)(o)),
          ...muts(f, o[k], (y) => put({ ...o, [k]: y }), `${at}.${k}`),
        ]);
        return [m("ill", "extra", { ...o, zz: 1 }), ...fields];
      }
    }
  };
  if (d.t === "T" || d.t === "sum") return own();
  const base = [null, undefined, typeof v === "string" ? 0 : "0"];
  const cls = (x: unknown): Cls => (x === null && d.t === "n" ? "ok" : "ill");
  return [...Arr.map(base, (x) => m(cls(x), String(x), x)), ...own()];
};

const strict = { onExcessProperty: "error" } as const;
const run = <T, E>(schema: S.Codec<T, E>) => {
  const decode = S.decodeUnknownResult(schema);
  const encode = S.encodeSync(schema);
  return (u: unknown): ReadonlyArray<E> => {
    const e = decode(u, strict);
    return Result.isSuccess(e) ? [encode(e.success)] : [];
  };
};
const BK = "=lean4|independent-kernel";
const PIN = `{toolchain:w,backend:${BK},kernelVersion:w}`;
const SCALAR =
  "<bool{value:b};u16{value:i0~65535};u32{value:i0~4294967295};u64{value:u64};u128{value:u128};i64{value:s64};i128{value:s128}>";
const AE =
  "{id:w,kind:=axiom|assumption|precondition|ignored-domain,scope:w,statement:w,evidence:w}";
const AL = `{schemaVersion:=assumptions-ledger/1,status:=verified|assumed|inconclusive,sealed:b,entries:[${AE}],ledgerDigest:w}`;
const IE =
  "{symbolId:w,seamId:w,justification:w,approvedBy:w,evidenceDigest:w}";
const IL = `{schemaVersion:=intent-ledger/1,entries:[${IE}],ledgerDigest:w}`;
const UA = "provenance:=untrusted-ai";
const PC = `{candidateId:w,specHash:w,leanSource:w,${UA}}`;
const VR =
  "{candidateId:w,preAndPostSat:b,preAndNotPostSat:b,mutantsTotal:i0,mutantsKilled:i0}";
const CS = "<@status:compared{};support{};reached{};left-out{reason:w}>";
const G = {
  AuditSurfaceMetrics:
    "{customDefCount:i0,atomicAssumptionCount:i0,internalAxiomViolations:[w],specAndAssumptionsLoc:i0,proofMachineryLoc:i0}",
  CopyEnumStatus: CS,
  CompiledDefAuditEntry: `{name:w,moduleName:w,kind:=def|abbrev|instance|opaque,bodyDigest:w,referencedByTheorems:[w],copyStatus:${CS},duplicateCopies:[w]}`,
  DiscrepancyReason:
    "=no-theorem|false-of-original|another-copy|leaves-x-out|too-weak",
  RefusalAsymmetry: "=none|original-only|model-only",
  HarnessQualificationReport:
    "{harnessId:w,buildPassed:b,codecRoundTripPassed:b,determinismPasses:i0,upstreamFixturesPassed:b,realTargetCalled:b,totalComparisons:i0,realComparisons:i0,plantedMutantsTotal:i0,plantedMutantsKilled:i0}",
  VerifierBackendKind: BK,
  CandidateId: "w",
  ToolchainPin: PIN,
  SeamScalarValue: SCALAR,
  SeamType: "T",
  VerificationReceipt: `{moduleName:w,specHash:w,backend:${BK},toolchain:w,tcbLoc:i0,deBruijnBudgetLoc:i1,theoremCount:i0,claims:[{name:w,status:=proven|assumed|unverified|inconclusive,evidence:w}]}`,
  CounterexampleProbe: "{probeId:w,inputJson:w,question:w,candidateIds:[w]+}",
  SeamIrModule: `{schemaVersion:=seam-ir/1,moduleName:w,constants:[{name:w,value:${SCALAR}}],structs:[{name:w,fields:[{name:w,type:_}]+}],errors:[{name:w,variants:[w]+}],functions:[{name:w,params:[{name:w,type:_}],returns:_}],invariants:[{name:w,theoremName:w,description:w}]}`,
  MerkleCacheKey: `{schemaVersion:=merkle-cache/1,targetId:w,targetKind:=module|theorem,closureHash:w,pin:${PIN},cacheKey:w}`,
  AssumptionsLedger: AL,
  IntentLedger: IL,
  ProposeCandidatesRequest:
    "{moduleName:w,promptHash:w,specificationContext:w,maxCandidates:i1}",
  ProposeCandidatesResponse: `{${UA},candidates:[${PC}]+}`,
  VacuityFilterRequest: `{moduleName:w,candidates:[${PC}]+}`,
  VacuityFilterResponse: `{${UA},reports:[${VR}]+}`,
  SynthesizeProbesRequest: `{moduleName:w,candidates:[{candidateId:w,specHash:w,leanSource:w,vacuity:${VR},eliminated:b}]+,maxProbes:i1}`,
  SynthesizeProbesResponse: `{${UA},partitions:[_]}`,
  AssuranceManifest: `{schemaVersion:=assurance/2,status:=verified|assumed|inconclusive,moduleName:w,specSources:[{path:w,digest:w}]+,theorems:[{name:w,digest:w}],receiptDigest:w,artifacts:[{path:w,role:=realized|verified,digest:w}],toolchain:${PIN},allowedExternalDeps:[w],assumptions:${AL},intent:${IL},differentialVectors:[{caseId:w,digest:w}],vectorCount:i0,manifestDigest:w}`,
  TaggedValue:
    "<none{};bool{value:b};int{value:q};str{value:t};bytes{value:x};list{value:[_]};tuple{value:[_]};struct{value:_};enum{value:w}>",
  WorkerRequest: "<echo{value:_};eval{input:_};check_q{input:_,output:_}>",
  WorkerReply: "<ok{value:_};err{code:w,message:w}>",
  HarnessCheckReport:
    "{preflight:b,codecEcho:b,determinism:b,fixtureCitation:b,targetInvocation:b,acceptanceRate:b,mutantKill:b,failures:[w],acceptRate:r,mutantKillRate:n,plantedMutantsTotal:i0,plantedMutantsKilled:i0,durationMs:i0}",
  DifferentialSummary:
    "{total:i0,accepted:i0,agreed:i0,discrepancies:i0,acceptRate:r,mutantKillRate:n,durationMs:i0,counterexamples:[{kind:=value_mismatch|error_mismatch|refusal_asymmetry|postcondition_violation|protocol_error,shrunk:_,left:_,right:_,steps:i0}]}",
};
const sp = Str.split(" ");
const SEALED = sp(
  "MerkleCacheKey AssumptionsLedger IntentLedger AssuranceManifest HarnessQualificationReport"
);
const BRANDED = sp(
  "CandidateId CounterexampleProbe MerkleCacheKey ProposeCandidatesResponse VacuityFilterRequest VacuityFilterResponse SynthesizeProbesRequest AssuranceManifest"
);
const seam = <T, E>(
  name: keyof typeof G,
  s: S.Codec<T, E>,
  seeds: ReadonlyArray<unknown>
) => ({
  name,
  seeds,
  d: parse(G[name]),
  sealed: Arr.contains(SEALED, name),
  branded: Arr.contains(BRANDED, name),
  direct: run(s),
  viaJson: run(S.fromJsonString(s)),
});

const hx = h("x");
const u = (r: string) => [J(S.Json, r)];
const js = (s: string) => J(S.Array(S.Json), s);
const intent = must(C.makeIntentLedger([ie("A", "s", hx)]));
const manifest = must(
  H.mkManifest({ allowedExternalDeps: ["effect"], intent })
);
const [pr, vr] = [aiCand("c1", hx), aiVac("c1")];
const p1 = `{"moduleName":"A","promptHash":"${hx}","specificationContext":"c","maxCandidates":2}`;
const p2 = `{"provenance":"${ua}","candidates":[${pr}]}`;
const v1 = `{"moduleName":"A","candidates":[${pr}]}`;
const v2 = `{"provenance":"${ua}","reports":[${vr}]}`;
const s1 = `{"moduleName":"A","candidates":[{"candidateId":"c1","specHash":"${hx}","leanSource":"s","vacuity":${vr},"eliminated":false}],"maxProbes":1}`;
const s2 = `{"provenance":"${ua}","partitions":[]}`;
const nodeR = `{"id":"M","contentHash":"${h("m")}","deps":[],"kind":"module"}`;
const node = J(C.DepNode, nodeR);
const key = must(
  C.computeMerkleCacheKey({ nodes: [node], pin: H.PIN, targetId: node.id })
);
const leaves = [
  { _tag: "scalar", kind: "u64" },
  { _tag: "struct", name: "P" },
];
const wrap = (t: unknown) => [
  { _tag: "option", inner: t },
  { _tag: "list", item: t },
  { _tag: "result", ok: t, err: "E" },
];
const depth1 = Arr.flatMap(leaves, wrap);
const depth2 = Arr.filter(Arr.flatMap(depth1, wrap), (_, i) => i % 6 === 0);
const edge = (e: bigint, d = 1n) => String(2n ** e - d);
const scalars = Arr.zipWith(
  sp("bool u16 u32 u64 u128 i64 i128"),
  [true, 65_535, 0, edge(64n), "0", edge(63n, 2n ** 64n), edge(127n)],
  (_tag, value) => ({ _tag, value })
);
const ir = `{"schemaVersion":"seam-ir/1","moduleName":"Arith","constants":[{"name":"MAX","value":{"_tag":"u16","value":9}}],"structs":[{"name":"P","fields":[{"name":"x","type":{"_tag":"scalar","kind":"u64"}}]}],"errors":[{"name":"E","variants":["Overflow"]}],"functions":[{"name":"f","params":[{"name":"a","type":{"_tag":"scalar","kind":"u64"}}],"returns":{"_tag":"scalar","kind":"u64"}}],"invariants":[{"name":"comm","theoremName":"Arith.comm","description":"c"}]}`;
const n0 = '{"_tag":"none"}';
const tvS = `[${n0},{"_tag":"bool","value":true},{"_tag":"int","value":"42"},{"_tag":"str","value":"a"},{"_tag":"bytes","value":"0a"},{"_tag":"enum","value":"case"},{"_tag":"list","value":[${n0}]},{"_tag":"tuple","value":[${n0}]},{"_tag":"struct","value":{"a":${n0}}}]`;
const wrS = `[{"_tag":"echo","value":${n0}},{"_tag":"eval","input":${n0}},{"_tag":"check_q","input":${n0},"output":${n0}}]`;
const waS = `[{"_tag":"ok","value":${n0}},{"_tag":"err","code":"E","message":"m"}]`;
const hcS =
  '{"preflight":true,"codecEcho":true,"determinism":true,"fixtureCitation":true,"targetInvocation":true,"acceptanceRate":true,"mutantKill":true,"failures":["e"],"acceptRate":1,"mutantKillRate":0.95,"plantedMutantsTotal":1,"plantedMutantsKilled":1,"durationMs":5}';
const dsS = `{"total":10,"accepted":10,"agreed":9,"discrepancies":1,"acceptRate":1,"mutantKillRate":1,"durationMs":5,"counterexamples":[{"kind":"value_mismatch","shrunk":${n0},"left":{"_tag":"ok","value":${n0}},"right":{"_tag":"ok","value":${n0}},"steps":2}]}`;
const csS =
  '[{"status":"compared"},{"status":"support"},{"status":"reached"},{"status":"left-out","reason":"dead"}]';
const dfS = `[{"name":"ps.m.f","moduleName":"ps.m","kind":"def","bodyDigest":"${hx}","referencedByTheorems":["ps.m.t"],"copyStatus":{"status":"compared"},"duplicateCopies":["ps.m.f2"]},{"name":"ps.m.f","moduleName":"ps.m","kind":"def","bodyDigest":"${hx}","referencedByTheorems":["ps.m.t"],"copyStatus":{"status":"left-out","reason":"dead"},"duplicateCopies":["ps.m.f2"]}]`;
const pbS =
  '{"probeId":"p","inputJson":"{}","question":"q","candidateIds":["a","b"]}';
const qr = [H.qualReport];
const SEAMS = [
  seam("AuditSurfaceMetrics", C.AuditSurfaceMetrics, [H.auditMetrics]),
  seam("CopyEnumStatus", C.CopyEnumStatus, js(csS)),
  seam("CompiledDefAuditEntry", C.CompiledDefAuditEntry, js(dfS)),
  seam("DiscrepancyReason", C.DiscrepancyReason, ["another-copy"]),
  seam("RefusalAsymmetry", C.RefusalAsymmetry, ["none"]),
  seam("HarnessQualificationReport", C.HarnessQualificationReport, qr),
  seam("VerifierBackendKind", C.VerifierBackendKind, ["lean4"]),
  seam("CandidateId", C.CandidateId, ["c1"]),
  seam("ToolchainPin", C.ToolchainPin, [H.PIN]),
  seam("SeamScalarValue", C.SeamScalarValue, scalars),
  seam("SeamType", C.SeamType, [...leaves, ...depth1, ...depth2]),
  seam("VerificationReceipt", C.VerificationReceipt, [H.baseReceipt]),
  seam("CounterexampleProbe", C.CounterexampleProbe, u(pbS)),
  seam("SeamIrModule", C.SeamIrModule, u(ir)),
  seam("MerkleCacheKey", C.MerkleCacheKey, [key]),
  seam("AssumptionsLedger", C.AssumptionsLedger, [H.verifiedLedger]),
  seam("IntentLedger", C.IntentLedger, [intent]),
  seam("ProposeCandidatesRequest", C.ProposeCandidatesRequest, u(p1)),
  seam("ProposeCandidatesResponse", C.ProposeCandidatesResponse, u(p2)),
  seam("VacuityFilterRequest", C.VacuityFilterRequest, u(v1)),
  seam("VacuityFilterResponse", C.VacuityFilterResponse, u(v2)),
  seam("SynthesizeProbesRequest", C.SynthesizeProbesRequest, u(s1)),
  seam("SynthesizeProbesResponse", C.SynthesizeProbesResponse, u(s2)),
  seam("AssuranceManifest", C.AssuranceManifest, [manifest]),
  seam("TaggedValue", C.TaggedValue, js(tvS)),
  seam("WorkerRequest", C.WorkerRequest, js(wrS)),
  seam("WorkerReply", C.WorkerReply, js(waS)),
  seam("HarnessCheckReport", C.HarnessCheckReport, u(hcS)),
  seam("DifferentialSummary", C.DifferentialSummary, u(dsS)),
];

const src = (v: unknown): string => {
  if (typeof v === "number" && !Number.isFinite(v)) return String(v);
  if (v === undefined) return "undefined";
  if (Arr.isArray(v)) return `[${Arr.join(Arr.map(v, src), ", ")}]`;
  if (!isObj(v)) return JSON.stringify(v);
  const kv = Arr.map(Rec.toEntries(v), ([k, x]) => `"${k}": ${src(x)}`);
  return `{ ${Arr.join(kv, ", ")} }`;
};

type Seam = (typeof SEAMS)[number];
type Case = M & { readonly seam: Seam; readonly line: string };
const mk = (seam: Seam, side: string, c: M, cls: Cls): Case => ({
  ...c,
  cls,
  seam,
  why: `${side} ${c.why}`,
  line: `typeof C.${seam.name}.${side} = ${src(c.v)}`,
});
const CASES = Arr.dedupeWith(
  Arr.flatMap(SEAMS, (seam): ReadonlyArray<Case> =>
    Arr.flatMap(seam.seeds, (seed) => {
      const self: M = { v: seed, cls: "ok", why: "seed" };
      const all = [self, ...muts(seam.d, seed, (x) => x, "$")];
      const cls = (c: M) =>
        seam.sealed && c !== self && c.cls === "ok" ? "ref" : c.cls;
      const enc = Arr.map(all, (c) => mk(seam, "Encoded", c, cls(c)));
      const ok = Arr.filter(all, (c) => cls(c) === "ok");
      const b = seam.branded ? "brand" : "ok";
      return [...enc, ...Arr.map(ok, (c) => mk(seam, "Type", c, b))];
    })
  ),
  (a: Case, b: Case) => a.line === b.line
);

const root = fileURLToPath(new URL("../../..", import.meta.url));
const SHARDS = 8;
const ALLOWED = new Set(["TS2322", "TS2353", "TS2739", "TS2741", "TS2820"]);
const FLAGS = `--ignoreConfig --noEmit --pretty false --checkers ${String(SHARDS)} --strict --exactOptionalPropertyTypes --noUncheckedIndexedAccess --skipLibCheck --lib es2023 --target ES2023 --module ESNext --moduleResolution bundler --allowImportingTsExtensions --types node`;
const tsgo = (lines: ReadonlyArray<string>) => {
  const dir = realpathSync(mkdtempSync(join(tmpdir(), "proofseam-typefuzz-")));
  const size = Math.ceil(lines.length / SHARDS);
  const files = Arr.map(Arr.range(1, SHARDS), (s) => join(dir, `${s}.ts`));
  const head = `import type * as C from ${JSON.stringify(join(root, "packages/contract/src/index.ts"))};`;
  try {
    for (const [s, file] of files.entries()) {
      const shard = lines.slice(s * size, (s + 1) * size);
      const body = Arr.map(shard, (l, i) => `export const c${i}: ${l};`);
      writeFileSync(file, Arr.join([head, ...body], "\n"));
    }
    const tsc = join(root, "node_modules/typescript/bin/tsc");
    const opts = { cwd: root, encoding: "utf8", maxBuffer: 1 << 28 } as const;
    const r = spawnSync(process.execPath, [tsc, ...sp(FLAGS), ...files], opts);
    assert.deepStrictEqual([r.error, r.stderr], [undefined, ""]);
    assert.include([0, 1, 2], r.status);
    const [rejected, foreign] = [new Set<number>(), [] as Array<string>];
    for (const out of Str.split(/\r?\n/u)(r.stdout)) {
      if (out === "" || Str.startsWith(" ")(out)) continue;
      const hit = /^(.+?)\((\d+),\d+\): error (TS\d+):/u.exec(out);
      const s = files.indexOf(resolve(root, hit?.[1] ?? ""));
      const row = Number(hit?.[2]) - 2;
      const at = s * size + row;
      const ok = s >= 0 && row >= 0 && row < size && at < lines.length;
      if (ok && ALLOWED.has(hit?.[3] ?? "")) rejected.add(at);
      else foreign.push(out);
    }
    return { rejected, foreign };
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
};

const EXPECT = { ok: "11", ill: "00", ref: "10", brand: "01" } as const;

describe("tsgo vs Effect Schema differential type fuzzing", () => {
  it("agrees with the grammar model on every case in one tsgo run", () => {
    const { rejected, foreign } = tsgo(Arr.map(CASES, (c) => c.line));
    assert.deepStrictEqual(foreign, []);
    const drift = Arr.flatMap(CASES, (c, i) => {
      const got = `${Number(!rejected.has(i))}${c.seam.direct(c.v).length}`;
      const tag = `${c.seam.name} ${c.why} [${c.cls}] tsgo,runtime=${got}`;
      return got === EXPECT[c.cls] ? [] : [tag];
    });
    assert.deepStrictEqual(drift, []);
    const classes = new Set(Arr.map(CASES, (c) => c.cls));
    assert.isTrue(classes.size === 4 && CASES.length > 500);
  });
  it("round-trips canonical JSON and rejects every ambiguity identically", () => {
    for (const c of Arr.filter(CASES, (x) => Str.startsWith("E")(x.why))) {
      const direct: ReadonlyArray<unknown> = c.seam.direct(c.v);
      const raw = c.v === undefined ? undefined : JSON.stringify(c.v);
      const viaJson: ReadonlyArray<unknown> = c.seam.viaJson(raw);
      assert.strictEqual(viaJson.length, direct.length, c.why);
      if (direct.length === 1) {
        assert.deepStrictEqual(direct, [c.v]);
        assert.deepStrictEqual(viaJson, [raw]);
      }
    }
  });
});
