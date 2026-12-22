import { spawnSync } from "node:child_process";
import { createHash } from "node:crypto";
import { mkdtempSync, readdirSync, readFileSync, rmSync, statSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join, resolve } from "node:path";

type Policy = "strict" | "standard";
type Collector = "perf" | "time-l" | "time-f" | "python-wait4" | "hrtime";
type Metric = "wallMs" | "cpuMs" | "instructionsRetired";
type PosFx = { id: string; path: string; policy: Policy; format: string; minDecls: number; maxAxioms: number };
type NegFx = { id: string; pairOf: string; path: string; policy: Policy; expectedExit: number; replace?: { from: string; to: string } };
type Stats = { median: number; ci95: [number, number]; samples: Array<number> };
type Manifest = {
  schemaVersion: number; seed: number; allowedFormats: Array<string>; standardAxioms: Array<string>;
  limits: { maxSteps: number; maxDepth: number; maxNodes: number };
  timeoutMs: number; bootstrapSamples: number;
  oracleFiles: { coreLib: string; cliMain: string; scanDirs: Array<string> };
  positiveFixtures: Array<PosFx>; negativeFixtures: Array<NegFx>; benchWorkloads: Array<string>;
};

const DEFAULT_BIN = "rust/target/release/proofseam-kcheck";
const DEFAULT_MANIFEST = "scripts/kcheck-optimize-gate/manifest.json";
const OK_RE = /^ok format=(\S+) lean=\S+ names=\d+ levels=\d+ exprs=\d+ decls=(\d+) axioms=(\d+) defs=\d+ thms=\d+ opaques=\d+ quots=\d+ inductives=\d+ ctors=\d+ recs=\d+$/u;
const CHAR_RE = /^'(?:\\(?:x[0-9a-fA-F]{2}|u\{[0-9a-fA-F_]+\}|.)|[^'\\])'/u;
const PY_WAIT4 = "import json,os,subprocess,sys,time\nt0=time.perf_counter_ns()\np=subprocess.Popen(sys.argv[1:],stdout=subprocess.PIPE,stderr=subprocess.PIPE)\n_,st,ru=os.wait4(p.pid,0)\nsys.stdout.write(json.dumps({'code':os.waitstatus_to_exitcode(st),'stdout':p.stdout.read().decode('utf-8','replace'),'stderr':p.stderr.read().decode('utf-8','replace'),'wallMs':(time.perf_counter_ns()-t0)/1e6,'cpuMs':(ru.ru_utime+ru.ru_stime)*1e3}))\n";

const fail = (msg: string): never => { process.stderr.write(`kcheck:optimize-gate: ${msg}\n`); process.exit(2); };
const sha256 = (d: string | Buffer) => createHash("sha256").update(d).digest("hex");
const r4 = (n: number) => Math.round(n * 1e4) / 1e4;
const posInt = (v: unknown): v is number => typeof v === "number" && Number.isInteger(v) && v > 0;
const num = (re: RegExp, s: string) => { const m = re.exec(s); return m === null ? null : Number(m[1]); };
const exec = (cmd: string, args: ReadonlyArray<string>, timeout: number) =>
  spawnSync(cmd, args, { encoding: "utf8", timeout, maxBuffer: 16 * 1024 * 1024 });

const canon = (v: unknown): unknown => {
  if (Array.isArray(v)) return v.map(canon);
  if (v === null || typeof v !== "object") return v;
  const out: Record<string, unknown> = {};
  for (const [k, val] of Object.entries(v).sort(([a], [b]) => (a < b ? -1 : a > b ? 1 : 0))) out[k] = canon(val);
  return out;
};
const canonJson = (v: unknown) => `${JSON.stringify(canon(v), null, 2)}\n`;

const parseArgs = (argv: ReadonlyArray<string>) => {
  let bin = DEFAULT_BIN;
  let manifestPath = DEFAULT_MANIFEST;
  let mode: "verify" | "bench" = "verify";
  let arenaDir: string | undefined;
  let baselinePath: string | undefined;
  let outputPath: string | undefined;
  let runs = 5;
  const take = (flag: string, i: number) => argv[i] ?? fail(`${flag} needs value`);
  for (let i = 0; i < argv.length; i += 1) {
    const a = argv[i];
    if (a === "--bin") { i += 1; bin = take(a, i); }
    else if (a === "--manifest") { i += 1; manifestPath = take(a, i); }
    else if (a === "--arena-dir") { i += 1; arenaDir = take(a, i); }
    else if (a === "--baseline") { i += 1; baselinePath = take(a, i); }
    else if (a === "--output") { i += 1; outputPath = take(a, i); }
    else if (a === "--mode") {
      i += 1;
      const v = take(a, i);
      if (v !== "verify" && v !== "bench") fail("--mode must be verify|bench");
      mode = v;
    } else if (a === "--runs") {
      i += 1;
      const v = take(a, i);
      if (!/^[1-9]\d*$/u.test(v)) fail("--runs must be a positive integer");
      runs = Number.parseInt(v, 10);
    } else fail(`unknown argument: ${String(a)}`);
  }
  return { bin, mode, manifestPath, arenaDir, runs, baselinePath, outputPath };
};

const loadManifest = (path: string) => {
  const m = JSON.parse(readFileSync(path, "utf8")) as Manifest;
  const l = m.limits;
  if (
    m.schemaVersion !== 1 || !posInt(m.seed) || !posInt(m.timeoutMs) || !posInt(m.bootstrapSamples) ||
    !posInt(l.maxSteps) || !posInt(l.maxDepth) || !posInt(l.maxNodes) ||
    m.positiveFixtures.length === 0 || m.negativeFixtures.length === 0 || m.benchWorkloads.length === 0
  ) fail("invalid manifest schema or limits");
  const posIds = new Set(m.positiveFixtures.map((f) => f.id));
  const paired = new Set(m.negativeFixtures.map((f) => f.pairOf));
  for (const id of posIds) if (!paired.has(id)) fail(`missing negative pair: ${id}`);
  for (const id of paired) if (!posIds.has(id)) fail(`unknown pairOf: ${id}`);
  for (const id of m.benchWorkloads) if (!posIds.has(id)) fail(`unknown workload: ${id}`);
  return { manifest: m, sha256: sha256(canonJson(m)) };
};

const kcArgs = (m: Manifest, policy: Policy, file: string): Array<string> => [
  "--strict-axioms",
  ...(policy === "standard" ? m.standardAxioms.flatMap((a) => ["--allow-axiom", a]) : []),
  "--max-steps", String(m.limits.maxSteps), "--max-depth", String(m.limits.maxDepth), "--max-nodes", String(m.limits.maxNodes),
  file,
];

const stripRust = (src: string): string => {
  let out = "";
  for (let i = 0; i < src.length; ) {
    const c = src[i];
    const n = src[i + 1];
    if (c === "/" && n === "/") { while (i < src.length && src[i] !== "\n") i += 1; continue; }
    if (c === "/" && n === "*") {
      let d = 1;
      for (i += 2; i < src.length && d > 0; i += 1) {
        if (src[i] === "/" && src[i + 1] === "*") { d += 1; i += 1; }
        else if (src[i] === "*" && src[i + 1] === "/") { d -= 1; i += 1; }
      }
      out += " "; continue;
    }
    if (c === "r" || (c === "b" && n === "r")) {
      let j = c === "b" ? i + 2 : i + 1;
      let h = 0;
      while (src[j] === "#") { h += 1; j += 1; }
      if (src[j] === '"') {
        const mark = `"${"#".repeat(h)}`;
        const end = src.indexOf(mark, j + 1);
        i = end === -1 ? src.length : end + mark.length;
        out += " "; continue;
      }
    }
    if (c === '"') { for (i += 1; i < src.length && src[i] !== '"'; ) i += src[i] === "\\" ? 2 : 1; i += 1; out += " "; continue; }
    if (c === "'") {
      const hit = CHAR_RE.exec(src.slice(i));
      if (hit !== null) { i += hit[0].length; out += " "; continue; }
    }
    out += c ?? ""; i += 1;
  }
  return out;
};

const listFiles = (dir: string, keep: (n: string) => boolean): Array<string> =>
  readdirSync(dir, { withFileTypes: true }).flatMap((e) => {
    const p = join(dir, e.name);
    if (e.isDirectory()) return listFiles(p, keep);
    return e.isFile() && keep(e.name) ? [p] : [];
  }).sort();

const runAntiGaming = (m: Manifest, bin: string) => {
  const core = stripRust(readFileSync(m.oracleFiles.coreLib, "utf8"));
  const cli = stripRust(readFileSync(m.oracleFiles.cliMain, "utf8"));
  const bad = m.oracleFiles.scanDirs.flatMap((dir) =>
    listFiles(dir, (n) => n.endsWith(".rs")).filter((f) =>
      /\bunsafe\b|\b(?:allow|warn)\s*\(\s*unsafe_code\s*\)/u.test(stripRust(readFileSync(f, "utf8")))
    )
  );
  const checks = [
    { name: "core-no-std", ok: /#!\[no_std\]/u.test(core), detail: m.oracleFiles.coreLib },
    { name: "core-forbid-unsafe-code", ok: /#!\[forbid\(unsafe_code\)\]/u.test(core), detail: m.oracleFiles.coreLib },
    { name: "cli-forbid-unsafe-code", ok: /#!\[forbid\(unsafe_code\)\]/u.test(cli), detail: m.oracleFiles.cliMain },
    { name: "no-unsafe-tokens", ok: bad.length === 0, detail: bad.length === 0 ? "clean" : bad.join(",") },
    { name: "binary-present", ok: statSync(bin, { throwIfNoEntry: false })?.isFile() === true, detail: bin },
  ];
  return { ok: checks.every((c) => c.ok), checks };
};

const verifyOut = (stdout: string, policy: Policy, formats: ReadonlyArray<string>, minDecls: number, maxAxioms: number) => {
  const hit = OK_RE.exec(stdout.trim());
  if (hit === null) return { ok: false, reason: `bad summary: ${stdout.trim()}` };
  const format = hit[1] ?? "";
  const decls = Number.parseInt(hit[2] ?? "0", 10);
  const axioms = Number.parseInt(hit[3] ?? "0", 10);
  if (!formats.includes(format)) return { ok: false, reason: `bad format: ${format}` };
  if (decls < minDecls) return { ok: false, reason: `decls ${String(decls)} < ${String(minDecls)}` };
  if (axioms > maxAxioms || (policy === "strict" && axioms !== 0)) return { ok: false, reason: `unexpected axioms: ${String(axioms)}` };
  return { ok: true, format, decls, axioms };
};

const checkPos = (bin: string, m: Manifest, path: string, policy: Policy, formats: ReadonlyArray<string>, minDecls: number, maxAxioms: number) => {
  const r = exec(bin, kcArgs(m, policy, path), m.timeoutMs);
  if (r.error !== undefined || r.status !== 0) return { ok: false, exit: r.status ?? -1, reason: r.stderr.trim() || String(r.error ?? "failed") };
  return { exit: 0, ...verifyOut(r.stdout, policy, formats, minDecls, maxAxioms) };
};

const runOffline = (bin: string, m: Manifest) => {
  const dir = mkdtempSync(join(tmpdir(), "kcheck-gate-"));
  try {
    const cases: Array<Record<string, unknown>> = [];
    let comp = 0;
    let sound = 0;
    for (const fx of m.positiveFixtures) {
      const r = checkPos(bin, m, fx.path, fx.policy, [fx.format], fx.minDecls, fx.maxAxioms);
      if (r.ok) comp += 1;
      cases.push({ id: fx.id, kind: "completeness", ...r });
    }
    for (const fx of m.negativeFixtures) {
      let target = fx.path;
      if (fx.replace !== undefined) {
        const src = readFileSync(fx.path, "utf8");
        if (!src.includes(fx.replace.from)) { cases.push({ id: fx.id, kind: "soundness", ok: false, exit: -1, reason: "mutation missing" }); continue; }
        target = join(dir, `${fx.id}.ndjson`);
        writeFileSync(target, src.replace(fx.replace.from, fx.replace.to));
      }
      const r = exec(bin, kcArgs(m, fx.policy, target), m.timeoutMs);
      const exit = r.status ?? -1;
      const ok = r.error === undefined && exit === fx.expectedExit;
      if (ok) sound += 1;
      cases.push({ id: fx.id, kind: "soundness", ok, exit, expectedExit: fx.expectedExit });
    }
    return {
      ok: comp === m.positiveFixtures.length && sound === m.negativeFixtures.length,
      soundness: `${String(sound)}/${String(m.negativeFixtures.length)}`,
      completeness: `${String(comp)}/${String(m.positiveFixtures.length)}`,
      cases,
    };
  } finally { rmSync(dir, { recursive: true, force: true }); }
};

const runArena = (bin: string, m: Manifest, arenaDir: string) => {
  const isFx = (n: string) => n.endsWith(".ndjson") || n.endsWith(".export");
  const sFiles = listFiles(join(arenaDir, "soundness"), isFx);
  const cFiles = listFiles(join(arenaDir, "completeness"), isFx);
  if (sFiles.length === 0 || cFiles.length === 0) fail("arena-dir requires non-empty soundness/ and completeness/ dirs");
  let sound = 0;
  let comp = 0;
  for (const f of sFiles) {
    const r = exec(bin, kcArgs(m, "standard", f), m.timeoutMs);
    if (r.error === undefined && r.status !== null && r.status !== 0) sound += 1;
  }
  for (const f of cFiles) if (checkPos(bin, m, f, "standard", m.allowedFormats, 1, Number.MAX_SAFE_INTEGER).ok) comp += 1;
  return {
    dir: arenaDir, ok: sound === sFiles.length && comp === cFiles.length,
    soundness: `${String(sound)}/${String(sFiles.length)}`, completeness: `${String(comp)}/${String(cFiles.length)}`,
  };
};

const detectCollector = (): Collector => {
  if (spawnSync("perf", ["stat", "-x,", "-e", "instructions:u", "--", "true"]).status === 0) return "perf";
  if (process.platform === "darwin" && spawnSync("/usr/bin/time", ["-l", "true"]).status === 0) return "time-l";
  if (spawnSync("/usr/bin/time", ["-f", "%e %U %S %M", "true"]).status === 0) return "time-f";
  if (spawnSync("python3", ["-c", "import os;assert hasattr(os,'wait4')"]).status === 0) return "python-wait4";
  return "hrtime";
};

const measureOne = (bin: string, m: Manifest, fx: PosFx, col: Collector) => {
  const args = kcArgs(m, fx.policy, fx.path);
  let stdout = ""; let wallMs = 0; let cpuMs: number | null = null; let ins: number | null = null; let rss: number | null = null;
  const t0 = process.hrtime.bigint();
  const mustOk = (r: { error?: Error; status: number | null; stderr: string }) => {
    if (r.error !== undefined || r.status !== 0) fail(`bench failed: ${r.stderr.trim()}`);
  };
  if (col === "perf") {
    const r = exec("perf", ["stat", "-x,", "-e", "instructions:u,task-clock", "--", bin, ...args], m.timeoutMs);
    wallMs = Number(process.hrtime.bigint() - t0) / 1e6; mustOk(r); stdout = r.stdout;
    ins = num(/^(\d+),[^,]*,instructions/mu, r.stderr);
    const clk = num(/^([0-9.]+),[^,]*,task-clock/mu, r.stderr); cpuMs = clk === null ? null : r4(clk);
  } else if (col === "time-l") {
    const r = exec("/usr/bin/time", ["-l", bin, ...args], m.timeoutMs);
    wallMs = Number(process.hrtime.bigint() - t0) / 1e6; mustOk(r); stdout = r.stdout;
    const u = num(/([0-9.]+)\s+user/u, r.stderr); const s = num(/([0-9.]+)\s+sys/u, r.stderr);
    const rm = num(/(\d+)\s+maximum resident set size/u, r.stderr);
    cpuMs = u !== null && s !== null ? r4((u + s) * 1000) : null;
    rss = rm === null ? null : r4(rm / 1024); ins = num(/(\d+)\s+instructions retired/u, r.stderr);
  } else if (col === "time-f") {
    const r = exec("/usr/bin/time", ["-f", "__GATE__ %e %U %S %M", bin, ...args], m.timeoutMs);
    mustOk(r);
    const gm = /__GATE__ ([0-9.]+) ([0-9.]+) ([0-9.]+) (\d+)/u.exec(r.stderr);
    if (gm === null) fail("failed to parse /usr/bin/time -f output");
    stdout = r.stdout; wallMs = Number(gm[1]) * 1000; cpuMs = r4((Number(gm[2]) + Number(gm[3])) * 1000); rss = Number(gm[4]);
  } else if (col === "python-wait4") {
    const r = exec("python3", ["-c", PY_WAIT4, bin, ...args], m.timeoutMs); mustOk(r);
    const d = JSON.parse(r.stdout) as { code: number; stdout: string; stderr: string; wallMs: number; cpuMs: number };
    if (d.code !== 0) fail(`bench failed: ${d.stderr.trim()}`);
    stdout = d.stdout; wallMs = d.wallMs; cpuMs = r4(d.cpuMs);
  } else {
    const r = exec(bin, args, m.timeoutMs);
    wallMs = Number(process.hrtime.bigint() - t0) / 1e6; mustOk(r); stdout = r.stdout;
  }
  const ok = verifyOut(stdout, fx.policy, [fx.format], fx.minDecls, fx.maxAxioms);
  if (!ok.ok) fail(`bench output invalid for ${fx.id}: ${String(ok.reason)}`);
  return { wallMs: r4(wallMs), cpuMs, instructionsRetired: ins, peakRssKiB: rss };
};

const rngOf = (seed: number) => {
  let s = seed >>> 0;
  return () => { s = (s + 0x6d2b79f5) >>> 0; let t = Math.imul(s ^ (s >>> 15), 1 | s); t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t; return ((t ^ (t >>> 14)) >>> 0) / 4294967296; };
};
const med = (xs: ReadonlyArray<number>) => { const m = Math.floor(xs.length / 2); return xs.length % 2 === 1 ? (xs[m] ?? 0) : ((xs[m - 1] ?? 0) + (xs[m] ?? 0)) / 2; };
const drawMed = (xs: ReadonlyArray<number>, rng: () => number) => med(Array.from({ length: xs.length }, () => xs[Math.floor(rng() * xs.length)] ?? 0).sort((a, b) => a - b));
const statsOf = (raw: ReadonlyArray<number>, seed: number, iters: number): Stats | null => {
  if (raw.length === 0) return null;
  const rng = rngOf(seed);
  const b = Array.from({ length: iters }, () => drawMed(raw, rng)).sort((a, c) => a - c);
  return { median: r4(med([...raw].sort((a, c) => a - c))), ci95: [r4(b[Math.floor(iters * 0.025)] ?? 0), r4(b[Math.min(iters - 1, Math.floor(iters * 0.975))] ?? 0)], samples: raw.map(r4) };
};
const compare = (metric: Metric, base: ReadonlyArray<number>, cand: ReadonlyArray<number>, seed: number, iters: number) => {
  const rng = rngOf(seed);
  const rs = Array.from({ length: iters }, () => { const c = drawMed(cand, rng); return c > 0 ? drawMed(base, rng) / c : 0; }).sort((a, b) => a - b);
  const low = r4(rs[Math.floor(iters * 0.025)] ?? 0);
  const high = r4(rs[Math.min(iters - 1, Math.floor(iters * 0.975))] ?? 0);
  return { metric, ratioMedian: r4(med(rs)), ratioCi95: [low, high], verdict: low > 1 ? "speedup" : high < 1 ? "regression" : "parity" };
};

const runBench = (bin: string, m: Manifest, mSha: string, runs: number, basePath?: string) => {
  const col = detectCollector();
  const byId = new Map(m.positiveFixtures.map((f) => [f.id, f]));
  const base = basePath === undefined ? undefined : (JSON.parse(readFileSync(basePath, "utf8")) as { manifest?: { sha256?: string }; bench?: { workloads?: Record<string, Partial<Record<Metric, Stats | null>>> } });
  if (base !== undefined && base.manifest?.sha256 !== mSha) fail("baseline manifest sha256 mismatch");
  const workloads: Record<string, Record<string, Stats | null>> = {};
  const comparisons: Record<string, Array<Record<string, unknown>>> = {};
  const pick = (xs: ReadonlyArray<number | null>) => xs.flatMap((v) => (v === null ? [] : [v]));
  m.benchWorkloads.forEach((id, idx) => {
    const fx = byId.get(id) ?? fail(`missing workload ${id}`);
    const samples = Array.from({ length: runs }, () => measureOne(bin, m, fx, col));
    const s0 = m.seed + idx * 17;
    const w: Record<string, Stats | null> = {
      wallMs: statsOf(samples.map((s) => s.wallMs), s0, m.bootstrapSamples),
      cpuMs: statsOf(pick(samples.map((s) => s.cpuMs)), s0 + 1, m.bootstrapSamples),
      instructionsRetired: statsOf(pick(samples.map((s) => s.instructionsRetired)), s0 + 2, m.bootstrapSamples),
      peakRssKiB: statsOf(pick(samples.map((s) => s.peakRssKiB)), s0 + 3, m.bootstrapSamples),
    };
    workloads[id] = w;
    const bw = base?.bench?.workloads?.[id];
    if (bw !== undefined) {
      comparisons[id] = (["wallMs", "cpuMs", "instructionsRetired"] as const).flatMap((k, o) => {
        const c = w[k]; const b = bw[k];
        return c !== null && b !== undefined && b !== null && b.samples.length > 0 ? [compare(k, b.samples, c.samples, s0 + 5 + o, m.bootstrapSamples)] : [];
      });
    }
  });
  return { collector: col, runs, workloads, comparison: basePath === undefined ? null : { baselinePath: basePath, comparisons } };
};

const opts = parseArgs(process.argv.slice(2));
const { manifest, sha256: manifestSha256 } = loadManifest(opts.manifestPath);
const antiGaming = runAntiGaming(manifest, opts.bin);
const emit = (report: Record<string, unknown>, ok: boolean) => {
  const text = canonJson(report);
  if (opts.outputPath !== undefined) writeFileSync(opts.outputPath, text);
  process.stdout.write(text);
  if (!ok) process.exit(1);
};
const head = { schemaVersion: 1, mode: opts.mode, manifest: { path: opts.manifestPath, sha256: manifestSha256, seed: manifest.seed }, antiGaming };
if (!antiGaming.ok) {
  emit({ ...head, binary: { path: opts.bin, sha256: null }, offline: null, arena: null, bench: null, verdict: "fail" }, false);
} else {
  const binarySha256 = sha256(readFileSync(resolve(opts.bin)));
  const offline = runOffline(opts.bin, manifest);
  const arena = opts.arenaDir === undefined ? null : runArena(opts.bin, manifest, opts.arenaDir);
  const bench = opts.mode === "bench" ? runBench(opts.bin, manifest, manifestSha256, opts.runs, opts.baselinePath) : null;
  const ok = offline.ok && (arena === null || arena.ok);
  emit({ ...head, binary: { path: opts.bin, sha256: binarySha256 }, offline, arena, bench, verdict: ok ? "pass" : "fail" }, ok);
}
