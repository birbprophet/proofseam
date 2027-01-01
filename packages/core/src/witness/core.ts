import { randomBytes } from "node:crypto";
import * as fs from "node:fs";
import { homedir } from "node:os";
import * as p from "node:path";

import * as A from "effect/Array";
import * as E from "effect/Effect";
import { dual } from "effect/Function";
import * as Num from "effect/Number";
import * as Order from "effect/Order";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import type * as Sem from "effect/Semaphore";
import * as Str from "effect/String";
import * as Toml from "smol-toml";

import * as C from "../contract/index.ts";
import type { MemGuard } from "../mem.ts";
import { readUtf8Strict } from "../strict-utf8.ts";
import { scanLeanTokens } from "./dx.ts";
import { WitnessReproSnippet } from "./repro.ts";

const s = S.String;
export const j = p.join;
export const ex = fs.existsSync;
export const rpl = Str.replace;
const sa = S.Array(s);
export const rd = (f: string) => readUtf8Strict(f);
export const rm = (d: string) => fs.rmSync(d, { recursive: true, force: true });

export type SMap = Map<string, string>;
export type SArr = ReadonlyArray<string>;
export type SrcFn = (m: string) => string | undefined;
export type Env = Record<string, string>;
export type Call = readonly [string, ReadonlyArray<string>];
export type Opt = {
  cwd: string;
  env: Env;
  timeout: number;
  sem: Sem.Semaphore;
  mem?: MemGuard | undefined;
};
export type PkgOwn = { readonly root: string; readonly out: string };
export type LakeOwn = {
  readonly root: string;
  readonly out: string;
  readonly lake: string;
  readonly pkgDir: string;
  readonly pkgs: ReadonlyArray<PkgOwn>;
};
export type LakeInfo = {
  readonly deps: SArr;
  readonly extra: SArr;
  readonly opts: SArr;
  readonly query: boolean;
  readonly own?: LakeOwn | undefined;
};
export type SbX = readonly [SArr, string, number?];

const anc = (x0: string): string | undefined => {
  let x = x0;
  for (;;) {
    if (ex(x)) return x;
    const parent = p.dirname(x);
    if (parent === x) return undefined;
    x = parent;
  }
};

export const rp = (x: string) => {
  const a = p.resolve(x);
  const cur = anc(a);
  if (cur === undefined) return a;
  const r = fs.realpathSync.native(cur);
  const rel = p.relative(cur, a);
  return rel === "" ? r : p.join(r, rel);
};

const ciM = new Map<number, boolean>();
const flip1 = (x: string) => {
  const m = /[A-Za-z]/.exec(x);
  if (!m) return x;
  const c = x[m.index] ?? "";
  const f = c === Str.toLowerCase(c) ? Str.toUpperCase(c) : Str.toLowerCase(c);
  return `${Str.slice(0, m.index)(x)}${f}${Str.slice(m.index + 1)(x)}`;
};

const ciAt = (x0: string) => {
  const x = anc(x0);
  if (x === undefined) return false;
  const dev = fs.statSync(x).dev;
  const hit = ciM.get(dev);
  if (hit !== undefined) return hit;
  for (let cur = x; ; cur = p.dirname(cur)) {
    const alt = flip1(p.basename(cur));
    if (alt !== p.basename(cur)) {
      const dir = p.dirname(cur);
      if (fs.statSync(dir).dev === dev && fs.statSync(cur).isDirectory()) {
        const q0 = p.join(dir, alt);
        const a = fs.statSync(cur);
        const b = ex(q0) ? fs.lstatSync(q0) : undefined;
        const v = Boolean(
          b?.isDirectory() && a.dev === b.dev && a.ino === b.ino
        );
        ciM.set(dev, v);
        return v;
      }
    }
    if (p.dirname(cur) === cur) break;
  }
  return false;
};

export const pK = (x: string) => {
  const c = rp(x);
  return ciAt(c) ? Str.toLowerCase(c) : c;
};

export const dedupeP = (xs: SArr) =>
  A.dedupeWith(A.map(xs, rp), (a: string, b: string) => pK(a) === pK(b));

export const inPath = ({
  root,
  x,
}: {
  readonly root: string;
  readonly x: string;
}) => {
  const [a, b] = [pK(root), pK(x)];
  const pre = a === p.sep ? a : `${a}${p.sep}`;
  return a === b || Str.startsWith(pre)(b);
};

export const isD = (x?: string): x is string =>
  Boolean(x && ex(x) && fs.statSync(x).isDirectory());

export const words = (x: string) =>
  A.filter(Str.split(/\s+/)(x), (v) => v !== "");

const SYSTEM_DIRS =
  "/ /tmp /private/tmp /private /var /Users /home /etc /usr /System /Library /Volumes /root /opt /dev /var/tmp /var/folders /bin /sbin /boot /mnt /media /run /snap";

interface SystemPaths {
  readonly exact: ReadonlySet<string>;
  readonly trees: SArr;
  readonly home: string;
}

const readSystemPaths = (): SystemPaths => {
  const home = homedir();
  const cache = j(home, ".cache");
  return {
    exact: new Set(A.map([...words(SYSTEM_DIRS), home, cache], pK)),
    trees: A.map(
      [
        "/etc",
        "/private/etc",
        "/proc",
        j(cache, "proofseam-witness"),
        j(cache, "proofseam-witness-run"),
      ],
      pK
    ),
    home: pK(home),
  };
};

let systemPaths: SystemPaths | undefined;

export const sysBad = ({
  x,
  tmp = "",
}: {
  readonly x: string;
  readonly tmp?: string;
}): boolean => {
  const { exact, trees, home } = (systemPaths ??= readSystemPaths());
  const z = pK(x);
  const hs = inPath({ root: home, x: z })
    ? A.filter(Str.split(/[\\/]+/)(Str.slice(home.length)(z)), Boolean)
    : [];
  const badHomeSeg = A.some(hs, (q, idx) => {
    if (q.length <= 1 || !Str.startsWith(".")(q)) return false;
    if (q === ".lake") return false;
    if (idx === 0 && q === ".cache" && hs.length > 1) return false;
    return true;
  });
  return (
    exact.has(z) ||
    (tmp !== "" && inPath({ root: z, x: tmp })) ||
    A.some(trees, (r) => inPath({ root: r, x: z })) ||
    A.some(Str.split(/[\\/]+/)(z), (q) => Str.toLowerCase(q) === ".git") ||
    badHomeSeg
  );
};

export const isDisallowedDepPath = (x: string): boolean => sysBad({ x });

export const leanReqs = (x: string) => {
  const ts = scanLeanTokens(x).tokens;
  const out = [] as Array<string | undefined>;
  for (const [i, t] of ts.entries()) {
    if (
      t.kind === "str" ||
      !/^require$/.test(t.text) ||
      !t.lineStart ||
      t.depth !== 0
    )
      continue;
    const sc = ts[i + 2]?.kind !== "str" && ts[i + 2]?.text === "/";
    const f = i + (sc ? 4 : 2);
    if (ts[f]?.kind === "str" || ts[f]?.text !== "from") continue;
    const v = ts[f + 1];
    out.push(v?.kind === "str" ? v.text : undefined);
  }
  return out;
};

export type TomlVal =
  | undefined
  | null
  | boolean
  | number
  | string
  | bigint
  | Date
  | ReadonlyArray<TomlVal>
  | { readonly [key: string]: TomlVal };
export type TomlRec = Record<string, TomlVal>;

export const isRec = (v: unknown): v is TomlRec =>
  typeof v === "object" && v !== null && !A.isArray(v);

const parseTomlRaw = (raw: string) => Toml.parse(raw);

export const parseToml = (
  raw: string
): Result.Result<ReturnType<typeof parseTomlRaw>, string> =>
  Result.try({
    try: () => parseTomlRaw(raw),
    catch: (e) => (e instanceof Error ? e.message : String(e)),
  });

export const parseLakeToml = (
  raw: string
): {
  readonly doc?: ReturnType<typeof parseTomlRaw>;
  readonly valid: boolean;
} => {
  const full = Result.try({
    try: () => parseTomlRaw(raw),
    catch: (e) => (e instanceof Toml.TomlError ? e.line : 0),
  });
  if (Result.isSuccess(full)) return { doc: full.success, valid: true };
  if (full.failure > 1) {
    const prefix = A.join(
      Str.split(/\r?\n/)(raw).slice(0, full.failure - 1),
      "\n"
    );
    const partial = parseToml(prefix);
    if (Result.isSuccess(partial))
      return { doc: partial.success, valid: false };
  }
  return { valid: false };
};

export const LakeToml = S.Struct({
  packagesDir: S.optionalKey(S.Unknown),
  require: S.optionalKey(S.Unknown),
  backward: S.optionalKey(S.Unknown),
  leanOptions: S.optionalKey(S.Unknown),
});

export class WitnessError extends S.TaggedError<
  WitnessError,
  { readonly brand: unique symbol }
>()("WitnessError", { message: s, axiomJson: S.optionalKey(s) }) {}

export class GateHit extends S.TaggedError<
  GateHit,
  { readonly brand: unique symbol }
>()("GateHit", { side: s, mod: s, line: S.Number, token: s }) {}

export const DriftKind = S.Literals([
  "UNCOVERED_CHANGE",
  "SILENT_WEAKENING",
  "SPEC_CHANGED",
  "REFACTOR_ONLY",
  "UNMENTIONED_DELTA",
]);
export type DriftKind = typeof DriftKind.Type;

const Wit = S.Struct({ input: s, baseOutcome: s, headOutcome: s });
const Dir = S.Literals([
  "equivalent",
  "weaker",
  "stronger",
  "incomparable",
  "removed",
  "added",
  "unknown",
]);
export const ClauseVerdict = S.Struct({
  index: S.Int.check(S.isGreaterThanOrEqualTo(0)),
  direction: S.Literals(["equivalent", "weaker", "stronger", "incomparable"]),
  base: s,
  head: s,
  witness: S.optionalKey(Wit),
});
export type ClauseVerdict = typeof ClauseVerdict.Type;

export const DeclFinding = S.Struct({
  name: s,
  renamedTo: S.optionalKey(s),
  declKind: S.Literals(["def", "theorem", "inductive", "axiom"]),
  kind: DriftKind,
  direction: Dir,
  coveringTheorems: sa,
  unfoldedDeps: sa,
  detail: s,
  unmentioned: S.Boolean,
  witness: S.optionalKey(Wit),
  clauses: S.optionalKey(S.Array(ClauseVerdict)),
  reproSnippet: S.optionalKey(WitnessReproSnippet),
  origin: S.optionalKey(S.Literals(["direct", "propagated"])),
  causedBy: S.optionalKey(sa),
});
export type DeclFinding = typeof DeclFinding.Type;

export const sourceHashVersion = "proofseam:lean-source/1";
const AxiomUses = S.Array(S.Struct({ declaration: s, axiom: s }));
const approvalFields = {
  acceptedAxiomUses: S.optionalKey(AxiomUses),
  acceptedAxiomUseCount: S.optionalKey(S.Int),
};

export const WitnessReport = S.Struct({
  ...approvalFields,
  sourceHashVersion: S.optionalKey(S.Literal(sourceHashVersion)),
  verdict: DriftKind,
  blocking: S.Boolean,
  mode: S.Literals(["lake", "standalone"]),
  toolchain: s,
  baseHash: C.Sha256Digest,
  headHash: C.Sha256Digest,
  durationMs: S.Number,
  findings: S.Array(DeclFinding),
  unmentionedSymbols: sa,
  assurance: S.optionalKey(C.AssuranceManifest),
});
export type WitnessReport = typeof WitnessReport.Type;

export const TheoremHashEntry = S.Struct({
  name: s,
  baseHash: S.optionalKey(C.Sha256Digest),
  headHash: S.optionalKey(C.Sha256Digest),
  status: S.Literals(["unchanged", "changed", "removed", "added"]),
});
export type TheoremHashEntry = typeof TheoremHashEntry.Type;

export const StatementImmutabilityReport = S.Struct({
  ...approvalFields,
  immutable: S.Boolean,
  mode: S.Literals(["lake", "standalone"]),
  toolchain: s,
  durationMs: S.Number,
  checkedCount: S.Number,
  entries: S.Array(TheoremHashEntry),
  violations: S.Array(TheoremHashEntry),
});
export type StatementImmutabilityReport =
  typeof StatementImmutabilityReport.Type;

export interface DiffLeanSpecsInput {
  readonly allowAxioms?: ReadonlyArray<string> | undefined;
  readonly baseSource?: string | undefined;
  readonly headSource?: string | undefined;
  readonly basePath?: string | undefined;
  readonly headPath?: string | undefined;
  readonly projectDir?: string | undefined;
  readonly leanPaths?: ReadonlyArray<string> | undefined;
  readonly specRoots?: ReadonlyArray<string> | undefined;
  readonly prTitle?: string | undefined;
  readonly prBody?: string | undefined;
  readonly timeoutMs?: number | undefined;
}

export interface VerifyStatementImmutabilityInput extends DiffLeanSpecsInput {
  readonly theorems?: ReadonlyArray<string> | undefined;
}

const StrMap = S.Record(s, s);
export const Raw = S.Struct({
  acceptedAxiomUses: S.optionalKey(AxiomUses),
  version: s,
  findings: S.Array(DeclFinding),
  baseTheorems: StrMap,
  headTheorems: StrMap,
});

export const LakeMan = S.fromJsonString(
  S.Struct({
    packagesDir: S.optionalKey(s),
    packages: S.Struct({
      name: s,
      type: S.optionalKey(s),
      dir: S.optionalKey(s),
      copy: S.optionalKey(S.Boolean),
      subDir: s.pipe(S.NullOr, S.optionalKey),
    }).pipe(S.Array, S.optionalKey),
  })
);

export const err = (message: string) => WitnessError.make({ message });
export const lk = (x: string) =>
  ex(j(x, "lakefile.toml")) || ex(j(x, "lakefile.lean"));
export const sync = <X>(f: () => X) =>
  E.try({ try: f, catch: (e) => err(String(e)) });
export const wr = ({ f, c }: { readonly f: string; readonly c: string }) => {
  const t = `${f}.${randomBytes(4).toString("hex")}.tmp`;
  return E.acquireUseRelease(
    sync(() => {
      fs.mkdirSync(p.dirname(f), { recursive: true });
      return fs.openSync(t, "w");
    }),
    (fd) => sync(() => fs.writeSync(fd, c, undefined, "utf8")),
    (fd) => E.sync(() => fs.closeSync(fd))
  ).pipe(E.andThen(sync(() => fs.renameSync(t, f))));
};

export const lakeOf = (fp?: string) => {
  let c = fp ? p.resolve(fp) : "";
  if (c && ex(c) && fs.statSync(c).isFile()) c = p.dirname(c);
  for (; c && !lk(c); c = p.dirname(c)) if (p.dirname(c) === c) return;
  return c || undefined;
};

export const escRe = (x: string) => rpl(/[.*+?^${}()|[\]\\]/g, "\\$&")(x);

export const MAX_TIMEOUT_MS = 2_147_483_647;
export const WITNESS_MEMORY_MAX_MIB = 8192;
export const leanJobs = ({
  parallelism,
  vitest,
}: {
  readonly parallelism: number;
  readonly vitest: boolean;
}) =>
  Num.clamp(Math.floor(parallelism), { minimum: 1, maximum: vitest ? 2 : 8 });

export const leanThreadArgs: {
  (rest: ReadonlyArray<string>): (jobs: number) => Array<string>;
  (jobs: number, rest: ReadonlyArray<string>): Array<string>;
} = dual(2, (jobs: number, rest: ReadonlyArray<string>) => [
  "-j",
  String(Num.clamp(Math.floor(jobs), { minimum: 1, maximum: 8 })),
  ...rest,
]);

const MOD_RE = /^[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*$/;
export const parseImports = (raw: string): Array<string> => {
  const ts = scanLeanTokens(raw).tokens;
  const imps: Array<string> = [];
  for (let i = 0; i < ts.length; i += 1) {
    const t = ts[i];
    if (!t || t.kind === "str") break;
    if (
      t.text === "module" ||
      t.text === "prelude" ||
      t.text === "public" ||
      t.text === "meta"
    )
      continue;
    if (t.text !== "import") break;
    let m = ts[(i += 1)];
    if (m && m.kind !== "str" && m.text === "all") m = ts[(i += 1)];
    if (m && m.kind !== "str" && MOD_RE.test(m.text)) imps.push(m.text);
  }
  return imps;
};

const SCAN_SKIP = new Set([".lake", ".git", "node_modules"]);
export const scanDir = (d0: string): SMap => {
  const d = p.resolve(d0);
  const rootReal = pK(d);
  const ci = ciAt(rp(d));
  const norm = (x: string) => (ci ? Str.toLowerCase(x) : x);
  const rootPre = Str.endsWith(p.sep)(rootReal)
    ? rootReal
    : `${rootReal}${p.sep}`;
  const inRoot = (x: string) => x === rootReal || Str.startsWith(rootPre)(x);
  const sk = /(?:^|[\\/])(?:\.lake|\.git|node_modules)(?:[\\/]|$)/;
  const out = new Map<string, string>();
  const own = new Map<string, string>();
  const cands: Array<{ raw: string; disp: string }> = [];
  const ancestors = new Set<string>([rootReal]);
  const toDisp = (raw: string) => (p.sep === "\\" ? rpl(/\\/g, "/")(raw) : raw);
  const walk = (cur: string, rel: string, curReal: string) => {
    for (const ent of fs.readdirSync(cur, { withFileTypes: true })) {
      const name = ent.name;
      const raw = rel === "" ? name : j(rel, name);
      if (ent.isDirectory()) {
        if (SCAN_SKIP.has(name)) continue;
        const full = j(cur, name);
        if (lk(full)) continue;
        const nextReal = norm(j(curReal, name));
        ancestors.add(nextReal);
        walk(full, raw, nextReal);
        ancestors.delete(nextReal);
        continue;
      }
      if (ent.isSymbolicLink()) {
        if (SCAN_SKIP.has(name)) continue;
        const full = j(cur, name);
        const st = fs.statSync(full, { throwIfNoEntry: false });
        if (st === undefined) {
          if (Str.endsWith(".lean")(name)) fs.statSync(full);
          continue;
        }
        const disp = toDisp(raw);
        const targetReal = pK(full);
        if (!inRoot(targetReal))
          throw new Error(
            `Symlinked ${st.isDirectory() ? "directory" : "file"} escapes root: ${disp}`
          );
        if (st.isDirectory()) {
          if (lk(full) || ancestors.has(targetReal)) continue;
          ancestors.add(targetReal);
          walk(full, raw, targetReal);
          ancestors.delete(targetReal);
          continue;
        }
        if (!st.isFile() || !Str.endsWith(".lean")(name)) continue;
        if (!sk.test(disp)) cands.push({ raw, disp });
        continue;
      }
      if (!ent.isFile() || !Str.endsWith(".lean")(name)) continue;
      const disp = toDisp(raw);
      if (!sk.test(disp)) cands.push({ raw, disp });
    }
  };
  walk(d, "", rootReal);
  const ents = A.sort((a: { raw: string; disp: string }, b) => {
    const c = Order.String(a.disp, b.disp);
    return c !== 0 ? c : Order.String(a.raw, b.raw);
  })(cands);
  for (const { raw, disp } of ents) {
    const mod = rpl(/[/\\]/g, ".")(Str.slice(0, -5)(raw));
    if (!MOD_RE.test(mod)) continue;
    const prev = own.get(mod);
    if (prev !== undefined && prev !== disp) {
      const [a, b] = A.sort(Order.String)([prev, disp]);
      throw new Error(`Duplicate Lean module ${mod}: ${a}, ${b}`);
    }
    own.set(mod, disp);
    out.set(mod, rd(fs.realpathSync.native(j(d, raw))));
  }
  return out;
};
