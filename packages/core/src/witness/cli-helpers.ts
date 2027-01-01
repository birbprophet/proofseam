import { availableParallelism } from "node:os";
import * as p from "node:path";

import * as A from "effect/Array";
import { type CliError, Flag } from "effect/cli";
import * as E from "effect/Effect";
import * as Order from "effect/Order";
import * as S from "effect/Schema";
import * as Sem from "effect/Semaphore";
import * as Str from "effect/String";

import * as C from "../contract/index.ts";
import {
  type DeclFinding,
  type DiffLeanSpecsInput,
  escRe,
  isD,
  lakeOf,
  leanJobs,
  lk,
  MAX_TIMEOUT_MS,
  pK,
  type Raw,
  rd,
  scanDir,
  StatementImmutabilityReport,
  sync,
  type TheoremHashEntry,
  WitnessError,
  WitnessReport,
} from "./core.ts";
import { AnalysisReport } from "./dx.ts";
import { buildPlan, gateFinding, runLean } from "./plan.ts";
import {
  type Ctx,
  ensureBin,
  lakeMeta,
  memGuardOnce,
  mkEnv,
  type Rt,
} from "./runtime.ts";

export const HELP = `proofseam-witness BASE HEAD [--project DIR] [--lean-path PATH] [--spec-root PREFIX] [--allow-axiom NAME]... [--timeout MS] [--json] [--gate]
  [--pr-title TEXT] [--pr-body TEXT] or --immutability [--theorem NAME]
proofseam-witness analyze [--cwd DIR] [--lang ts|rust|auto] [--preview | --baseline init|update] [--include GLOB]... [--exclude GLOB]... [--json]
proofseam-witness explain CODE

--allow-axiom accepts new uses of one unchanged base axiom by exact full name (including literal guillemet names such as Own.«a b»). Duplicates, wildcards, and unused names are errors.
Use --base PATH and --head PATH in place of positional paths.
Exit 0 on success, 1 on error, 2 on a blocked gate or failed analysis.`;

const VALUE_FLAGS = new Set(
  Str.split(" ")(
    "--base --head --project --pr-title --pr-body --lean-path --allow-axiom --theorem --spec-root --baseline --cwd --timeout --include --exclude --lang"
  )
);
const BOOL_FLAGS = new Set(
  Str.split(" ")(
    "--json --gate --immutability --preview --baseline-init --baseline-update"
  )
);
const FREE_FLAGS = new Set(["--pr-title", "--pr-body"]);

export const fail = (message: string) => WitnessError.make({ message });
export const encW = S.encodeEffect(S.fromJsonString(WitnessReport));
export const encI = S.encodeEffect(
  S.fromJsonString(StatementImmutabilityReport)
);
export const encA = S.encodeEffect(S.fromJsonString(AnalysisReport));
export const encodeSources = S.encodeSync(S.fromJsonString(S.Json));
export const byModule = Order.mapInput(
  Order.String,
  ([name]: [string, string]) => name
);
export const hThm = (sig: string) =>
  C.sha256Digest(`proofseam:lean-thm-type/1\0${sig}`);

export const fmtI = (r: StatementImmutabilityReport) => {
  const hd = `### Proofseam Statement Immutability: \`${r.immutable ? "IMMUTABLE" : "VIOLATED"}\` (${r.immutable ? "PASS" : "BLOCK"})\nMode: \`${r.mode}\` | Toolchain: \`${r.toolchain}\` | Checked: \`${String(r.checkedCount)}\` | Elapsed: \`${String(r.durationMs)}ms\``;
  if (r.violations.length === 0)
    return `${hd}\n\nAll base theorem hashes match.`;
  const row = (v: TheoremHashEntry) =>
    `| \`${v.name}\` | \`${v.status}\` | \`${v.baseHash ?? "-"}\` | \`${v.headHash ?? "-"}\` |`;
  return `${hd}\n\n| Theorem | Status | Base Hash | Head Hash |\n| --- | --- | --- | --- |\n${A.join(A.map(r.violations, row), "\n")}`;
};

export interface CliResult {
  readonly output: string;
  readonly exitCode: number;
  readonly report?: WitnessReport | undefined;
  readonly immutReport?: StatementImmutabilityReport | undefined;
  readonly analysis?: AnalysisReport | undefined;
}

export interface WitnessRunState {
  result?: CliResult;
  helpRequested: boolean;
  versionRequested?: string;
}

export const parseTimeout = (raw?: string): number | string | undefined => {
  if (raw === undefined) return undefined;
  if (!/^[1-9]\d*$/.test(raw)) return raw;
  const n = Number(raw);
  return Number.isSafeInteger(n) && n > 0 && n <= MAX_TIMEOUT_MS ? n : raw;
};

export const normalizeArgv = (
  av: ReadonlyArray<string>
): E.Effect<ReadonlyArray<string>, WitnessError> => {
  const out: Array<string> = [];
  for (let i = 0; i < av.length; i += 1) {
    const a = av[i] ?? "";
    if (a === "--") {
      out.push(...av.slice(i));
      break;
    }
    if (
      a !== "-h" &&
      a.length > 1 &&
      Str.startsWith("-")(a) &&
      !Str.startsWith("--")(a)
    )
      return E.fail(fail(`Unknown: ${a}`));
    if (Str.startsWith("--")(a)) {
      const eq = Str.indexOf("=")(a);
      if (eq._tag === "Some") {
        const k = Str.slice(0, eq.value)(a);
        const v = Str.slice(eq.value + 1)(a);
        if (!VALUE_FLAGS.has(k) || BOOL_FLAGS.has(k))
          return E.fail(fail(`Unknown: ${a}`));
        if (
          v === "" &&
          !FREE_FLAGS.has(k) &&
          k !== "--spec-root" &&
          k !== "--allow-axiom"
        )
          return E.fail(fail(`Unknown: ${a}`));
        out.push(a);
        continue;
      }
      if (VALUE_FLAGS.has(a)) {
        const nx = av[i + 1];
        if (nx === undefined) return E.fail(fail(`Unknown: ${a}`));
        const free = FREE_FLAGS.has(a);
        if (!free && Str.startsWith("--")(nx))
          return E.fail(fail(`Unknown: ${a}`));
        if (!free && a !== "--spec-root" && a !== "--allow-axiom" && nx === "")
          return E.fail(fail(`Unknown: ${a}`));
        if (free || (Str.startsWith("-")(nx) && !Str.startsWith("--")(nx))) {
          out.push(`${a}=${nx}`);
          i += 1;
          continue;
        }
        out.push(a, nx);
        i += 1;
        continue;
      }
      if (a !== "--help" && a !== "--version" && !BOOL_FLAGS.has(a))
        return E.fail(fail(`Unknown: ${a}`));
    }
    out.push(a);
  }
  return E.succeed(out);
};

export const SHARED_FLAGS = {
  base: Flag.String("base").pipe(Flag.optional),
  head: Flag.String("head").pipe(Flag.optional),
  project: Flag.String("project").pipe(Flag.optional),
  prTitle: Flag.String("pr-title").pipe(Flag.optional),
  prBody: Flag.String("pr-body").pipe(Flag.optional),
  allowAxiom: Flag.String("allow-axiom").pipe(Flag.atLeast(0)),
  leanPath: Flag.String("lean-path").pipe(Flag.atLeast(0)),
  theorem: Flag.String("theorem").pipe(Flag.atLeast(0)),
  specRoot: Flag.String("spec-root").pipe(Flag.atLeast(0)),
  include: Flag.String("include").pipe(Flag.atLeast(0)),
  exclude: Flag.String("exclude").pipe(Flag.atLeast(0)),
  lang: Flag.String("lang").pipe(Flag.optional),
  baseline: Flag.String("baseline").pipe(Flag.optional),
  cwd: Flag.String("cwd").pipe(Flag.optional),
  timeout: Flag.String("timeout").pipe(Flag.optional),
  json: Flag.Boolean("json").pipe(Flag.withDefault(false)),
  gate: Flag.Boolean("gate").pipe(Flag.withDefault(false)),
  immutability: Flag.Boolean("immutability").pipe(Flag.withDefault(false)),
  preview: Flag.Boolean("preview").pipe(Flag.withDefault(false)),
  baselineInit: Flag.Boolean("baseline-init").pipe(Flag.withDefault(false)),
  baselineUpdate: Flag.Boolean("baseline-update").pipe(Flag.withDefault(false)),
} as const;

export const cliErrorText = (e: CliError.CliError): string => {
  if (e._tag === "ShowHelp" && e.errors.length > 0)
    return e.errors[0]?.message ?? e.message;
  return e.message;
};

interface LoadedWitnessSources {
  readonly bM: Map<string, string>;
  readonly hM: Map<string, string>;
  readonly multi: boolean;
  readonly pM: Map<string, string>;
  readonly lr: string | undefined;
}

export const witnessCliOps = {
  mentioned: (pr: string, f: DeclFinding) => {
    const has = (x: string) => {
      const q = escRe(Str.toLowerCase(x));
      return q !== "" && new RegExp(`(?<!\\w)${q}(?!\\w)`).test(pr);
    };
    const sp = Str.split(/_|(?<=[a-z])(?=[A-Z])/);
    for (const full of [f.name, f.renamedTo ?? "", ...f.unfoldedDeps]) {
      const lv = Str.split(".")(full).at(-1) ?? "";
      const ws = A.filter(sp(lv), (w) => w.length > 2);
      const hit = has(full) || (lv.length > 1 && has(lv));
      if (hit || (ws.length > 0 && A.every(ws, has))) return true;
    }
    const w = f.witness;
    return Boolean(
      w?.input === "()" && has(w.baseOutcome) && has(w.headOutcome)
    );
  },
  toJ: <X>(f: (x: X) => E.Effect<string, S.SchemaError>, r: X) =>
    f(r).pipe(E.mapError((e) => fail(String(e)))),
  loadSources: (i: DiffLeanSpecsInput): LoadedWitnessSources | null => {
    const [bp, hp] = [i.basePath, i.headPath];
    const fb = lakeOf(i.headPath) ?? lakeOf(i.basePath);
    const root = i.projectDir ? p.resolve(i.projectDir) : fb;
    const lr = root !== undefined && lk(root) ? root : undefined;
    if (!i.baseSource && !i.headSource && isD(bp) && isD(hp)) {
      const bM = scanDir(bp);
      const hM = scanDir(hp);
      if (lr && pK(lr) !== pK(bp) && pK(lr) !== pK(hp)) scanDir(lr);
      return { bM, hM, multi: true, pM: new Map<string, string>(), lr };
    }
    const bS = i.baseSource ?? (bp ? rd(bp) : null);
    const hS = i.headSource ?? (hp ? rd(hp) : null);
    const mk = (x: string) => new Map([["_PSMod", x]]);
    return bS === null || hS === null
      ? null
      : {
          bM: mk(bS),
          hM: mk(hS),
          multi: false,
          pM: lr ? scanDir(lr) : new Map<string, string>(),
          lr,
        };
  },
  executePlan: (
    i: DiffLeanSpecsInput,
    ld: LoadedWitnessSources,
    hOnly: boolean
  ) =>
    E.gen(function* () {
      const pl = yield* sync(() =>
        buildPlan({
          b: ld.bM,
          h: ld.hM,
          p: ld.pM,
          e: hOnly,
          roots: i.specRoots,
        })
      );
      const lr = ld.lr;
      const rt0 = yield* sync(() => mkEnv({ src: process.env, root: lr }));
      const res: typeof Raw.Type = yield* E.gen(function* () {
        const jobs = leanJobs({
          parallelism: availableParallelism(),
          vitest: rt0.vitest,
        });
        const [sem, mem] = [yield* Sem.make(jobs), yield* memGuardOnce];
        const rt: Rt = { ...rt0, sem, jobs, mem };
        const li = yield* sync(() =>
          lakeMeta({ lr, extra: i.leanPaths, tmp: rt.tmp })
        );
        const drv = yield* ensureBin(rt);
        const ctx: Ctx = [rt, drv, lr, i.timeoutMs, li];
        return yield* runLean({
          c: ctx,
          pl,
          o: hOnly,
          sr: i.specRoots,
          allowAxioms: i.allowAxioms,
        });
      }).pipe(
        E.catchTag("GateHit", (g) =>
          E.succeed({
            version: "",
            findings: [gateFinding(g)],
            baseTheorems: {},
            headTheorems: {},
          })
        )
      );
      return { res, lr, rt0 };
    }),
};
