import { existsSync, readdirSync, statSync } from "node:fs";
import { join } from "node:path";

import * as A from "effect/Array";
import * as Clock from "effect/Clock";
import * as Effect from "effect/Effect";
import * as Option from "effect/Option";
import * as Order from "effect/Order";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import * as C from "../contract/index.ts";
import { RUST_LEAN_TOOLCHAIN } from "./rust-guard.ts";
import {
  renderAeneasLeanType,
  renderLeanPreconditionProp,
  type RustFunctionSignature,
} from "./rust-ir.ts";
import { runProcAsync } from "./rust-toolchain.ts";

const encJSync = S.encodeUnknownSync(S.fromJsonString(S.Unknown));
export const encJ = (v: unknown): string => encJSync(v);
export const byS = <K extends string>(k: K) =>
  Order.mapInput(Order.String, (x: Readonly<Record<K, string>>) => x[k]);
export const modToFile = (name: string) =>
  `${A.join(Str.split(".")(name), "/")}.lean`;
export const sha = (v: unknown) => C.sha256Digest(encJ(v));

export const DEFAULT_MAX_REPLAY_MS = 90_000;

export const LeancheckerReplayModuleReport = S.Struct({
  moduleName: C.WellFormedString,
  fresh: S.Boolean,
  passed: S.Boolean,
  durationMs: S.Int,
  timedOut: S.Boolean,
});
export type LeancheckerReplayModuleReport =
  typeof LeancheckerReplayModuleReport.Type;

export const LeancheckerReplayReport = S.Struct({
  fresh: S.Boolean,
  boundMs: S.Int,
  totalDurationMs: S.Int,
  bounded: S.Boolean,
  modules: S.Array(LeancheckerReplayModuleReport),
});
export type LeancheckerReplayReport = typeof LeancheckerReplayReport.Type;

export const buildLeancheckerReplayArgs = (i: {
  readonly moduleName: string;
  readonly fresh: boolean;
}): ReadonlyArray<string> =>
  i.fresh ? ["--fresh", i.moduleName] : [i.moduleName];

export const summarizeReplayReport = (i: {
  readonly fresh: boolean;
  readonly boundMs: number;
  readonly modules: ReadonlyArray<LeancheckerReplayModuleReport>;
}): LeancheckerReplayReport => {
  const totalDurationMs = A.reduce(
    i.modules,
    0,
    (sum, m) => sum + m.durationMs
  );
  const bounded = A.every(
    i.modules,
    (m) => !m.timedOut && m.durationMs <= i.boundMs
  );
  return Object.freeze({
    fresh: i.fresh,
    boundMs: i.boundMs,
    totalDurationMs,
    bounded,
    modules: Object.freeze([...i.modules]),
  });
};

const harnessDep = (crateName: string, crateDir: string) => {
  const crateNorm = Str.replace(/-/g, "_")(crateName);
  const pkg = crateName === crateNorm ? "" : `package = ${encJ(crateName)}, `;
  return `${crateNorm} = { ${pkg}path = ${encJ(crateDir)} }\n`;
};

export const vecHarnessCargoToml = (i: {
  readonly crateName: string;
  readonly crateDir: string;
  readonly ownerCrates?:
    | ReadonlyArray<{ readonly crateName: string; readonly crateDir: string }>
    | undefined;
}) =>
  `[workspace]\n[package]\nname = "vec_harness"\nversion = "0.1.0"\nedition = "2024"\n[dependencies]\n${harnessDep(i.crateName, i.crateDir)}${A.join(
    A.map(i.ownerCrates ?? [], (o) => harnessDep(o.crateName, o.crateDir)),
    ""
  )}`;

export const vecHarnessCall = (i: {
  readonly rustPath: string;
  readonly renderedArgs: ReadonlyArray<string>;
  readonly returnType: string;
}) =>
  `    let actual: ${i.returnType} = ${i.rustPath}(${A.join(i.renderedArgs, ", ")});`;

const normEDef = (
  fn: string
) => `partial def ${fn} : _root_.Lean.Expr → _root_.String
  | .bvar i => s!"B{i}" | .sort u => s!"S({u})" | .const n ls => s!"C({n},{ls})"
  | .app f a => s!"A({${fn} f},{${fn} a})" | .lam _ t b _ => s!"L({${fn} t},{${fn} b})"
  | .forallE _ t b _ => s!"F({${fn} t},{${fn} b})" | .letE _ t v b _ => s!"E({${fn} t},{${fn} v},{${fn} b})"
  | .lit (.natVal n) => s!"N{n}" | .lit (.strVal s) => s!"Q{_root_.ByteArray.toList (_root_.String.toUTF8 s)}"
  | .mdata _ e => ${fn} e | .proj n i e => s!"P({n},{i},{${fn} e})" | _ => "?"`;

export const renderCrateAuditScript = (i: {
  readonly nonce: string;
  readonly aeneasModuleName: string;
  readonly generatedModules: ReadonlyArray<string>;
  readonly crateNorm: string;
  readonly proofModuleName: string;
  readonly theoremName: string;
  readonly allowedAxioms: ReadonlyArray<string>;
}) => {
  const fn = `psN${i.nonce}`;
  const ax = A.join(
    A.map(i.allowedAxioms, (a) => `\`${a}`),
    ", "
  );
  const gen = A.join(
    A.map(i.generatedModules, (m) => `\`${m}`),
    ", "
  );
  return `import Lean.CoreM\nimport Lean.Meta.Basic\nimport Lean.Util.CollectAxioms\n${normEDef(fn)}\ndef psRun${i.nonce} : _root_.IO _root_.Unit := do\n  if _root_.List.isEmpty (← _root_.Lean.searchPathRef.get) then\n    _root_.Lean.initSearchPath (← _root_.Lean.findSysroot)\n  let env ← _root_.Lean.importModules #[{ module := \`${i.aeneasModuleName} }, { module := \`${i.proofModuleName} }] {}\n  let ctx : _root_.Lean.Core.Context := { fileName := "AuditRun.lean", fileMap := _root_.Lean.FileMap.ofString "" }\n  let st : _root_.Lean.Core.State := { env := env }\n  let ((), _) ← _root_.Lean.Core.CoreM.toIO (do\n    let some proofIdx := _root_.Lean.Environment.getModuleIdx? env \`${i.proofModuleName} | _root_.Lean.throwError "missing module ${i.proofModuleName}"\n    let modName := if h : proofIdx.toNat < env.header.modules.size then env.header.modules[proofIdx].module else _root_.Lean.Name.anonymous\n    if modName != \`${i.proofModuleName} then _root_.Lean.throwError "proof module mismatch"\n    let some _ := _root_.Lean.Environment.getModuleIdx? env \`${i.aeneasModuleName} | _root_.Lean.throwError "missing module ${i.aeneasModuleName}"\n    let aeneasIdxs := _root_.List.filterMap (fun m => _root_.Lean.Environment.getModuleIdx? env m) [${gen}]\n    let nm := \`${i.theoremName}\n    if _root_.Lean.Environment.getModuleIdxFor? env nm != _root_.Option.some proofIdx then _root_.Lean.throwError s!"theorem not defined in ${i.proofModuleName}: {nm}"\n    match _root_.Lean.Environment.find? env nm with\n    | some (.thmInfo ti) =>\n      if !(_root_.List.isEmpty ti.levelParams) then _root_.Lean.throwError s!"universe polymorphic theorem {nm}"\n      let allowed : _root_.List _root_.Lean.Name := [${ax}]\n      let axs ← _root_.Lean.collectAxioms nm\n      for ax in axs do\n        if !(_root_.List.contains allowed ax) then _root_.Lean.throwError s!"unexpected axiom {ax}"\n      for c in _root_.Lean.Expr.getUsedConstants ti.type do\n        let cMod := _root_.Lean.Environment.getModuleIdxFor? env c\n        if cMod == _root_.Option.none || cMod == _root_.Option.some proofIdx then _root_.Lean.throwError s!"theorem type references proof-module constant {c}"\n        if _root_.Lean.Name.getRoot c == \`${i.crateNorm} && !(_root_.List.any aeneasIdxs (fun ai => cMod == _root_.Option.some ai)) then _root_.Lean.throwError s!"crate constant not defined in Aeneas-extracted module: {c}"\n      let pp ← _root_.Lean.Meta.MetaM.run' do return _root_.Std.Format.pretty (← _root_.Lean.Meta.ppExpr ti.type)\n      let norm := ${fn} ti.type\n      _root_.IO.println s!"THM:${i.nonce}:{nm}"\n      _root_.IO.println s!"AX:${i.nonce}:{_root_.String.intercalate "," (_root_.Array.toList (_root_.Array.map _root_.ToString.toString axs))}"\n      _root_.IO.println s!"PP:${i.nonce}:{_root_.String.replace pp "\\n" " "}"\n      _root_.IO.println s!"NORM:${i.nonce}:{norm}"\n      _root_.IO.println "DONE:${i.nonce}"\n    | _ => _root_.Lean.throwError s!"missing theorem {nm}"\n  ) ctx st\n#eval psRun${i.nonce}\n`;
};

export const expectedStatement = (i: {
  readonly sig: RustFunctionSignature;
  readonly extracted: string;
}): string => {
  const { sig, extracted } = i;
  const args = A.join(
    A.map(sig.params, (p) => p.name),
    " "
  );
  const applied = (nm: string) =>
    args === "" ? `_root_.${nm}` : `_root_.${nm} ${args}`;
  const eq = `${applied(extracted)} = _root_.Aeneas.Std.Result.ok (${applied(sig.leanName)} : ${renderAeneasLeanType(sig.returnType)})`;
  const pres = sig.preconditions ?? [];
  const body =
    pres.length === 0
      ? eq
      : `(${A.join(
          A.map(pres, (p) => renderLeanPreconditionProp(p)),
          " ∧ "
        )}) → ${eq}`;
  const binders = A.join(
    A.map(sig.params, (p) => `(${p.name} : ${renderAeneasLeanType(p.type)})`),
    " "
  );
  return binders === "" ? body : `∀ ${binders}, ${body}`;
};

export const expectedScript = (i: {
  readonly nonce: string;
  readonly imports: ReadonlyArray<string>;
  readonly statements: ReadonlyArray<string>;
}): string => {
  const fn = `psN${i.nonce}`;
  const imp = A.join(
    A.map(i.imports, (m) => `import ${m}`),
    "\n"
  );
  const defs = A.join(
    A.map(
      i.statements,
      (s, idx) => `def psExp${i.nonce}x${String(idx)} : Prop := ${s}`
    ),
    "\n"
  );
  const items = A.join(
    A.map(
      i.statements,
      (_, idx) => `("${String(idx)}", \`psExp${i.nonce}x${String(idx)})`
    ),
    ", "
  );
  return `import Lean.CoreM\n${imp}\n${defs}\n${normEDef(fn)}\ndef psRunExp${i.nonce} : _root_.Lean.Core.CoreM _root_.Unit := do\n  let env ← _root_.Lean.MonadEnv.getEnv\n  for (nm, expNm) in ([${items}] : _root_.List (_root_.String × _root_.Lean.Name)) do\n    match _root_.Lean.Environment.find? env expNm with\n    | some (.defnInfo expDi) =>\n      _root_.IO.println s!"EXP:${i.nonce}:{nm}:{${fn} expDi.value}"\n    | _ => _root_.Lean.throwError s!"missing expected definition {nm}"\n  _root_.IO.println "EXP_DONE:${i.nonce}"\n#eval psRunExp${i.nonce}\n`;
};

export const parseExpNorms = (i: {
  readonly lines: ReadonlyArray<string>;
  readonly nonce: string;
  readonly count: number;
}): Map<string, string> | undefined => {
  const { lines, nonce, count } = i;
  const prefix = `EXP:${nonce}:`;
  const allowed = new Set(A.makeBy(count + 1, (idx) => String(idx)));
  const out = new Map<string, string>();
  for (const line of lines) {
    if (!Str.startsWith(prefix)(line)) continue;
    const rest = Str.slice(prefix.length)(line);
    const sepIdx = Option.getOrElse(Str.indexOf(":")(rest), () => -1);
    if (sepIdx <= 0) return undefined;
    const key = Str.slice(0, sepIdx)(rest);
    if (!allowed.has(key) || out.has(key)) return undefined;
    out.set(key, Str.slice(sepIdx + 1)(rest));
  }
  return out.size === allowed.size ? out : undefined;
};

export const leadingLeanImports = (src: string): Array<string> => {
  const out: Array<string> = [];
  for (const line of Str.split("\n")(src)) {
    const trimmed = Str.trim(line);
    if (trimmed === "" || Str.startsWith("--")(trimmed)) continue;
    const hit =
      /^import\s+([A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*)$/u.exec(
        trimmed
      );
    if (hit === null) break;
    out.push(hit[1] ?? "");
  }
  return out;
};

export const topoLeanModuleOrder = (i: {
  readonly names: ReadonlyArray<string>;
  readonly deps: ReadonlyMap<string, ReadonlyArray<string>>;
}): {
  readonly order: ReadonlyArray<string>;
  readonly cycle: ReadonlyArray<string>;
} => {
  const nameSet = new Set(i.names);
  const indeg = new Map<string, number>();
  const dependents = new Map<string, Array<string>>();
  for (const n of i.names) {
    indeg.set(n, 0);
    dependents.set(n, []);
  }
  for (const n of i.names) {
    const ds = A.dedupe(A.filter(i.deps.get(n) ?? [], (d) => nameSet.has(d)));
    indeg.set(n, ds.length);
    for (const d of ds) dependents.get(d)?.push(n);
  }
  const ready = A.sort(
    A.filter(i.names, (n) => (indeg.get(n) ?? 0) === 0),
    Order.String
  );
  const order: Array<string> = [];
  while (ready.length > 0) {
    const n = ready.shift() ?? "";
    order.push(n);
    for (const dep of dependents.get(n) ?? []) {
      const next = (indeg.get(dep) ?? 1) - 1;
      indeg.set(dep, next);
      if (next === 0) {
        ready.push(dep);
        ready.sort(Order.String);
      }
    }
  }
  const cycle = A.sort(
    A.filter(i.names, (n) => (indeg.get(n) ?? 0) > 0),
    Order.String
  );
  return { order, cycle };
};

export const fileToMod = (rel: string): string =>
  A.join(Str.split("/")(Str.replace(/\.lean$/u, "")(rel)), ".");

export const listLeanFiles = (dir: string): Array<string> => {
  const out: Array<string> = [];
  const walk = (d: string): void => {
    if (!existsSync(d)) return;
    for (const e of A.sort(readdirSync(d), Order.String)) {
      const p = join(d, e);
      const st = statSync(p);
      if (st.isDirectory()) walk(p);
      else if (Str.endsWith(".lean")(e)) out.push(p);
    }
  };
  walk(dir);
  return A.sort(out, Order.String);
};

export interface ProcResult {
  readonly code: number;
  readonly stdout: string;
  readonly stderr: string;
  readonly timedOut?: boolean | undefined;
}

export interface ReplayRunResult {
  readonly chk: ProcResult;
  readonly report: LeancheckerReplayModuleReport;
}

export const runProcSafe = (i: {
  readonly cmd: string;
  readonly args: ReadonlyArray<string>;
  readonly cwd: string;
  readonly env?: Record<string, string>;
  readonly timeoutMs?: number;
}): Effect.Effect<ProcResult> =>
  runProcAsync(i).pipe(
    Effect.catch((err) =>
      Effect.succeed({
        code: 1,
        stdout: "",
        stderr: err.message,
        timedOut: Str.includes("timed out")(Str.toLowerCase(err.message)),
      })
    )
  );

export const topoWaves = (i: {
  readonly order: ReadonlyArray<string>;
  readonly deps: ReadonlyMap<string, ReadonlyArray<string>>;
}): Array<Array<string>> => {
  const set = new Set(i.order);
  const level = new Map<string, number>();
  const waves: Array<Array<string>> = [];
  for (const name of i.order) {
    let lv = 0;
    for (const dep of i.deps.get(name) ?? []) {
      if (set.has(dep)) lv = Math.max(lv, (level.get(dep) ?? 0) + 1);
    }
    level.set(name, lv);
    while (waves.length <= lv) waves.push([]);
    waves[lv]?.push(name);
  }
  return waves;
};

export const runLeanAsync = (i: {
  readonly lean: string;
  readonly args: ReadonlyArray<string>;
  readonly cwd: string;
  readonly leanPath: string;
  readonly timeoutMs?: number;
}): Effect.Effect<ProcResult> =>
  runProcSafe({
    cmd: i.lean,
    args: i.args,
    cwd: i.cwd,
    env: { ELAN_TOOLCHAIN: RUST_LEAN_TOOLCHAIN, LEAN_PATH: i.leanPath },
    ...(i.timeoutMs === undefined ? {} : { timeoutMs: i.timeoutMs }),
  });

export const runReplayAsync = (i: {
  readonly checker: string;
  readonly moduleName: string;
  readonly fresh: boolean;
  readonly boundMs: number;
  readonly cwd: string;
  readonly leanPath: string;
}): Effect.Effect<ReplayRunResult> =>
  Effect.gen(function* () {
    const startMs = yield* Clock.currentTimeMillis;
    const chk = yield* runLeanAsync({
      lean: i.checker,
      args: buildLeancheckerReplayArgs({
        moduleName: i.moduleName,
        fresh: i.fresh,
      }),
      cwd: i.cwd,
      leanPath: i.leanPath,
      timeoutMs: i.boundMs,
    });
    const endMs = yield* Clock.currentTimeMillis;
    const durationMs = Math.max(0, Math.round(endMs - startMs));
    const timedOut = chk.timedOut === true || durationMs > i.boundMs;
    return {
      chk,
      report: {
        moduleName: i.moduleName,
        fresh: i.fresh,
        passed: chk.code === 0 && !timedOut,
        durationMs,
        timedOut,
      },
    };
  });

export const compileLeanAsync = (i: {
  readonly lean: string;
  readonly src: string;
  readonly outOlean: string;
  readonly cwd: string;
  readonly leanPath: string;
}): Effect.Effect<ProcResult> =>
  runLeanAsync({
    lean: i.lean,
    args: [
      "-DwarningAsError=true",
      "-DautoImplicit=false",
      "-R",
      i.cwd,
      "-o",
      i.outOlean,
      i.src,
    ],
    cwd: i.cwd,
    leanPath: i.leanPath,
  });
