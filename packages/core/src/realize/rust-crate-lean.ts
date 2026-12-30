import { existsSync, readdirSync, statSync } from "node:fs";
import { join } from "node:path";

import * as A from "effect/Array";
import * as Clock from "effect/Clock";
import * as Effect from "effect/Effect";
import * as Order from "effect/Order";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { bunGlobFiles } from "../bun-runtime.ts";
import * as C from "../contract/index.ts";
import { type ProcResult, runProcSafe } from "./proc.ts";
import { RUST_LEAN_TOOLCHAIN } from "./rust-guard.ts";
import {
  renderAeneasLeanType,
  renderLeanPreconditionProp,
  type RustFunctionSignature,
} from "./rust-ir.ts";

const encJSync = S.encodeUnknownSync(S.fromJsonString(S.Unknown));
export const encJ = (v: unknown): string => encJSync(v);
export const modToFile = (name: string) =>
  `${A.join(Str.split(".")(name), "/")}.lean`;
export const fileToMod = (rel: string): string =>
  A.join(Str.split("/")(Str.replace(/\.lean$/u, "")(rel)), ".");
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
  i.fresh ? ["-v", "--fresh", i.moduleName] : ["-v", i.moduleName];

export const summarizeReplayReport = (i: {
  readonly fresh: boolean;
  readonly boundMs: number;
  readonly modules: ReadonlyArray<LeancheckerReplayModuleReport>;
}): LeancheckerReplayReport =>
  Object.freeze({
    fresh: i.fresh,
    boundMs: i.boundMs,
    totalDurationMs: A.reduce(i.modules, 0, (sum, m) => sum + m.durationMs),
    bounded: A.every(
      i.modules,
      (m) => !m.timedOut && m.durationMs <= i.boundMs
    ),
    modules: Object.freeze([...i.modules]),
  });

const harnessDep = (crateName: string, crateDir: string) => {
  const crateNorm = Str.replace(/-/g, "_")(crateName);
  return `${crateNorm} = { ${crateName === crateNorm ? "" : `package = ${encJ(crateName)}, `}path = ${encJ(crateDir)} }\n`;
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

export const STRICT_LEAN_FLAGS = [
  "-DwarningAsError=true",
  "-DautoImplicit=false",
] as const;

const FORBIDDEN_CRATE_AXIOMS = new Set([
  "Lean.ofReduceBool",
  "Lean.ofReduceNat",
  "Lean.trustCompiler",
]);
const NATIVE_CRATE_AXIOM_RE = /(?:^|\.)_native(?:\.|$)/u;
const LEAN_AXIOM_NAME_RE =
  /^[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*$/u;

export const isForbiddenCrateAxiom = (name: string): boolean =>
  FORBIDDEN_CRATE_AXIOMS.has(name) ||
  NATIVE_CRATE_AXIOM_RE.test(name) ||
  /(?:^|\.)sorryAx$/u.test(name);

export const parseCrateAuditOutput = (i: {
  readonly nonce: string;
  readonly theoremName: string;
  readonly allowedAxioms: ReadonlyArray<string>;
  readonly result: ProcResult;
}):
  | { readonly _tag: "Ok"; readonly norm: string }
  | { readonly _tag: "Err"; readonly reason: string } => {
  const err = (reason: string) => ({ _tag: "Err" as const, reason });
  const r = i.result;
  if (r.timedOut === true) return err("Kernel audit timed out");
  if (r.code !== 0)
    return err(`Kernel audit failed: ${Str.trim(`${r.stderr}\n${r.stdout}`)}`);
  if (Str.includes("\0")(r.stdout) || Str.includes("\0")(r.stderr))
    return err("Kernel audit output contained NUL byte");
  if (Str.trim(r.stderr) !== "")
    return err(`Kernel audit emitted stderr output: ${Str.trim(r.stderr)}`);
  const normOut = Str.replace(/\r\n/gu, "\n")(r.stdout);
  if (!Str.endsWith("\n")(normOut))
    return err("Kernel audit output is truncated");
  const lines = Str.split("\n")(Str.slice(0, -1)(normOut));
  const warning = A.findFirst(
    lines,
    (line) =>
      !Str.startsWith(`PP:${i.nonce}:`)(line) &&
      !Str.startsWith(`NORM:${i.nonce}:`)(line) &&
      /warning:/iu.test(line)
  );
  if (warning._tag === "Some")
    return err(`Kernel audit emitted a warning: ${warning.value}`);
  if (lines.length !== 5)
    return err(
      `Kernel audit protocol mismatch: expected 5 lines, got ${String(lines.length)}`
    );
  const { nonce } = i;
  const prefixes = [
    `THM:${nonce}:`,
    `AX:${nonce}:`,
    `PP:${nonce}:`,
    `NORM:${nonce}:`,
    `DONE:${nonce}`,
  ] as const;
  for (let idx = 0; idx < 4; idx += 1) {
    const prefix = prefixes[idx];
    if (prefix === undefined || !Str.startsWith(prefix)(lines[idx] ?? ""))
      return err(
        `Kernel audit missing, repeated, or out-of-order row at line ${String(idx + 1)}`
      );
  }
  if (lines[4] !== prefixes[4])
    return err("Kernel audit missing, repeated, or invalid DONE marker");
  const thm = Str.slice(prefixes[0].length)(lines[0]);
  if (thm !== i.theoremName)
    return err(
      `Kernel audit theorem mismatch: expected ${i.theoremName}, got ${thm}`
    );
  const rawAx = Str.slice(prefixes[1].length)(lines[1] ?? "");
  const allowed = new Set(i.allowedAxioms);
  const seen = new Set<string>();
  if (rawAx !== "") {
    for (const ax of Str.split(",")(rawAx)) {
      if (!LEAN_AXIOM_NAME_RE.test(ax))
        return err(`Kernel audit reported unreadable axiom name: ${ax}`);
      if (seen.has(ax))
        return err(`Kernel audit reported duplicate axiom: ${ax}`);
      if (isForbiddenCrateAxiom(ax))
        return err(`Kernel audit reported forbidden axiom: ${ax}`);
      if (!allowed.has(ax))
        return err(`Kernel audit reported unexpected axiom: ${ax}`);
      seen.add(ax);
    }
  }
  const pp = Str.slice(prefixes[2].length)(lines[2] ?? "");
  const norm = Str.slice(prefixes[3].length)(lines[3] ?? "");
  if (Str.trim(pp) === "") return err("Kernel audit reported empty type");
  if (norm === "" || Str.includes("?")(norm))
    return err("Kernel audit reported invalid normalized statement");
  return { _tag: "Ok", norm };
};

export const renderCrateAuditScript = (i: {
  readonly nonce: string;
  readonly aeneasModuleName: string;
  readonly generatedModules: ReadonlyArray<string>;
  readonly crateNorm: string;
  readonly proofModuleName: string;
  readonly theoremName: string;
  readonly allowedAxioms: ReadonlyArray<string>;
}) => {
  const [fn, ax, gen] = [
    `psN${i.nonce}`,
    A.join(
      A.map(i.allowedAxioms, (a) => `\`${a}`),
      ", "
    ),
    A.join(
      A.map(i.generatedModules, (m) => `\`${m}`),
      ", "
    ),
  ];
  return `import Lean.CoreM\nimport Lean.Meta.Basic\nimport Lean.Util.CollectAxioms\n${normEDef(fn)}\ndef psRun${i.nonce} : _root_.IO _root_.Unit := do\n  if _root_.List.isEmpty (← _root_.Lean.searchPathRef.get) then\n    _root_.Lean.initSearchPath (← _root_.Lean.findSysroot)\n  let env ← _root_.Lean.importModules #[{ module := \`${i.aeneasModuleName} }, { module := \`${i.proofModuleName} }] {}\n  let ctx : _root_.Lean.Core.Context := { fileName := "AuditRun.lean", fileMap := _root_.Lean.FileMap.ofString "" }\n  let st : _root_.Lean.Core.State := { env := env }\n  let ((), _) ← _root_.Lean.Core.CoreM.toIO (do\n    let some proofIdx := _root_.Lean.Environment.getModuleIdx? env \`${i.proofModuleName} | _root_.Lean.throwError "missing module ${i.proofModuleName}"\n    let modName := if h : proofIdx.toNat < env.header.modules.size then env.header.modules[proofIdx].module else _root_.Lean.Name.anonymous\n    if modName != \`${i.proofModuleName} then _root_.Lean.throwError "proof module mismatch"\n    let some _ := _root_.Lean.Environment.getModuleIdx? env \`${i.aeneasModuleName} | _root_.Lean.throwError "missing module ${i.aeneasModuleName}"\n    let aeneasIdxs := _root_.List.filterMap (fun m => _root_.Lean.Environment.getModuleIdx? env m) [${gen}]\n    let nm := \`${i.theoremName}\n    if _root_.Lean.Environment.getModuleIdxFor? env nm != _root_.Option.some proofIdx then _root_.Lean.throwError s!"theorem not defined in ${i.proofModuleName}: {nm}"\n    match _root_.Lean.Environment.find? env nm with\n    | some (.thmInfo ti) =>\n      if !(_root_.List.isEmpty ti.levelParams) then _root_.Lean.throwError s!"universe polymorphic theorem {nm}"\n      let allowed : _root_.List _root_.Lean.Name := [${ax}]\n      let axs ← _root_.Lean.collectAxioms nm\n      for ax in axs do\n        let s := _root_.ToString.toString ax\n        if (ax matches .str _ "sorryAx") || s == "Lean.ofReduceBool" || s == "Lean.ofReduceNat" || s == "Lean.trustCompiler" || (s.splitOn ".").contains "_native" then _root_.Lean.throwError s!"forbidden axiom {ax}"\n        if !(_root_.List.contains allowed ax) then _root_.Lean.throwError s!"unexpected axiom {ax}"\n      for c in _root_.Lean.Expr.getUsedConstants ti.type do\n        let cMod := _root_.Lean.Environment.getModuleIdxFor? env c\n        if cMod == _root_.Option.none || cMod == _root_.Option.some proofIdx then _root_.Lean.throwError s!"theorem type references proof-module constant {c}"\n        if _root_.Lean.Name.getRoot c == \`${i.crateNorm} && !(_root_.List.any aeneasIdxs (fun ai => cMod == _root_.Option.some ai)) then _root_.Lean.throwError s!"crate constant not defined in Aeneas-extracted module: {c}"\n      let pp ← _root_.Lean.Meta.MetaM.run' do return _root_.Std.Format.pretty (← _root_.Lean.Meta.ppExpr ti.type)\n      let norm := ${fn} ti.type\n      _root_.IO.println s!"THM:${i.nonce}:{nm}"\n      _root_.IO.println s!"AX:${i.nonce}:{_root_.String.intercalate "," (_root_.Array.toList (_root_.Array.map _root_.ToString.toString axs))}"\n      _root_.IO.println s!"PP:${i.nonce}:{_root_.String.replace pp "\\n" " "}"\n      _root_.IO.println s!"NORM:${i.nonce}:{norm}"\n      _root_.IO.println "DONE:${i.nonce}"\n    | _ => _root_.Lean.throwError s!"missing theorem {nm}"\n  ) ctx st\n#eval psRun${i.nonce}\n`;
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
  const app = (nm: string) =>
    args === "" ? `_root_.${nm}` : `_root_.${nm} ${args}`;
  const eq = `${app(extracted)} = _root_.Aeneas.Std.Result.ok (${app(sig.leanName)} : ${renderAeneasLeanType(sig.returnType)})`;
  const pres = sig.preconditions ?? [];
  const body =
    pres.length === 0
      ? eq
      : `(${A.join(A.map(pres, renderLeanPreconditionProp), " ∧ ")}) → ${eq}`;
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
}) => {
  const fn = `psN${i.nonce}`;
  const imp = A.join(
    A.map(i.imports, (m) => `import ${m}`),
    "\n"
  );
  const defs = A.join(
    A.map(
      i.statements,
      (s, idx) =>
        `theorem psExp${i.nonce}x${String(idx)} (h : ${s}) : ${s} := h`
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
  return `import Lean.CoreM\n${imp}\n${defs}\n${normEDef(fn)}\ndef psRunExp${i.nonce} : _root_.Lean.Core.CoreM _root_.Unit := do\n  let env ← _root_.Lean.MonadEnv.getEnv\n  for (nm, expNm) in ([${items}] : _root_.List (_root_.String × _root_.Lean.Name)) do\n    match _root_.Lean.Environment.find? env expNm with\n    | some (.thmInfo expTi) =>\n      _root_.IO.println s!"EXP:${i.nonce}:{nm}:{${fn} (_root_.Lean.Expr.bindingDomain! expTi.type)}"\n    | _ => _root_.Lean.throwError s!"missing expected definition {nm}"\n  _root_.IO.println "EXP_DONE:${i.nonce}"\n#eval psRunExp${i.nonce}\n`;
};

export interface KernelVector {
  readonly leanName: string;
  readonly renderedArgs: ReadonlyArray<string>;
  readonly renderedExpected: string;
  readonly returnType: string;
}

export const KERNEL_VECTOR_MODULE = "KernelVectorRun";

const kernelVectorStatement = (v: KernelVector): string =>
  `(${A.join([`_root_.${v.leanName}`, ...v.renderedArgs], " ")} : ${v.returnType}) = (${v.renderedExpected} : ${v.returnType})`;

export const kernelVectorModule = (i: {
  readonly imports: ReadonlyArray<string>;
  readonly vectors: ReadonlyArray<KernelVector>;
}): string =>
  `${A.join(
    [
      ...A.map(i.imports, (m) => `import ${m}`),
      ...A.map(
        i.vectors,
        (v, idx) =>
          `theorem psVec${String(idx)} : ${kernelVectorStatement(v)} := _root_.rfl`
      ),
    ],
    "\n"
  )}\n`;

export const kernelVectorAuditScript = (i: {
  readonly nonce: string;
  readonly imports: ReadonlyArray<string>;
  readonly vectors: ReadonlyArray<KernelVector>;
  readonly allowedAxioms: ReadonlyArray<string>;
}): string => {
  const { nonce } = i;
  const count = String(i.vectors.length);
  const names = (xs: ReadonlyArray<string>) =>
    A.join(
      A.map(xs, (x) => `\`${x}`),
      ", "
    );
  const rows = A.join(
    A.map(
      i.vectors,
      (_, k) =>
        `(\`psVec${String(k)}, \`psWant${nonce}x${String(k)}, \`psCheck${nonce}x${String(k)})`
    ),
    ", "
  );
  return `${A.join(
    [
      "import Lean.AddDecl",
      "import Lean.Util.CollectAxioms",
      ...A.map(i.imports, (m) => `import ${m}`),
      `import ${KERNEL_VECTOR_MODULE}`,
      ...A.map(
        i.vectors,
        (v, k) =>
          `def psWant${nonce}x${String(k)} : Prop := ${kernelVectorStatement(v)}`
      ),
      `def psRunVec${nonce} : _root_.Lean.Core.CoreM _root_.Unit := do`,
      "  let env ← _root_.Lean.MonadEnv.getEnv",
      `  let some modIdx := _root_.Lean.Environment.getModuleIdx? env \`${KERNEL_VECTOR_MODULE} | _root_.Lean.throwError "missing vector module"`,
      '  let some modData := env.header.moduleData[modIdx.toNat]? | _root_.Lean.throwError "missing vector module data"',
      "  let isThm := fun (n : _root_.Lean.Name) => match _root_.Lean.Environment.find? env n with | some (.thmInfo _) => !n.isInternal | _ => false",
      `  if (modData.constNames.filter isThm).size != ${count} then _root_.Lean.throwError "unexpected vector theorem count"`,
      `  let allowed : _root_.List _root_.Lean.Name := [${names(i.allowedAxioms)}]`,
      `  for (nm, want, chk) in ([${rows}] : _root_.List (_root_.Lean.Name × _root_.Lean.Name × _root_.Lean.Name)) do`,
      '    if _root_.Lean.Environment.getModuleIdxFor? env nm != _root_.Option.some modIdx then _root_.Lean.throwError s!"vector theorem not in vector module: {nm}"',
      '    let some (.thmInfo ti) := _root_.Lean.Environment.find? env nm | _root_.Lean.throwError s!"missing vector theorem {nm}"',
      "    for ax in ← _root_.Lean.collectAxioms nm do",
      '      if !(_root_.List.contains allowed ax) then _root_.Lean.throwError s!"unexpected axiom {ax}"',
      "    let decl := _root_.Lean.Declaration.thmDecl ⟨⟨chk, [], .const want []⟩, ti.value, [chk]⟩",
      "    match _root_.Lean.Kernel.Environment.addDecl (_root_.Lean.Environment.toKernelEnv env) {} decl with",
      `    | .ok _ => _root_.IO.println s!"VEC:${nonce}:{nm}"`,
      '    | .error _ => _root_.Lean.throwError s!"kernel rejected vector theorem {nm}"',
      `  _root_.IO.println "VEC_DONE:${nonce}:${count}"`,
      `#eval psRunVec${nonce}`,
    ],
    "\n"
  )}\n`;
};

export const kernelVectorFailure = (i: {
  readonly nonce: string;
  readonly vectors: ReadonlyArray<KernelVector>;
  readonly audited: ProcResult;
  readonly replayed: ReplayRunResult;
  readonly compiledDigest: string | undefined;
  readonly checkedDigest: string | undefined;
}): string | undefined => {
  const count = i.vectors.length;
  const output = (r: ProcResult) => Str.trim(`${r.stderr}\n${r.stdout}`);
  if (!i.replayed.report.passed)
    return `Kernel vector replay failed: ${output(i.replayed.chk)}`;
  if (i.audited.code !== 0 || i.audited.timedOut === true)
    return `Kernel vector audit failed: ${output(i.audited)}`;
  if (i.compiledDigest === undefined || i.compiledDigest !== i.checkedDigest)
    return "Kernel vector module changed between compilation, replay, and audit";
  const markers = A.filter(
    Str.split("\n")(i.audited.stdout),
    (line) =>
      Str.startsWith(`VEC:${i.nonce}:`)(line) ||
      Str.startsWith(`VEC_DONE:${i.nonce}:`)(line)
  );
  const wanted = [
    ...A.map(i.vectors, (_, k) => `VEC:${i.nonce}:psVec${String(k)}`),
    `VEC_DONE:${i.nonce}:${String(count)}`,
  ];
  return count > 0 &&
    markers.length === wanted.length &&
    A.every(wanted, (line, k) => line === markers[k])
    ? undefined
    : `Kernel vector audit is incomplete: expected ${String(count)} checked theorems`;
};

export const parseExpNorms = (i: {
  readonly result: ProcResult;
  readonly nonce: string;
  readonly count: number;
}): Map<string, string> | undefined => {
  const { result, nonce, count } = i;
  if (
    result.timedOut === true ||
    result.code !== 0 ||
    Str.trim(result.stderr) !== "" ||
    Str.includes("\0")(result.stdout)
  )
    return undefined;
  const lines = Str.split("\n")(Str.replace(/\r\n/gu, "\n")(result.stdout));
  if (
    lines.length !== count + 3 ||
    lines[count + 1] !== `EXP_DONE:${nonce}` ||
    lines[count + 2] !== ""
  )
    return undefined;
  const out = new Map<string, string>();
  for (let idx = 0; idx <= count; idx += 1) {
    const key = String(idx);
    const prefix = `EXP:${nonce}:${key}:`;
    const line = lines[idx] ?? "";
    if (!Str.startsWith(prefix)(line)) return undefined;
    const norm = Str.slice(prefix.length)(line);
    if (
      Str.trim(norm) === "" ||
      Str.includes("?")(norm) ||
      Str.includes("\r")(norm) ||
      Str.includes(`EXP_DONE:${nonce}`)(norm)
    )
      return undefined;
    out.set(key, norm);
  }
  return out;
};

export const leadingLeanImports = (src: string): Array<string> => {
  const out: Array<string> = [];
  for (const line of Str.split("\n")(src)) {
    const t = Str.trim(line);
    if (t === "" || Str.startsWith("--")(t)) continue;
    const hit =
      /^import\s+([A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*)$/u.exec(
        t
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
  const indeg = new Map<string, number>(A.map(i.names, (n) => [n, 0] as const));
  const dependents = new Map(
    A.map(i.names, (n) => [n, [] as Array<string>] as const)
  );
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
  for (let n = ready.shift(); n !== undefined; n = ready.shift()) {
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
  return {
    order,
    cycle: A.sort(
      A.filter(i.names, (n) => (indeg.get(n) ?? 0) > 0),
      Order.String
    ),
  };
};

export const topoWaves = (i: {
  readonly order: ReadonlyArray<string>;
  readonly deps: ReadonlyMap<string, ReadonlyArray<string>>;
}): Array<Array<string>> => {
  const [set, level, waves] = [
    new Set(i.order),
    new Map<string, number>(),
    [] as Array<Array<string>>,
  ];
  for (const name of i.order) {
    let lv = 0;
    for (const dep of i.deps.get(name) ?? [])
      if (set.has(dep)) lv = Math.max(lv, (level.get(dep) ?? 0) + 1);
    level.set(name, lv);
    while (waves.length <= lv) waves.push([]);
    waves[lv]?.push(name);
  }
  return waves;
};

export const listLeanFiles = (dir: string): Array<string> => {
  if (!existsSync(dir)) return [];
  const fast = bunGlobFiles({ pattern: "**/*.lean", cwd: dir });
  if (fast !== undefined)
    return A.sort(
      A.map(fast, (rel) => join(dir, rel)),
      Order.String
    );
  const out: Array<string> = [];
  const walk = (d: string): void => {
    for (const e of A.sort(readdirSync(d), Order.String)) {
      const p = join(d, e);
      if (statSync(p).isDirectory()) walk(p);
      else if (Str.endsWith(".lean")(e)) out.push(p);
    }
  };
  walk(dir);
  return A.sort(out, Order.String);
};

export interface ReplayRunResult {
  readonly chk: ProcResult;
  readonly report: LeancheckerReplayModuleReport;
}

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

export const judgeReplay = (i: {
  readonly moduleName: string;
  readonly fresh: boolean;
  readonly boundMs: number;
  readonly durationMs: number;
  readonly chk: ProcResult;
}): LeancheckerReplayModuleReport => {
  const timedOut = i.chk.timedOut === true || i.durationMs > i.boundMs;
  const marker = `replaying ${i.moduleName}${i.fresh ? " with --fresh" : ""}`;
  const named = A.filter(
    Str.split("\n")(i.chk.stdout),
    (line) => Str.trim(line) === marker
  ).length;
  return {
    moduleName: i.moduleName,
    fresh: i.fresh,
    passed: i.chk.code === 0 && !timedOut && named === 1,
    durationMs: i.durationMs,
    timedOut,
  };
};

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
    const durationMs = Math.max(
      0,
      Math.round((yield* Clock.currentTimeMillis) - startMs)
    );
    return {
      chk,
      report: judgeReplay({
        moduleName: i.moduleName,
        fresh: i.fresh,
        boundMs: i.boundMs,
        durationMs,
        chk,
      }),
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
    args: [...STRICT_LEAN_FLAGS, "-R", i.cwd, "-o", i.outOlean, i.src],
    cwd: i.cwd,
    leanPath: i.leanPath,
  });
