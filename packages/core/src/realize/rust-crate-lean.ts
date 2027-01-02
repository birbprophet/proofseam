import * as A from "effect/Array";
import * as Clock from "effect/Clock";
import * as Effect from "effect/Effect";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import * as C from "../contract/index.ts";
import { type ProcResult, runProcSafe } from "./proc.ts";
import {
  DEFAULT_MAX_REPLAY_MS,
  encJ,
  expectedScript,
  expectedStatement,
  fileToMod,
  leadingLeanImports,
  listLeanFiles,
  modToFile,
  renderCrateAuditScript,
  sha,
  STRICT_LEAN_FLAGS,
  topoLeanModuleOrder,
  topoWaves,
  vecHarnessCall,
  vecHarnessCargoToml,
} from "./rust-crate-lean-scripts.ts";
import { RUST_LEAN_TOOLCHAIN } from "./rust-guard.ts";

export {
  DEFAULT_MAX_REPLAY_MS,
  encJ,
  expectedScript,
  expectedStatement,
  fileToMod,
  leadingLeanImports,
  listLeanFiles,
  modToFile,
  renderCrateAuditScript,
  sha,
  STRICT_LEAN_FLAGS,
  topoLeanModuleOrder,
  topoWaves,
  vecHarnessCall,
  vecHarnessCargoToml,
};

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

export interface KernelVector {
  readonly leanName: string;
  readonly renderedArgs: ReadonlyArray<string>;
  readonly renderedExpected: string;
  readonly returnType: string;
  readonly maxToleranceUnits?: number | undefined;
}

export const KERNEL_VECTOR_MODULE = "KernelVectorRun";

const kernelVectorStatement = (v: KernelVector): string => {
  const call = A.join([`_root_.${v.leanName}`, ...v.renderedArgs], " ");
  return v.maxToleranceUnits === undefined
    ? `(${call} : ${v.returnType}) = (${v.renderedExpected} : ${v.returnType})`
    : `_root_.Int.natAbs (((${call} : ${v.returnType}).val : _root_.Int) - ((${v.renderedExpected} : ${v.returnType}).val : _root_.Int)) ≤ ${String(v.maxToleranceUnits)}`;
};

export const kernelVectorModule = (i: {
  readonly imports: ReadonlyArray<string>;
  readonly vectors: ReadonlyArray<KernelVector>;
}): string =>
  `${A.join(
    [
      ...A.map(i.imports, (m) => `import ${m}`),
      ...A.map(i.vectors, (v, idx) =>
        v.maxToleranceUnits === undefined
          ? `theorem psVec${String(idx)} : ${kernelVectorStatement(v)} := _root_.rfl`
          : `theorem psVec${String(idx)} : ${kernelVectorStatement(v)} := by decide`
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
  if (
    Str.includes("\0")(i.audited.stdout) ||
    Str.includes("\0")(i.audited.stderr)
  )
    return "Kernel vector audit output contained NUL byte";
  if (Str.trim(i.audited.stderr) !== "")
    return `Kernel vector audit emitted stderr output: ${Str.trim(i.audited.stderr)}`;
  if (/\bwarning:/iu.test(i.audited.stdout))
    return "Kernel vector audit emitted a warning";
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
