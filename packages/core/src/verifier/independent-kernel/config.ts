import * as P from "node:path";

import * as Arr from "effect/Array";
import { dual } from "effect/Function";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import * as C from "../../contract/index.ts";
import * as Q from "../nanoda-quorum.ts";
import {
  type BaseCfg,
  canCompare,
  type ExecOut,
  type IndependentKernelBinaryChecker,
  type IndependentKernelBinaryKind,
  type IndependentKernelOptions,
  PERMITTED,
  type QuorumErrorCode,
} from "./types.ts";

const STD_AX = new Set<string>(C.STANDARD_KERNEL_AXIOMS);
const isNN = (n: number) => Number.isSafeInteger(n) && n >= 0;
const isPos = (n: number) => Number.isSafeInteger(n) && n > 0;
const isWF = S.is(C.WellFormedString);

const encCfg = S.encodeSync(
  S.fromJsonString(
    S.Struct({
      ...Q.NanodaAxiomConfig.fields,
      export_file_path: S.String,
      use_stdin: S.Literal(false),
      nat_extension: S.Literal(true),
      string_extension: S.Literal(true),
      print_success_message: S.Literal(true),
      print_axioms: S.Literal(false),
      num_threads: S.Int,
    })
  )
);

export const nanodaConfig = (i: {
  readonly path: string;
  readonly jobs: number;
}) =>
  encCfg({
    ...Q.NANODA_STRICT_AXIOM_CONFIG,
    export_file_path: i.path,
    use_stdin: false,
    nat_extension: true,
    string_extension: true,
    print_success_message: true,
    print_axioms: false,
    num_threads: i.jobs,
  });

const successLine = {
  nanoda: /^Checked [1-9]\d* declarations with no errors\n$/u,
  "con-leche": /^con-leche: accepted [1-9]\d* declarations \(--verified\)\n$/u,
  "con-ron": /^con-ron: accepted [1-9]\d* declarations \(--verified\)\n$/u,
};
const statsLines = [
  /^con-leche: stats: phases: parse \d+\.\ds \(index \d+\.\ds\), check \d+\.\ds$/u,
  /^con-leche: stats: check \(one worker\): \d+\.\d{3}s wall, 1 worker, \d+ records, busy \d+\.\d{3}s \(\d+\.\d%\)$/u,
  /^con-leche: stats: check pool: \d+\.\d{3}s wall, (?:[2-9]|[1-9]\d+) workers, \d+ records, busy \d+\.\d{3}s \(\d+\.\d%\); tail \d+\.\d{3}s after the last start, \d+ busy then, \d+\.\d{3}s worker-time in it \(\d+\.\d%\)$/u,
  /^con-leche: stats: peak RSS \d+\.\d{2} GiB$/u,
];
const statsOnly = (text: string) =>
  Str.endsWith("\n")(text) &&
  Arr.every(Str.split("\n")(Str.slice(0, -1)(text)), (line) =>
    Arr.some(statsLines, (pattern) => pattern.test(line))
  );
const badCfg = (msg: string, code: QuorumErrorCode = "invalid-input") => ({
  ok: false as const,
  code,
  msg,
});
export const measuredTcbFits: {
  (tcbLoc: number): (budget: number) => boolean;
  (tcbLoc: number, budget: number): boolean;
} = dual(
  2,
  (tcbLoc: number, budget: number) =>
    isNN(tcbLoc) &&
    isPos(budget) &&
    budget <= C.DEFAULT_DE_BRUIJN_BUDGET_LOC &&
    tcbLoc <= budget
);
export const checkCfg = <Req, Err>(
  c: BaseCfg & IndependentKernelOptions<Req, Err>
) => {
  const [budget, ms] = [
    c.deBruijnBudgetLoc ?? C.DEFAULT_DE_BRUIJN_BUDGET_LOC,
    c.checkerTimeoutMs ?? c.timeoutMs ?? 60_000,
  ];
  if (
    !isPos(budget) ||
    budget > C.DEFAULT_DE_BRUIJN_BUDGET_LOC ||
    !Number.isFinite(ms) ||
    ms <= 0
  )
    return badCfg("Invalid budget or checkerTimeoutMs");
  if (Arr.some(c.expectedAxioms ?? [], (a) => !STD_AX.has(a)))
    return badCfg("Forbidden expected axiom", "unexpected-axiom");
  if (c.receiptHmacKey !== undefined && !C.isUsableHmacKey(c.receiptHmacKey))
    return badCfg("Receipt HMAC key is blank or malformed");
  if (c.checkers.length < 2) return badCfg("At least two checkers required");
  if (c.leanExportCommand && !P.isAbsolute(c.leanExportCommand))
    return badCfg("leanExportCommand must be absolute");
  if (
    c.exportDeclarations !== undefined &&
    (c.exportDeclarations.length === 0 ||
      !Arr.every(c.exportDeclarations, isWF))
  )
    return badCfg("Invalid exportDeclarations");
  if (c.compareArtifact && c.compareExportPath)
    return badCfg("Specify compareArtifact or compareExportPath, not both");
  if (c.compareExportPath && !P.isAbsolute(c.compareExportPath))
    return badCfg("compareExportPath must be absolute");
  if (c.compareArtifact && !Q.validateLeanExportArtifact(c.compareArtifact))
    return badCfg("Invalid compareArtifact export", "spoofing");
  const pf = c.preFilter;
  if (
    pf &&
    (!P.isAbsolute(pf.command) ||
      (pf.timeoutMs !== undefined &&
        (!Number.isFinite(pf.timeoutMs) || pf.timeoutMs <= 0)))
  )
    return badCfg("Invalid preFilter config");
  const hasCmp =
    c.compareArtifact !== undefined || c.compareExportPath !== undefined;
  const hasCompareChecker = Arr.some(c.checkers, canCompare);
  if (c.requireCompare === true && !hasCmp)
    return badCfg("compare artifact required");
  if ((hasCmp || c.requireCompare === true) && !hasCompareChecker)
    return badCfg("compare requires a con-leche or con-ron checker");
  const ids = new Set<string>();
  const kinds = new Set<IndependentKernelBinaryKind>();
  for (const ch of c.checkers) {
    if (!isWF(ch.kernelId) || !isWF(ch.kernelFamily))
      return badCfg("Invalid checker id or family");
    if (/slean/iu.test(ch.kernelId) || /slean/iu.test(ch.kernelFamily))
      return badCfg("slean-kcheck may only run as a non-TCB preFilter");
    if (ids.has(ch.kernelId)) return badCfg(`Duplicate ID: ${ch.kernelId}`);
    ids.add(ch.kernelId);
    if (ch.nominalLoc !== undefined && !isPos(ch.nominalLoc))
      return badCfg(`Positive integer nominalLoc required for ${ch.kernelId}`);
    if (ch.kind !== "runner" && ch.kind !== "wasm") {
      if (kinds.has(ch.kind)) return badCfg(`Duplicate backend: ${ch.kind}`);
      kinds.add(ch.kind);
      if (
        !P.isAbsolute(ch.command) ||
        (ch.jobs !== undefined && !isPos(ch.jobs))
      )
        return badCfg(`Invalid binary checker: ${ch.kernelId}`);
      if (
        ch.requireCompare === true &&
        (ch.kind === "nanoda" || ch.kind === "proofseam-kcheck")
      )
        return badCfg(`Checker ${ch.kernelId} does not support compare`);
      if (ch.requireCompare === true && !hasCmp)
        return badCfg(`Checker ${ch.kernelId} requires compare artifact`);
    }
  }
  return { ok: true as const, budget, ms };
};

export const failQuorum = ({
  execs,
  art,
  outcome,
}: {
  readonly execs: ReadonlyArray<ExecOut>;
  readonly art: Q.LeanExportArtifact;
  readonly outcome: string;
}): readonly [QuorumErrorCode, string] => {
  const rs = Arr.map(execs, (e) => e.report);
  const sum = Arr.join(
    Arr.map(
      execs,
      (e) => `${e.report.kernelId}=${e.report.verdict}(${e.detail})`
    ),
    ", "
  );
  if (
    Arr.some(rs, (r) => Arr.some(r.axioms, (a) => !PERMITTED.has(a))) ||
    Arr.some(execs, (e) => e.detail === "unexpected-axiom")
  )
    return ["unexpected-axiom", sum];
  if (Arr.some(rs, (r) => r.digest !== art.expectedDigest))
    return ["spoofing", sum];
  if (outcome === "Disagreement") return ["spoofing", sum];
  return Arr.some(rs, (r) => r.verdict === "timeout")
    ? ["timeout", sum]
    : ["process-failed", sum];
};

export const checkerArgs = ({
  ch,
  dir,
  index,
  exportPath,
  threads,
}: {
  readonly ch: IndependentKernelBinaryChecker;
  readonly dir: string;
  readonly index: number;
  readonly exportPath: string;
  readonly threads: number;
}) => {
  if (ch.kind === "nanoda")
    return [P.join(dir, `nanoda-${String(index)}.json`)];
  if (ch.kind === "proofseam-kcheck")
    return [
      "--strict-axioms",
      ...Arr.flatMap(Q.NANODA_STRICT_AXIOM_CONFIG.permitted_axioms, (a) => [
        "--allow-axiom",
        a,
      ]),
      exportPath,
    ];
  return ["--verified", `--jobs=${String(ch.jobs ?? threads)}`, exportPath];
};

const kcheckSuccess =
  /^ok format=3\.1\.0 lean=4\.\d+\.\d+ names=\d+ levels=\d+ exprs=\d+ decls=([1-9]\d*) axioms=(\d+) defs=\d+ thms=\d+ opaques=\d+ quots=\d+ inductives=\d+ ctors=\d+ recs=\d+$/u;

const kcheckVerdict = (
  code: number,
  out: string,
  stderr: string,
  axioms: ReadonlyArray<string>
): readonly [C.QuorumCheckerVerdict, string | undefined] => {
  if (code === 1) return ["reject", undefined];
  if (code === 3) return ["error", "unexpected-axiom"];
  if (code !== 0 || Str.trim(stderr).length > 0) return ["error", undefined];
  if (Arr.some(axioms, (a) => !PERMITTED.has(a)))
    return ["error", "unexpected-axiom"];
  const m = kcheckSuccess.exec(out);
  return m !== null && Number(m[2]) === axioms.length
    ? ["accept", undefined]
    : ["error", undefined];
};

export const parseOut = ({
  kind,
  code,
  raw,
  stderr: notes,
  dig,
  axioms,
}: {
  readonly kind: IndependentKernelBinaryKind;
  readonly code: number;
  readonly raw: string;
  readonly stderr: string;
  readonly dig: C.Sha256Digest;
  readonly axioms: ReadonlyArray<string>;
}) => {
  const stderr = kind === "con-leche" && statsOnly(notes) ? "" : notes;
  if (kind === "proofseam-kcheck") {
    const out = Str.trim(raw);
    const [verdict, detail] = kcheckVerdict(code, out, stderr, axioms);
    return { verdict, digest: dig, axioms, detail };
  }
  const ok = code === 0 && stderr === "" && successLine[kind].test(raw);
  const failed = kind !== "nanoda" && code >= 3 ? "error" : "reject";
  const verdict: C.QuorumCheckerVerdict = ok ? "accept" : failed;
  const expected =
    kind === "nanoda"
      ? "Checked N declarations with no errors"
      : `${kind}: accepted N declarations (--verified)`;
  const detail = ok
    ? undefined
    : `${kind} expected exit 0, one line "${expected}" and ${kind === "con-leche" ? "only optional timing statistics" : "nothing"} on stderr (tested with Lean 4.36.0 and 4.37.0)`;
  return { verdict, digest: dig, axioms, detail };
};
