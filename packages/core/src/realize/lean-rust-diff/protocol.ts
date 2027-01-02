import * as A from "effect/Array";
import * as R from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import type { ProcResult } from "../proc.ts";
import {
  type ArithDiffOp,
  type ArithDiffSemantic,
  type ArithDiffVector,
  isValidArithToken,
} from "./types.ts";

const checkProcOutput = (
  result: ProcResult,
  label: string
): R.Result<ReadonlyArray<string>, string> => {
  if (result.timedOut === true) return R.fail(`${label} timed out`);
  if (result.code !== 0)
    return R.fail(
      `${label} failed (exit ${String(result.code)}): ${Str.trim(`${result.stderr}\n${result.stdout}`)}`
    );
  if (Str.includes("\0")(result.stdout) || Str.includes("\0")(result.stderr))
    return R.fail(`${label} output contained NUL byte`);
  if (Str.trim(result.stderr) !== "")
    return R.fail(`${label} emitted stderr: ${Str.trim(result.stderr)}`);
  const norm = Str.replace(/\r\n/gu, "\n")(result.stdout);
  if (!Str.endsWith("\n")(norm)) return R.fail(`${label} output is truncated`);
  const lines = Str.split("\n")(Str.slice(0, -1)(norm));
  if (A.some(lines, (line) => /\bwarning:/iu.test(line)))
    return R.fail(`${label} emitted a warning`);
  return R.succeed(lines);
};

export const parseRustArithDiffRows = (i: {
  readonly result: ProcResult;
  readonly expectedCount: number;
}): R.Result<ReadonlyArray<string>, string> => {
  if (!Number.isSafeInteger(i.expectedCount) || i.expectedCount < 1)
    return R.fail("Expected at least one differential vector");
  const linesRes = checkProcOutput(i.result, "Rust arith_eval");
  if (R.isFailure(linesRes)) return linesRes;
  const lines = linesRes.success;
  if (lines.length !== i.expectedCount)
    return R.fail(
      `Rust arith_eval row count mismatch: expected ${String(i.expectedCount)}, got ${String(lines.length)}`
    );
  for (let idx = 0; idx < lines.length; idx += 1) {
    const row = lines[idx] ?? "";
    if (!isValidArithToken(row))
      return R.fail(
        `Rust arith_eval invalid token at row ${String(idx)}: ${row}`
      );
  }
  return R.succeed(lines);
};

export const parseFramedArithDiffRows = (i: {
  readonly result: ProcResult;
  readonly nonce: string;
  readonly expectedCount: number;
}): R.Result<ReadonlyArray<string>, string> => {
  if (!Number.isSafeInteger(i.expectedCount) || i.expectedCount < 1)
    return R.fail("Expected at least one differential vector");
  const linesRes = checkProcOutput(i.result, "Lean arith_diff");
  if (R.isFailure(linesRes)) return linesRes;
  const lines = linesRes.success;
  if (lines.length !== i.expectedCount + 1)
    return R.fail(
      `Lean arith_diff line count mismatch: expected ${String(i.expectedCount + 1)}, got ${String(lines.length)}`
    );
  const doneLine = lines[i.expectedCount];
  if (doneLine !== `DIFF_DONE:${i.nonce}:${String(i.expectedCount)}`)
    return R.fail("Lean arith_diff missing or invalid DONE marker");
  const values: Array<string> = [];
  for (let idx = 0; idx < i.expectedCount; idx += 1) {
    const prefix = `DIFF:${i.nonce}:${String(idx)}:`;
    const line = lines[idx] ?? "";
    if (!Str.startsWith(prefix)(line))
      return R.fail(`Lean arith_diff framing mismatch at row ${String(idx)}`);
    const val = Str.slice(prefix.length)(line);
    if (!isValidArithToken(val))
      return R.fail(
        `Lean arith_diff invalid token at row ${String(idx)}: ${val}`
      );
    values.push(val);
  }
  return R.succeed(values);
};

export const formatArithDiffRustInput = (
  vectors: ReadonlyArray<ArithDiffVector>
): string =>
  `${A.join(
    A.map(vectors, (v) => `${v.op} ${v.mode} ${String(v.width)} ${v.a} ${v.b}`),
    "\n"
  )}\n`;

export const renderLeanArithDiffScript = (i: {
  readonly arithLeanSource: string;
  readonly vectors: ReadonlyArray<ArithDiffVector>;
  readonly leanSemantic: ArithDiffSemantic;
  readonly leanOpOverride?: ArithDiffOp | undefined;
  readonly nonce: string;
}): string => {
  const rows = A.join(
    A.map(
      i.vectors,
      (v) =>
        `${i.leanOpOverride ?? v.op} ${v.mode} ${String(v.width)} ${v.a} ${v.b}`
    ),
    "\\n"
  );
  const evalFn =
    i.leanSemantic === "unbounded-nat"
      ? `def psEvalDiff (op _mode : String) (_bound a b : Nat) : String :=
  match op with
  | "add" => toString (a + b)
  | "sub" => toString (a - b)
  | "mul" => toString (a * b)
  | "div" => toString (a / b)
  | "ceil_div" => toString (ceilDiv a b)
  | "bps_floor" => toString (bpsMulFloor a b)
  | "bps_ceil" => toString (bpsMulCeil a b)
  | "bps_round" => toString (bpsMulRound a b)
  | _ => "invalid"`
      : `def psEvalDiff (op mode : String) (bound a b : Nat) : String :=
  match op, mode with
  | "add", "wrap" => toString (wrappingAdd bound a b)
  | "add", "sat" => toString (saturatingAdd bound a b)
  | "add", "chk" => (checkedAdd bound a b).elim "none" toString
  | "add", "panic" => (checkedAdd bound a b).elim "panic" toString
  | "sub", "wrap" => toString (wrappingSub bound a b)
  | "sub", "sat" => toString (saturatingSub a b)
  | "sub", "chk" => (checkedSub a b).elim "none" toString
  | "sub", "panic" => (checkedSub a b).elim "panic" toString
  | "mul", "wrap" => toString (wrappingMul bound a b)
  | "mul", "sat" => toString (saturatingMul bound a b)
  | "mul", "chk" => (checkedMul bound a b).elim "none" toString
  | "mul", "panic" => (checkedMul bound a b).elim "panic" toString
  | "div", "wrap" => toString (if b = 0 then 0 else (a / b) % (bound + 1))
  | "div", "sat" => toString (if b = 0 then 0 else min (a / b) bound)
  | "div", "chk" => (checkedDiv a b).elim "none" toString
  | "div", "panic" => (checkedDiv a b).elim "panic" toString
  | "ceil_div", "chk" => (checkedCeilDiv bound a b).elim "none" toString
  | "bps_floor", "chk" => (checkedBpsMulFloor bound a b).elim "none" toString
  | "bps_ceil", "chk" => (checkedBpsMulCeil bound a b).elim "none" toString
  | "bps_round", "chk" => (checkedBpsMulRound bound a b).elim "none" toString
  | _, _ => "invalid"`;
  return `${i.arithLeanSource}
open Proofseam.Arith
def psBoundFor (width : Nat) : Nat := if width == 64 then maxU64 else maxUint width
${evalFn}
#eval show IO Unit from do
  let raw := "${rows}"
  let items := if raw == "" then [] else raw.splitOn "\\n"
  let mut idx : Nat := 0
  for row in items do
    let [op, mode, w, x, y] := row.splitOn " " | throw (IO.userError "bad vector")
    let out := psEvalDiff op mode (psBoundFor w.toNat!) x.toNat! y.toNat!
    IO.println s!"DIFF:${i.nonce}:{idx}:{out}"
    idx := idx + 1
  IO.println s!"DIFF_DONE:${i.nonce}:{idx}"
`;
};

const CargoArtifactTarget = S.Struct({
  name: S.String,
  kind: S.Array(S.String),
});

const CargoCompilerArtifact = S.Struct({
  reason: S.Literal("compiler-artifact"),
  target: CargoArtifactTarget,
  executable: S.NullOr(S.String),
});

const CargoCompilerMessage = S.Struct({
  reason: S.Literal("compiler-message"),
  message: S.Struct({
    level: S.String,
    rendered: S.optionalKey(S.String),
  }),
});

const CargoBuildFinished = S.Struct({
  reason: S.Literal("build-finished"),
  success: S.Boolean,
});

const CargoReasonEnvelope = S.Struct({
  reason: S.String,
});

const decCargoJson = S.decodeUnknownResult(S.fromJsonString(S.Unknown));

export const extractCargoExampleExecutable = (i: {
  readonly result: ProcResult;
  readonly exampleName: string;
}): R.Result<string, string> => {
  const r = i.result;
  if (r.timedOut === true)
    return R.fail(`Rust ${i.exampleName} build timed out`);
  if (Str.includes("\0")(r.stdout) || Str.includes("\0")(r.stderr))
    return R.fail("build output contained NUL byte");
  if (r.code !== 0)
    return R.fail(
      `build failed (exit ${String(r.code)}): ${Str.trim(`${r.stderr}\n${r.stdout}`)}`
    );
  if (/\bwarning:/iu.test(r.stderr))
    return R.fail(`build emitted warning: ${Str.trim(r.stderr)}`);
  const norm = Str.replace(/\r\n/gu, "\n")(r.stdout);
  if (!Str.endsWith("\n")(norm))
    return R.fail("Cargo build JSON output is truncated");
  const rawLines = A.filter(
    Str.split("\n")(Str.slice(0, -1)(norm)),
    (line) => Str.trim(line) !== ""
  );
  if (rawLines.length === 0)
    return R.fail("Cargo build emitted no JSON messages");
  const executables: Array<string> = [];
  let finishedSuccess = false;
  for (const line of rawLines) {
    const parsed = decCargoJson(line);
    if (R.isFailure(parsed))
      return R.fail("Cargo build emitted invalid JSON message");
    const envMsg = S.decodeUnknownResult(CargoReasonEnvelope)(parsed.success);
    if (R.isFailure(envMsg))
      return R.fail("Cargo build JSON message missing reason");
    const reason = envMsg.success.reason;
    if (reason === "compiler-message") {
      const msg = S.decodeUnknownResult(CargoCompilerMessage)(parsed.success);
      if (R.isFailure(msg))
        return R.fail("Invalid Cargo compiler-message JSON");
      const level = Str.toLowerCase(msg.success.message.level);
      if (level === "warning" || level === "error")
        return R.fail(
          `build emitted ${level}: ${Str.trim(msg.success.message.rendered ?? "")}`
        );
    } else if (reason === "compiler-artifact") {
      const art = S.decodeUnknownResult(CargoCompilerArtifact)(parsed.success);
      if (R.isFailure(art))
        return R.fail("Invalid Cargo compiler-artifact JSON");
      const { target, executable } = art.success;
      if (
        target.name === i.exampleName &&
        A.some(target.kind, (k) => k === "example")
      ) {
        if (typeof executable !== "string" || Str.trim(executable) === "")
          return R.fail(
            `Matching Cargo example artifact for ${i.exampleName} missing executable path`
          );
        executables.push(executable);
      }
    } else if (reason === "build-finished") {
      const fin = S.decodeUnknownResult(CargoBuildFinished)(parsed.success);
      if (R.isFailure(fin) || !fin.success.success)
        return R.fail("Cargo build did not finish successfully");
      finishedSuccess = true;
    }
  }
  if (!finishedSuccess)
    return R.fail("Cargo build output missing build-finished message");
  if (executables.length !== 1)
    return R.fail(
      `Expected exactly 1 Cargo example artifact for ${i.exampleName}, got ${String(executables.length)}`
    );
  const exe = executables[0];
  if (exe === undefined)
    return R.fail(`Missing Cargo example executable for ${i.exampleName}`);
  return R.succeed(exe);
};
