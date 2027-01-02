import { randomBytes } from "node:crypto";
import { homedir } from "node:os";
import { join } from "node:path";

import * as A from "effect/Array";
import * as E from "effect/Effect";
import * as R from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { readUtf8Strict } from "../strict-utf8.ts";
import { runToolchainProc } from "./lean-root-audit.ts";
import { type ProcResult, sanitizedEnv } from "./proc.ts";
import { STRICT_LEAN_FLAGS } from "./rust-crate-lean-scripts.ts";
import { RUST_TOOLCHAIN_CHANNEL } from "./rust-guard.ts";
import { MAX_ROUNDING_TOLERANCE_UNITS } from "./rust-ir.ts";

const NON_NEG_DEC_RE = /^(?:0|[1-9]\d*)$/u;
const NonNegDecimal = S.NonEmptyString.check(S.isPattern(NON_NEG_DEC_RE));

export const ArithDiffOp = S.Literals([
  "add",
  "sub",
  "mul",
  "div",
  "ceil_div",
  "bps_floor",
  "bps_ceil",
  "bps_round",
]);
export type ArithDiffOp = typeof ArithDiffOp.Type;

export const ArithDiffMode = S.Literals(["wrap", "sat", "chk", "panic"]);
export type ArithDiffMode = typeof ArithDiffMode.Type;

export const ArithDiffWidth = S.Literals([2, 4, 64]);
export type ArithDiffWidth = typeof ArithDiffWidth.Type;

export const ArithDiffSemantic = S.Literals(["bounded", "unbounded-nat"]);
export type ArithDiffSemantic = typeof ArithDiffSemantic.Type;

export const ArithDiffVector = S.Struct({
  op: ArithDiffOp,
  mode: ArithDiffMode,
  width: ArithDiffWidth,
  a: NonNegDecimal,
  b: NonNegDecimal,
});
export type ArithDiffVector = typeof ArithDiffVector.Type;

export const ArithDiffMismatchKind = S.Literals([
  "overflow-nat-vs-u64",
  "underflow-nat-vs-u64",
  "div-by-zero-mismatch",
  "tolerance-exceeded",
  "value-mismatch",
  "none-vs-some",
  "panic-mismatch",
]);
export type ArithDiffMismatchKind = typeof ArithDiffMismatchKind.Type;

export const ArithDiffMismatch = S.Struct({
  index: S.Int,
  vector: ArithDiffVector,
  leanValue: S.String,
  rustValue: S.String,
  kind: ArithDiffMismatchKind,
  delta: S.optionalKey(S.String),
});
export type ArithDiffMismatch = typeof ArithDiffMismatch.Type;

export const LeanRustArithDiffReport = S.Struct({
  ok: S.Boolean,
  totalVectors: S.Int,
  matchedVectors: S.Int,
  toleranceUnits: S.Int,
  overflowDivergences: S.Int,
  mismatches: S.Array(ArithDiffMismatch),
  error: S.optionalKey(S.String),
});
export type LeanRustArithDiffReport = typeof LeanRustArithDiffReport.Type;

const MAX_U64 = (1n << 64n) - 1n;

export const maxForWidth = (width: ArithDiffWidth): bigint => {
  if (width === 2) return 3n;
  if (width === 4) return 15n;
  return MAX_U64;
};

const isValidArithToken = (token: string): boolean =>
  token === "none" || token === "panic" || NON_NEG_DEC_RE.test(token);

const isDecimal = (token: string): boolean => NON_NEG_DEC_RE.test(token);

const absDiffBigInt = (a: bigint, b: bigint): bigint =>
  a >= b ? a - b : b - a;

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

const classifyMismatch = (i: {
  readonly vector: ArithDiffVector;
  readonly leanValue: string;
  readonly rustValue: string;
  readonly toleranceUnits: number;
}): { readonly kind: ArithDiffMismatchKind; readonly delta?: string } => {
  const { vector, leanValue, rustValue, toleranceUnits } = i;
  const max = maxForWidth(vector.width);
  const leanIsDec = isDecimal(leanValue);
  const rustIsDec = isDecimal(rustValue);
  if (
    (leanIsDec && BigInt(leanValue) > max) ||
    (rustIsDec && BigInt(rustValue) > max)
  )
    return {
      kind: "overflow-nat-vs-u64",
      ...(leanIsDec && rustIsDec
        ? { delta: String(absDiffBigInt(BigInt(leanValue), BigInt(rustValue))) }
        : {}),
    };
  if (vector.op === "sub" && BigInt(vector.b) > BigInt(vector.a))
    return {
      kind: "underflow-nat-vs-u64",
      ...(leanIsDec && rustIsDec
        ? { delta: String(absDiffBigInt(BigInt(leanValue), BigInt(rustValue))) }
        : {}),
    };
  if ((vector.op === "div" || vector.op === "ceil_div") && vector.b === "0")
    return { kind: "div-by-zero-mismatch" };
  if (leanValue === "panic" || rustValue === "panic")
    return { kind: "panic-mismatch" };
  if (leanValue === "none" || rustValue === "none")
    return { kind: "none-vs-some" };
  const delta = String(absDiffBigInt(BigInt(leanValue), BigInt(rustValue)));
  return {
    kind: toleranceUnits > 0 ? "tolerance-exceeded" : "value-mismatch",
    delta,
  };
};

export const evaluateArithDiff = (i: {
  readonly vectors: ReadonlyArray<ArithDiffVector>;
  readonly leanRows: ReadonlyArray<string>;
  readonly rustRows: ReadonlyArray<string>;
  readonly toleranceUnits?: number | undefined;
}): LeanRustArithDiffReport => {
  const toleranceUnits = i.toleranceUnits ?? 0;
  const failReport = (error: string): LeanRustArithDiffReport => ({
    ok: false,
    totalVectors: i.vectors.length,
    matchedVectors: 0,
    toleranceUnits,
    overflowDivergences: 0,
    mismatches: [],
    error,
  });
  if (
    !Number.isSafeInteger(toleranceUnits) ||
    toleranceUnits < 0 ||
    toleranceUnits > MAX_ROUNDING_TOLERANCE_UNITS
  )
    return failReport(
      `Invalid toleranceUnits: must be integer in 0..${String(MAX_ROUNDING_TOLERANCE_UNITS)}`
    );
  if (i.vectors.length === 0)
    return failReport("Differential execution requires at least one vector");
  if (
    i.leanRows.length !== i.vectors.length ||
    i.rustRows.length !== i.vectors.length
  )
    return failReport(
      `Output length mismatch: vectors=${String(i.vectors.length)} lean=${String(i.leanRows.length)} rust=${String(i.rustRows.length)}`
    );
  const tol = BigInt(toleranceUnits);
  const mismatches: Array<ArithDiffMismatch> = [];
  let matchedVectors = 0;
  let overflowDivergences = 0;
  for (let idx = 0; idx < i.vectors.length; idx += 1) {
    const vector = i.vectors[idx];
    const leanValue = i.leanRows[idx] ?? "";
    const rustValue = i.rustRows[idx] ?? "";
    if (!vector) continue;
    if (!isValidArithToken(leanValue) || !isValidArithToken(rustValue))
      return failReport(
        `Invalid arithmetic output token at index ${String(idx)}: lean=${leanValue} rust=${rustValue}`
      );
    const max = maxForWidth(vector.width);
    const leanInRange = !isDecimal(leanValue) || BigInt(leanValue) <= max;
    const rustInRange = !isDecimal(rustValue) || BigInt(rustValue) <= max;
    const bothInRange = leanInRange && rustInRange;
    const exactMatch = bothInRange && leanValue === rustValue;
    const boundedMatch =
      bothInRange &&
      !exactMatch &&
      toleranceUnits > 0 &&
      isDecimal(leanValue) &&
      isDecimal(rustValue) &&
      absDiffBigInt(BigInt(leanValue), BigInt(rustValue)) <= tol;
    if (exactMatch || boundedMatch) {
      matchedVectors += 1;
      continue;
    }
    const classified = classifyMismatch({
      vector,
      leanValue,
      rustValue,
      toleranceUnits,
    });
    if (classified.kind === "overflow-nat-vs-u64") overflowDivergences += 1;
    mismatches.push({
      index: idx,
      vector,
      leanValue,
      rustValue,
      kind: classified.kind,
      ...(classified.delta === undefined ? {} : { delta: classified.delta }),
    });
  }
  return {
    ok: mismatches.length === 0,
    totalVectors: i.vectors.length,
    matchedVectors,
    toleranceUnits,
    overflowDivergences,
    mismatches,
  };
};

const stepXorShift64 = (state: bigint): bigint => {
  const mask = MAX_U64;
  let x = state & mask;
  x = (x ^ ((x << 13n) & mask)) & mask;
  x = (x ^ (x >> 7n)) & mask;
  x = (x ^ ((x << 17n) & mask)) & mask;
  return x === 0n ? 0x9e3779b97f4a7c15n : x;
};

export const buildBoundaryArithVectors = (i: {
  readonly ops: ReadonlyArray<ArithDiffOp>;
  readonly modes: ReadonlyArray<ArithDiffMode>;
  readonly widths: ReadonlyArray<ArithDiffWidth>;
  readonly randomCount?: number | undefined;
  readonly seed?: bigint | undefined;
}): ReadonlyArray<ArithDiffVector> => {
  const out: Array<ArithDiffVector> = [];
  const edges64 = [
    0n,
    1n,
    2n,
    999n,
    4_999n,
    5_000n,
    10_000n,
    10_001n,
    MAX_U64 >> 1n,
    1n << 63n,
    MAX_U64 - 1n,
    MAX_U64,
  ];
  let rng = i.seed ?? 0x243f6a8885a308d3n;
  for (const op of i.ops) {
    const fixedPointOp =
      op === "ceil_div" ||
      op === "bps_floor" ||
      op === "bps_ceil" ||
      op === "bps_round";
    for (const mode of i.modes) {
      if (fixedPointOp && mode !== "chk") continue;
      for (const width of i.widths) {
        if (fixedPointOp && width !== 64) continue;
        if (width === 2) {
          for (let a = 0; a <= 3; a += 1)
            for (let b = 0; b <= 3; b += 1)
              out.push({ op, mode, width, a: String(a), b: String(b) });
        } else if (width === 4) {
          for (const a of [0, 1, 7, 8, 14, 15])
            for (const b of [0, 1, 7, 8, 14, 15])
              out.push({ op, mode, width, a: String(a), b: String(b) });
        } else {
          for (const a of edges64)
            for (const b of edges64)
              out.push({ op, mode, width, a: String(a), b: String(b) });
          const n = i.randomCount ?? 0;
          for (let k = 0; k < n; k += 1) {
            rng = stepXorShift64(rng);
            const a = rng;
            rng = stepXorShift64(rng);
            const b = rng;
            out.push({ op, mode, width, a: String(a), b: String(b) });
          }
        }
      }
    }
  }
  return out;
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

export const runLeanRustArithDiff = (i: {
  readonly repoRoot: string;
  readonly vectors: ReadonlyArray<ArithDiffVector>;
  readonly leanSemantic?: ArithDiffSemantic | undefined;
  readonly leanOpOverride?: ArithDiffOp | undefined;
  readonly toleranceUnits?: number | undefined;
  readonly leanBin?: string | undefined;
  readonly cargoBin?: string | undefined;
  readonly timeoutMs?: number | undefined;
}): E.Effect<LeanRustArithDiffReport> =>
  E.gen(function* () {
    const toleranceUnits = i.toleranceUnits ?? 0;
    const failReport = (error: string): LeanRustArithDiffReport => ({
      ok: false,
      totalVectors: i.vectors.length,
      matchedVectors: 0,
      toleranceUnits,
      overflowDivergences: 0,
      mismatches: [],
      error,
    });
    if (i.vectors.length === 0)
      return failReport("Differential execution requires at least one vector");
    for (const [idx, v] of i.vectors.entries()) {
      const dec = S.decodeResult(ArithDiffVector)(v, {
        onExcessProperty: "error",
      });
      if (R.isFailure(dec))
        return failReport(`Invalid vector at index ${String(idx)}`);
      const max = maxForWidth(v.width);
      if (BigInt(v.a) > max || BigInt(v.b) > max)
        return failReport(
          `Vector operand exceeds width ${String(v.width)} at index ${String(idx)}`
        );
    }
    const leanDir = join(i.repoRoot, "lean");
    const arithPath = join(leanDir, "proofseam", "arith.lean");
    const tcPath = join(leanDir, "lean-toolchain");
    const readFiles = R.try(() => ({
      arith: readUtf8Strict(arithPath),
      toolchain: Str.trim(readUtf8Strict(tcPath)),
    }));
    if (R.isFailure(readFiles))
      return failReport(
        "Unable to read lean/proofseam/arith.lean or lean-toolchain"
      );
    const nonce = randomBytes(8).toString("hex");
    const rustInput = formatArithDiffRustInput(i.vectors);
    const leanScript = renderLeanArithDiffScript({
      arithLeanSource: readFiles.success.arith,
      vectors: i.vectors,
      leanSemantic: i.leanSemantic ?? "bounded",
      leanOpOverride: i.leanOpOverride,
      nonce,
    });
    const elanHome = sanitizedEnv()["ELAN_HOME"] ?? join(homedir(), ".elan");
    const leanBin = i.leanBin ?? join(elanHome, "bin", "lean");
    const cargoBin = i.cargoBin ?? "cargo";
    const timeoutMs = i.timeoutMs ?? 60_000;
    const targetDir = join(i.repoRoot, "rust", "target");
    const runRustArith = E.gen(function* () {
      const buildRes = yield* runToolchainProc({
        cmd: cargoBin,
        args: [
          "build",
          "--quiet",
          "--message-format=json",
          "--manifest-path",
          "rust/Cargo.toml",
          "--example",
          "arith_eval",
        ],
        cwd: i.repoRoot,
        env: {
          RUSTUP_TOOLCHAIN: RUST_TOOLCHAIN_CHANNEL,
          CARGO_TARGET_DIR: targetDir,
        },
        timeoutMs,
      });
      const execRes = extractCargoExampleExecutable({
        result: buildRes,
        exampleName: "arith_eval",
      });
      if (R.isFailure(execRes))
        return {
          code: 1,
          stdout: "",
          stderr: execRes.failure,
          ...(buildRes.timedOut === true ? { timedOut: true } : {}),
        };
      return yield* runToolchainProc({
        cmd: execRes.success,
        args: [],
        cwd: i.repoRoot,
        input: rustInput,
        timeoutMs,
      });
    });
    const [rustRes, leanRes] = yield* E.all(
      [
        runRustArith,
        runToolchainProc({
          cmd: leanBin,
          args: [...STRICT_LEAN_FLAGS, "--stdin"],
          cwd: leanDir,
          env: { ELAN_TOOLCHAIN: readFiles.success.toolchain },
          input: leanScript,
          timeoutMs,
        }),
      ],
      { concurrency: 2 }
    );
    const rustRows = parseRustArithDiffRows({
      result: rustRes,
      expectedCount: i.vectors.length,
    });
    if (R.isFailure(rustRows)) return failReport(rustRows.failure);
    const leanRows = parseFramedArithDiffRows({
      result: leanRes,
      nonce,
      expectedCount: i.vectors.length,
    });
    if (R.isFailure(leanRows)) return failReport(leanRows.failure);
    return evaluateArithDiff({
      vectors: i.vectors,
      leanRows: leanRows.success,
      rustRows: rustRows.success,
      toleranceUnits,
    });
  });
