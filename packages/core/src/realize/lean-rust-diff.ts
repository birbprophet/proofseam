import { randomBytes } from "node:crypto";
import { homedir } from "node:os";
import { join } from "node:path";

import * as E from "effect/Effect";
import * as R from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { readUtf8Strict } from "../strict-utf8.ts";
import { runToolchainProc } from "./lean-root-audit.ts";
import { evaluateArithDiff } from "./lean-rust-diff/evaluate.ts";
import {
  extractCargoExampleExecutable,
  formatArithDiffRustInput,
  parseFramedArithDiffRows,
  parseRustArithDiffRows,
  renderLeanArithDiffScript,
} from "./lean-rust-diff/protocol.ts";
import {
  type ArithDiffOp,
  type ArithDiffSemantic,
  ArithDiffVector,
  type LeanRustArithDiffReport,
  maxForWidth,
} from "./lean-rust-diff/types.ts";
import { sanitizedEnv } from "./proc.ts";
import { STRICT_LEAN_FLAGS } from "./rust-crate-lean-scripts.ts";
import { RUST_TOOLCHAIN_CHANNEL } from "./rust-guard.ts";

export {
  buildBoundaryArithVectors,
  evaluateArithDiff,
} from "./lean-rust-diff/evaluate.ts";
export {
  extractCargoExampleExecutable,
  formatArithDiffRustInput,
  parseFramedArithDiffRows,
  parseRustArithDiffRows,
  renderLeanArithDiffScript,
} from "./lean-rust-diff/protocol.ts";
export {
  ArithDiffMismatch,
  ArithDiffMismatchKind,
  ArithDiffMode,
  ArithDiffOp,
  ArithDiffSemantic,
  ArithDiffVector,
  ArithDiffWidth,
  LeanRustArithDiffReport,
  maxForWidth,
} from "./lean-rust-diff/types.ts";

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
