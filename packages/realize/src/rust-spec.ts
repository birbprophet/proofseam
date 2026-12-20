import {
  existsSync,
  mkdirSync,
  mkdtempSync,
  readFileSync,
  realpathSync,
  rmSync,
} from "node:fs";
import { dirname, join, resolve, sep } from "node:path";

import {
  type CaseId,
  ConformanceVector,
  KernelAxiom,
  Sha256Digest,
  WellFormedString,
} from "@proofseam/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Order from "effect/Order";
import * as Result from "effect/Result";
import * as Schema from "effect/Schema";
import * as SchemaIssue from "effect/SchemaIssue";
import * as Str from "effect/String";

import { writeAtomicFile } from "./differential.ts";
import { runProcAsync } from "./proc.ts";
import {
  elanBin,
  isolatedTempRoot,
  probeLeanBinary,
  resolveInsideWorkspace,
  RUST_LEAN_TOOLCHAIN,
} from "./rust-guard.ts";

const U64_MAX = (1n << 64n) - 1n;
const RESERVED_CRATES = new Set([
  "equiv_proof",
  "audit_run",
  "expected_run",
  "proofseam",
  "aeneas",
  "core",
  "std",
  "alloc",
]);
const RESERVED_MODULES = new Set([
  "equiv_proof",
  "equivproof",
  "audit_run",
  "auditrun",
  "expected_run",
  "expectedrun",
  "proofseam",
  "aeneas",
  "lean",
  "init",
  "std",
]);

const LeanIdent = WellFormedString.check(
  Schema.isPattern(/^[A-Za-z_][A-Za-z0-9_']*(\.[A-Za-z_][A-Za-z0-9_']*)*$/)
);
const RustCrateName = WellFormedString.check(
  Schema.isPattern(/^[a-z][a-z0-9_]*$/)
);
const U64Dec = Schema.String.check(
  Schema.makeFilter(
    (v) => /^(?:0|[1-9]\d*)$/u.test(v) && v.length <= 20 && BigInt(v) <= U64_MAX
  )
);

export const ArithRustOp = Schema.Literals([
  "checkedAddU64",
  "checkedSubU64",
  "checkedMulU64",
  "checkedDivU64",
  "saturatingAddU64",
  "saturatingSubU64",
  "saturatingMulU64",
]);
export type ArithRustOp = typeof ArithRustOp.Type;

export const OP_META = {
  checkedAddU64: [
    "checked_add_u64",
    "_root_.Proofseam.Arith.checkedAdd _root_.Proofseam.Arith.maxU64",
    true,
  ],
  checkedSubU64: ["checked_sub_u64", "_root_.Proofseam.Arith.checkedSub", true],
  checkedMulU64: [
    "checked_mul_u64",
    "_root_.Proofseam.Arith.checkedMul _root_.Proofseam.Arith.maxU64",
    true,
  ],
  checkedDivU64: ["checked_div_u64", "_root_.Proofseam.Arith.checkedDiv", true],
  saturatingAddU64: [
    "saturating_add_u64",
    "_root_.Proofseam.Arith.saturatingAdd _root_.Proofseam.Arith.maxU64",
    false,
  ],
  saturatingSubU64: [
    "saturating_sub_u64",
    "_root_.Proofseam.Arith.saturatingSub",
    false,
  ],
  saturatingMulU64: [
    "saturating_mul_u64",
    "_root_.Proofseam.Arith.saturatingMul _root_.Proofseam.Arith.maxU64",
    false,
  ],
} as const satisfies Record<ArithRustOp, readonly [string, string, boolean]>;

export const expectedLeanStatement = (i: {
  readonly crateName: string;
  readonly op: ArithRustOp;
}): string => {
  const [rustFn, leanSpec, isOpt] = OP_META[i.op];
  return isOpt
    ? `∀ (a b : _root_.Aeneas.Std.U64), _root_.${i.crateName}.${rustFn} a b = _root_.Aeneas.Std.Result.ok ((${leanSpec} a.val b.val).map (fun n => ⟨_root_.BitVec.ofNat 64 n⟩))`
    : `∀ (a b : _root_.Aeneas.Std.U64), _root_.${i.crateName}.${rustFn} a b = _root_.Aeneas.Std.Result.ok ⟨_root_.BitVec.ofNat 64 (${leanSpec} a.val b.val)⟩`;
};

export const RequiredEquivTheorem = Schema.Struct({
  op: ArithRustOp,
  name: LeanIdent,
});
export type RequiredEquivTheorem = typeof RequiredEquivTheorem.Type;

export const RustCoveragePolicy = Schema.Literals(["strict", "disclose"]);
export type RustCoveragePolicy = typeof RustCoveragePolicy.Type;

export const RustKernelManifest = Schema.Struct({
  ops: Schema.NonEmptyArray(ArithRustOp),
  crateName: RustCrateName,
  aeneasModuleName: LeanIdent,
  equivalenceProofPath: WellFormedString,
  requiredTheorems: Schema.NonEmptyArray(RequiredEquivTheorem),
  allowedAxioms: KernelAxiom.pipe(Schema.Array, Schema.optionalKey),
  assuranceRelativePath: Schema.optionalKey(WellFormedString),
  checkWasm32: Schema.optionalKey(Schema.Boolean),
  coveragePolicy: Schema.optionalKey(RustCoveragePolicy),
});
export type RustKernelManifest = typeof RustKernelManifest.Type;

export const RealizeRustRequest = Schema.Struct({
  moduleName: WellFormedString,
  relativePath: WellFormedString,
  vectors: Schema.NonEmptyArray(ConformanceVector),
  manifest: RustKernelManifest,
  expectedSpecHash: Schema.optionalKey(Sha256Digest),
  allowedExternalDeps: WellFormedString.pipe(Schema.Array, Schema.optionalKey),
});
export type RealizeRustRequest = typeof RealizeRustRequest.Type;

const VectorInput = Schema.fromJsonString(
  Schema.Struct({ op: ArithRustOp, a: U64Dec, b: U64Dec })
);
const VectorOptOut = U64Dec.pipe(Schema.NullOr, Schema.fromJsonString);
const VectorU64Out = Schema.fromJsonString(U64Dec);

interface ExpectedToolchainPinsConfig {
  readonly leanCommit?: string | undefined;
  readonly charonCommit?: string | undefined;
  readonly aeneasVersion?: string | undefined;
}

export interface NoStdRustRealizationConfig {
  readonly workspaceRoot: string;
  readonly leanBinary?: string;
  readonly lakeBinary?: string;
  readonly leancheckerBinary?: string;
  readonly lakeDirectory?: string;
  readonly charonBinary?: string;
  readonly aeneasBinary?: string;
  readonly aeneasLakePackagesDir?: string;
  readonly cargoBinary?: string;
  readonly expectedToolchainPins?: ExpectedToolchainPinsConfig | undefined;
}

export interface ConcreteDisagreement {
  readonly caseId: CaseId;
  readonly inputJson: string;
  readonly expectedJson: string;
  readonly rustOutputJson: string;
  readonly leanOutputJson: string;
}

export interface ValidatedRustRequest {
  readonly req: RealizeRustRequest;
  readonly outPath: string;
  readonly proofPath: string;
  readonly assurancePath: string | undefined;
  readonly parsedVectors: ReadonlyArray<{
    readonly vector: ConformanceVector;
    readonly op: ArithRustOp;
    readonly a: string;
    readonly b: string;
  }>;
}

const vecOrd = Order.mapInput(Order.String, (v: ConformanceVector) => v.caseId);
const hasDup = (xs: ReadonlyArray<string>) => new Set(xs).size !== xs.length;

const defaultIssueFmt = SchemaIssue.makeFormatterDefault();
const cleanWs = (s: string): string =>
  Str.trim(Str.replace(/(?:\\[rnt]|\s)+/gu, " ")(s));
const formatBracketPath = (s: string): string => {
  let out = "";
  let cursor = 0;
  for (const match of Str.matchAll(
    /\bat ((?:\[(?:"(?:[^"\\]|\\.)*"|\d+)\])+)/gu
  )(s)) {
    const start = match.index ?? cursor;
    const chain = match[1] ?? "";
    out += Str.slice(cursor, start)(s);
    const segs: Array<string> = [];
    for (const hit of Str.matchAll(/\[(?:"((?:[^"\\]|\\.)*)"|(\d+))\]/gu)(
      chain
    )) {
      segs.push(hit[1] ?? hit[2] ?? "");
    }
    out += `at ${Arr.join(segs, ".")}`;
    cursor = start + match[0].length;
  }
  return `${out}${Str.slice(cursor)(s)}`;
};

export const formatSchemaIssueSummary = (err: Schema.SchemaError): string => {
  const formatted = cleanWs(formatBracketPath(defaultIssueFmt(err.issue)));
  return formatted.length > 240
    ? `${Str.slice(0, 237)(formatted)}...`
    : formatted;
};

export const extractSchemaIssueFieldPath = (
  err: Schema.SchemaError
): string | undefined => {
  const formatted = cleanWs(formatBracketPath(defaultIssueFmt(err.issue)));
  const hit = /\bat\s+([^\s,;()]+)(?:\s|$)/u.exec(formatted);
  return hit?.[1];
};

export const validateRustRequest = (i: {
  readonly raw: unknown;
  readonly root: string;
}): Result.Result<ValidatedRustRequest, string> => {
  const dec = Schema.decodeUnknownResult(RealizeRustRequest)(i.raw, {
    onExcessProperty: "error",
  });
  if (Result.isFailure(dec)) {
    const detail = formatSchemaIssueSummary(dec.failure);
    return Result.fail(
      detail === ""
        ? "Invalid request or forbidden caller proof flag"
        : `Invalid request or forbidden caller proof flag: ${detail}`
    );
  }
  const req = dec.success;
  if (RESERVED_CRATES.has(req.manifest.crateName))
    return Result.fail("Reserved crateName rejected");
  const rootMod = Str.toLowerCase(
    Str.split(".")(req.manifest.aeneasModuleName)[0]
  );
  if (RESERVED_MODULES.has(rootMod))
    return Result.fail("Reserved aeneasModuleName rejected");
  if (req.manifest.checkWasm32 === false)
    return Result.fail(
      "wasm32 check cannot be disabled for verified realization"
    );
  if (hasDup(req.manifest.ops)) return Result.fail("Duplicate ops in manifest");
  if (hasDup(Arr.map(req.vectors, (v) => v.caseId)))
    return Result.fail("Duplicate conformance vector case IDs");
  if (hasDup(Arr.map(req.manifest.requiredTheorems, (t) => t.name)))
    return Result.fail("Duplicate required theorem names");
  if (hasDup(Arr.map(req.manifest.requiredTheorems, (t) => t.op)))
    return Result.fail("Duplicate required theorem op");
  const opSet = new Set(req.manifest.ops);
  const thmOpSet = new Set(Arr.map(req.manifest.requiredTheorems, (t) => t.op));
  for (const op of req.manifest.ops) {
    if (!thmOpSet.has(op))
      return Result.fail(`Missing required theorem for op ${op}`);
  }
  for (const t of req.manifest.requiredTheorems) {
    if (!opSet.has(t.op))
      return Result.fail(`Required theorem references unlisted op ${t.op}`);
  }
  if (
    req.manifest.allowedAxioms !== undefined &&
    hasDup(req.manifest.allowedAxioms)
  )
    return Result.fail("Duplicate allowedAxioms in manifest");
  if (req.allowedExternalDeps !== undefined && hasDup(req.allowedExternalDeps))
    return Result.fail("Duplicate allowedExternalDeps");
  const outPath = resolveInsideWorkspace({
    root: i.root,
    relPath: req.relativePath,
  });
  const proofPath = resolveInsideWorkspace({
    root: i.root,
    relPath: req.manifest.equivalenceProofPath,
  });
  const realRoot = existsSync(i.root) ? realpathSync(i.root) : resolve(i.root);
  if (
    outPath === undefined ||
    !(
      outPath === resolve(realRoot, "lib.rs") ||
      Str.endsWith(`${sep}lib.rs`)(outPath)
    )
  )
    return Result.fail("Rust output path must be a crate root lib.rs");
  if (
    proofPath === undefined ||
    !Str.endsWith(".lean")(proofPath) ||
    !existsSync(proofPath)
  )
    return Result.fail("Missing or invalid equivalence proof path");
  let assurancePath: string | undefined;
  if (req.manifest.assuranceRelativePath !== undefined) {
    assurancePath = resolveInsideWorkspace({
      root: i.root,
      relPath: req.manifest.assuranceRelativePath,
    });
    if (
      assurancePath === undefined ||
      !Str.endsWith(".json")(assurancePath) ||
      assurancePath === outPath
    )
      return Result.fail("Invalid assurance.json path");
  }
  const parsedVectors: Array<ValidatedRustRequest["parsedVectors"][number]> =
    [];
  for (const v of Arr.sort(req.vectors, vecOrd)) {
    const inp = Schema.decodeResult(VectorInput)(v.inputJson);
    if (Result.isFailure(inp) || !opSet.has(inp.success.op))
      return Result.fail(`Invalid vector input for ${v.caseId}`);
    const outS = OP_META[inp.success.op][2] ? VectorOptOut : VectorU64Out;
    if (Result.isFailure(Schema.decodeResult(outS)(v.expectedJson)))
      return Result.fail(`Invalid vector expected output for ${v.caseId}`);
    parsedVectors.push({
      vector: v,
      op: inp.success.op,
      a: inp.success.a,
      b: inp.success.b,
    });
  }
  return Result.succeed({
    req,
    outPath,
    proofPath,
    assurancePath,
    parsedVectors,
  });
};

export class RustSpecError extends Schema.TaggedError<
  RustSpecError,
  { readonly brand: unique symbol }
>()("RustSpecError", {
  code: Schema.Literals(["missing-source", "toolchain", "io", "emit"]),
  message: Schema.String,
}) {}

const specError = (code: RustSpecError["code"], message: string) =>
  RustSpecError.make({ code, message });
const errMsg = (err: unknown) =>
  err instanceof Error ? err.message : String(err);

export const emitArithRustFromLean = (i: {
  readonly cfg: NoStdRustRealizationConfig;
  readonly ops: ReadonlyArray<ArithRustOp>;
}): Effect.Effect<string, RustSpecError> =>
  Effect.gen(function* () {
    const root = resolve(i.cfg.workspaceRoot);
    const lakeRel = i.cfg.lakeDirectory ?? "lean";
    const arithPath = resolveInsideWorkspace({
      root,
      relPath: join(lakeRel, "proofseam", "arith.lean"),
    });
    const emitPath = resolveInsideWorkspace({
      root,
      relPath: join(lakeRel, "proofseam", "rustemit.lean"),
    });
    if (
      arithPath === undefined ||
      emitPath === undefined ||
      !existsSync(arithPath) ||
      !existsSync(emitPath)
    )
      return yield* specError(
        "missing-source",
        "Canonical proofseam arith/rustemit Lean sources missing"
      );
    const leanInfo = yield* probeLeanBinary({
      leanSpec: i.cfg.leanBinary ?? elanBin("lean"),
      cwd: dirname(arithPath),
    });
    if (leanInfo === undefined)
      return yield* specError(
        "toolchain",
        "Lean 4.36.0 provenance check failed"
      );
    const stage = yield* Effect.try({
      try: () => mkdtempSync(join(isolatedTempRoot(), "proofseam-emit-")),
      catch: (err) => specError("io", errMsg(err)),
    });
    const emit = Effect.gen(function* () {
      const psDir = join(stage, "proofseam");
      const stageArith = join(psDir, "arith.lean");
      const stageEmit = join(psDir, "rustemit.lean");
      const [arithSrc, emitSrc] = yield* Effect.try({
        try: () => {
          mkdirSync(psDir, { recursive: true });
          return [
            readFileSync(arithPath, "utf8"),
            readFileSync(emitPath, "utf8"),
          ] as const;
        },
        catch: (err) => specError("io", errMsg(err)),
      });
      const wroteArith = yield* writeAtomicFile({
        path: stageArith,
        data: arithSrc,
      });
      const wroteEmit = yield* writeAtomicFile({
        path: stageEmit,
        data: emitSrc,
      });
      if (!wroteArith || !wroteEmit)
        return yield* specError("io", "Failed to stage Lean emitter sources");
      const env = { ELAN_TOOLCHAIN: RUST_LEAN_TOOLCHAIN, LEAN_PATH: stage };
      yield* Effect.forEach(
        [
          [stageArith, join(psDir, "arith.olean")],
          [stageEmit, join(psDir, "rustemit.olean")],
        ] as const,
        ([src, out]) =>
          runProcAsync({
            cmd: leanInfo.binary,
            args: [
              "-DwarningAsError=true",
              "-DautoImplicit=false",
              "-R",
              stage,
              "-o",
              out,
              src,
            ],
            cwd: stage,
            env,
          }).pipe(
            Effect.catch((err) =>
              Effect.succeed({ code: 1, stdout: "", stderr: err.message })
            ),
            Effect.flatMap((c) =>
              c.code === 0
                ? Effect.void
                : Effect.fail(
                    specError(
                      "emit",
                      `Fresh Lean emitter build failed: ${Str.trim(c.stderr)}`
                    )
                  )
            )
          ),
        { concurrency: 1 }
      );
      const list = Arr.join(
        Arr.map(i.ops, (o) => `.${o}`),
        ", "
      );
      const input = `import proofseam.rustemit\n#eval show IO Unit from do\n  match Proofseam.RustEmit.emitArithModule [${list}] with\n  | .ok code => IO.print code\n  | .error e => throw <| IO.userError e\n`;
      const res = yield* runProcAsync({
        cmd: leanInfo.binary,
        args: ["--stdin"],
        cwd: stage,
        env,
        input,
      }).pipe(
        Effect.catch((err) =>
          Effect.succeed({ code: 1, stdout: "", stderr: err.message })
        )
      );
      if (res.code !== 0)
        return yield* specError(
          "emit",
          `Lean Rust emission failed: ${Str.trim(res.stderr)}`
        );
      return res.stdout;
    });
    return yield* emit.pipe(
      Effect.ensuring(
        Effect.sync(() => {
          rmSync(stage, { recursive: true, force: true });
        })
      )
    );
  });
