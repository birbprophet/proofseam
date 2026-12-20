import { randomBytes } from "node:crypto";
import {
  existsSync,
  mkdirSync,
  mkdtempSync,
  readFileSync,
  rmSync,
  writeFileSync,
} from "node:fs";
import { delimiter, join } from "node:path";

import {
  type KernelAxiom,
  type Sha256Digest,
  sha256Digest,
  STANDARD_KERNEL_AXIOMS,
  theoremSignatureDigest,
} from "@proofseam/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Option from "effect/Option";
import * as Order from "effect/Order";
import * as Schema from "effect/Schema";
import * as Str from "effect/String";

import { classifyRustCompilerDiagnostics } from "./rust-diagnostics.ts";
import {
  findAncestorCargoConfig,
  isolatedTempRoot,
  RUST_LEAN_TOOLCHAIN,
  RUST_TOOLCHAIN_CHANNEL,
} from "./rust-guard.ts";
import {
  type ArithRustOp,
  type ConcreteDisagreement,
  expectedLeanStatement,
  type NoStdRustRealizationConfig,
  OP_META,
  type RequiredEquivTheorem,
  type ValidatedRustRequest,
} from "./rust-spec.ts";
import {
  cargoToml,
  probeToolchain,
  runProcAsync,
  rustVectorBin,
} from "./rust-toolchain.ts";
import type { ProcExecError } from "./rust-toolchain.ts";

const encJson = Schema.encodeSync(Schema.fromJsonString(Schema.Json));
const vecJson = Schema.fromJsonString(Schema.NullOr(Schema.String));
const decVec = Schema.decodeResult(vecJson);
const decOut = (s: string): string | null | undefined => {
  const r = decVec(s);
  return r._tag === "Success" ? r.success : undefined;
};

interface AuditedTheoremRow {
  readonly op: ArithRustOp;
  readonly name: string;
  readonly digest: Sha256Digest;
  readonly axioms: ReadonlyArray<KernelAxiom>;
}

export type FreshKernelOutcome =
  | {
      readonly _tag: "Proved";
      readonly extractionDigest: Sha256Digest;
      readonly theorems: ReadonlyArray<AuditedTheoremRow>;
      readonly allAxioms: ReadonlyArray<KernelAxiom>;
      readonly wasmChecked: true;
      readonly kernelVersion: string;
    }
  | {
      readonly _tag: "Failed";
      readonly reason: string;
      readonly extractionSucceeded: boolean;
      readonly extractionDigest: Sha256Digest | undefined;
      readonly proofPassed: boolean;
      readonly concreteDisagreements: ReadonlyArray<ConcreteDisagreement>;
      readonly wasmChecked: boolean;
    };

const normEDef = (fnName: string) =>
  `partial def ${fnName} : _root_.Lean.Expr → _root_.String\n  | .bvar i => s!"B{i}" | .sort u => s!"S({u})" | .const n ls => s!"C({n},{ls})"\n  | .app f a => s!"A({${fnName} f},{${fnName} a})" | .lam _ t b _ => s!"L({${fnName} t},{${fnName} b})"\n  | .forallE _ t b _ => s!"F({${fnName} t},{${fnName} b})" | .letE _ t v b _ => s!"E({${fnName} t},{${fnName} v},{${fnName} b})"\n  | .lit (.natVal n) => s!"N{n}" | .lit (.strVal s) => s!"Q{_root_.ByteArray.toList (_root_.String.toUTF8 s)}"\n  | .mdata _ e => ${fnName} e | .proj n i e => s!"P({n},{i},{${fnName} e})" | _ => "?"`;

const expectedScript = (i: {
  readonly nonce: string;
  readonly crateName: string;
  readonly aeneasModuleName: string;
  readonly thms: ReadonlyArray<RequiredEquivTheorem>;
}) => {
  const fnName = `psNormE${i.nonce}`;
  const expDefs = Arr.map(
    i.thms,
    (t, idx) =>
      `def psExp${i.nonce}x${String(idx)} : Prop := ${expectedLeanStatement({ crateName: i.crateName, op: t.op })}`
  );
  const items = Arr.join(
    Arr.map(
      i.thms,
      (t, idx) => `(\`${t.name}, \`psExp${i.nonce}x${String(idx)})`
    ),
    ", "
  );
  return `import Lean.CoreM\nimport ${i.aeneasModuleName}\nimport proofseam.arith\n${Arr.join(expDefs, "\n")}\n${normEDef(fnName)}\ndef psRunExp${i.nonce} : _root_.Lean.Core.CoreM _root_.Unit := do\n  let env ← _root_.Lean.MonadEnv.getEnv\n  for (nm, expNm) in ([${items}] : _root_.List (_root_.Lean.Name × _root_.Lean.Name)) do\n    match _root_.Lean.Environment.find? env expNm with\n    | some (.defnInfo expDi) =>\n      _root_.IO.println s!"EXP:${i.nonce}:{nm}:{${fnName} expDi.value}"\n    | _ => _root_.Lean.throwError s!"missing expected definition {nm}"\n  _root_.IO.println "EXP_DONE:${i.nonce}"\n#eval psRunExp${i.nonce}\n`;
};

export const renderRustAuditScript = (i: {
  readonly nonce: string;
  readonly aeneasModuleName: string;
  readonly crateName: string;
  readonly thms: ReadonlyArray<RequiredEquivTheorem>;
  readonly allowedAxioms: ReadonlyArray<KernelAxiom>;
  readonly expectedNorms?: ReadonlyMap<string, string>;
}): string => {
  const fnName = `psNormE${i.nonce}`;
  const items = Arr.join(
    Arr.map(
      i.thms,
      (t) => `(\`${t.name}, ${encJson(i.expectedNorms?.get(t.name) ?? "")})`
    ),
    ", "
  );
  const axList = Arr.join(
    Arr.map(i.allowedAxioms, (a) => `\`${a}`),
    ", "
  );
  return `import Lean.CoreM\nimport Lean.Meta.Basic\nimport Lean.Util.CollectAxioms\n${normEDef(fnName)}\ndef psRunAudit${i.nonce} : _root_.IO _root_.Unit := do\n  if _root_.List.isEmpty (← _root_.Lean.searchPathRef.get) then\n    _root_.Lean.initSearchPath (← _root_.Lean.findSysroot)\n  let env ← _root_.Lean.importModules #[{ module := \`${i.aeneasModuleName} }, { module := \`proofseam.arith }, { module := \`EquivProof }] {}\n  let ctx : _root_.Lean.Core.Context := { fileName := "AuditRun.lean", fileMap := _root_.Lean.FileMap.ofString "" }\n  let st : _root_.Lean.Core.State := { env := env }\n  let ((), _) ← _root_.Lean.Core.CoreM.toIO (do\n    let some aeneasIdx := _root_.Lean.Environment.getModuleIdx? env \`${i.aeneasModuleName} | _root_.Lean.throwError "missing module ${i.aeneasModuleName}"\n    let some arithIdx := _root_.Lean.Environment.getModuleIdx? env \`proofseam.arith | _root_.Lean.throwError "missing module proofseam.arith"\n    let some equivIdx := _root_.Lean.Environment.getModuleIdx? env \`EquivProof | _root_.Lean.throwError "missing module EquivProof"\n    let allowed : _root_.List _root_.Lean.Name := [${axList}]\n    for (nm, expectedNorm) in ([${items}] : _root_.List (_root_.Lean.Name × _root_.String)) do\n      if _root_.Lean.Environment.getModuleIdxFor? env nm != _root_.Option.some equivIdx then _root_.Lean.throwError s!"theorem not defined in EquivProof: {nm}"\n      let modName := if h : equivIdx.toNat < env.header.modules.size then env.header.modules[equivIdx].module else _root_.Lean.Name.anonymous\n      if modName != \`EquivProof then _root_.Lean.throwError s!"theorem not defined in EquivProof: {nm}"\n      match _root_.Lean.Environment.find? env nm with\n      | some (.thmInfo ti) =>\n        if !(_root_.List.isEmpty ti.levelParams) then _root_.Lean.throwError s!"universe polymorphic theorem {nm}"\n        let axs ← _root_.Lean.collectAxioms nm\n        for ax in axs do\n          if !(_root_.List.contains allowed ax) then _root_.Lean.throwError s!"unexpected axiom {ax}"\n        let actualNorm := ${fnName} ti.type\n        if expectedNorm != "" && actualNorm != expectedNorm then _root_.Lean.throwError s!"statement mismatch {nm}"\n        for c in _root_.Lean.Expr.getUsedConstants ti.type do\n          let cMod := _root_.Lean.Environment.getModuleIdxFor? env c\n          if cMod == _root_.Option.none || cMod == _root_.Option.some equivIdx then _root_.Lean.throwError s!"theorem type references EquivProof constant {c}"\n          if _root_.Lean.Name.getRoot c == \`${i.crateName} && cMod != _root_.Option.some aeneasIdx then _root_.Lean.throwError s!"crate constant not defined in ${i.aeneasModuleName}: {c}"\n          if _root_.Lean.Name.isPrefixOf \`Proofseam.Arith c && cMod != _root_.Option.some arithIdx then _root_.Lean.throwError s!"spec constant not defined in proofseam.arith: {c}"\n        let pp ← _root_.Lean.Meta.MetaM.run' do return _root_.Std.Format.pretty (← _root_.Lean.Meta.ppExpr ti.type)\n        _root_.IO.println s!"MOD:${i.nonce}:{nm}:{modName}"\n        _root_.IO.println s!"LVLS:${i.nonce}:{nm}:{_root_.List.length ti.levelParams}"\n        _root_.IO.println s!"AX:${i.nonce}:{nm}:{_root_.String.intercalate "," (_root_.Array.toList (_root_.Array.map _root_.ToString.toString axs))}"\n        _root_.IO.println s!"THM:${i.nonce}:{nm}:{actualNorm}"\n        _root_.IO.println s!"PP:${i.nonce}:{nm}:{_root_.String.replace pp "\\n" " "}"\n      | _ => _root_.Lean.throwError s!"missing theorem {nm}"\n    _root_.IO.println "DONE:${i.nonce}"\n  ) ctx st\n#eval psRunAudit${i.nonce}\n`;
};

const parseTaggedRows = (i: {
  readonly lines: ReadonlyArray<string>;
  readonly tag: string;
  readonly nonce: string;
  readonly allowedNames: ReadonlySet<string>;
}): Map<string, string> | undefined => {
  const prefix = `${i.tag}:${i.nonce}:`;
  const out = new Map<string, string>();
  for (const line of i.lines) {
    if (!Str.startsWith(prefix)(line)) continue;
    const rest = Str.slice(prefix.length)(line);
    const sepIdx = Option.getOrElse(Str.indexOf(":")(rest), () => -1);
    if (sepIdx <= 0) return undefined;
    const name = Str.slice(0, sepIdx)(rest);
    const val = Str.slice(sepIdx + 1)(rest);
    if (!i.allowedNames.has(name) || out.has(name)) return undefined;
    out.set(name, val);
  }
  return out.size === i.allowedNames.size ? out : undefined;
};

const failed = (
  reason: string,
  s: {
    readonly extractionSucceeded?: boolean;
    readonly extractionDigest?: Sha256Digest | undefined;
    readonly proofPassed?: boolean;
    readonly concreteDisagreements?: ReadonlyArray<ConcreteDisagreement>;
    readonly wasmChecked?: boolean;
  } = {}
): FreshKernelOutcome => ({
  _tag: "Failed",
  reason,
  extractionSucceeded: s.extractionSucceeded ?? false,
  extractionDigest: s.extractionDigest,
  proofPassed: s.proofPassed ?? false,
  concreteDisagreements: s.concreteDisagreements ?? [],
  wasmChecked: s.wasmChecked ?? false,
});

export const runFreshRustKernelVerification = Effect.fnUntraced(function* (i: {
  readonly cfg: NoStdRustRealizationConfig;
  readonly validated: ValidatedRustRequest;
  readonly arithSrc: string;
  readonly rustCode: string;
  readonly proofSrc: string;
}): Effect.fn.Return<FreshKernelOutcome, ProcExecError> {
  const { cfg, validated, arithSrc, rustCode, proofSrc } = i;
  if (validated.req.manifest.checkWasm32 === false)
    return failed("wasm32 check cannot be disabled for verified realization");
  const stage = mkdtempSync(join(isolatedTempRoot(), "proofseam-rust-"));
  const runBody = Effect.gen(function* () {
    const ancestorCargo = findAncestorCargoConfig(stage);
    if (ancestorCargo !== undefined)
      return failed("Forbidden ancestor .cargo config detected");
    const cargoHome = join(stage, "cargo-home");
    mkdirSync(cargoHome, { recursive: true, mode: 0o700 });
    const probed = yield* probeToolchain({ cfg, stage, cargoHome });
    if ("err" in probed) return failed(probed.err);
    const { lean, kernelVersion, checker, cargo, charon, aeneas, leanPaths } =
      probed.ok;
    const crateDir = join(stage, "crate");
    const leanOut = join(stage, "lean_out");
    const psDir = join(leanOut, "proofseam");
    mkdirSync(join(crateDir, "src", "bin"), { recursive: true });
    mkdirSync(psDir, { recursive: true });
    const cargoPath = join(crateDir, "Cargo.toml");
    writeFileSync(cargoPath, cargoToml(validated.req.manifest.crateName));
    writeFileSync(join(crateDir, "src", "lib.rs"), rustCode);
    writeFileSync(
      join(crateDir, "src", "bin", "vec_eval.rs"),
      rustVectorBin({
        crateName: validated.req.manifest.crateName,
        ops: validated.req.manifest.ops,
      })
    );
    const arithFile = join(psDir, "arith.lean");
    writeFileSync(arithFile, arithSrc);
    const freshArithEnv = {
      ELAN_TOOLCHAIN: RUST_LEAN_TOOLCHAIN,
      LEAN_PATH: leanOut,
    };
    const clipEnv = {
      RUSTUP_TOOLCHAIN: RUST_TOOLCHAIN_CHANNEL,
      CARGO_HOME: cargoHome,
      CARGO_TARGET_DIR: join(stage, "target-clippy"),
    };
    const wasmEnv = {
      RUSTUP_TOOLCHAIN: RUST_TOOLCHAIN_CHANNEL,
      CARGO_HOME: cargoHome,
      CARGO_TARGET_DIR: join(stage, "target-wasm"),
    };
    const charonEnv = {
      RUSTUP_TOOLCHAIN: RUST_TOOLCHAIN_CHANNEL,
      CARGO_HOME: cargoHome,
      CARGO_TARGET_DIR: join(stage, "target-charon"),
    };
    const llbc = join(stage, `${validated.req.manifest.crateName}.llbc`);
    const [clip, wasm, cArith, ch] = yield* Effect.all(
      [
        runProcAsync({
          cmd: cargo,
          args: [
            "clippy",
            "--lib",
            "--manifest-path",
            cargoPath,
            "--",
            "-D",
            "warnings",
          ],
          cwd: stage,
          env: clipEnv,
        }),
        runProcAsync({
          cmd: cargo,
          args: [
            "check",
            "--lib",
            "--target",
            "wasm32-unknown-unknown",
            "--manifest-path",
            cargoPath,
          ],
          cwd: stage,
          env: wasmEnv,
        }),
        runProcAsync({
          cmd: lean,
          args: [
            "-DwarningAsError=true",
            "-DautoImplicit=false",
            "-R",
            leanOut,
            "-o",
            join(psDir, "arith.olean"),
            arithFile,
          ],
          cwd: leanOut,
          env: freshArithEnv,
        }),
        runProcAsync({
          cmd: charon,
          args: [
            "cargo",
            "--preset=aeneas",
            `--dest-file=${llbc}`,
            "--",
            "--manifest-path",
            cargoPath,
            "--lib",
          ],
          cwd: stage,
          env: charonEnv,
        }),
      ],
      { concurrency: 4 }
    );
    if (clip.code !== 0) {
      const deadCode = classifyRustCompilerDiagnostics(clip.stderr);
      const deadSummary =
        deadCode.length > 0
          ? ` [${Arr.join(
              Arr.map(deadCode, (d) => `${d.code}:${d.symbol ?? "unknown"}`),
              ", "
            )}]`
          : "";
      return failed(
        `Rust clippy failed${deadSummary}: ${Str.trim(clip.stderr)}`
      );
    }
    if (wasm.code !== 0)
      return failed(`wasm32 check failed: ${Str.trim(wasm.stderr)}`);
    const wasmChecked = true;
    if (cArith.code !== 0)
      return failed(
        `Fresh Proofseam.Arith compile failed: ${Str.trim(cArith.stderr)}`,
        { wasmChecked }
      );
    if (ch.code !== 0)
      return failed(`Charon extraction failed: ${Str.trim(ch.stderr)}`, {
        wasmChecked,
      });
    const [chkArith, ae] = yield* Effect.all(
      [
        runProcAsync({
          cmd: checker,
          args: ["proofseam.arith"],
          cwd: leanOut,
          env: freshArithEnv,
        }),
        runProcAsync({
          cmd: aeneas,
          args: ["-backend", "lean", "-dest", leanOut, llbc],
          cwd: stage,
        }),
      ],
      { concurrency: 2 }
    );
    if (chkArith.code !== 0)
      return failed(
        `leanchecker replay failed (proofseam.arith): ${Str.trim(chkArith.stderr)}`,
        { wasmChecked }
      );
    const extFile = join(
      leanOut,
      `${validated.req.manifest.aeneasModuleName}.lean`
    );
    if (ae.code !== 0 || !existsSync(extFile))
      return failed(`Aeneas translation failed: ${Str.trim(ae.stderr)}`, {
        wasmChecked,
      });
    const extractionDigest = sha256Digest(
      encJson([
        "proofseam:aeneas-extraction/1",
        sha256Digest(readFileSync(llbc)),
        sha256Digest(readFileSync(extFile, "utf8")),
      ])
    );
    const st = {
      extractionSucceeded: true,
      extractionDigest,
      wasmChecked,
    };
    const leanEnv = {
      ELAN_TOOLCHAIN: RUST_LEAN_TOOLCHAIN,
      LEAN_PATH: Arr.join([leanOut, ...leanPaths], delimiter),
    };
    const cExt = yield* runProcAsync({
      cmd: lean,
      args: [
        "-R",
        leanOut,
        "-o",
        join(leanOut, `${validated.req.manifest.aeneasModuleName}.olean`),
        extFile,
      ],
      cwd: leanOut,
      env: leanEnv,
    });
    if (cExt.code !== 0)
      return failed(`Aeneas Lean compile failed: ${Str.trim(cExt.stderr)}`, st);
    const allowedPolicy =
      validated.req.manifest.allowedAxioms ?? STANDARD_KERNEL_AXIOMS;
    const allowedSet = new Set<string>(allowedPolicy);
    const nonce = randomBytes(8).toString("hex");
    const equivFile = join(leanOut, "EquivProof.lean");
    const expFile = join(leanOut, "ExpectedRun.lean");
    const audFile = join(leanOut, "AuditRun.lean");
    writeFileSync(equivFile, proofSrc);
    writeFileSync(
      expFile,
      expectedScript({
        nonce,
        crateName: validated.req.manifest.crateName,
        aeneasModuleName: validated.req.manifest.aeneasModuleName,
        thms: validated.req.manifest.requiredTheorems,
      })
    );
    const [cEq, expRes] = yield* Effect.all(
      [
        runProcAsync({
          cmd: lean,
          args: [
            "-DwarningAsError=true",
            "-DautoImplicit=false",
            "-R",
            leanOut,
            "-o",
            join(leanOut, "EquivProof.olean"),
            equivFile,
          ],
          cwd: leanOut,
          env: leanEnv,
        }),
        runProcAsync({
          cmd: lean,
          args: [expFile],
          cwd: leanOut,
          env: leanEnv,
        }),
      ],
      { concurrency: 2 }
    );
    if (cEq.code !== 0)
      return failed(
        `Universal equality proof failed: ${Str.trim(`${cEq.stderr}\n${cEq.stdout}`)}`,
        st
      );
    if (expRes.code !== 0 || !Str.includes(`EXP_DONE:${nonce}`)(expRes.stdout))
      return failed(
        `Expected statement audit failed: ${Str.trim(`${expRes.stderr}\n${expRes.stdout}`)}`,
        st
      );
    const reqNames = new Set(
      Arr.map(validated.req.manifest.requiredTheorems, (t) => t.name)
    );
    const expLines = Str.split("\n")(Str.trim(expRes.stdout));
    const expMap = parseTaggedRows({
      lines: expLines,
      tag: "EXP",
      nonce,
      allowedNames: reqNames,
    });
    if (expMap === undefined)
      return failed(
        "Expected statement audit failed: missing or duplicate expected row",
        st
      );
    for (const reqThm of validated.req.manifest.requiredTheorems) {
      const expectedNorm = expMap.get(reqThm.name) ?? "";
      if (expectedNorm === "" || Str.includes("?")(expectedNorm))
        return failed(
          `Expected statement audit failed: invalid expected statement ${reqThm.name}`,
          st
        );
    }
    writeFileSync(
      audFile,
      renderRustAuditScript({
        nonce,
        aeneasModuleName: validated.req.manifest.aeneasModuleName,
        crateName: validated.req.manifest.crateName,
        thms: validated.req.manifest.requiredTheorems,
        allowedAxioms: allowedPolicy,
        expectedNorms: expMap,
      })
    );
    const parallelRes = yield* Effect.result(
      Effect.all(
        [
          runProcAsync({
            cmd: lean,
            args: [audFile],
            cwd: leanOut,
            env: leanEnv,
          }).pipe(
            Effect.filterOrFail(
              (res) =>
                res.code === 0 && Str.includes(`DONE:${nonce}`)(res.stdout),
              (res) =>
                `Theorem kernel audit failed: ${Str.trim(`${res.stderr}\n${res.stdout}`)}`
            )
          ),
          runProcAsync({
            cmd: checker,
            args: ["EquivProof"],
            cwd: leanOut,
            env: leanEnv,
          }).pipe(
            Effect.filterOrFail(
              (res) => res.code === 0,
              (res) =>
                `leanchecker replay failed (EquivProof): ${Str.trim(res.stderr)}`
            )
          ),
        ],
        { concurrency: 2 }
      )
    );
    if (parallelRes._tag === "Failure") {
      const f = parallelRes.failure;
      return failed(f instanceof Error ? f.message : f, st);
    }
    const [audRes] = parallelRes.success;
    const audLines = Str.split("\n")(Str.trim(audRes.stdout));
    const thmMap = parseTaggedRows({
      lines: audLines,
      tag: "THM",
      nonce,
      allowedNames: reqNames,
    });
    const modMap = parseTaggedRows({
      lines: audLines,
      tag: "MOD",
      nonce,
      allowedNames: reqNames,
    });
    const lvlsMap = parseTaggedRows({
      lines: audLines,
      tag: "LVLS",
      nonce,
      allowedNames: reqNames,
    });
    const axMap = parseTaggedRows({
      lines: audLines,
      tag: "AX",
      nonce,
      allowedNames: reqNames,
    });
    const ppMap = parseTaggedRows({
      lines: audLines,
      tag: "PP",
      nonce,
      allowedNames: reqNames,
    });
    if (
      thmMap === undefined ||
      modMap === undefined ||
      lvlsMap === undefined ||
      axMap === undefined ||
      ppMap === undefined
    )
      return failed(
        "Theorem kernel audit failed: missing or duplicate audit row",
        st
      );
    const allAxioms: Array<KernelAxiom> = [];
    const theorems: Array<AuditedTheoremRow> = [];
    for (const reqThm of validated.req.manifest.requiredTheorems) {
      if (modMap.get(reqThm.name) !== "EquivProof")
        return failed(
          `Theorem kernel audit failed: theorem not defined in EquivProof: ${reqThm.name}`,
          st
        );
      if (lvlsMap.get(reqThm.name) !== "0")
        return failed(
          `Theorem kernel audit failed: universe polymorphic theorem ${reqThm.name}`,
          st
        );
      const expectedNorm = expMap.get(reqThm.name) ?? "";
      const actualNorm = thmMap.get(reqThm.name) ?? "";
      if (
        expectedNorm === "" ||
        actualNorm === "" ||
        actualNorm !== expectedNorm ||
        Str.includes("?")(expectedNorm) ||
        Str.includes("?")(actualNorm)
      )
        return failed(
          `Theorem kernel audit failed: statement mismatch ${reqThm.name}`,
          st
        );
      const axRaw = axMap.get(reqThm.name) ?? "";
      const rawAxs = axRaw === "" ? [] : Str.split(",")(axRaw);
      const stmt = ppMap.get(reqThm.name) ?? "";
      const axs: Array<KernelAxiom> = [];
      for (const a of rawAxs) {
        if (
          (a === "propext" || a === "Classical.choice" || a === "Quot.sound") &&
          allowedSet.has(a)
        ) {
          axs.push(a);
          allAxioms.push(a);
        } else if (a !== "")
          return failed(
            `Theorem kernel audit failed: unexpected axiom ${a}`,
            st
          );
      }
      theorems.push({
        op: reqThm.op,
        name: reqThm.name,
        digest: theoremSignatureDigest({
          name: reqThm.name,
          statementHash: sha256Digest(actualNorm),
          statement: stmt,
          allowedAxioms: axs,
        }),
        axioms: Arr.dedupe(Arr.sort(axs, Order.String)),
      });
    }
    const stdin = `${Arr.join(
      Arr.map(validated.parsedVectors, (v) => `${v.op} ${v.a} ${v.b}`),
      "\n"
    )}\n`;
    const lLines = Arr.map(validated.parsedVectors, (v) => {
      const [, l, opt] = OP_META[v.op];
      return opt
        ? `  IO.println (match ${l} ${v.a} ${v.b} with | none => "null" | some n => s!"\\"{n}\\"")`
        : `  IO.println s!"\\"{${l} ${v.a} ${v.b}}\\""`;
    });
    const [rRun, lRun] = yield* Effect.all(
      [
        runProcAsync({
          cmd: cargo,
          args: [
            "run",
            "--quiet",
            "--bin",
            "vec_eval",
            "--manifest-path",
            cargoPath,
          ],
          cwd: stage,
          env: clipEnv,
          input: stdin,
        }),
        runProcAsync({
          cmd: lean,
          args: ["--stdin"],
          cwd: leanOut,
          env: freshArithEnv,
          input: `import proofseam.arith\n#eval show IO Unit from do\n${Arr.join(lLines, "\n")}\n`,
        }),
      ],
      { concurrency: 2 }
    );
    const rOuts = Str.split("\n")(Str.trim(rRun.stdout));
    const lOuts = Str.split("\n")(Str.trim(lRun.stdout));
    const disagreements: Array<ConcreteDisagreement> = [];
    for (const [idx, pv] of validated.parsedVectors.entries()) {
      const ro = rOuts[idx] ?? "";
      const lo = lOuts[idx] ?? "";
      const exp = decOut(pv.vector.expectedJson);
      if (exp === undefined || decOut(ro) !== exp || decOut(lo) !== exp)
        disagreements.push({
          caseId: pv.vector.caseId,
          inputJson: pv.vector.inputJson,
          expectedJson: pv.vector.expectedJson,
          rustOutputJson: ro,
          leanOutputJson: lo,
        });
    }
    if (
      disagreements.length > 0 ||
      rRun.code !== 0 ||
      lRun.code !== 0 ||
      rOuts.length !== validated.parsedVectors.length ||
      lOuts.length !== validated.parsedVectors.length
    )
      return failed("Concrete differential vector disagreement", {
        ...st,
        concreteDisagreements: disagreements,
        proofPassed: true,
      });
    return {
      _tag: "Proved",
      extractionDigest,
      theorems,
      allAxioms: Arr.dedupe(Arr.sort(allAxioms, Order.String)),
      wasmChecked: true,
      kernelVersion,
    } satisfies FreshKernelOutcome;
  });
  return yield* runBody.pipe(
    Effect.ensuring(
      Effect.sync(() => {
        rmSync(stage, { recursive: true, force: true });
      })
    )
  );
});
