import { createHash, randomBytes } from "node:crypto";
import {
  existsSync,
  mkdirSync,
  mkdtempSync,
  readFileSync,
  rmSync,
} from "node:fs";
import { delimiter, join } from "node:path";

import * as A from "effect/Array";
import * as E from "effect/Effect";
import * as Fiber from "effect/Fiber";
import * as Option from "effect/Option";
import * as Order from "effect/Order";
import * as R from "effect/Result";
import type * as Scope from "effect/Scope";
import * as Semaphore from "effect/Semaphore";
import * as S from "effect/String";

import * as C from "../contract/index.ts";
import { readUtf8Strict } from "../strict-utf8.ts";
import {
  byKey,
  type ProcResult,
  runProcSafe,
  stageEphemeralFiles,
  writeStagedFile,
} from "./proc.ts";
import {
  compileLeanAsync,
  encJ,
  expectedScript,
  expectedStatement,
  fileToMod,
  KERNEL_VECTOR_MODULE,
  kernelVectorAuditScript,
  kernelVectorFailure,
  kernelVectorModule,
  leadingLeanImports,
  type LeancheckerReplayModuleReport,
  listLeanFiles,
  modToFile,
  parseCrateAuditOutput,
  parseExpNorms,
  renderCrateAuditScript,
  type ReplayRunResult,
  runLeanAsync,
  runReplayAsync,
  STRICT_LEAN_FLAGS,
  summarizeReplayReport,
  topoLeanModuleOrder,
  topoWaves,
  vecHarnessCall,
  vecHarnessCargoToml,
} from "./rust-crate-lean.ts";
import {
  computeCrateSpecHash,
  type CrateRealizationStage,
  type CrateRustRealizationOutcome,
  type PreparedCrateRealization,
  prepareCrateRealization,
  rejected,
} from "./rust-crate-prepare.ts";
import { charonIncludeArgs } from "./rust-crate.ts";
import {
  classifyRustCompilerDiagnostics as clsDc,
  codeDiag,
  type CrateDiagnostic as CD,
} from "./rust-diagnostics.ts";
import { isolatedTempRoot, RUST_TOOLCHAIN_CHANNEL } from "./rust-guard.ts";
import {
  renderRustType,
  type RustFunctionSignature,
  type RustType,
} from "./rust-ir.ts";
import {
  formatSchemaIssueSummary,
  type NoStdRustRealizationConfig,
} from "./rust-spec.ts";
import { prepareRustSyntax } from "./rust-syntax.ts";
import {
  type ProbedToolchain,
  probeToolchain,
  toolchainPinIssues,
} from "./rust-toolchain.ts";
import { checkWasmAbi, formatWasmAbiFindings } from "./wasm-abi.ts";

type Extra = Parameters<typeof rejected>[0]["extra"];
type OptFiber = Fiber.Fiber<ProcResult> | "failed" | undefined;
const rej = (s: CrateRealizationStage, reason: string, extra?: Extra) =>
  rejected({ stage: s, reason, ...(extra === undefined ? {} : { extra }) });
const trimOut = (r: ProcResult) => S.trim(`${r.stderr}\n${r.stdout}`);
const olean = (src: string) => S.replace(/\.lean$/u, ".olean")(src);
const cargoEnv = (stage: string, ch: string, td: string) => ({
  RUSTUP_TOOLCHAIN: RUST_TOOLCHAIN_CHANNEL,
  CARGO_HOME: ch,
  CARGO_TARGET_DIR: join(stage, td),
});

const compileWaves = <R0 = never>(
  waves: ReadonlyArray<ReadonlyArray<string>>,
  lean: string,
  cwd: string,
  leanPath: string,
  pathOf: (n: string) => string | undefined,
  onWave?: (
    xs: ReadonlyArray<{ readonly name: string; readonly res: ProcResult }>
  ) => E.Effect<void, never, R0>
) =>
  E.reduce<
    ReadonlyArray<string>,
    { readonly name: string; readonly res: ProcResult } | undefined,
    never,
    R0
  >(
    waves,
    () => undefined,
    (acc, wave) => {
      if (acc !== undefined) return E.succeed(acc);
      return E.forEach(
        wave,
        (name) => {
          const src = pathOf(name);
          if (!src)
            return E.succeed({
              name,
              res: { code: 0, stdout: "", stderr: "" },
            });
          return compileLeanAsync({
            lean,
            src,
            outOlean: olean(src),
            cwd,
            leanPath,
          }).pipe(E.map((res) => ({ name, res })));
        },
        { concurrency: 2 }
      ).pipe(
        E.tap((xs) =>
          onWave && !A.some(xs, (c) => c.res.code !== 0) ? onWave(xs) : E.void
        ),
        E.map((xs) =>
          Option.getOrUndefined(A.findFirst(xs, (c) => c.res.code !== 0))
        )
      );
    }
  );

const runAeneas = (
  p: PreparedCrateRealization,
  t: ProbedToolchain,
  stage: string,
  ch: string,
  out: string,
  toml: string,
  lp: string
) =>
  E.gen(function* () {
    const cov = { coverage: p.coverage };
    const llbc = join(stage, `${p.req.crateManifest.crateName}.llbc`);
    const chArgs = [
      "cargo",
      "--preset=aeneas",
      `--dest-file=${llbc}`,
      ...charonIncludeArgs(p.targetPaths),
      "--",
      "--manifest-path",
      toml,
      "--lib",
    ];
    const cr = yield* runProcSafe({
      cmd: t.charon,
      args: chArgs,
      cwd: stage,
      env: cargoEnv(stage, ch, "target-charon"),
    });
    if (cr.code !== 0 || !existsSync(llbc))
      return rej("charon", `Charon failed: ${trimOut(cr)}`, cov);
    const ae = yield* runProcSafe({
      cmd: t.aeneas,
      args: ["-backend", "lean", "-dest", out, llbc],
      cwd: stage,
    });
    if (ae.code !== 0)
      return rej("aeneas", `Aeneas failed: ${trimOut(ae)}`, cov);
    const files = listLeanFiles(out);
    if (files.length === 0)
      return rej("aeneas", "Aeneas produced no Lean files", cov);
    const rel = (f: string) => S.slice(out.length + 1)(f);
    const byMod = new Map(A.map(files, (f) => [fileToMod(rel(f)), f] as const));
    const mods = A.sort([...byMod.keys()], Order.String);
    const clash = A.filter(mods, (m) => p.leanFileByName.has(m));
    if (clash.length > 0)
      return rej(
        "aeneas",
        `Aeneas output collides with bundle module: ${A.join(clash, ", ")}`,
        cov
      );
    const am = p.req.aeneasModuleName;
    if (!byMod.has(am))
      return rej(
        "aeneas",
        `aeneasModuleName ${am} is not an Aeneas-generated module (${A.join(mods, ", ")})`,
        cov
      );
    const deps = new Map(
      A.map(
        mods,
        (m) =>
          [m, leadingLeanImports(readUtf8Strict(byMod.get(m) ?? ""))] as const
      )
    );
    const topo = topoLeanModuleOrder({ names: mods, deps });
    if (topo.cycle.length > 0)
      return rej(
        "aeneas",
        `Aeneas Lean dependency cycle: ${A.join(topo.cycle, ", ")}`,
        cov
      );
    const extractionDigest = C.sha256Digest(
      encJ(
        A.map(files, (f) => ({
          path: rel(f),
          digest: C.sha256Digest(readUtf8Strict(f)),
        }))
      )
    );
    const waves = topoWaves({ order: topo.order, deps });
    const gf = yield* compileWaves(waves, t.lean, out, lp, (m) => byMod.get(m));
    if (gf)
      return rej(
        "aeneas",
        `Aeneas Lean compile failed: ${S.trim(gf.res.stderr)}`,
        {
          ...cov,
          extractionDigest,
        }
      );
    return { _tag: "Ok" as const, extractionDigest, genMods: mods };
  });

const checkAudit = (
  p: PreparedCrateRealization,
  nonce: string,
  sigs: PreparedCrateRealization["sigs"],
  exp: ProcResult,
  aud: ProcResult,
  extractionDigest: C.Sha256Digest
) => {
  const x = { coverage: p.coverage, extractionDigest };
  if (
    exp.timedOut === true ||
    exp.code !== 0 ||
    S.trim(exp.stderr) !== "" ||
    /\bwarning:/iu.test(exp.stdout) ||
    !S.includes(`EXP_DONE:${nonce}`)(exp.stdout)
  )
    return rej(
      "lean-proof",
      `Expected statement audit failed: ${trimOut(exp)}`,
      x
    );
  const em = parseExpNorms({
    lines: S.split("\n")(S.trim(exp.stdout)),
    nonce,
    count: sigs.length,
  });
  if (!em)
    return rej(
      "lean-proof",
      "Expected statement audit failed: missing or duplicate expected row",
      x
    );
  if (A.some([...em.values()], (v) => v === "" || S.includes("?")(v)))
    return rej(
      "lean-proof",
      "Expected statement audit failed: invalid expected statement",
      x
    );
  const parsed = parseCrateAuditOutput({
    nonce,
    theoremName: p.req.crateManifest.leanBundle.theoremName,
    allowedAxioms: p.allowedAxioms,
    result: aud,
  });
  if (parsed._tag === "Err") return rej("lean-proof", parsed.reason, x);
  const { norm } = parsed.value;
  const unb = A.filter(sigs, (_, i) => (em.get(String(i)) ?? "") !== norm);
  if (
    norm === "" ||
    S.includes("?")(norm) ||
    (norm !== (em.get(String(sigs.length)) ?? "") && unb.length > 0)
  ) {
    const thm = p.req.crateManifest.leanBundle.theoremName;
    const ns = A.join(
      A.map(unb, (s) => s.rustPath),
      ", "
    );
    return rej(
      "lean-proof",
      `Statement mismatch: audited theorem ${thm} does not prove equivalence for ${ns}`,
      x
    );
  }
  return undefined;
};

const ownerCrates = (
  p: PreparedCrateRealization,
  ws: string,
  ids: ReadonlyArray<string>
) => [
  ...new Map(
    A.filterMap(ids, (id) => {
      const o = p.pathById.get(id)?.owner;
      if (!o || o.main) return R.failVoid;
      return R.succeed([
        o.ownerPackage,
        { crateName: o.ownerPackage, crateDir: join(ws, o.ownerPath) },
      ] as const);
    })
  ).values(),
];

const stageVec = (
  p: PreparedCrateRealization,
  t: ProbedToolchain,
  stage: string,
  ws: string,
  crateDir: string,
  ch: string
): E.Effect<OptFiber, never, Scope.Scope> => {
  if (p.validatedVectors.length === 0)
    return E.succeed<OptFiber>(
      p.vectorPolicy === "none" ? undefined : "failed"
    );
  const dir = join(stage, "vec_harness");
  const body = A.map(p.validatedVectors, (v) =>
    A.join(
      [
        "  {",
        vecHarnessCall({
          rustPath: p.pathById.get(v.fnName)?.rustPath ?? "",
          renderedArgs: v.renderedArgs,
          returnType: v.returnType,
        }),
        `    let expected: ${v.returnType} = ${v.renderedExpected};`,
        `    if actual != expected { bad.push(${encJ(v.input.caseId)}.to_string()); }`,
        "  }",
      ],
      "\n"
    )
  );
  const toml = vecHarnessCargoToml({
    crateName: p.req.crateManifest.crateName,
    crateDir,
    ownerCrates: ownerCrates(
      p,
      ws,
      A.map(p.validatedVectors, (v) => v.fnName)
    ),
  });
  const main = `fn main() {\n  let mut bad: Vec<String> = Vec::new();\n${A.join(body, "\n")}\n  if bad.is_empty() { println!("OK"); } else { println!("BAD\\t{}", bad.join(",")); }\n}\n`;
  const tm = join(dir, "Cargo.toml");
  return stageEphemeralFiles({
    files: [
      { path: tm, data: toml },
      { path: join(dir, "src", "main.rs"), data: main },
    ],
    concurrency: 2,
  }).pipe(
    E.flatMap((ok) =>
      ok
        ? E.forkScoped(
            runProcSafe({
              cmd: t.cargo,
              args: ["run", "--quiet", "--manifest-path", tm],
              cwd: dir,
              env: cargoEnv(stage, ch, "target-vec"),
            })
          )
        : E.succeed<OptFiber>("failed")
    )
  );
};

const passesByValue = (t: RustType) =>
  t.kind === "scalar" && !S.endsWith("128")(t.scalar);

const wasmExport = (
  sig: RustFunctionSignature,
  rustPath: string,
  index: number
) => {
  const byValue = passesByValue(sig.returnType);
  const returned = renderRustType(sig.returnType);
  const params = A.map(sig.params, ({ type }, i) => {
    const rendered = renderRustType(type);
    return `a${String(i)}: ${passesByValue(type) ? rendered : `*const ${rendered}`}`;
  });
  const args = A.map(sig.params, ({ type }, i) =>
    passesByValue(type) ? `a${String(i)}` : `a${String(i)}.read()`
  );
  const call = `${rustPath}(${A.join(args, ", ")})`;
  const inputs = byValue ? params : [...params, `out: *mut ${returned}`];
  return `#[unsafe(export_name = ${encJ(sig.rustPath)})]
pub unsafe extern "C" fn export_${String(index)}(${A.join(inputs, ", ")})${byValue ? ` -> ${returned}` : ""} {
  unsafe { ${byValue ? call : `out.write(${call})`} }
}
`;
};

export const buildWasm = (i: {
  readonly p: PreparedCrateRealization;
  readonly t: ProbedToolchain;
  readonly stage: string;
  readonly ws: string;
  readonly crateDir: string;
  readonly ch: string;
}): E.Effect<R.Result<Uint8Array, string>> =>
  E.gen(function* () {
    const { p, t, stage, ws, crateDir, ch } = i;
    const target = "wasm32-unknown-unknown";
    const env = cargoEnv(stage, ch, "target-wasm");
    const cargo = (args: ReadonlyArray<string>, manifest: string) =>
      runProcSafe({
        cmd: t.cargo,
        args: [
          ...args,
          "--lib",
          "--target",
          target,
          "--manifest-path",
          manifest,
        ],
        cwd: stage,
        env,
      });
    const checked = yield* cargo(["check"], join(crateDir, "Cargo.toml"));
    if (checked.code !== 0) return R.fail(checked.stderr);
    const dir = join(stage, "wasm_harness");
    const manifest = join(dir, "Cargo.toml");
    const toml = vecHarnessCargoToml({
      crateName: p.req.crateManifest.crateName,
      crateDir,
      ownerCrates: ownerCrates(
        p,
        ws,
        A.map(p.sigs, (s) => s.rustPath)
      ),
    });
    const staged = yield* stageEphemeralFiles({
      files: [
        {
          path: manifest,
          data: `${toml}[lib]\nname = "wasm_harness"\ncrate-type = ["cdylib"]\n`,
        },
        {
          path: join(dir, "src", "lib.rs"),
          data: A.join(
            A.map(p.sigs, (sig, idx) =>
              wasmExport(sig, p.pathById.get(sig.rustPath)?.rustPath ?? "", idx)
            ),
            ""
          ),
        },
      ],
      concurrency: 2,
    });
    if (!staged) return R.fail("Failed to stage wasm32 harness");
    const built = yield* cargo(["build", "--release"], manifest);
    if (built.code !== 0) return R.fail(built.stderr);
    return R.mapError(
      R.try(() =>
        readFileSync(
          join(stage, "target-wasm", target, "release", "wasm_harness.wasm")
        )
      ),
      () => "wasm32 build produced no readable artifact"
    );
  });

export const settleWasmResult = (i: {
  readonly wr: R.Result<Uint8Array, string>;
  readonly wasmAbi: C.WasmAbiSpec | undefined;
  readonly base: Extra;
  readonly deadCodeDiags: ReadonlyArray<CD>;
}): CrateRustRealizationOutcome | undefined => {
  if (R.isFailure(i.wr)) {
    const msg = `wasm32 check failed: ${S.trim(i.wr.failure)}`;
    const d = codeDiag({ code: "CRATE_WASM_CHECK_FAILED", message: msg });
    return rej("wasm", msg, {
      ...i.base,
      diagnostics: [d, ...clsDc(i.wr.failure), ...i.deadCodeDiags],
    });
  }
  const abi = checkWasmAbi({ bytes: i.wr.success, abi: i.wasmAbi });
  if (!abi.accepted)
    return rej(
      "wasm",
      `wasm32 ABI closure failed: ${formatWasmAbiFindings(abi)}`,
      i.base
    );
  return undefined;
};

const fileDigest = (file: string): string | undefined =>
  R.getOrUndefined(
    R.try(() => createHash("sha256").update(readFileSync(file)).digest("hex"))
  );

const checkKernelVectors = (
  p: PreparedCrateRealization,
  t: ProbedToolchain,
  leanOut: string,
  leanPath: string,
  replay: E.Effect<ReplayRunResult>
): E.Effect<string | undefined> =>
  E.gen(function* () {
    const nonce = randomBytes(8).toString("hex");
    const src = join(leanOut, modToFile(KERNEL_VECTOR_MODULE));
    const audit = join(leanOut, "KernelVectorAudit.lean");
    const imports = A.filter(
      A.map(p.validated.leanFiles, (lf) => lf.moduleName),
      (m) => m !== p.req.crateManifest.leanBundle.proofModuleName
    );
    const vectors = A.map(p.validatedVectors, (v) => v.kernel);
    const staged = yield* stageEphemeralFiles({
      files: [
        { path: src, data: kernelVectorModule({ imports, vectors }) },
        {
          path: audit,
          data: kernelVectorAuditScript({
            nonce,
            imports,
            vectors,
            allowedAxioms: p.allowedAxioms,
          }),
        },
      ],
      concurrency: 2,
    });
    if (!staged) return "Failed to write kernel vector modules";
    const compiled = yield* compileLeanAsync({
      lean: t.lean,
      src,
      outOlean: olean(src),
      cwd: leanOut,
      leanPath,
    });
    if (compiled.code !== 0)
      return `Kernel vector check failed: ${trimOut(compiled)}`;
    const compiledDigest = fileDigest(olean(src));
    const [replayed, audited] = yield* E.all(
      [
        replay,
        runLeanAsync({
          lean: t.lean,
          args: [...STRICT_LEAN_FLAGS, audit],
          cwd: leanOut,
          leanPath,
        }),
      ],
      { concurrency: 2 }
    );
    return kernelVectorFailure({
      nonce,
      vectors,
      audited,
      replayed,
      compiledDigest,
      checkedDigest: fileDigest(olean(src)),
    });
  });

const checkVecResult = (
  p: PreparedCrateRealization,
  vr: ProcResult,
  base: Extra
) => {
  const out = S.trim(vr.stdout);
  if (vr.code === 0 && S.startsWith("OK")(out)) return undefined;
  const badIds = S.startsWith("BAD\t")(out)
    ? S.split(",")(S.slice(4)(out))
    : [];
  const src =
    badIds.length === 0
      ? p.validatedVectors
      : A.filter(p.validatedVectors, (v) => A.contains(badIds, v.input.caseId));
  const msg =
    vr.code !== 0
      ? `Vector harness failed: ${trimOut(vr)}`
      : `Concrete vector disagreement: ${out}`;
  return rej("vectors", msg, {
    ...base,
    concreteDisagreements: A.map(src, (v) => ({
      caseId: v.input.caseId,
      inputJson: encJ({ args: v.input.args }),
      expectedJson: encJ(v.input.expected),
      rustOutputJson: "mismatch",
      leanOutputJson: "not-run",
    })),
    diagnostics: [
      codeDiag({ code: "CRATE_VECTOR_DISAGREEMENT", message: msg }),
      ...clsDc(vr.stderr),
      ...p.deadCodeDiags,
    ],
  });
};

const executeStaged = (
  p: PreparedCrateRealization,
  cfg: Omit<NoStdRustRealizationConfig, "workspaceRoot"> | undefined,
  workspaceRoot: string,
  stage: string,
  wasmAbi: C.WasmAbiSpec | undefined
): E.Effect<CrateRustRealizationOutcome> =>
  E.scoped(
    E.gen(function* () {
      const j = (d: string) => join(stage, d);
      const [ch, chV, chW, ws, leanOut, aeOut] = [
        j("cargo-home"),
        j("cargo-home-vec"),
        j("cargo-home-wasm"),
        j("ws"),
        j("lean"),
        j("aeneas"),
      ];
      for (const d of [ch, chV, chW, ws, leanOut, aeOut])
        mkdirSync(d, { recursive: true, mode: 0o700 });
      const tool = yield* probeToolchain({
        cfg: { ...cfg, workspaceRoot },
        stage,
        cargoHome: ch,
      });
      if ("err" in tool) {
        const drift = S.startsWith("Toolchain provenance drift:")(tool.err);
        const code = drift
          ? "CRATE_TOOLCHAIN_PROVENANCE_DRIFT"
          : "CRATE_TOOLCHAIN_UNAVAILABLE";
        return rej("toolchain", tool.err, {
          coverage: p.coverage,
          diagnostics: [
            codeDiag({ code, message: tool.err }),
            ...p.deadCodeDiags,
          ],
        });
      }
      const t = tool.ok;
      const staged = yield* stageEphemeralFiles({
        files: [
          ...A.map(p.validated.files, (f) => ({
            path: join(ws, f.relativePath),
            data: p.stagedText(f.relativePath),
          })),
          ...A.map(p.validated.leanFiles, (lf) => ({
            path: join(leanOut, modToFile(lf.moduleName)),
            data: p.validated.leanContents.get(lf.relativePath) ?? "",
          })),
        ],
        concurrency: 8,
      });
      if (!staged)
        return rej("validate", "Failed to stage crate files", {
          coverage: p.coverage,
        });
      const crRoot = p.req.crateManifest.crateRoot;
      const crateDir = join(ws, crRoot === "." ? "" : crRoot);
      const crateToml = join(crateDir, "Cargo.toml");
      const crateNorm = S.replace(/-/g, "_")(p.req.crateManifest.crateName);
      const pMod = p.req.crateManifest.leanBundle.proofModuleName;
      const [bLp, aLp, fLp] = [
        A.join([leanOut, ...t.leanPaths], delimiter),
        A.join([aeOut, ...t.leanPaths], delimiter),
        A.join([leanOut, aeOut, ...t.leanPaths], delimiter),
      ];
      const chkF = new Map<string, Fiber.Fiber<ReplayRunResult>>();
      const sem = yield* Semaphore.make(2);
      const replay = (moduleName: string, cwd: string, lp: string) =>
        sem.withPermits(1)(
          runReplayAsync({
            checker: t.checker,
            moduleName,
            fresh: p.freshReplay,
            boundMs: p.maxReplayMs,
            cwd,
            leanPath: lp,
          })
        );
      const aeF = yield* E.forkScoped(
        runAeneas(p, t, stage, ch, aeOut, crateToml, aLp)
      );
      const preW = topoWaves({
        order: A.filter(p.topo.order, (m) => m !== pMod),
        deps: p.bundleDeps,
      });
      const preF = yield* E.forkScoped(
        compileWaves(
          preW,
          t.lean,
          leanOut,
          bLp,
          (bn) => {
            const lf = p.leanFileByName.get(bn);
            return lf ? join(leanOut, modToFile(lf.moduleName)) : undefined;
          },
          (xs) =>
            E.forEach(
              A.filter(xs, (c) => p.leanFileByName.has(c.name)),
              (c) =>
                E.forkScoped(replay(c.name, leanOut, bLp)).pipe(
                  E.tap((f) => E.sync(() => chkF.set(c.name, f)))
                ),
              { concurrency: 2, discard: true }
            )
        )
      );
      const vecF = yield* stageVec(p, t, stage, ws, crateDir, chV);
      if (vecF === "failed")
        return rej("vectors", "Failed to stage vector harness", {
          coverage: p.coverage,
        });
      const wasmF =
        p.req.checkWasm === true || wasmAbi !== undefined
          ? yield* E.forkScoped(
              buildWasm({ p, t, stage, ws, crateDir, ch: chW })
            )
          : undefined;
      const aeR = yield* Fiber.join(aeF);
      if (aeR._tag === "Rejected") return aeR;
      const { extractionDigest, genMods } = aeR;
      const preFail = yield* Fiber.join(preF);
      if (preFail)
        return rej(
          "lean-proof",
          `Lean compile failed (${preFail.name}): ${trimOut(preFail.res)}`,
          { coverage: p.coverage, extractionDigest }
        );

      const kernelVecF =
        p.vectorPolicy === "kernel"
          ? yield* E.forkScoped(
              checkKernelVectors(
                p,
                t,
                leanOut,
                bLp,
                replay(KERNEL_VECTOR_MODULE, leanOut, bLp)
              )
            )
          : undefined;
      const nonce = randomBytes(8).toString("hex");
      const sortedSigs = A.sort(p.sigs, byKey("rustPath"));
      const perSig = A.map(sortedSigs, (s) =>
        expectedStatement({
          sig: s,
          extracted: p.pathById.get(s.rustPath)?.leanName ?? "",
        })
      );
      const allS =
        perSig.length === 1
          ? (perSig[0] ?? "")
          : A.join(
              A.map(perSig, (s) => `(${s})`),
              " ∧ "
            );
      const expImports = A.dedupe([
        p.req.aeneasModuleName,
        ...A.filter(
          A.map(p.validated.leanFiles, (lf) => lf.moduleName),
          (m) => m !== pMod
        ),
      ]);
      const expP = join(leanOut, "ExpectedRun.lean");
      const expD = expectedScript({
        nonce,
        imports: expImports,
        statements: [...perSig, allS],
      });
      if (!(yield* writeStagedFile({ path: expP, data: expD })))
        return rej("lean-proof", "Failed to write ExpectedRun.lean", {
          coverage: p.coverage,
          extractionDigest,
        });
      const proofLf = p.leanFileByName.get(pMod);
      const proofSrc = proofLf
        ? join(leanOut, modToFile(proofLf.moduleName))
        : undefined;
      const pCompF = proofSrc
        ? yield* E.forkScoped(
            compileLeanAsync({
              lean: t.lean,
              src: proofSrc,
              outOlean: olean(proofSrc),
              cwd: leanOut,
              leanPath: fLp,
            })
          )
        : undefined;
      const expF = yield* E.forkScoped(
        runLeanAsync({
          lean: t.lean,
          args: [...STRICT_LEAN_FLAGS, expP],
          cwd: leanOut,
          leanPath: fLp,
        })
      );
      if (pCompF) {
        const pc = yield* Fiber.join(pCompF);
        if (pc.code !== 0)
          return rej(
            "lean-proof",
            `Lean compile failed (${pMod}): ${trimOut(pc)}`,
            { coverage: p.coverage, extractionDigest }
          );
      }
      const audP = join(leanOut, "AuditRun.lean");
      const audD = renderCrateAuditScript({
        nonce,
        aeneasModuleName: p.req.aeneasModuleName,
        generatedModules: genMods,
        crateNorm,
        proofModuleName: pMod,
        theoremName: p.req.crateManifest.leanBundle.theoremName,
        allowedAxioms: p.allowedAxioms,
      });
      if (!(yield* writeStagedFile({ path: audP, data: audD })))
        return rej("lean-proof", "Failed to write AuditRun.lean", {
          coverage: p.coverage,
          extractionDigest,
        });
      const audF = yield* E.forkScoped(
        runLeanAsync({
          lean: t.lean,
          args: [...STRICT_LEAN_FLAGS, audP],
          cwd: leanOut,
          leanPath: fLp,
        })
      );
      const pRepF = yield* E.forkScoped(replay(pMod, leanOut, fLp));
      chkF.set(pMod, pRepF);
      const [expR, audR] = [yield* Fiber.join(expF), yield* Fiber.join(audF)];
      const audE = checkAudit(
        p,
        nonce,
        sortedSigs,
        expR,
        audR,
        extractionDigest
      );
      if (audE) return audE;

      const mods = [...p.topo.order];
      const repMods: Array<LeancheckerReplayModuleReport> = [];
      const chkBad = yield* E.reduce(
        mods,
        ():
          | { readonly moduleName: string; readonly chk: ProcResult }
          | undefined => undefined,
        (acc, m) => {
          if (acc) return E.succeed(acc);
          const f = chkF.get(m);
          return (f ? Fiber.join(f) : replay(m, leanOut, fLp)).pipe(
            E.map((res) => {
              repMods.push(res.report);
              return res.report.passed
                ? undefined
                : { moduleName: m, chk: res.chk };
            })
          );
        }
      );
      const replayReport = summarizeReplayReport({
        fresh: p.freshReplay,
        boundMs: p.maxReplayMs,
        modules: repMods,
      });
      const base = { coverage: p.coverage, extractionDigest, replayReport };
      if (chkBad || !replayReport.bounded) {
        const slow = A.filter(
          replayReport.modules,
          (m) => m.timedOut || m.durationMs > replayReport.boundMs
        );
        const msg = chkBad
          ? `leanchecker replay failed (${chkBad.moduleName}): ${trimOut(chkBad.chk)}`
          : `leanchecker replay exceeded per-module bound (${A.join(
              A.map(slow, (m) => `${m.moduleName}=${String(m.durationMs)}ms`),
              ", "
            )}; bound=${String(replayReport.boundMs)}ms)`;
        const d = codeDiag({
          code: "CRATE_REPLAY_FAILED",
          symbol: chkBad?.moduleName ?? slow[0]?.moduleName,
          context: `fresh=${String(p.freshReplay)}; boundMs=${String(replayReport.boundMs)}`,
          message: msg,
        });
        return rej("lean-proof", msg, {
          ...base,
          diagnostics: [d, ...p.deadCodeDiags],
        });
      }
      const crateSpecHash = computeCrateSpecHash({
        crateSourceHash: p.validated.crateSourceHash,
        leanBundleHash: p.validated.leanBundleHash,
        extractionDigest,
        signatures: p.sigs,
        vectors: p.req.vectors,
        aeneasModuleName: p.req.aeneasModuleName,
        allowedAxioms: p.allowedAxioms,
        coveragePolicy: p.coveragePolicy,
        stagedSourceHash: p.stagedSourceHash,
        workspaceSubset: p.req.crateManifest.workspaceSubset === true,
        excludeCfgTest: p.req.crateManifest.excludeCfgTest === true,
        policy: p.req.crateManifest,
        vectorPolicy: p.vectorPolicy,
      });
      if (kernelVecF) {
        const msg = yield* Fiber.join(kernelVecF);
        if (msg !== undefined) return rej("vectors", msg, base);
      }
      if (vecF) {
        const vr = yield* Fiber.join(vecF);
        const ve = checkVecResult(p, vr, base);
        if (ve) return ve;
      }
      let wasmChecked = false;
      if (wasmF) {
        const wr = yield* Fiber.join(wasmF);
        const we = settleWasmResult({
          wr,
          wasmAbi,
          base,
          deadCodeDiags: p.deadCodeDiags,
        });
        if (we) return we;
        wasmChecked = true;
      }
      return {
        _tag: "Verified",
        crateSourceHash: p.validated.crateSourceHash,
        leanBundleHash: p.validated.leanBundleHash,
        extractionDigest,
        crateSpecHash,
        verifiedFunctions: p.targets,
        vectorsChecked: p.validatedVectors.length,
        vectorPolicy: p.vectorPolicy,
        ...(p.vectorsDigest === undefined
          ? {}
          : { vectorsDigest: p.vectorsDigest }),
        coverage: p.coverage,
        wasmChecked,
        kernelVersion: t.kernelVersion,
        leancheckerModules: mods,
        diagnostics: p.deadCodeDiags,
        toolchainProvenance: t.provenance,
        replayReport,
      } satisfies CrateRustRealizationOutcome;
    })
  );

export const runCrateRustRealization = (i: {
  readonly workspaceRoot: string;
  readonly request: unknown;
  readonly config?: Omit<NoStdRustRealizationConfig, "workspaceRoot">;
  readonly wasmAbi?: unknown;
}): E.Effect<CrateRustRealizationOutcome> =>
  E.suspend(() => {
    const pinIssues = toolchainPinIssues(i.config?.expectedToolchainPins);
    if (pinIssues.length > 0) {
      const message = A.join(pinIssues, "; ");
      return E.succeed(
        rej("toolchain", message, {
          diagnostics: [
            codeDiag({ code: "CRATE_TOOLCHAIN_PROVENANCE_DRIFT", message }),
          ],
        })
      );
    }
    const wasmAbi =
      i.wasmAbi === undefined
        ? R.succeed(undefined)
        : C.decodeWasmAbiSpec(i.wasmAbi);
    if (R.isFailure(wasmAbi))
      return E.succeed(
        rej(
          "wasm",
          `Invalid WASM ABI contract: ${formatSchemaIssueSummary(wasmAbi.failure)}`
        )
      );
    const realize = E.suspend(() => {
      const prep = prepareCrateRealization({
        workspaceRoot: i.workspaceRoot,
        request: i.request,
      });
      if (prep._tag === "Rejected") return E.succeed(prep);
      const stage = mkdtempSync(join(isolatedTempRoot(), "proofseam-crate-"));
      return executeStaged(
        prep.data,
        i.config,
        i.workspaceRoot,
        stage,
        wasmAbi.success
      ).pipe(
        E.catchCause((c) => E.succeed(rej("validate", String(c)))),
        E.ensuring(
          E.sync(() =>
            rmSync(stage, {
              recursive: true,
              force: true,
              maxRetries: 5,
              retryDelay: 25,
            })
          )
        )
      );
    });
    return prepareRustSyntax().pipe(
      E.matchEffect({
        onFailure: ({ message }) =>
          E.succeed(
            rej("toolchain", message, {
              diagnostics: [
                codeDiag({ code: "CRATE_TOOLCHAIN_UNAVAILABLE", message }),
              ],
            })
          ),
        onSuccess: () => realize,
      })
    );
  });
