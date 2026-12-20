import { randomBytes } from "node:crypto";
import {
  existsSync,
  mkdirSync,
  mkdtempSync,
  readFileSync,
  rmSync,
} from "node:fs";
import { delimiter, join } from "node:path";

import * as C from "@proofseam/contract";
import * as A from "effect/Array";
import * as Effect from "effect/Effect";
import * as Fiber from "effect/Fiber";
import * as Option from "effect/Option";
import * as Order from "effect/Order";
import * as R from "effect/Result";
import * as Semaphore from "effect/Semaphore";
import * as Str from "effect/String";

import { stageEphemeralFiles, writeStagedFile } from "./ephemeral-stage.ts";
import {
  byS,
  compileLeanAsync,
  encJ,
  expectedScript,
  expectedStatement,
  fileToMod,
  leadingLeanImports,
  type LeancheckerReplayModuleReport,
  listLeanFiles,
  modToFile,
  parseExpNorms,
  type ProcResult,
  renderCrateAuditScript,
  type ReplayRunResult,
  runLeanAsync,
  runProcSafe,
  runReplayAsync,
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
  prepareCrateRealization,
  rejected,
} from "./rust-crate-prepare.ts";
import { charonIncludeArgs } from "./rust-crate.ts";
import {
  classifyRustCompilerDiagnostics,
  makeCrateDiagnostic,
} from "./rust-diagnostics.ts";
import { isolatedTempRoot, RUST_TOOLCHAIN_CHANNEL } from "./rust-guard.ts";
import type {
  ConcreteDisagreement,
  NoStdRustRealizationConfig,
} from "./rust-spec.ts";
import { probeToolchain } from "./rust-toolchain.ts";

const rejectStage = (
  stage: CrateRealizationStage,
  reason: string,
  extra?: Parameters<typeof rejected>[0]["extra"]
) => rejected({ stage, reason, ...(extra === undefined ? {} : { extra }) });

export const runCrateRustRealization = (i: {
  readonly workspaceRoot: string;
  readonly request: unknown;
  readonly config?: Omit<NoStdRustRealizationConfig, "workspaceRoot">;
}): Effect.Effect<CrateRustRealizationOutcome> =>
  Effect.gen(function* () {
    const prep = prepareCrateRealization({
      workspaceRoot: i.workspaceRoot,
      request: i.request,
    });
    if (prep._tag === "Rejected") return prep;
    const {
      req,
      freshReplay,
      maxReplayMs,
      allowedAxioms,
      coveragePolicy,
      sigs,
      targets,
      validatedVectors,
      validated,
      deadCodeDiags,
      stagedText,
      stagedSourceHash,
      coverage,
      targetPaths,
      pathById,
      leanFileByName,
      bundleDeps,
      topo,
    } = prep.data;
    const stage = mkdtempSync(join(isolatedTempRoot(), "proofseam-crate-"));
    return yield* Effect.scoped(
      Effect.gen(function* () {
        const cargoHome = join(stage, "cargo-home");
        const cargoHomeVec = join(stage, "cargo-home-vec");
        const cargoHomeWasm = join(stage, "cargo-home-wasm");
        mkdirSync(cargoHome, { recursive: true, mode: 0o700 });
        mkdirSync(cargoHomeVec, { recursive: true, mode: 0o700 });
        mkdirSync(cargoHomeWasm, { recursive: true, mode: 0o700 });
        const tool = yield* probeToolchain({
          cfg: { ...i.config, workspaceRoot: i.workspaceRoot },
          stage,
          cargoHome,
        });
        if ("err" in tool) {
          const isDrift = Str.startsWith("Toolchain provenance drift:")(
            tool.err
          );
          return rejectStage("toolchain", tool.err, {
            coverage,
            diagnostics: [
              makeCrateDiagnostic({
                code: isDrift
                  ? "CRATE_TOOLCHAIN_PROVENANCE_DRIFT"
                  : "CRATE_TOOLCHAIN_UNAVAILABLE",
                severity: "error",
                category: "toolchain",
                message: tool.err,
                hint: isDrift
                  ? "Re-provision Charon, Aeneas, and Lean together so their pinned revisions and lean-toolchain match."
                  : "Ensure pinned Lean, leanchecker, cargo, Charon, and Aeneas binaries are installed and executable.",
              }),
              ...deadCodeDiags,
            ],
          });
        }
        const t = tool.ok;
        const ws = join(stage, "ws");
        const leanOut = join(stage, "lean");
        const aeneasOut = join(stage, "aeneas");
        mkdirSync(ws, { recursive: true });
        mkdirSync(leanOut, { recursive: true });
        mkdirSync(aeneasOut, { recursive: true });
        const stagedOk = yield* stageEphemeralFiles({
          files: [
            ...A.map(validated.files, (f) => ({
              path: join(ws, f.relativePath),
              data: stagedText(f.relativePath),
            })),
            ...A.map(validated.leanFiles, (lf) => ({
              path: join(leanOut, modToFile(lf.moduleName)),
              data: validated.leanContents.get(lf.relativePath) ?? "",
            })),
          ],
          concurrency: 8,
        });
        if (!stagedOk)
          return rejectStage("validate", "Failed to stage crate files", {
            coverage,
          });
        const crateDir = join(
          ws,
          req.crateManifest.crateRoot === "." ? "" : req.crateManifest.crateRoot
        );
        const crateToml = join(crateDir, "Cargo.toml");
        const crateNorm = Str.replace(/-/g, "_")(req.crateManifest.crateName);
        const llbc = join(stage, `${req.crateManifest.crateName}.llbc`);
        const proofModuleName = req.crateManifest.leanBundle.proofModuleName;
        const preBundleOrder = A.filter(
          topo.order,
          (m) => m !== proofModuleName
        );
        const bundleLeanPath = A.join([leanOut, ...t.leanPaths], delimiter);
        const aeneasLeanPath = A.join([aeneasOut, ...t.leanPaths], delimiter);
        const fullLeanPath = A.join(
          [leanOut, aeneasOut, ...t.leanPaths],
          delimiter
        );
        const leancheckerFibers = new Map<
          string,
          Fiber.Fiber<ReplayRunResult>
        >();
        const leancheckerSem = yield* Semaphore.make(2);

        const aeneasFiber = yield* Effect.forkScoped(
          Effect.gen(function* () {
            const ch = yield* runProcSafe({
              cmd: t.charon,
              args: [
                "cargo",
                "--preset=aeneas",
                `--dest-file=${llbc}`,
                ...charonIncludeArgs(targetPaths),
                "--",
                "--manifest-path",
                crateToml,
                "--lib",
              ],
              cwd: stage,
              env: {
                RUSTUP_TOOLCHAIN: RUST_TOOLCHAIN_CHANNEL,
                CARGO_HOME: cargoHome,
                CARGO_TARGET_DIR: join(stage, "target-charon"),
              },
            });
            if (ch.code !== 0 || !existsSync(llbc))
              return rejectStage(
                "charon",
                `Charon failed: ${Str.trim(`${ch.stderr}\n${ch.stdout}`)}`,
                { coverage }
              );
            const ae = yield* runProcSafe({
              cmd: t.aeneas,
              args: ["-backend", "lean", "-dest", aeneasOut, llbc],
              cwd: stage,
            });
            if (ae.code !== 0)
              return rejectStage(
                "aeneas",
                `Aeneas failed: ${Str.trim(`${ae.stderr}\n${ae.stdout}`)}`,
                { coverage }
              );
            const extracted = listLeanFiles(aeneasOut);
            if (extracted.length === 0)
              return rejectStage("aeneas", "Aeneas produced no Lean files", {
                coverage,
              });
            const genByMod = new Map(
              A.map(
                extracted,
                (p) =>
                  [fileToMod(Str.slice(aeneasOut.length + 1)(p)), p] as const
              )
            );
            const genMods = A.sort([...genByMod.keys()], Order.String);
            const clash = A.filter(genMods, (m) => leanFileByName.has(m));
            if (clash.length > 0)
              return rejectStage(
                "aeneas",
                `Aeneas output collides with bundle module: ${A.join(clash, ", ")}`,
                { coverage }
              );
            if (!genByMod.has(req.aeneasModuleName))
              return rejectStage(
                "aeneas",
                `aeneasModuleName ${req.aeneasModuleName} is not an Aeneas-generated module (${A.join(genMods, ", ")})`,
                { coverage }
              );
            const genDeps = new Map(
              A.map(
                genMods,
                (m) =>
                  [
                    m,
                    leadingLeanImports(
                      readFileSync(genByMod.get(m) ?? "", "utf8")
                    ),
                  ] as const
              )
            );
            const genTopo = topoLeanModuleOrder({
              names: genMods,
              deps: genDeps,
            });
            if (genTopo.cycle.length > 0)
              return rejectStage(
                "aeneas",
                `Aeneas Lean dependency cycle: ${A.join(genTopo.cycle, ", ")}`,
                { coverage }
              );
            const extractionDigest = C.sha256Digest(
              encJ(
                A.map(extracted, (p) => ({
                  path: Str.slice(aeneasOut.length + 1)(p),
                  digest: C.sha256Digest(readFileSync(p, "utf8")),
                }))
              )
            );
            const genWaves = topoWaves({
              order: genTopo.order,
              deps: genDeps,
            });
            const genFail = yield* Effect.reduce(
              genWaves,
              (): ProcResult | undefined => undefined,
              (acc, wave) =>
                acc !== undefined
                  ? Effect.succeed(acc)
                  : Effect.forEach(
                      wave,
                      (gm) => {
                        const p = genByMod.get(gm) ?? "";
                        return compileLeanAsync({
                          lean: t.lean,
                          src: p,
                          outOlean: Str.replace(/\.lean$/u, ".olean")(p),
                          cwd: aeneasOut,
                          leanPath: aeneasLeanPath,
                        });
                      },
                      { concurrency: 2 }
                    ).pipe(
                      Effect.map((compiled) =>
                        Option.getOrUndefined(
                          A.findFirst(compiled, (c) => c.code !== 0)
                        )
                      )
                    )
            );
            if (genFail !== undefined)
              return rejectStage(
                "aeneas",
                `Aeneas Lean compile failed: ${Str.trim(genFail.stderr)}`,
                { coverage, extractionDigest }
              );
            return {
              _tag: "Ok" as const,
              extractionDigest,
              genMods,
            };
          })
        );

        type PreBundleRes =
          | { readonly _tag: "Ok" }
          | {
              readonly _tag: "Err";
              readonly moduleName: string;
              readonly res: ProcResult;
            };
        const preBundleFiber = yield* Effect.forkScoped(
          Effect.reduce(
            topoWaves({
              order: preBundleOrder,
              deps: bundleDeps,
            }),
            (): PreBundleRes => ({ _tag: "Ok" }),
            (acc, wave) =>
              acc._tag === "Err"
                ? Effect.succeed(acc)
                : Effect.gen(function* () {
                    const compiled = yield* Effect.forEach(
                      wave,
                      (bundleName) => {
                        const lf = leanFileByName.get(bundleName);
                        if (lf === undefined)
                          return Effect.succeed({
                            bundleName,
                            res: { code: 0, stdout: "", stderr: "" },
                          });
                        const src = join(leanOut, modToFile(lf.moduleName));
                        return compileLeanAsync({
                          lean: t.lean,
                          src,
                          outOlean: Str.replace(/\.lean$/u, ".olean")(src),
                          cwd: leanOut,
                          leanPath: bundleLeanPath,
                        }).pipe(Effect.map((res) => ({ bundleName, res })));
                      },
                      { concurrency: 2 }
                    );
                    const failed = A.findFirst(
                      compiled,
                      (item) => item.res.code !== 0
                    );
                    if (failed._tag === "Some")
                      return {
                        _tag: "Err" as const,
                        moduleName: failed.value.bundleName,
                        res: failed.value.res,
                      };
                    yield* Effect.forEach(
                      A.filter(compiled, (item) =>
                        leanFileByName.has(item.bundleName)
                      ),
                      (item) =>
                        Effect.forkScoped(
                          leancheckerSem.withPermits(1)(
                            runReplayAsync({
                              checker: t.checker,
                              moduleName: item.bundleName,
                              fresh: freshReplay,
                              boundMs: maxReplayMs,
                              cwd: leanOut,
                              leanPath: bundleLeanPath,
                            })
                          )
                        ).pipe(
                          Effect.tap((chkFiber) =>
                            Effect.sync(() => {
                              leancheckerFibers.set(item.bundleName, chkFiber);
                            })
                          )
                        ),
                      { concurrency: 2 }
                    );
                    return { _tag: "Ok" as const };
                  })
          )
        );

        let vecFiber: Fiber.Fiber<ProcResult> | undefined;
        if (validatedVectors.length > 0) {
          const harness = join(stage, "vec_harness");
          const lines: Array<string> = [
            "fn main() {",
            "  let mut bad: Vec<String> = Vec::new();",
          ];
          for (const vv of validatedVectors) {
            lines.push("  {");
            lines.push(
              vecHarnessCall({
                rustPath: pathById.get(vv.fnName)?.rustPath ?? "",
                renderedArgs: vv.renderedArgs,
                returnType: vv.returnType,
              })
            );
            lines.push(
              `    let expected: ${vv.returnType} = ${vv.renderedExpected};`
            );
            lines.push(
              `    if actual != expected { bad.push(${encJ(vv.input.caseId)}.to_string()); }`
            );
            lines.push("  }");
          }
          lines.push(
            '  if bad.is_empty() { println!("OK"); } else { println!("BAD\\t{}", bad.join(",")); }',
            "}"
          );
          const harnessOk = yield* stageEphemeralFiles({
            files: [
              {
                path: join(harness, "Cargo.toml"),
                data: vecHarnessCargoToml({
                  crateName: req.crateManifest.crateName,
                  crateDir,
                  ownerCrates: A.dedupeWith(
                    A.filterMap(validatedVectors, (vv) => {
                      const o = pathById.get(vv.fnName)?.owner;
                      return o === undefined || o.main
                        ? R.failVoid
                        : R.succeed({
                            crateName: o.ownerPackage,
                            crateDir: join(ws, o.ownerPath),
                          });
                    }),
                    (a, b) => a.crateName === b.crateName
                  ),
                }),
              },
              {
                path: join(harness, "src", "main.rs"),
                data: A.join(lines, "\n") + "\n",
              },
            ],
            concurrency: 2,
          });
          if (!harnessOk)
            return rejectStage("vectors", "Failed to stage vector harness", {
              coverage,
            });
          vecFiber = yield* Effect.forkScoped(
            runProcSafe({
              cmd: t.cargo,
              args: [
                "run",
                "--quiet",
                "--manifest-path",
                join(harness, "Cargo.toml"),
              ],
              cwd: harness,
              env: {
                RUSTUP_TOOLCHAIN: RUST_TOOLCHAIN_CHANNEL,
                CARGO_HOME: cargoHomeVec,
                CARGO_TARGET_DIR: join(stage, "target-vec"),
              },
            })
          );
        }

        const wasmFiber =
          req.checkWasm === true
            ? yield* Effect.forkScoped(
                runProcSafe({
                  cmd: t.cargo,
                  args: [
                    "check",
                    "--lib",
                    "--target",
                    "wasm32-unknown-unknown",
                    "--manifest-path",
                    crateToml,
                  ],
                  cwd: stage,
                  env: {
                    RUSTUP_TOOLCHAIN: RUST_TOOLCHAIN_CHANNEL,
                    CARGO_HOME: cargoHomeWasm,
                    CARGO_TARGET_DIR: join(stage, "target-wasm"),
                  },
                })
              )
            : undefined;

        const aeneasRes = yield* Fiber.join(aeneasFiber);
        if (aeneasRes._tag === "Rejected") return aeneasRes;
        const { extractionDigest, genMods } = aeneasRes;

        const preBundleRes = yield* Fiber.join(preBundleFiber);
        if (preBundleRes._tag === "Err")
          return rejectStage(
            "lean-proof",
            `Lean compile failed (${preBundleRes.moduleName}): ${Str.trim(`${preBundleRes.res.stderr}\n${preBundleRes.res.stdout}`)}`,
            { coverage, extractionDigest }
          );

        const nonce = randomBytes(8).toString("hex");
        const sortedSigs = A.sort(sigs, byS("rustPath"));
        const perSigStatements = A.map(sortedSigs, (s) =>
          expectedStatement({
            sig: s,
            extracted: pathById.get(s.rustPath)?.leanName ?? "",
          })
        );
        const allStatement =
          perSigStatements.length === 1
            ? (perSigStatements[0] ?? "")
            : A.join(
                A.map(perSigStatements, (s) => `(${s})`),
                " ∧ "
              );
        const expImports = A.dedupe([
          req.aeneasModuleName,
          ...A.filter(
            A.map(validated.leanFiles, (lf) => lf.moduleName),
            (m) => m !== proofModuleName
          ),
        ]);
        const expPath = join(leanOut, "ExpectedRun.lean");
        const expWrote = yield* writeStagedFile({
          path: expPath,
          data: expectedScript({
            nonce,
            imports: expImports,
            statements: [...perSigStatements, allStatement],
          }),
        });
        if (!expWrote)
          return rejectStage("lean-proof", "Failed to write ExpectedRun.lean", {
            coverage,
            extractionDigest,
          });

        const proofLf = leanFileByName.get(proofModuleName);
        const proofCompileFiber =
          proofLf === undefined
            ? undefined
            : yield* Effect.forkScoped(
                compileLeanAsync({
                  lean: t.lean,
                  src: join(leanOut, modToFile(proofLf.moduleName)),
                  outOlean: Str.replace(
                    /\.lean$/u,
                    ".olean"
                  )(join(leanOut, modToFile(proofLf.moduleName))),
                  cwd: leanOut,
                  leanPath: fullLeanPath,
                })
              );
        const expFiber = yield* Effect.forkScoped(
          runLeanAsync({
            lean: t.lean,
            args: [expPath],
            cwd: leanOut,
            leanPath: fullLeanPath,
          })
        );

        if (proofCompileFiber !== undefined) {
          const proofCompile = yield* Fiber.join(proofCompileFiber);
          if (proofCompile.code !== 0)
            return rejectStage(
              "lean-proof",
              `Lean compile failed (${proofModuleName}): ${Str.trim(`${proofCompile.stderr}\n${proofCompile.stdout}`)}`,
              { coverage, extractionDigest }
            );
        }

        const auditPath = join(leanOut, "AuditRun.lean");
        const auditWrote = yield* writeStagedFile({
          path: auditPath,
          data: renderCrateAuditScript({
            nonce,
            aeneasModuleName: req.aeneasModuleName,
            generatedModules: genMods,
            crateNorm,
            proofModuleName,
            theoremName: req.crateManifest.leanBundle.theoremName,
            allowedAxioms,
          }),
        });
        if (!auditWrote)
          return rejectStage("lean-proof", "Failed to write AuditRun.lean", {
            coverage,
            extractionDigest,
          });
        const auditFiber = yield* Effect.forkScoped(
          runLeanAsync({
            lean: t.lean,
            args: [auditPath],
            cwd: leanOut,
            leanPath: fullLeanPath,
          })
        );
        const proofCheckerFiber = yield* Effect.forkScoped(
          leancheckerSem.withPermits(1)(
            runReplayAsync({
              checker: t.checker,
              moduleName: proofModuleName,
              fresh: freshReplay,
              boundMs: maxReplayMs,
              cwd: leanOut,
              leanPath: fullLeanPath,
            })
          )
        );
        leancheckerFibers.set(proofModuleName, proofCheckerFiber);

        const expRes = yield* Fiber.join(expFiber);
        const expOut = `${expRes.stdout}\n${expRes.stderr}`;
        if (
          expRes.code !== 0 ||
          !Str.includes(`EXP_DONE:${nonce}`)(expRes.stdout)
        )
          return rejectStage(
            "lean-proof",
            `Expected statement audit failed: ${Str.trim(expOut)}`,
            { coverage, extractionDigest }
          );
        const expMap = parseExpNorms({
          lines: Str.split("\n")(Str.trim(expRes.stdout)),
          nonce,
          count: sortedSigs.length,
        });
        if (expMap === undefined)
          return rejectStage(
            "lean-proof",
            "Expected statement audit failed: missing or duplicate expected row",
            { coverage, extractionDigest }
          );
        let expInvalid = false;
        for (const v of expMap.values())
          if (v === "" || Str.includes("?")(v)) expInvalid = true;
        if (expInvalid)
          return rejectStage(
            "lean-proof",
            "Expected statement audit failed: invalid expected statement",
            { coverage, extractionDigest }
          );

        const aud = yield* Fiber.join(auditFiber);
        const audOut = `${aud.stdout}\n${aud.stderr}`;
        if (aud.code !== 0 || !Str.includes(`DONE:${nonce}`)(audOut))
          return rejectStage(
            "lean-proof",
            `Kernel audit failed: ${Str.trim(audOut)}`,
            { coverage, extractionDigest }
          );
        if (
          !A.some(Str.split("\n")(audOut), (l) =>
            Str.startsWith(`THM:${nonce}:`)(l)
          )
        )
          return rejectStage("lean-proof", "Kernel audit missing theorem row", {
            coverage,
            extractionDigest,
          });
        const normLine = A.findFirst(Str.split("\n")(audOut), (l) =>
          Str.startsWith(`NORM:${nonce}:`)(l)
        );
        if (normLine._tag === "None")
          return rejectStage("lean-proof", "Kernel audit missing NORM row", {
            coverage,
            extractionDigest,
          });
        const audNorm = Str.slice(`NORM:${nonce}:`.length)(normLine.value);
        const expAll = expMap.get(String(sortedSigs.length)) ?? "";
        const unbound = A.filter(
          sortedSigs,
          (s, idx) => (expMap.get(String(idx)) ?? "") !== audNorm
        );
        if (
          audNorm === "" ||
          Str.includes("?")(audNorm) ||
          (audNorm !== expAll && unbound.length > 0)
        )
          return rejectStage(
            "lean-proof",
            `Statement mismatch: audited theorem ${req.crateManifest.leanBundle.theoremName} does not prove equivalence for ${A.join(
              A.map(unbound, (s) => s.rustPath),
              ", "
            )}`,
            { coverage, extractionDigest }
          );

        type CheckerFail =
          | { readonly moduleName: string; readonly chk: ProcResult }
          | undefined;
        const leancheckerModules = [...topo.order];
        const replayModuleReports: Array<LeancheckerReplayModuleReport> = [];
        const chkFailed = yield* Effect.reduce(
          leancheckerModules,
          (): CheckerFail => undefined,
          (acc, m) => {
            if (acc !== undefined) return Effect.succeed(acc);
            const chkFiber = leancheckerFibers.get(m);
            const run =
              chkFiber === undefined
                ? leancheckerSem.withPermits(1)(
                    runReplayAsync({
                      checker: t.checker,
                      moduleName: m,
                      fresh: freshReplay,
                      boundMs: maxReplayMs,
                      cwd: leanOut,
                      leanPath: fullLeanPath,
                    })
                  )
                : Fiber.join(chkFiber);
            return run.pipe(
              Effect.map((res) => {
                replayModuleReports.push(res.report);
                return res.chk.code !== 0 || res.report.timedOut
                  ? { moduleName: m, chk: res.chk }
                  : undefined;
              })
            );
          }
        );
        const replayReport = summarizeReplayReport({
          fresh: freshReplay,
          boundMs: maxReplayMs,
          modules: replayModuleReports,
        });
        if (chkFailed !== undefined) {
          const msg = `leanchecker replay failed (${chkFailed.moduleName}): ${Str.trim(`${chkFailed.chk.stderr}\n${chkFailed.chk.stdout}`)}`;
          return rejectStage("lean-proof", msg, {
            coverage,
            extractionDigest,
            replayReport,
            diagnostics: [
              makeCrateDiagnostic({
                code: "CRATE_REPLAY_FAILED",
                severity: "error",
                category: "replay",
                symbol: chkFailed.moduleName,
                context: freshReplay
                  ? `fresh=true; boundMs=${String(maxReplayMs)}`
                  : `fresh=false; boundMs=${String(maxReplayMs)}`,
                message: msg,
                hint: "Ensure compiled .olean modules pass leanchecker replay within the configured maxReplayMs bound.",
              }),
              ...deadCodeDiags,
            ],
          });
        }
        if (!replayReport.bounded) {
          const slow = A.filter(
            replayReport.modules,
            (m) => m.timedOut || m.durationMs > replayReport.boundMs
          );
          const detail = A.join(
            A.map(slow, (m) => `${m.moduleName}=${String(m.durationMs)}ms`),
            ", "
          );
          const msg = `leanchecker replay exceeded per-module bound (${detail}; bound=${String(replayReport.boundMs)}ms)`;
          return rejectStage("lean-proof", msg, {
            coverage,
            extractionDigest,
            replayReport,
            diagnostics: [
              makeCrateDiagnostic({
                code: "CRATE_REPLAY_FAILED",
                severity: "error",
                category: "replay",
                symbol: slow[0]?.moduleName,
                context: `fresh=${String(freshReplay)}; totalDurationMs=${String(replayReport.totalDurationMs)}; boundMs=${String(replayReport.boundMs)}`,
                message: msg,
                hint: "Increase maxReplayMs or split large proof modules to keep per-module replay bounded.",
              }),
              ...deadCodeDiags,
            ],
          });
        }

        const crateSpecHash = computeCrateSpecHash({
          crateSourceHash: validated.crateSourceHash,
          leanBundleHash: validated.leanBundleHash,
          extractionDigest,
          signatures: sigs,
          vectors: req.vectors,
          aeneasModuleName: req.aeneasModuleName,
          allowedAxioms,
          coveragePolicy,
          stagedSourceHash,
          workspaceSubset: req.crateManifest.workspaceSubset === true,
          excludeCfgTest: req.crateManifest.excludeCfgTest === true,
        });

        if (vecFiber !== undefined) {
          const vr = yield* Fiber.join(vecFiber);
          const vOut = Str.trim(vr.stdout);
          if (vr.code !== 0 || !Str.startsWith("OK")(vOut)) {
            const badIds = Str.startsWith("BAD\t")(vOut)
              ? Str.split(",")(Str.slice(4)(vOut))
              : [];
            const src =
              badIds.length === 0
                ? validatedVectors
                : A.filter(validatedVectors, (vv) =>
                    A.some(badIds, (id) => id === vv.input.caseId)
                  );
            const disagreements: Array<ConcreteDisagreement> = A.map(
              src,
              (vv) => ({
                caseId: vv.input.caseId,
                inputJson: encJ({ args: vv.input.args }),
                expectedJson: encJ(vv.input.expected),
                rustOutputJson: "mismatch",
                leanOutputJson: "not-run",
              })
            );
            const compilerDeadCode = classifyRustCompilerDiagnostics(vr.stderr);
            const msg =
              vr.code !== 0
                ? `Vector harness failed: ${Str.trim(`${vr.stderr}\n${vr.stdout}`)}`
                : `Concrete vector disagreement: ${vOut}`;
            return rejectStage("vectors", msg, {
              coverage,
              extractionDigest,
              concreteDisagreements: disagreements,
              replayReport,
              diagnostics: [
                makeCrateDiagnostic({
                  code: "CRATE_VECTOR_DISAGREEMENT",
                  severity: "error",
                  category: "vectors",
                  message: msg,
                  hint:
                    vr.code !== 0
                      ? "Ensure target functions and enclosing modules are pub so the vector harness can call them."
                      : "Reconcile the Rust implementation with the failing conformance vectors.",
                }),
                ...compilerDeadCode,
                ...deadCodeDiags,
              ],
            });
          }
        }

        let wasmChecked = false;
        if (wasmFiber !== undefined) {
          const wr = yield* Fiber.join(wasmFiber);
          if (wr.code !== 0) {
            const compilerDeadCode = classifyRustCompilerDiagnostics(wr.stderr);
            const msg = `wasm32 check failed: ${Str.trim(wr.stderr)}`;
            return rejectStage("wasm", msg, {
              coverage,
              extractionDigest,
              replayReport,
              diagnostics: [
                makeCrateDiagnostic({
                  code: "CRATE_WASM_CHECK_FAILED",
                  severity: "error",
                  category: "wasm",
                  message: msg,
                  hint: "Ensure the crate builds cleanly for wasm32-unknown-unknown under strict no_std rules.",
                }),
                ...compilerDeadCode,
                ...deadCodeDiags,
              ],
            });
          }
          wasmChecked = true;
        }

        const out: CrateRustRealizationOutcome = {
          _tag: "Verified",
          crateSourceHash: validated.crateSourceHash,
          leanBundleHash: validated.leanBundleHash,
          extractionDigest,
          crateSpecHash,
          verifiedFunctions: targets,
          vectorsChecked: validatedVectors.length,
          coverage,
          wasmChecked,
          kernelVersion: t.kernelVersion,
          leancheckerModules,
          diagnostics: deadCodeDiags,
          toolchainProvenance: t.provenance,
          replayReport,
        };
        return out;
      })
    ).pipe(
      Effect.catchCause((cause) =>
        Effect.succeed(rejectStage("validate", String(cause)))
      ),
      Effect.ensuring(
        Effect.sync(() => {
          rmSync(stage, {
            recursive: true,
            force: true,
            maxRetries: 5,
            retryDelay: 25,
          });
        })
      )
    );
  });
